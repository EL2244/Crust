import Refine.NilasRoot.Proof.Game.Moves
import Refine.NilasRoot.Main
import Refine.NilasRoot.Witness.Serial
import Refine.Nilas.Witness.Control
/-!
# Controls for the game under a root: both terms are needed

The root here holds the key vector 0, under which anyone signs, and the identity keys bind nothing. One adversary forges the
root's signature and sends no request, and the adversary of Nilas's game that the reduction makes of it never wins. Then the root
is made ideal: its test also asks that it has signed the message, so no forger wins against it. Two adversaries take a certificate
on false vouches through an approver of the crate, one in each format, and show the signature that this root gives. So neither
term of the bound can be left out.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas Refine.Nilas.Code ShortLived.Witness
open _root_.NilasRoot (Root sharedH certContext)

abbrev none₀ : _root_.NilasRoot.Oracles := ⟨Empty, fun _ => Unit, nofun⟩
/-- One signer under the key vector 0, which notes the messages that it signs. If `ideal` holds, its test asks for a noted message. -/
abbrev signer (ideal : Prop) : Root (sharedH.sum none₀) where
  I := Unit
  Q := Bytes
  σ := List Bytes
  R _ := Option Sig
  first := pure ((), [])
  host m s := (some ·, m :: s) <$> zeroSig (fun y => call (R := (sharedH.sum none₀).V) (.inl y)) (0, 0) m
  Key := Unit
  Witness := Sig
  names m := some ((), m)
  took _ _ := true
  valid _ m σ s := (· ∧ (ideal → m ∈ s)) <$> accepts (fun y => call (R := (sharedH.sum none₀).V) (.inl y)) 55 (.of (0, 0) 0) m σ
  enough _ _ l := l ≠ []
/-- At each threshold all three adversaries win for sure. For the first, the term of Nilas's game is 0. For the last two, the term
of the root is 0. They leave Nilas's parties alone, their one request is passed, and they end in the plain and in the X.509 format. -/
def TermsAreNeeded : Prop := ∀ (T : ℕ) (row : ShortLived.Row), let Y : Setting := ⟨T, row, lax, .MlDsa87⟩
  2 ≤ T → Y.Ok → ∃ (C : Calls Y) (W : Tester C.toOutside),
    (∃ (F : Face Y (signer False)) (A : Adversary F), Counted A 6 0 0 1 ∧ chance F C.toOutside 1 A = 1 ∧
      Nilas.chance Y.P Y.I 1 (toNilas F W C.mat 1 A) = 0) ∧
    (∀ B, (signer True).forge B = 0) ∧ ∃ F : Face Y (signer True), ∀ x509 : Bool,
    ∃ A : Adversary F, Counted A 4 1 0 1 ∧ chance F C.toOutside 1 A = 1 ∧ ∀ (t : Tables Y none₀) i s, s.passes = [] →
      ∀ r ∈ (Common.fixed t ((A i).serve (host F C.toOutside (C.O t.nilas i.2.1) i) s)).support,
        r.2.leaf = s.leaf ∧ r.2.passes.length = 1 ∧ r.1.x509.isSome = x509

open Aeneas Aeneas.Std Result Rust nilas nilas_root Classical MeasureTheory
set_option maxRecDepth 10000
variable (b : Prop) (T : ℕ) (row : ShortLived.Row)
def face : Face (laxly T row) (signer b) := ⟨Unit, id, fun _ _ σ => σ, fun _ _ _ => .of (0, 0) 0, fun _ _ m s => b → m ∈ s,
  fun _ _ _ _ => True, True, fun _ _ _ => True, fun t _ _ _ _ => (fixed_ofRoot t _).trans (Hop.fixed_map ..),
  fun _ _ _ w _ _ => ⟨(), w, rfl, rfl⟩⟩
def tester : Tester (laxCalls T row).toOutside := ⟨fun a pk m σ => if pk.length = 1952 then
    (σ.length = 3309 ∧ (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧ ·) <$> accepts call 55 (keyOf (fun _ => a.2) pk) m (sigOf σ)
  else pure True, fun g a pk m σ => by
    unfold setOf; split
    · have e := Nilas.Split.fixed_accepts (P := (laxly T row).P) (I := (laxly T row).I) g (keyOf (fun _ => a.2) pk) m (sigOf σ)
      refine (congrArg (Common.fixed g) (_root_.NilasRoot.via_map ..)).trans ((fixed_map ..).trans ?_)
      rw [show Common.fixed g (Prog.via Nilas.hashH (accepts call 55 (keyOf (fun _ => a.2) pk) m (sigOf σ))) = _ from e, PMF.pure_map, lax_verify, e]
      exact congrArg PMF.pure (propext (by
        simp only [true_or, true_implies]
        exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun w => by rw [eq_true w], fun w => pure_inj w ▸ trivial⟩))
    · exact congrArg PMF.pure (eq_true ((lax_verify T row g a 87 pk m σ).2 fun c => absurd c (by decide))).symm,
  _, fun g a => serial_with _ g a _, _, fun g a => apart_with _ g a _⟩
/-- The game's matrix under a seed that is not the root's, since the verifier refuses the root's own key. -/
def away (a : Rho × Mat) : Rho × Mat := (1, a.2)
/-- The string for the key vector 0 under the list's hash `h`, and the forgery with the root's signature `σr`. -/
def stringOf (h : Dig) (a : Rho × Mat) : Bytes := List.ofFn h ++ (PK.of a 0).encode ++ (terms Nilas.Witness.plainTerms).bytes
def shown (l c : Bytes) (h : Dig) (a : Rho × Mat) (σr σ : Sig) : Output Unit := ⟨(), slice (stringOf h a ++ Fips204.encodeSig σr), none, 0#u64,
  slice [], slice [], [slice (Fips204.encodeSig σ)], slice l, slice c⟩
def hashed (x : Bytes) : Prog (Move (laxly T row) (signer b)) Move.Reply Out := call (R := Move.Reply) (Move.leaf (.point (.h x)))
def alone : Adversary (face b T row) := fun i => do
  let σr ← zeroSig (hashed b T row) (0, 0) (Nilas.formatted certContext (stringOf 0 (away i.2.1)))
  pure (shown [] [] 0 (away i.2.1) σr (← zeroSig (hashed b T row) (away i.2.1) (Nilas.formatted [] [])))
def anyTerms : Policy := ⟨0#u64, 0#u64, .new U8⟩
def asking : Adversary (face b T row) := fun i => do
  let h ← call (R := Move.Reply) (Move.leaf (.point (.list (listOf (listBytes T)).1)))
  let r ← call (R := Move.Reply) (Move.approve (Nilas.formatted certContext (stringOf h (away i.2.1))) (slice (listBytes T)) anyTerms
    (slice (certBytes T (away i.2.1))) 0#u64 none)
  pure (shown (listBytes T) (certBytes T (away i.2.1)) h (away i.2.1) (r.join.getD ⟨[], 0, 0⟩) (← zeroSig (hashed b T row) (away i.2.1) (Nilas.formatted [] [])))

/-- An anchor whose digest is zero, and the X.509 string for the same key and terms. -/
def model : _root_.NilasRoot.X509.Anchor := ⟨18, .replicate 56 0⟩
def anchor : x509.Anchor := ⟨.MlDsa65, Nilas.Witness.vecOf (.replicate 1952 0), Nilas.Witness.vecOf model.name,
  Nilas.Witness.vecOf model.digest⟩
def tbs (h : Dig) (a : Rho × Mat) : Bytes := (_root_.NilasRoot.X509.string model (first 0 20) (List.ofFn h) (PK.of a 0).encode
  (terms Nilas.Witness.plainTerms)).getD []
def read (h : Dig) (a : Rho × Mat) (σr σ : Sig) : Output Unit :=
  { shown (listBytes T) (certBytes T a) h a σr σ with x509 := some (tbs h a, Fips204.encodeSig σr) }
def reading : Adversary (face b T row) := fun i => do
  let h ← call (R := Move.Reply) (Move.leaf (.point (.list (listOf (listBytes T)).1)))
  let r ← call (R := Move.Reply) (Move.approve (Nilas.formatted [] (tbs h (away i.2.1))) (slice (listBytes T)) anyTerms
    (slice (certBytes T (away i.2.1))) 0#u64 (some anchor))
  pure (read T h (away i.2.1) (r.join.getD ⟨[], 0, 0⟩) (← zeroSig (hashed b T row) (away i.2.1) (Nilas.formatted [] [])))

theorem anchor_holds : anchorOf anchor = model ∧ HoldsAnchor anchor (anchorOf anchor) := by
  have big := Nilas.Witness.max_ge
  have e : anchorOf anchor = model := congrArg (_root_.NilasRoot.X509.Anchor.mk 18)
    (Nilas.Witness.vecOf_bytes (by rw [model, List.length_replicate]; omega))
  refine ⟨e, rfl, rfl, by rw [e]; exact List.length_replicate, ?_, ?_⟩
  · rw [e]; exact Nilas.Witness.vecOf_bytes (le_trans (by decide : model.name.length ≤ 64) (by omega))
  · show (Nilas.Witness.vecOf _).val.length = 1952
    rw [← bytes_length, Nilas.Witness.vecOf_bytes (by rw [List.length_replicate]; omega), List.length_replicate]
theorem tbs_eq (h a) : _root_.NilasRoot.X509.string model (first 0 20) (List.ofFn h) (PK.of a 0).encode
    (terms Nilas.Witness.plainTerms) = some (tbs h a) := by
  rw [tbs, _root_.NilasRoot.X509.string, if_pos (by rw [Nilas.Witness.terms_plain, encode_len]; simp)]; rfl
theorem string_length (h a) : (stringOf h a).length = 2033 := by
  simp [stringOf, encode_len, Nilas.Witness.plain_bytes]
variable {b T row} (t : Tables (laxly T row) none₀) (a : Rho × Mat)
abbrev H₀ (y : Bytes) : Out := t.nilas (.h y)
theorem zero_passes (a' : Rho × Mat) (m : Bytes) : (Fips204.encodeSig (zeroAt (H₀ t) a' m)).length = 3309 ∧
    ((laxCalls T row).O t.nilas a').verify 65 (PK.of a' 0).encode m (Fips204.encodeSig (zeroAt (H₀ t) a' m)) = true := by
  obtain ⟨s1, s2, s3⟩ := sig_zero (ct := (zeroAt (H₀ t) a' m).ct) (by rw [zeroAt, take, List.length_take, List.length_ofFn]; rfl)
  refine ⟨s1, (lax_verify ..).2 fun _ => ⟨s1, s2, ?_⟩⟩
  rw [keyOf_zero]
  exact (congrArg (fun σ => Common.fixed t.nilas (accepts _ 55 _ m σ)) s3).trans
    (accepts_zero (g := t.nilas) (hash := Nilas.hashH) (fun _ => rfl) a' m)
theorem away_passes (m : Bytes) : (Fips204.encodeSig (zeroAt (H₀ t) (away a) m)).length = 3309 ∧
    ((laxCalls T row).O t.nilas a).verify 0 (PK.of (away a) 0).encode m (Fips204.encodeSig (zeroAt (H₀ t) (away a) m)) = true :=
  ⟨(zero_passes t (away a) m).1, (lax_verify ..).2 fun _ => (lax_verify ..).1 (zero_passes t (away a) m).2 (.inl rfl)⟩
theorem away_ne (a : Rho × Mat) : (PK.of (away a) 0).encode ≠ (PK.of (0, 0) 0).encode :=
  fun e => absurd (congrFun (PK.encode_inj e).1 0) (show (1 : Fin 256) ≠ 0 by decide)
theorem shown_verdict (l' c' : Bytes) (h : Dig) : verdict ((laxCalls T row).X ((laxCalls T row).O t.nilas (0, 0)))
    ((laxCalls T row).X ((laxCalls T row).O t.nilas a)) (slice (PK.of (0, 0) 0).encode)
    (shown l' c' h (away a) (zeroAt (H₀ t) (0, 0) (Nilas.formatted certContext (stringOf h (away a)))) (zeroAt (H₀ t) (away a) (Nilas.formatted [] []))) =
      some (some (stringOf h (away a))) := by
  have big := Nilas.Witness.max_ge
  obtain ⟨r1, r2⟩ := zero_passes t (0, 0) (Nilas.formatted certContext (stringOf h (away a)))
  obtain ⟨s1, s2⟩ := away_passes t a (Nilas.formatted [] [])
  generalize zeroAt (H₀ t) (0, 0) _ = σr at r1 r2 ⊢
  have l := string_length h (away a)
  have ec := slice_bytes (x := stringOf h (away a) ++ Fips204.encodeSig σr) (by rw [List.length_append]; omega)
  obtain ⟨hstr, -, hchk⟩ := (refines.2 ((laxCalls T row).O t.nilas (0, 0))).2.1
  obtain ⟨rc, erc, post⟩ := WP.spec_imp_exists (hchk { toExt := (laxCalls T row).X _ } .MlDsa65 (slice (PK.of (0, 0) 0).encode)
    (slice (stringOf h (away a) ++ Fips204.encodeSig σr)) ((laxCalls T row).runs t.nilas (0, 0)).1
    (by rw [← bytes_length, ec, List.length_append]; omega))
  have d64 : (stringOf h (away a) ++ Fips204.encodeSig σr).drop 64 =
      (PK.of (away a) 0).encode ++ ((terms Nilas.Witness.plainTerms).bytes ++ Fips204.encodeSig σr) := by
    simp only [stringOf, List.append_assoc]; exact Nilas.Witness.drop_append_ofFn ..
  have d : (stringOf h (away a) ++ Fips204.encodeSig σr).drop 2016 = (terms Nilas.Witness.plainTerms).bytes ++ Fips204.encodeSig σr := by
    rw [show 2016 = 64 + 1952 from rfl, ← List.drop_drop, d64, List.drop_left' (encode_len _)]
  simp only [ec, d, Nilas.Witness.termsOf_plain, List.take_left' l, List.drop_left' l, d64, List.take_left' (encode_len _),
    slice_bytes (x := (PK.of (0, 0) 0).encode) (by rw [encode_len]; omega)] at post
  rw [if_neg (away_ne a), if_pos (by exact r2)] at post
  obtain ⟨k, rfl, -, k1, k2, k3, -⟩ := post
  have e0 := slice_bytes (x := []) (by simp)
  rw [Nilas.Witness.terms_plain] at k3
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (verifiesSignature _ _ k 0#u64 (slice []) (slice [])
    (slice (Fips204.encodeSig (zeroAt (H₀ t) (away a) (Nilas.formatted [] [])))) ((laxCalls T row).runs t.nilas a).1)
  obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k3).le, Nat.zero_le _⟩, by rw [← bytes_length, e0]; simp, by
    rw [k2, e0, slice_bytes (s1.le.trans (by decide))]; exact s2⟩
  obtain ⟨st, est, hst⟩ := WP.spec_imp_exists (hstr k (by
    have a2 := congrArg List.length k2
    have a3 := congrArg (·.free.length) k3
    simp only [bytes_length, encode_len, terms, List.length_nil] at a2 a3
    omega))
  rw [k1, k2, k3, ← Nilas.Witness.terms_plain, show (stringOf h (away a) ++ Fips204.encodeSig σr).take 64 = List.ofFn h by
    simp only [stringOf, List.append_assoc]; exact List.take_left' List.length_ofFn] at hst
  replace hst : bytes st.val = stringOf h (away a) := hst
  simp only [verdict, shown, value_ok erc, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok eb, value_ok est,
    Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id, Bool.and_true, if_true, hst]
theorem shown_wins (l' c' : Bytes) (h : Dig) (s : State (signer b)) (g : b → Nilas.formatted certContext (stringOf h (away a)) ∈ s.held)
    (w : s.passes = [] ∨ Fits (laxly T row) (bytes (slice l').val) ∧ ∃ y ∈ s.passes, y.list = slice l' ∧ y.cert = slice c' ∧ y.move = Nilas.formatted certContext (stringOf h (away a)) ∧
        ∃ j ∈ ((bytes (slice c').val).drop 1).take T, ∃ p y, s.leaf.parties[p]? = some y ∧ p ∉ s.leaf.corrupt ∧
          (listOf (bytes (slice l').val)).1.key j.val = some y.key ∧ s.leaf.log = []) :
    wins (face b T row) (laxCalls T row).toOutside t a (shown l' c' h (away a) (zeroAt (H₀ t) (0, 0)
      (Nilas.formatted certContext (stringOf h (away a)))) (zeroAt (H₀ t) (away a) (Nilas.formatted [] []))) s := by
  have big := Nilas.Witness.max_ge
  have l := string_length h (away a)
  have r1 := (zero_passes t (0, 0) (Nilas.formatted certContext (stringOf h (away a)))).1
  refine .inr (.inr ⟨?_, slice (PK.of (0, 0) 0).encode, slice_bytes (by rw [encode_len]; omega), ?_⟩)
  · show 2 * (slice _).val.length ≤ _
    rw [← bytes_length, slice_bytes (by rw [List.length_append]; omega), List.length_append]; omega
  erw [shown_verdict t a l' c' h]
  refine ⟨List.nodup_singleton _, .inr (.inr ⟨g, w.imp (fun (e : s.passes = []) c => c (by rw [e]; rfl)) ?_⟩)⟩
  rintro ⟨fits, y, hy, e1, e2, e3, j, hj, p, x, hx, hp, hL, hl⟩
  exact ⟨fits, y, hy, e1, e2, by rw [e3], j, hj, p, x, hx, hp, hL, by rw [hl]; exact Nat.one_pos⟩
theorem read_wins (h : Dig) (s : State (signer b)) (g : b → Nilas.formatted [] (tbs h (away a)) ∈ s.held)
    (w : Fits (laxly T row) (bytes (slice (listBytes T)).val) ∧ ∃ y ∈ s.passes, y.list = slice (listBytes T) ∧
      y.cert = slice (certBytes T (away a)) ∧ y.move = Nilas.formatted [] (tbs h (away a)) ∧
        ∃ j ∈ ((bytes (slice (certBytes T (away a))).val).drop 1).take T, ∃ p y, s.leaf.parties[p]? = some y ∧ p ∉ s.leaf.corrupt ∧
          (listOf (bytes (slice (listBytes T)).val)).1.key j.val = some y.key ∧ s.leaf.log = []) :
    wins (face b T row) (laxCalls T row).toOutside t a (read T h (away a) (zeroAt (H₀ t) (0, 0)
      (Nilas.formatted [] (tbs h (away a)))) (zeroAt (H₀ t) (away a) (Nilas.formatted [] []))) s := by
  have big := Nilas.Witness.max_ge
  have rd := _root_.NilasRoot.X509.reads _ _ _ _ _ _ (tbs_eq h (away a))
  obtain ⟨s1, s2⟩ := away_passes (row := row) t a (Nilas.formatted [] [])
  have e0 := slice_bytes (x := []) (by simp)
  obtain ⟨fits, y, hy, e1, e2, e3, j, hj, p, x, hx, hp, hL, hl⟩ := w
  have nu : ¬ _root_.NilasRoot.X509.Units (Nilas.formatted [] (tbs h (away a))) := by
    rintro ⟨M, v, e, r, u, hu, ev⟩
    have hM : M = tbs h (away a) := ((List.cons.inj (List.cons.inj e).2).2).symm
    rw [hM, rd, Option.some.injEq] at r
    have l : (_root_.NilasRoot.X509.unhex u).length = 64 := by
      rw [← ev, ← r]
      show ((List.ofFn h).take 64).length = 64
      rw [List.length_take, List.length_ofFn]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact absurd l (by decide)
  refine .inr (.inr ⟨trivial, nu, g, (laxCalls T row).wider _ _ _ _ _ (zero_passes t (0, 0) _).2, List.nodup_singleton _, fun _ v hv => ?_,
    .inr ⟨_, rd, fits, y, hy, e1, e2, by rw [e3], j, hj, p, x, hx, hp, hL, by rw [hl]; exact Nat.one_pos⟩⟩)
  obtain rfl := Option.some.inj (Eq.trans hv.symm rd)
  rw [Nilas.Witness.terms_plain]
  refine ⟨le_rfl, le_rfl, by show (slice []).val.length ≤ _; rw [← bytes_length, e0]; simp, fun σ hσ => ?_⟩
  obtain rfl := List.mem_singleton.1 hσ
  show Oracles.verify _ 0 _ (Nilas.formatted (bytes (slice []).val) (bytes (slice []).val)) _ = true
  rw [e0, slice_bytes (s1.le.trans (by decide))]; exact s2

variable (h2 : 2 ≤ T) (h128 : T ≤ 128)
include h2 h128
theorem list_facts : bytes (slice (listBytes T)).val = listBytes T ∧ Fits (laxly T row) (listBytes T) ∧ (listOf (listBytes T)).1.n = T ∧
    ∀ j, 1 ≤ j → j ≤ T → (listOf (listBytes T)).1.key j = some (.replicate 2592 (.ofNat 256 (j - 1))) := by
  obtain ⟨ll, good, e⟩ := lax_list h2 h128
  exact ⟨slice_bytes (by omega), ⟨good, by rw [e]; rfl, by rw [e]; rfl⟩, by rw [e]; rfl, fun j h1 hj => by rw [e]; exact lax_key h1 hj⟩
theorem cert_facts : bytes (slice (certBytes T (away a))).val = certBytes T (away a) ∧ Short (slice (certBytes T (away a))) ∧
    (((certBytes T (away a)).drop 1).take T).map Fin.val = List.range' 1 T ∧
    let form := @formed { toExt := (laxCalls T row).X ((laxCalls T row).O t.nilas a) } (slice (listBytes T)) anyTerms
      (slice (certBytes T (away a))) 0#u64
    form none = some (some (Nilas.formatted certContext (stringOf (t.nilas (.list (listOf (listBytes T)).1)) (away a)))) ∧
    form (some anchor) = some (some (Nilas.formatted [] (tbs (t.nilas (.list (listOf (listBytes T)).1)) (away a)))) := by
  have big := Nilas.Witness.max_ge
  obtain ⟨el, fits, ln, key⟩ := list_facts (row := row) h2 h128
  have lc := cert_length T (away a)
  have ec := slice_bytes (x := certBytes T (away a)) (by omega)
  have sh : Short (slice (certBytes T (away a))) := by unfold Nilas.Code.Short; rw [← bytes_length, ec]; omega
  have ls : (byteList (List.range' 1 T)).length = T := by rw [byteList, List.length_map, List.length_range']
  have eS : (((certBytes T (away a)).drop 1).take T).map Fin.val = List.range' 1 T := by
    rw [certBytes, List.drop_succ_cons, List.drop_zero, List.take_left' ls, byteList, List.map_map]
    exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (by have := List.mem_range'_1.1 hj; omega)).trans (List.map_id _)
  have d1 : (certBytes T (away a)).drop (1 + T) = (PK.of (away a) 0).encode ++ .replicate (17 + T * 4627) 0 := by
    rw [Nat.add_comm 1 T, certBytes, List.drop_succ_cons, List.drop_left' ls]
  have d2 : termsOf ((certBytes T (away a)).drop (1 + T + 1952)) = some (terms Nilas.Witness.plainTerms, 17) := by
    rw [← List.drop_drop, d1, List.drop_left' (encode_len _), List.replicate_add, ← Nilas.Witness.plain_bytes,
      Nilas.Witness.termsOf_plain]
  have lt : (listOf (listBytes T)).1.t = T := fits.2.2
  obtain ⟨v, hv, lv⟩ : ∃ v, certOf (tester T row) a (slice (listBytes T)) (slice (certBytes T (away a))) = some v ∧
      v.vouches.length = T := by
    simp only [certOf, vouchedOf, el, ec, lt, d2, Option.bind_some]
    rw [if_pos ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩, if_pos (by rw [lc]; rfl)]
    exact ⟨_, rfl, by simp [recast]⟩
  obtain ⟨c1, c2, -, -, -, c6, τ, hτ, c7⟩ := certOf_some _ a hv
  simp only [el, ec, lt, eS, d1, d2, List.take_left' (encode_len _), Option.mem_def, Option.some.injEq] at c1 c2 c6 hτ
  subst hτ
  dsimp only at c7
  have shaped : Shaped (laxly T row).P v := by
    rw [Shaped, c1, c2, c7, Nilas.Witness.terms_plain, ln]
    exact ⟨⟨listOf_ok fits.1.1, lt, List.length_range', List.pairwise_lt_range' .., fun j hj => by
      have := List.mem_range'_1.1 hj; omega, lv⟩, le_rfl, Nat.zero_le _, by simp⟩
  have pass : passed (laxly T row).P (t.nilas (.list v.L)) (taken (C := laxCalls T row) t a) v =
      some (fieldsOf (t.nilas (.list v.L)) v shaped) := by
    refine (dif_pos shaped).trans (if_pos fun x hx => ?_)
    have := List.mem_range'_1.1 (c2 ▸ (List.of_mem_zip hx).1)
    exact ⟨_, c1 ▸ key x.1 this.1 (by omega), (lax_verify T row _ a _ ..).2 fun c => absurd c (by simp [setOf])⟩
  have al : Allows anyTerms (fieldsOf (t.nilas (.list v.L)) v shaped).terms (0#u64).val := by
    show Allows _ v.terms _
    rw [c7, Nilas.Witness.terms_plain]; simp [Allows, anyTerms]
  have fit := passed_fit (tester T row) t a (el.symm ▸ fits) (el.symm ▸ c1) (taken (C := laxCalls T row) t a)
  refine ⟨ec, sh, eS, ?_, ?_⟩
  · rw [formed_eq (tester T row) t a refines _ _ (el.symm ▸ fits.1) sh none nofun, hv, Option.bind_some, fit, pass, Option.bind_some,
      if_pos al, ← c1, stringOf, ← c6, ← c7]; rfl
  · have other : ¬ keyBytes (fieldsOf (t.nilas (.list v.L)) v shaped) = bytes anchor.key.val := fun c => by
      rw [show bytes anchor.key.val = .replicate 1952 0 from Nilas.Witness.vecOf_bytes (by rw [List.length_replicate]; omega)] at c
      have := congrArg (·.head?) (c6.symm.trans c)
      simp [PK.encode_form, PK.of, away, List.ofFn_succ, List.head?_replicate] at this
    rw [formed_eq (tester T row) t a refines _ _ (el.symm ▸ fits.1) sh _ (by rintro _ ⟨⟩; exact anchor_holds.2), hv, Option.bind_some,
      fit, pass, Option.bind_some, if_pos al, stringFor, Option.elim_some, if_neg other, ← c1, ← Option.map_some (f := Nilas.formatted []), ← tbs_eq, ← c6, ← c7, ← anchor_holds.1]
    rfl
theorem asking_run (i : Input (signer b)) (s : State (signer b)) : Common.fixed t ((asking b T row i).serve (host (face b T row)
    (laxCalls T row).toOutside ((laxCalls T row).O t.nilas i.2.1) i) s) =
      let h := t.nilas (.list (listOf (listBytes T)).1); let m := Nilas.formatted certContext (stringOf h (away i.2.1))
      PMF.pure (shown (listBytes T) (certBytes T (away i.2.1)) h (away i.2.1) (zeroAt (H₀ t) (0, 0) m) (zeroAt (H₀ t) (away i.2.1) (Nilas.formatted [] [])),
        ⟨s.leaf, m :: s.held, ⟨m, slice (listBytes T), slice (certBytes T (away i.2.1)), anyTerms, 0#u64⟩ :: s.passes⟩) := by
  obtain ⟨el, fits, -⟩ := list_facts (row := row) h2 h128
  obtain ⟨-, sh, -, e, -⟩ := cert_facts t i.2.1 h2 h128
  show Common.fixed t (Prog.bind (host _ _ _ i (.approve _ _ _ _ _ _) s) _) = _
  rw [host, if_pos ⟨⟨trivial, el.symm ▸ fits.1, nofun⟩, sh⟩, e]
  dsimp only
  rw [if_pos ⟨_, rfl, rfl⟩]
  rfl
theorem reading_run (i : Input (signer b)) (s : State (signer b)) : Common.fixed t ((reading b T row i).serve (host (face b T row)
    (laxCalls T row).toOutside ((laxCalls T row).O t.nilas i.2.1) i) s) =
      let h := t.nilas (.list (listOf (listBytes T)).1); let m := Nilas.formatted [] (tbs h (away i.2.1))
      PMF.pure (read T h (away i.2.1) (zeroAt (H₀ t) (0, 0) m) (zeroAt (H₀ t) (away i.2.1) (Nilas.formatted [] [])),
        ⟨s.leaf, m :: s.held, ⟨m, slice (listBytes T), slice (certBytes T (away i.2.1)), anyTerms, 0#u64⟩ :: s.passes⟩) := by
  obtain ⟨el, fits, -⟩ := list_facts (row := row) h2 h128
  obtain ⟨-, sh, -, -, e⟩ := cert_facts t i.2.1 h2 h128
  show Common.fixed t (Prog.bind (host _ _ _ i (.approve _ _ _ _ _ _) s) _) = _
  rw [host, if_pos ⟨⟨trivial, el.symm ▸ fits.1, by rintro _ ⟨⟩; exact ⟨trivial, trivial, anchor_holds.2⟩⟩, sh⟩, e]
  dsimp only
  rw [if_pos ⟨_, rfl, rfl⟩]
  rfl
include t in
theorem place_one (x : Party) (hx : x.key = .replicate 2592 0) : ∃ j ∈ ((bytes (slice (certBytes T (away a))).val).drop 1).take T,
    (listOf (bytes (slice (listBytes T)).val)).1.key j.val = some x.key := by
  obtain ⟨el, -, -, key⟩ := list_facts (row := row) h2 h128
  obtain ⟨ec, -, eS, -⟩ := cert_facts t a h2 h128
  obtain ⟨j, hj, e⟩ := List.mem_map.1 (show 1 ∈ (((certBytes T (away a)).drop 1).take T).map Fin.val by
    rw [eS]; exact List.mem_range'_1.2 ⟨le_rfl, by omega⟩)
  exact ⟨j, by rwa [ec], by rw [el, e, hx]; exact key 1 le_rfl (by omega)⟩
omit h2 h128

theorem sure {F : Face (laxly T row) (signer b)} {A : Adversary F} (h : ∀ (t : Tables (laxly T row) none₀) a x, x.key = .replicate 2592 0 →
    let i : Input (signer b) := ((), a, [x.key]); ∃ o s, Common.fixed t ((A i).serve (host F (laxCalls T row).toOutside
      ((laxCalls T row).O t.nilas a) i) ⟨⟨[x], [], fun _ => none, 0, [], false, []⟩, [], []⟩) = PMF.pure (o, s) ∧
      wins F (laxCalls T row).toOutside t a o s) : chance F (laxCalls T row).toOutside 1 A = 1 := by
  have one (t : Tables (laxly T row) none₀) : Common.fixed t (game F (laxCalls T row).toOutside t 1 A) = PMF.pure True := by
    have all {α : Type} (p : Both (laxly T row) none₀ α) (k : α → Both (laxly T row) none₀ Prop)
        (h : ∀ x, Common.fixed t (k x) = PMF.pure True) : Common.fixed t (p >>= k) = PMF.pure True :=
      (Nilas.Code.fixed_bind ..).trans (by rw [funext h, PMF.bind_const])
    refine all (sample (unif (Rho × Mat))) _ fun a => all _ _ fun coins => ?_
    obtain ⟨x, ex, hx⟩ := lax_enrol t.nilas a (coins 0)
    obtain ⟨o, s, e, w⟩ := h t a x hx
    rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
    exact (Nilas.Code.fixed_bind ..).trans ((congrArg (PMF.bind · _) e).trans ((PMF.pure_bind ..).trans
      (congrArg PMF.pure (eq_true w))))
  let _ : ∀ z : Nilas.Point Bytes row.b ⊕ none₀.Z, MeasurableSpace (Two Nilas.Point.Ans none₀.V z) := fun _ => ⊤
  rw [chance]
  simp only [one, PMF.pure_apply_self, lintegral_const, measure_univ, mul_one]

theorem y {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem alone_counted : Counted (alone b T row) 6 0 0 1 := fun _ => ⟨
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩,
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩,
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩,
  fun _ _ _ _ _ _ => le_rfl⟩
theorem asking_counted : Counted (asking b T row) 4 1 0 1 := fun _ => ⟨
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩,
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩,
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩,
  fun _ _ _ _ _ => le_rfl⟩
theorem reading_counted : Counted (reading b T row) 4 1 0 1 := fun _ => ⟨
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩,
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩,
  ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩⟩⟩,
  fun _ _ _ _ _ => le_rfl⟩
theorem alone_run (O) (i : Input (signer b)) (s : State (signer b)) :
    Common.fixed t ((alone b T row i).serve (host (face b T row) (laxCalls T row).toOutside O i) s) =
      PMF.pure (shown [] [] 0 (away i.2.1) (zeroAt (H₀ t) (0, 0) (Nilas.formatted certContext (stringOf 0 (away i.2.1))))
        (zeroAt (H₀ t) (away i.2.1) (Nilas.formatted [] [])), s) := rfl

theorem alone_sure : chance (face False T row) (laxCalls T row).toOutside 1 (alone False T row) = 1 :=
  sure fun t a x _ => ⟨_, _, alone_run t _ ((), a, [x.key]) _, shown_wins t a _ _ 0 _ False.elim (.inl rfl)⟩
theorem asking_sure (h2 : 2 ≤ T) (h128 : T ≤ 128) : chance (face b T row) (laxCalls T row).toOutside 1 (asking b T row) = 1 := by
  refine sure fun t a x hx => ⟨_, _, asking_run t h2 h128 ((), a, [x.key]) _, shown_wins t a _ _ _ _ (fun _ => List.mem_cons_self) (.inr ?_)⟩
  obtain ⟨j, hj, e⟩ := place_one t a h2 h128 x hx
  obtain ⟨el, fits, -⟩ := list_facts (row := row) h2 h128
  exact ⟨el.symm ▸ fits, _, List.mem_cons_self, rfl, rfl, rfl, j, hj, 0, x, rfl, List.not_mem_nil, e, rfl⟩
theorem reading_sure (h2 : 2 ≤ T) (h128 : T ≤ 128) : chance (face b T row) (laxCalls T row).toOutside 1 (reading b T row) = 1 := by
  refine sure fun t a x hx => ⟨_, _, reading_run t h2 h128 ((), a, [x.key]) _, read_wins t a _ _ (fun _ => List.mem_cons_self) ?_⟩
  obtain ⟨j, hj, e⟩ := place_one t a h2 h128 x hx
  obtain ⟨el, fits, -⟩ := list_facts (row := row) h2 h128
  exact ⟨el.symm ▸ fits, _, List.mem_cons_self, rfl, rfl, rfl, j, hj, 0, x, rfl, List.not_mem_nil, e, rfl⟩

/-! ## The terms that are 0 -/
section
open _root_.NilasRoot (leaves_bind leaves_map leaves_all leaves_via)
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem lazy_none (ν : (x : Q) → PMF (R x)) {p : Prog Q R Prop} (h : Leaves (¬ ·) p) (T) : lazy ν p T True = 0 := by
  induction p generalizing T with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw l k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask z k ih =>
    rw [lazy]; split
    · exact ih _ (h _) _
    · simp only [PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
theorem leaves_run {P : α → Prop} {J : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (step : ∀ x s, J s → Leaves (fun r => J r.2) (h x s)) {p : Prog Q R α} (l : Leaves P p) (s : σ) (j : J s) :
    Leaves (fun r => P r.1 ∧ J r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨l, j⟩
  | draw q k ih => exact fun c => ih c (l c) s j
  | ask x k ih => exact leaves_bind (step x s j) fun r => ih r.1 (l r.1) r.2
theorem next {β : Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p)
    (g : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := _root_.NilasRoot.leaves_bind h g
theorem skip {β : Type} {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (g : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  next (_root_.NilasRoot.leaves_true p) fun a _ => g a
theorem leaves_out {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (l : Leaves P p) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun c => ih c (l c) s
  | ask x k ih => exact skip _ fun r => ih r.1 (l r.1) r.2
theorem leaves_layer {I I' α' : Type} {P : α → Prop} {P' : α' → Prop} (L : Layer I R α I' R' α') {A : I → Prog Q R α}
    (l : ∀ i, Leaves P (A i)) (e : ∀ o s, P o → Leaves P' (L.last o s)) (i) : Leaves P' (L.run A i) :=
  leaves_map (leaves_out _ (skip _ fun _ => next (leaves_out _ (l _) _) fun r => e r.1 r.2) _)
theorem nilas_zero {P : Nilas.Params} {I : SigScheme Bytes fun _ => Out} {n : ℕ} {B : Nilas.Adversary P I}
    (out : ∀ i, Leaves (fun o => ¬ o.L.Ok) (B i)) : Nilas.chance P I n B = 0 := by
  rw [Nilas.chance, lazy_none, ENNReal.toReal_zero]
  refine skip _ fun a => skip _ fun ks => next (leaves_via (leaves_out _ (out _) _) _) fun r e => ?_
  exact next (P := fun v => ¬ v) (skip _ fun _ c => e c.1.1) fun v hv => skip _ fun _ => skip _ fun _ c => hv c.1
theorem ideal_zero (B) : (signer True).forge B = 0 := by
  rw [Root.forge, _root_.NilasRoot.Challenger.adv, Env.Pr, Env.law_random, lazy_none, ENNReal.toReal_zero]
  refine leaves_bind (p := (B ()).serve (signer True).logged.answer ([], [])) (leaves_run (J := fun s => s.1 = s.2) ?_
    (_root_.NilasRoot.leaves_true _) _ rfl) fun r e => leaves_bind (leaves_all (P := fun v => v → r.1.2.1 ∈ r.2.1) _
      fun _ v => v.2 trivial) fun v hv w => w.2 (List.ne_nil_of_mem (a := r.1.2.1) ?_)
  · rintro (z | m) s e
    · exact leaves_all _ fun _ => e
    · exact leaves_map (leaves_all _ fun _ => congrArg (m :: ·) e)
  · exact List.mem_filter.2 ⟨e.2 ▸ hv w.1, @decide_eq_true _ (_) rfl⟩
theorem unnamed_zero {Y : Setting} {Z₀} {root : Root (sharedH.sum Z₀)} (F : Face Y root) {C : Outside Y} (W : Tester C) (mat n)
    {A : Adversary F} (l : ∀ i, Leaves (fun o => o.cert = slice []) (A i)) : Nilas.chance Y.P Y.I n (toNilas F W mat n A) = 0 := by
  have join (j) : Leaves (fun o => ¬ o.2.L.Ok) (toJoin (n := n) F W mat A j) := by
    refine Nilas.Code.leaves_serve _ _ (fun r e => ?_) _ (l j) _
    show ¬ Nilas.Committee.Ok (Option.getD (Option.map (marked j.2.1) (certOf W j.2.1 r.1.list r.1.cert)) _ :
      _root_.NilasRoot.Vouched Y.I).L
    rw [e, certOf, vouchedOf, slice_bytes (x := []) (by simp), if_neg (by simp)]
    exact fun c => absurd c.1 (by simp)
  refine nilas_zero fun i => ?_
  rw [asNilas_eq]
  exact leaves_map (leaves_via (leaves_layer (P' := fun o : _root_.NilasRoot.Vouched Y.I × _ => ¬ o.1.L.Ok) (lay F n) join
    (fun _ _ e => e) i) _)
end

theorem termsAreNeeded : TermsAreNeeded := fun T row h2 ok => by
  have h128 : T ≤ 128 := by
    have a := List.find?_some ok
    have b : ∀ w ∈ ShortLived.rows, w.tMax ≤ 128 := by unfold ShortLived.rows; decide
    exact (of_decide_eq_true a).trans (b _ (List.mem_of_find?_eq_some ok))
  refine ⟨laxCalls T row, tester T row, ⟨face False T row, alone False T row, alone_counted, alone_sure,
    unnamed_zero _ _ _ _ fun _ _ _ _ _ _ _ => rfl⟩, ideal_zero,
    face True T row, ?_⟩
  rintro (_ | _)
  · refine ⟨asking True T row, asking_counted, asking_sure h2 h128, fun t i s hs r hr => ?_⟩
    have hr := (congrArg (fun p => r ∈ PMF.support p) (asking_run t h2 h128 i s)).mp hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨rfl, by rw [hs]; rfl, rfl⟩
  · refine ⟨reading True T row, reading_counted, reading_sure h2 h128, fun t i s hs r hr => ?_⟩
    have hr := (congrArg (fun p => r ∈ PMF.support p) (reading_run t h2 h128 i s)).mp hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨rfl, by rw [hs]; rfl, rfl⟩
end Refine.NilasRoot.Code
