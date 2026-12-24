import Refine.Nilas.Statement.GameU
import Refine.Nilas.Witness.Calls
import Refine.Nilas.Proof.Game.Win
import Fips204.Statement.Derived
import ShortLived.Witness.Sure
/-!
# A control for the game on the code: the vouches carry the claim

With identity keys whose verifier takes every signature, an adversary that sends no request to any party wins for sure. It
certifies the key vector 0, under which anyone signs. So the crate's verifier can be led to a win, and the term for the
identity keys cannot be left out of the bound. Its list holds distinct keys, so it also wins the game of `Statement/GameU.lean` at `R = 1`.
-/
noncomputable section
namespace Refine.Nilas.Code
open Common

/-- An identity scheme that binds nothing, with the lengths of ML-DSA-87. -/
def lax : Keys := ⟨fun _ => pure (some (.replicate 2592 0, [])), fun _ _ _ => pure (some (.replicate 4627 0)), fun _ _ _ => pure True⟩
/-- At each threshold, a forger with three calls of `H` and no other move wins for sure, under calls that meet all laws, also where the
list must hold no key twice. All calls return, and the verifier passes the forgery. -/
def VouchesAreNeeded : Prop := ∀ (T : ℕ) (row : ShortLived.Row), let Y : Setting := ⟨T, row, lax, .MlDsa87⟩
  2 ≤ T → Y.Ok → ∃ (C : Calls Y) (A : Adversary Y), Counted A 3 0 0 1 ∧ chance C.toOutside 1 A = 1 ∧
    chanceFew 1 C.toOutside 1 A = 1 ∧ ∀ g a,
    (∀ c, (@enrol (C.X (C.O g a)) Y.ids c).isSome) ∧ ∀ keys s, ∀ r ∈ (Common.fixed g ((A (a, keys)).serve (host C.X (C.O g a)) s)).support,
      r.2 = s ∧ ∃ v, @verdict (C.X (C.O g a)) r.1 = some (some v)

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nilas Classical MeasureTheory ShortLived.Witness
set_option maxRecDepth 10000

/-! ## The calls -/
variable (T : ℕ) (row : ShortLived.Row)
abbrev laxly : Setting := ⟨T, row, lax, .MlDsa87⟩
def laxAnswers (g : (laxly T row).Table) (a : Rho × Mat) : Answers where
  h x := g (.h x)
  mat _ := a.2
  keygen _ _ := some (.replicate 2592 0, [])
  sign _ _ _ _ := some (.replicate 4627 0)
  verify s pk m σ := decide (s = 65 ∨ s = 0 → σ.length = 3309 ∧ (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧
    Common.fixed g (accepts Nilas.hashH 55 (keyOf (fun _ => a.2) pk) m (sigOf σ)) = PMF.pure True)
def laxCalls : Calls (laxly T row) where
  toOutside := outsideWith _ (laxAnswers T row) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by
    have := Witness.max_ge
    refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => ?_⟩
    · obtain rfl := Option.some.inj h; simp only [List.length_replicate, List.length_nil]; omega
    · obtain rfl := Option.some.inj h; simp only [List.length_replicate]; omega
  mat a _ := a.2
  own _ := rfl
  keys _ _ := ⟨fix 32 (.replicate 2592 0), _, rfl, fun _ _ => ⟨rfl, fun x hx => by
    obtain rfl := Option.some.inj hx; exact ⟨rfl, fun _ _ => rfl⟩⟩⟩
  vouch _ _ _ _ _ _ _ := rfl
  stock _ _ _ _ _ _ _ v := of_decide_eq_true v (.inr rfl)
  wider _ _ _ _ _ v := decide_eq_true fun _ => of_decide_eq_true v (.inl rfl)

theorem lax_verify (g a s pk m σ) : ((laxCalls T row).O g a).verify s pk m σ = true ↔ (s = 65 ∨ s = 0 → σ.length = 3309 ∧
    (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧
    Common.fixed g (accepts Nilas.hashH 55 (keyOf (fun _ => a.2) pk) m (sigOf σ)) = PMF.pure True) := by
  simp only [laxCalls, outsideWith, oraclesWith, laxAnswers, decide_eq_true_eq]

/-! ## The forger -/
def slice (x : Bytes) : Slice U8 := (Witness.vecOf x).deref
theorem slice_bytes {x : Bytes} (h : x.length ≤ 2 ^ 32 - 1) : bytes (slice x).val = x := by
  rw [slice, deref_val, Witness.vecOf_bytes (h.trans Witness.max_ge)]
/-- A list of `T` keys, of which the first is that of party 0, a certificate for the key vector 0, and one signature. -/
def laxList : Nilas.Committee Bytes := ⟨T, T, 0, (List.range T).map fun j => .replicate 2592 (.ofNat 256 j)⟩
def listBytes : Bytes := encodeList 87 (laxList T)
def certBytes (a : Rho × Mat) : Bytes :=
  .ofNat 256 T :: (byteList (List.range' 1 T) ++ ((PK.of a 0).encode ++ .replicate (17 + T * 4627) 0))
def claimed (a : Rho × Mat) (σ : Sig) : Output :=
  ⟨slice (listBytes T), slice (certBytes T a), 0#u64, slice [], slice [], [slice (Fips204.encodeSig σ)]⟩
def laxForger : Adversary (laxly T row) := fun i => do
  pure (claimed T i.1 (← zeroSig (fun x => call (R := Move.Reply) (Move.point (.h x))) i.1 (Nilas.formatted [] [])))

theorem encode_len (k : PK) : k.encode.length = 1952 := by
  rw [PK.encode_form, List.length_append, Common.bitPack, List.length_ofFn, List.length_ofFn]
theorem keyOf_zero (a : Rho × Mat) : keyOf (fun _ => a.2) (PK.of a 0).encode = PK.of a 0 := by
  obtain ⟨e1, e2⟩ := PK.encode_inj (Fips204.encode_toPK (encode_len (PK.of a 0))
    (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0))))
  exact congrArg₂ (PK.mk · a.2 ·) e1 e2
theorem sig_zero {ct : Bytes} (l : ct.length = 48) : let s := Fips204.encodeSig ⟨ct, 0, fun _ => false⟩
    s.length = 3309 ∧ (Fips204.sigDecode Fips204.ml65 s).2.2.isSome ∧ sigOf s = ⟨ct, 0, fun _ => false⟩ := by
  have z : Fips204.ofVec (centred (0 : Vec 5 Fq)) = Vector.replicate 5 (Vector.replicate 256 0) := by
    ext i hi j hj; simp [Fips204.ofVec, centred]
  have h : Fips204.ofVec (fun _ => false : Vec 6 Bool) = Vector.replicate 6 (Vector.replicate 256 false) := by
    ext i hi j hj; simp [Fips204.ofVec]
  obtain ⟨g1, g2⟩ := Fips204.sig_trip (p := Fips204.ml65) (.inr (.inl rfl)) ct (Vector.replicate 5 (Vector.replicate 256 0))
    (Vector.replicate 6 (Vector.replicate 256 false)) l ((Fips204.norm_lt _ (by decide)).2 fun i j => by simp)
    (by simp [Vector.count_replicate])
  simp only [Fips204.encodeSig, z, h, sigOf]
  refine ⟨g1, by rw [g2]; rfl, ?_⟩
  rw [g2, Fips204.toSig]
  congr 1 <;> funext i <;> simp [Fips204.toVec, Common.modq]
theorem cert_length (a : Rho × Mat) : (certBytes T a).length = 1 + T + 1952 + 17 + T * 4627 := by
  simp only [certBytes, byteList, List.length_cons, List.length_append, List.length_map, List.length_range', encode_len,
    List.length_replicate]; omega

variable {T row} (h2 : 2 ≤ T) (h128 : T ≤ 128) (g : (laxly T row).Table) (a : Rho × Mat)
include h2 h128
theorem lax_list : (listBytes T).length = 11 + T * 2592 ∧ ListGood (listBytes T) ∧ listOf (listBytes T) = (laxList T, 87) := by
  obtain ⟨l, wf, e⟩ := Witness.listOf_encode (L := laxList T) (.inr rfl) ⟨h2, le_rfl, h128, Nat.two_pow_pos 64, by simp [laxList]⟩
    fun k hk => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk; exact List.length_replicate
  refine ⟨l, ⟨wf, ?_⟩, e⟩
  rw [listBytes, e]
  refine List.Nodup.map_on (fun i hi j hj c => ?_) List.nodup_range
  have := congrArg Fin.val ((List.replicate_right_inj (by decide)).1 c)
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by have := List.mem_range.1 hi; omega),
    Nat.mod_eq_of_lt (by have := List.mem_range.1 hj; omega)] at this
omit h2 h128 in
theorem lax_key {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ T) : (laxList T).key j = some (.replicate 2592 (.ofNat 256 (j - 1))) := by
  rw [Nilas.Committee.key, if_neg (by omega), laxList, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
theorem lax_verdict : ∃ st, @verdict ((laxCalls T row).X ((laxCalls T row).O g a))
    (claimed T a (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] []))) = some (some (List.range' 1 T, st)) := by
  let _ : nilas.Ext := (laxCalls T row).X ((laxCalls T row).O g a)
  have hX := ((laxCalls T row).runs g a).1
  have big := Witness.max_ge
  have t : (Fin.ofNat 256 T).val = T := Nat.mod_eq_of_lt (by omega)
  obtain ⟨ll, ⟨wf, nd⟩, eL⟩ := lax_list h2 h128
  have el := slice_bytes (x := listBytes T) (by omega)
  have lt : (listOf (listBytes T)).1.t = T := by rw [eL]; rfl
  have ln : (listOf (listBytes T)).1.n = T := by rw [eL]; rfl
  have l87 : (listOf (listBytes T)).2 = 87 := by rw [eL]
  have ls : (byteList (List.range' 1 T)).length = T := by rw [byteList, List.length_map, List.length_range']
  have lc := cert_length T a
  have ec := slice_bytes (x := certBytes T a) (by omega)
  have lc' : (slice (certBytes T a)).val.length = 1 + T + 1952 + 17 + T * 4627 := by rw [← bytes_length, ec, lc]
  have d1 : (certBytes T a).drop (1 + T) = (PK.of a 0).encode ++ .replicate (17 + T * 4627) 0 := by
    rw [Nat.add_comm 1 T, certBytes, List.drop_succ_cons, List.drop_left' ls]
  have d2 (k : ℕ) : (certBytes T a).drop (1 + T + (1952 + k)) = .replicate (17 + T * 4627 - k) 0 := by
    rw [← List.drop_drop, d1, ← List.drop_drop, List.drop_left' (encode_len _), List.drop_replicate]
  have zero (m : ℕ) : number (List.take 8 (List.replicate m 0)) = 0 := by
    rw [List.take_replicate]; generalize min 8 m = n; induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, number_cons, ih]; rfl
  have g16 : (certBytes T a).getD (1 + T + 1952 + 16) 0 = 0 := by
    rw [Witness.getD_drop, Nat.add_assoc (1 + T), d2]; cases (17 + T * 4627 - 16) <;> rfl
  have eS : (((certBytes T a).drop 1).take T).map Fin.val = List.range' 1 T := by
    rw [certBytes, List.drop_succ_cons, List.drop_zero, List.take_left' ls, byteList, List.map_map]
    exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (by have := List.mem_range'_1.1 hj; omega)).trans (List.map_id _)
  have rising : Rising T (List.range' 1 T) := ⟨List.pairwise_lt_range' .., fun j hj => by have := List.mem_range'_1.1 hj; omega⟩
  have lax87 (pk m σ) : ((laxCalls T row).O g a).verify 87 pk m σ = true := (lax_verify ..).2 fun c => absurd c (by decide)
  obtain ⟨rv, ev, hv⟩ := spec_imp_exists (holds_of_decode hX (slice (listBytes T)))
  rw [el] at hv
  rcases rv with v | _
  swap; · exact absurd wf hv
  obtain ⟨rc, erc, post⟩ := spec_imp_exists (checks _ _ _ _ v (slice (certBytes T a)) hX hv.2 (by omega))
  rw [if_neg (not_not.2 nd)] at post
  simp only [l87, ec, lt, ln, g16, eS, lc, d1, List.take_left' (encode_len _), show 1 + T + 1952 = 1 + T + (1952 + 0) from rfl,
    show 1 + T + 1960 = 1 + T + (1952 + 8) from rfl, d2, zero] at post
  rw [if_neg (by rw [not_or]; exact ⟨by omega, not_not.2 t⟩), if_neg (by simp), if_neg fun c => c rfl, if_neg (not_not.2 rising),
    if_neg (not_not.2 ⟨le_rfl, Nat.zero_le _, by simp⟩), if_neg (by
      rintro ⟨j, -, c⟩; exact Bool.noConfusion ((lax87 _ _ _).symm.trans c))] at post
  obtain ⟨k, rfl, -, k2, k3, k4⟩ := post
  obtain ⟨s1, s2, s3⟩ := sig_zero (ct := (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] [])).ct)
    (by rw [zeroAt, take, List.length_take, List.length_ofFn]; rfl)
  have e0 := slice_bytes (x := []) (by simp)
  have acc := accepts_zero (g := g) (hash := Nilas.hashH) (fun _ => rfl) a (Nilas.formatted [] [])
  have eta : (⟨_, 0, fun _ => false⟩ : Sig) = zeroAt (fun y => g (.h y)) a (Nilas.formatted [] []) := rfl
  rw [show (⟨(zeroAt (fun y => g (.h y)) a (Nilas.formatted [] [])).ct, 0, fun _ => false⟩ : Sig) = _ from eta] at s1 s2 s3
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (verifiesSignature _ _ k 0#u64 (slice []) (slice [])
    (slice (Fips204.encodeSig (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] [])))) hX)
  obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k4).le, Nat.zero_le _⟩, by rw [← bytes_length, e0]; simp, by
    rw [k3, e0, slice_bytes (s1.le.trans (by decide)), lax_verify, keyOf_zero, s3]
    exact fun _ => ⟨s1, s2, acc⟩⟩
  obtain ⟨st, est, -⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    have a1 := congrArg List.length k2
    have a2 := congrArg List.length k3
    have a3 := congrArg (·.free.length) k4
    simp only [nats_length, List.length_range', bytes_length, encode_len, terms, List.length_take] at a1 a2 a3
    simp only [deref_val]; omega))
  refine ⟨bytes st.val, ?_⟩
  simp only [verdict, claimed, value_ok ev, value_ok erc, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok eb,
    value_ok est, Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id, Bool.and_true, if_true, k2]
theorem lax_wins (x : Party) (hx : x.key = .replicate 2592 0) :
    @wins (laxly T row) ((laxCalls T row).X ((laxCalls T row).O g a))
      (claimed T a (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] []))) ⟨[x], [], fun _ => none, 0, [], false, []⟩ := by
  obtain ⟨st, e⟩ := lax_verdict h2 h128 g a
  have big := Witness.max_ge
  obtain ⟨ll, -, eL⟩ := lax_list h2 h128
  have lc := cert_length T a
  have lc' : (slice (certBytes T a)).val.length = 1 + T + 1952 + 17 + T * 4627 := by
    rw [← bytes_length, slice_bytes (by omega), lc]
  refine .inr ⟨by unfold Short claimed; dsimp only; omega, ?_⟩
  rw [e]
  simp only [claimed, slice_bytes (x := listBytes T) (by omega), eL]
  refine ⟨rfl, rfl, by simp, .inr (.inr ⟨1, List.mem_range'_1.2 ⟨le_rfl, by omega⟩, 0, x, rfl, nofun, ?_, by simp⟩)⟩
  rw [hx]; exact lax_key le_rfl (by omega)
theorem lax_few (σ : Sig) : (claimed T a σ).Few 1 := fun _ k => by
  obtain ⟨ll, good, -⟩ := lax_list h2 h128
  simp only [claimed, slice_bytes (x := listBytes T) (by omega)]
  exact List.nodup_iff_count_le_one.1 good.2 k
omit h2 h128
theorem lax_enrol (c : Coins × Dig) : ∃ x, @enrol ((laxCalls T row).X ((laxCalls T row).O g a)) .MlDsa87 c = some x ∧
    x.key = .replicate 2592 0 := by
  obtain ⟨r, er, hr, -⟩ := spec_imp_exists (from_seed_spec ((laxCalls T row).runs g a).1 .MlDsa87 (arr 32#usize c.1))
  obtain ⟨i, rfl, hi⟩ := Option.map_eq_some_iff.1 hr
  exact ⟨⟨c.1, c.2, some i⟩, congrArg (Option.map _) (value_ok er), congrArg Prod.fst hi⟩

theorem vouchesAreNeeded : VouchesAreNeeded := fun T row h2 ok => by
  have h128 : T ≤ 128 := by
    have a := List.find?_some ok
    have b : ∀ w ∈ ShortLived.rows, w.tMax ≤ 128 := by unfold ShortLived.rows; decide
    exact (of_decide_eq_true a).trans (b _ (List.mem_of_find?_eq_some ok))
  have all (g : (laxly T row).Table) {α : Type} (p : Nilas.Code Bytes row.b α) (k : α → Nilas.Code Bytes row.b Prop)
      (h : ∀ x, Common.fixed g (k x) = PMF.pure True) : Common.fixed g (p >>= k) = PMF.pure True := by
    rw [ShortLived.Witness.fixed_bind, funext h, PMF.bind_const]
  let _ : ∀ z : Nilas.Point Bytes row.b, MeasurableSpace z.Ans := fun _ => ⊤
  have one (p : (laxly T row).Table → Nilas.Code Bytes row.b Prop) (h : ∀ g, Common.fixed g (p g) = PMF.pure True) :
      ∫⁻ g, Common.fixed g (p g) True ∂Measure.infinitePi (fun z => (Nilas.Point.law z).toMeasure) = 1 := by
    simp only [h, PMF.pure_apply_self, lintegral_const, measure_univ, mul_one]
  refine ⟨laxCalls T row, laxForger T row, fun i => ⟨
    ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => le_rfl⟩, ?_, ?_,
    fun g a => ⟨fun c => ?_, fun keys s r hr => ?_⟩⟩
  · refine one _ fun g => all g _ _ fun a => all g _ _ fun coins => ?_
    obtain ⟨x, ex, hx⟩ := lax_enrol g a (coins 0)
    rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
    exact congrArg PMF.pure (eq_true (lax_wins h2 h128 g a x hx))
  · refine one _ fun g => all g _ _ fun a => all g _ _ fun coins => ?_
    obtain ⟨x, ex, hx⟩ := lax_enrol g a (coins 0)
    rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
    exact congrArg PMF.pure (eq_true (.inr ⟨lax_few h2 h128 a _, lax_wins h2 h128 g a x hx⟩))
  · obtain ⟨x, ex, -⟩ := lax_enrol g a c
    rw [ex]; rfl
  · obtain rfl : r = (claimed T a (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] [])), s) := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, (lax_verdict h2 h128 g a).elim fun _ e => ⟨_, e⟩⟩
end Refine.Nilas.Code
