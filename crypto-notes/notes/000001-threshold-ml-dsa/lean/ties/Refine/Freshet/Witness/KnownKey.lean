import Refine.Freshet.Witness.Host
import Refine.Nilas.Witness.Control
/-! # A known key wins by a finalization -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function
open Refine.RangeKeys.Spec (cut pack zeros Expands)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value value_ok sigOf keyOf sig_zero)
open _root_.Freshet
open ShortLived.Witness (zeroSig zeroAt muAt accepts_zero)

/-! ## The identity keys -/

/-- The model's verifier on the decoded key, with the matrix of the game, and on a signature of 3,309 bytes. -/
def modelVerify (a : Rho × Mat) (pk m σ : Bytes) : P Prop :=
  (σ.length = 3309 ∧ ·) <$> accepts call 55 (keyOf (fun _ => a.2) pk) m (sigOf σ)
abbrev judging : Keys := { lax with shared := modelVerify }
theorem keyOf_encode (a : Rho × Mat) (t : Vec 6 Fq) : keyOf (fun _ => a.2) (PK.of a t).encode = PK.of a t := by
  obtain ⟨e1, e2⟩ := PK.encode_inj (Fips204.encode_toPK (PK.of a t).length_encode
    (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0))))
  exact congrArg₂ (PK.mk · a.2 ·) e1 e2
variable [Lock] {S : ShortLived.Signer} {K : Keys}
/-- What the verifier of these keys takes. -/
def Taken (g : (small S judging).Table) (a : Rho × Mat) (pk m σ : Bytes) : Prop := σ.length = 3309 ∧ (fix 32 pk = a.1 →
  Common.fixed g (accepts Views.hashH 55 (keyOf (fun _ => a.2) pk) m (sigOf σ)) = PMF.pure True)
theorem judging_check (g : (small S judging).Table) (a pk m σ) :
    Common.fixed g (onH (judging.check a pk m σ)) = PMF.pure (Taken g a pk m σ) := by
  unfold Keys.check Taken
  split_ifs with c
  · simp only [modelVerify]
    generalize keyOf _ pk = k
    generalize sigOf σ = s
    obtain ⟨p, e1, e2⟩ : ∃ p, Common.fixed g (accepts Views.hashH 55 k m s) = PMF.pure p ∧
      Common.fixed g (onH ((σ.length = 3309 ∧ ·) <$> accepts call 55 k m s)) = PMF.pure (σ.length = 3309 ∧ p) := ⟨_, rfl, rfl⟩
    rw [e1, e2, Fips204.pure_eq_true, forall_prop_of_true c]
  · exact congrArg PMF.pure (by simp [c])
theorem judging_calls (S : ShortLived.Signer) : Nonempty (Calls (small S judging)) := by
  refine ⟨callsWith ⟨le_rfl, (by decide : 4 ≤ 128)⟩ (fun g a => ⟨fun x => g (.h x), fun _ => a.2, fun _ _ => none, fun _ _ _ _ => none,
    fun _ pk m σ => decide (Taken g a pk m σ)⟩) (fun g a => ⟨nofun, nofun, nofun, nofun, fun _ _ _ _ h => ?_⟩)
    (fun _ _ _ _ => rfl) (fun g a pk m σ => ?_) (fun _ _ _ _ _ => id) fun g a t M σ h => ?_⟩
  · exact (of_decide_eq_true h).1.trans_le (by decide)
  · exact (judging_check ..).trans (congrArg PMF.pure (decide_eq_true_eq ..).symm)
  · exact keyOf_encode a t ▸ (of_decide_eq_true h).2 (seed_encode _)
theorem judging_verify (C : Calls (small S judging)) (g a pk m σ) : (C.O g a).verify 65 pk m σ = true ↔ Taken g a pk m σ := by
  have e := (C.verify g a pk m σ).symm.trans (judging_check g a pk m σ)
  have : _ ∈ (PMF.pure (Taken g a pk m σ)).support := e ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  rw [(PMF.mem_support_pure_iff ..).1 this]

/-! ## The moves and the card -/

/-- Four distinct keys are enrolled, under any scheme. -/
theorem enrol_four (hw : Wide) (C : Calls (small S K)) (g a) {x : setting.Setting} (hx : SettingIs x ⟨4⟩)
    {k : Fin 4 → Bytes × K.SK} (inj : Injective fun i => (k i).1) (l : ∀ i, (k i).1.length = 1952) : ∃ m : members.Members,
    bytes m.keys.val = (List.ofFn fun i => (k i).1).flatten ∧ ∀ s : State (small S K), s.members = none →
      @host _ (small S K) (C.X (C.O g a)) x a k (.enrol (slice (List.ofFn fun i => (k i).1).flatten)) s =
        pure (some (.ok ([], none)), { s with members := some m }) := by
  generalize hk : (fun i => (k i).1) = key at inj ⊢
  replace l (i) : (key i).length = 1952 := hk ▸ l i
  have lf := flatten_length l
  have e := (slice_bytes (b := (List.ofFn key).flatten) (by omega)).1
  obtain ⟨r, er, hr⟩ := spec_imp_exists ((@lists (C.O g a) ⟨4⟩ (C.X (C.O g a)) x ⟨hw, C.runs g a, hx⟩).1
    (arr 61#usize (small S K).frame) (slice (List.ofFn key).flatten))
  have nodup : ((List.range 4).map (keyAt (List.ofFn key).flatten)).Nodup := List.nodup_range.map_on fun i hi j hj c =>
    congrArg Fin.val (inj ((keyAt_flatten l ⟨i, List.mem_range.1 hi⟩).symm.trans (c.trans (keyAt_flatten l ⟨j, List.mem_range.1 hj⟩))))
  rw [e, newMembers, if_neg (by rw [lf]; decide), if_pos nodup] at hr
  rcases r with m | _
  swap; · cases hr
  refine ⟨m, (congrArg Members.keys (Except.ok.inj hr.1)).symm, fun s hs => ?_⟩
  refine (if_pos ⟨hs, fun i _ => by rw [e]; exact (keyAt_flatten l i).trans (congrFun hk i).symm⟩).trans ?_
  rw [step, value_ok er]
/-- If the honest lot is zero, the key vector is zero. -/
theorem key_vector_zero {Y : Setting} (h : Y.S.share = .pure 0) (c : Y.count = 1) (g : Y.Table) (a : Rho × Mat) {r}
    (hr : r ∈ (Common.fixed g (Views.step Y.St a (.key 0 0 0) .empty)).support) : r.1.map (·.1) = some 0 := by
  rw [Views.step, if_pos ⟨by show 0 < Y.count; omega, rfl⟩, show Y.St.S.share = _ from h] at hr
  obtain ⟨s, hs, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hs
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  simp only [ShortLived.rotP, Option.map_some, add_zero, Prod.fst_zero, Prod.snd_zero, rot_zero]
  exact congrArg some (image_zero a.2)
omit [Lock] in
/-- A card for the table tab and the key pk, with the vouches of parties 1 and 2. -/
def cardFor (S : ShortLived.Signer) (K : Keys) (tab pk : Bytes) : Bytes :=
  tab ++ ((small S K).terms pk).bytes ++ (listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2))
omit [Lock] in
theorem cardFor_length {tab pk : Bytes} (lt : tab.length = 64) (l : pk.length = 1952) : (cardFor S K tab pk).length = 8653 := by
  simp only [cardFor, Terms.bytes, Setting.terms, small, lt, l, List.length_append, zeros_length, le_length, be_length,
    List.length_singleton]
  rfl
omit [Lock] in
theorem card_passes (c1 : 1 ≤ S.cap) (c2 : S.cap ≤ 1024) (O : Oracles) {m : Members} (lm : m.keys.length = 4 * 1952)
    (hv : ∀ i < 4, ∀ b σ : Bytes, σ.length = 3309 → O.verify 65 (keyAt m.keys i) b σ = true) {tab pk : Bytes}
    (lt : tab.length = 64) (l : pk.length = 1952) (hp : Expands pk) :
    checkCard O ⟨4⟩ m 2 (cardFor S K tab pk) = .ok ⟨tab, (small S K).terms pk⟩ := by
  have c : ((small S K).terms pk).count = 1 := by show pk.length / 1952 = 1; rw [l]
  have ok : ((small S K).terms pk).Ok ⟨4⟩ := ⟨le_rfl, show 1 ≤ 255 by decide,
    by rw [c]; exact (small_ok (K := K) c1 c2).2.2.2.2.trans (by rw [small_count c1]), by rw [c]; exact l⟩
  have e := read_terms ok tab (listHead ⟨4⟩ (.range' 1 2) ++ zeros (3309 * 2))
  rw [← List.length_append, lt] at e
  have ex : ((small S K).terms pk).Expand := fun k hk => by
    obtain rfl : k = 0 := by omega
    exact (key_first l).symm ▸ hp
  rw [checkCard, readCard, cardFor, e, ok_bind]
  dsimp only
  rw [if_pos ex, List.append_assoc tab, List.take_left' lt, ← List.append_assoc]
  show (if m.Check O _ _ _ (List.drop _ _) then _ else _) = _
  rw [List.drop_left, if_pos]
  · rfl
  refine ⟨_, signers_first (by omega) (zeros_length _), by decide, fun j hj => ?_⟩
  rw [show (List.range' 1 2)[j]! = j + 1 by interval_cases j <;> rfl]
  refine ⟨by omega, by omega, hv j (by omega) _ _ ?_⟩
  rw [signature, Refine.RangeKeys.cut_length, List.length_append, zeros_length]
  show min 3309 (3 + 3309 * 2 - (3 + 3309 * j)) = 3309
  omega

/-! ## The forger -/

/-- The forger has key, nonces and lock dealt, enrols the keys, and has party 1 vouch for a table with the key vector 0. It signs alone. -/
def signsAlone (S : ShortLived.Signer) (K : Keys) : Adversary (small S K) := fun i => do
  let pk := (PK.of i.1 0).encode; let x := oneTable S K pk; let M : Bytes := zeros 8 ++ [1, 1]
  let _ ← move (.key 0 0 0); let _ ← move (.nonces 0 0); let _ ← move (.deal 0 0)
  let _ ← move (.enrol (slice (List.ofFn i.2).flatten))
  let _ ← move (.hold (0 : Fin 4) (slice x) ⟨0, 0, 0⟩)
  let tab ← move (.point (.g (.table x ((small S K).entries x))))
  let σ ← zeroSig (fun y => move (.point (.h y))) i.1 (Nilas.formatted [] (zeros 48 ++ M))
  pure ⟨2#usize, slice (cardFor S K (.ofFn tab) pk), slice M, slice (zeros 48 ++ Fips204.encodeSig σ)⟩
theorem alone_counted : Counted (signsAlone S K) 3 1 1 := fun _ => by
  refine ⟨?_, ?_, ?_⟩ <;> repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
/-- The signature under the key vector 0 passes. -/
theorem zero_taken (g : (small S judging).Table) (a : Rho × Mat) (m : Bytes) :
    Taken g a (PK.of a 0).encode m (Fips204.encodeSig (zeroAt (fun y => g (.h y)) a m)) := by
  obtain ⟨s1, -, s3⟩ := sig_zero (ct := (zeroAt (fun y => g (.h y)) a m).ct) (by rw [zeroAt]; exact length_take48 _)
  refine ⟨s1, fun _ => ?_⟩
  rw [keyOf_encode, show sigOf (Fips204.encodeSig (zeroAt (fun y => g (.h y)) a m)) = zeroAt (fun y => g (.h y)) a m from s3]
  exact accepts_zero (fun _ => rfl) a m

theorem knownKeyWins : KnownKeyWins := fun S hS hw c1 c2 => by
  refine ⟨modelVerify, judging_calls S, signsAlone S judging, alone_counted, fun C g a x key hx hE inj hk r hr => ?_⟩
  have ok : (small S judging).Ok := small_ok c1 c2
  let _ : Ext := C.X (C.O g a)
  have U : Under (C.X (C.O g a)) (C.O g a) x (small S judging).s := ⟨hw, C.runs g a, hx⟩
  have bind {α β : Type} (p : Views.O (small S judging).St α) (c : α → Views.O (small S judging).St β) :
    Common.fixed g (p >>= c) = (Common.fixed g p).bind fun a => Common.fixed g (c a) := fixed_next g p c
  rw [signsAlone] at hr
  simp only [move, serve_seq, serve_call, bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨r1, h1, r2, h2, r3, h3, r4, h4, r5, h5, r6, h6, r7, h7, hr⟩ := hr
  obtain ⟨u1, g1, rfl⟩ := mem_dealer h1
  obtain ⟨u2, g2, rfl⟩ := mem_dealer h2
  obtain ⟨u3, g3, rfl⟩ := mem_dealer h3
  clear h1 h2 h3
  dsimp only at *
  obtain ⟨shaped, ready, t, e1, e2⟩ := dealing ok (small_count c1) rfl g a g1 g2 g3
  rw [key_vector_zero hS (small_count c1) g a g1, keyBytes, small_count c1, List.range_one, List.flatMap_singleton, Option.getD_some] at e1
  rw [← e1] at e2
  obtain ⟨m, hm, e4⟩ := enrol_four (k := fun i => (key i, ())) hw C g a hx inj fun i => (hk i).1
  obtain rfl := mem_pure (e4 _ rfl) h4
  have lp := (PK.of a 0).length_encode
  have hp : Expands (PK.of a 0).encode := by rewrite [PK.encode_form]; exact expands_seed hE
  have taken := zero_taken g a (Nilas.formatted [] (zeros 48 ++ (zeros 8 ++ [1, 1])))
  obtain ⟨T, read, terms, place⟩ := read_oneTable (K := judging) c1 c2 (C.O g a) lp hp
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := read_entries ok read terms
  have lt : T.tab.length = 64 := by rw [t5]; exact List.length_ofFn
  have L : Laid a u3.2 T := ⟨ok, t1, t2, lt, shaped, ready, by rw [e2]; exact terms, t4⟩
  have lx := oneTable_length (S := S) (K := judging) lp
  obtain ⟨x1, x2⟩ := slice_bytes (b := oneTable S judging (PK.of a 0).encode) (by omega)
  obtain ⟨s5, e5, a5⟩ := At.hold (s := ⟨u3.2, some m, fun _ => none, [], [], False, false⟩) (stage := fun _ => 0) (n := 0) (p := 0)
    (k := fun i => (key i, ())) (i := (0 : Fin 4)) ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => absurd rfl h⟩ U (fun _ _ => rfl) L
    (by unfold Short; omega) (x1.symm ▸ read) Nat.one_pos (show (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide) rfl
  obtain rfl := mem_pure e5 h5
  have e6 : r6 = (fix 64 T.tab, s5) := by
    rw [t5]
    exact ((PMF.mem_support_pure_iff ..).1 h6).trans (congrArg (·, s5) (C.tables g a (.g (.table _ _)) rfl).symm)
  subst e6
  obtain rfl : r7 = (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] (zeros 48 ++ (zeros 8 ++ [1, 1]))), s5) :=
    (PMF.mem_support_pure_iff ..).1 h7
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  dsimp only
  rw [ofFn_fix _ _ lt]
  generalize Fips204.encodeSig _ = σ at taken ⊢
  obtain ⟨T', h', _, e0, -, eT, -⟩ := a5.held (0 : Fin 4) ((update_self ..).trans_ne one_ne_zero)
  have lc := cardFor_length (S := S) (K := judging) lt lp
  obtain ⟨y1, y2⟩ := slice_bytes (b := cardFor S judging T.tab (PK.of a 0).encode) (by omega)
  have pass := card_passes (K := judging) c1 c2 (C.O g a) (m := membersOf m)
    ((congrArg List.length hm).trans (flatten_length fun i => (hk i).1)) (fun i hi b σ l => by
      rw [judging_verify, show (membersOf m).keys = _ from hm, keyAt_flatten (fun i => (hk i).1) ⟨i, hi⟩]
      exact ⟨l, fun c => ((hk _).2 c).elim⟩) lt lp hp
  obtain ⟨c | _, ec, hc⟩ := spec_imp_exists (card_check_spec U m 2#usize
    (slice (cardFor S judging T.tab (PK.of a 0).encode)) (by unfold Short; omega)
    ((congrArg List.length hm).trans (flatten_length fun i => (hk i).1))) <;> rw [y1] at hc
  swap; · cases pass.symm.trans hc
  have hc := Except.ok.inj (pass.symm.trans hc.1)
  refine ⟨List.length_eq_zero_iff.1 a5.votes, a5.whole, m, a5.members, c, _, e0, ec, Aeneas.Std.Array.ext _ _
    (bytes_inj.1 ((congrArg Carded.tab hc).symm.trans (congrArg Spec.Table.tab eT).symm)),
    (congrArg Carded.terms hc).symm.trans (terms.symm.trans (congrArg Spec.Table.terms eT).symm), ?_⟩
  have lf : (zeros 48 ++ σ).length = 3357 := by rw [List.length_append, zeros_length, taken.1]
  rw [← hc, (slice_bytes (b := zeros 8 ++ [1, 1]) (by decide)).1, (slice_bytes (b := zeros 48 ++ σ) (by omega)).1]
  refine ⟨0, rfl, lf, C.wider _ _ _ _ _ ((judging_verify ..).2 ?_)⟩
  rw [List.take_left' (zeros_length 48), List.drop_left' (zeros_length 48), Terms.keyFor, Nat.zero_div]
  exact (key_first lp).symm ▸ taken

end Refine.Freshet.Code
