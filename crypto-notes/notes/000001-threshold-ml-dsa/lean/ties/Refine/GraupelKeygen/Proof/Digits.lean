import Refine.GraupelKeygen.Proof.Weights
import Refine.GraupelKeygen.Proof.DigitsSums
/-! # src/claims.rs: digit sums, factors and K4 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

variable {p : claims.Public} {v : Public} {m : projection.Projection}
omit X in theorem digit_sums_spec (c : upload.Claim) (n : ℕ) (hc : ClaimIs c n) (hn : n < 248) (weights values : Slice U64)
    (w : ℕ → ZMod (target n).p) (z : ℕ → Fp) (hw : nats weights.val = upTo At.long fun i => (w i).val) (hz : Holding values.val (upTo At.long z)) :
    claims.digit_sums c weights values ⦃ s => Holding s.val (upTo (target n).digits fun j =>
      ∑ i ∈ Finset.range At.long, (digit (w i).valMinAbs j : Fp) * z i) ⦄ := digit_sums_spec' c n hc hn weights values w z hw hz
omit X in theorem add_factors_spec (c : upload.Claim) (n : ℕ) (hc : ClaimIs c n) (hn : n < 248) (weights : Slice U64)
    (forms factors : Slice moulin_core.field.F3) (w : ℕ → ZMod (target n).p) (g : Fin (target n).digits → F) (a : Fin At.long → F)
    (hw : nats weights.val = upTo At.long fun i => (w i).val) (hg : Elts forms.val g) (ha : Elts factors.val a) :
    claims.add_factors c weights forms factors ⦃ s => Elts s.val fun i => a i + ∑ j, g j * MoulinUnaided.el (digit (w i).valMinAbs j) ⦄ :=
  spec_mono (add_factors_spec' c n hc hn weights forms factors w _ _ hw (elts_tab hg) (elts_tab ha)) fun s hs => by
    have := tab_elts.1 hs
    simp only [anywhere_fin] at this
    simpa only [← Fin.sum_univ_eq_sum_range (fun j => anywhere g j * MoulinUnaided.el (digit (w _).valMinAbs j)), anywhere_fin] using this

/-! ## The first claim at each prime -/
omit X in theorem first_succ (c : ℕ) : firstDigit (c + 1) = firstDigit c + (target c).digits := Finset.sum_range_succ _ _
omit X in theorem first_mono : Monotone firstDigit := monotone_nat_of_le_succ fun c => by rw [first_succ]; omega
omit X in theorem first_le {c : ℕ} (h : c ≤ 248) : firstDigit c ≤ 4364 := firstDigit_end.2 ▸ first_mono h
omit X in theorem claims_tab {l} (h : ClaimsAre l) : Tab ClaimIs l 248 id := tab_iff.2 (by simpa [upTo, ClaimsAre] using h)
omit X in theorem Tab.push {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f : ℕ → β} (h : Tab R l n f) {x} (hx : R x (f n)) :
    Tab R (l ++ [x]) (n + 1) f := by
  rw [tab_iff] at h ⊢; rw [upTo_succ]; exact List.rel_append h (.cons hx .nil)
def startAt (j : ℕ) : ℕ := ((List.range 249).filter fun c => c = 0 ∨ c = 248 ∨ (target c).p ≠ (target (c - 1)).p).getD j 0
omit X in theorem starts_facts : ((List.range 249).filter fun c => c = 0 ∨ c = 248 ∨ (target c).p ≠ (target (c - 1)).p).length = 42 ∧
    startAt 0 = 0 ∧ startAt 41 = 248 ∧ ∀ j < 41, startAt j < startAt (j + 1) ∧ startAt (j + 1) ≤ 248 ∧
      ∀ c < startAt (j + 1), startAt j ≤ c → (target c).p = (target (startAt j)).p ∧ (c < 182 → startAt j < 182) := by
  unfold startAt; decide +kernel
theorem starts_tab {t : claims.Tables} {A} (ht : TablesAre U t A) : Tab (fun x y => x.val = y) t.starts.val 42 startAt := by
  refine tab_nats.2 (ht.2.1.trans (List.ext_getElem (by rw [starts_facts.1, upTo_length]) fun i h1 _ => ?_))
  rw [upTo_getElem, startAt, List.getD_eq_getElem _ _ h1]

section
variable {t : claims.Tables} (h : Lawful U) (ht : TablesAre U t (U.matrix v.rho)) (hp : PublicIs p v)
  (hm : MatrixIs m (U.projection v.sid (v.coin 1))) (j : Usize) (hj : j.val < 41)
include h ht hp hm hj
theorem sums_spec (values : Slice U64) (z : ℕ → Fp) (hz : Holding values.val (upTo At.long z)) (D : ℕ → Fp)
    (hD : ∀ d, D d = ∑ i ∈ Finset.range At.long, (v.digitAt U (ofDigit d).1 (ofDigit d).2 i : Fp) * z i) :
    claims.Tables.sums t p m values j ⦃ r =>
      Holding (alloc.vec.Vec.val r.1) (upTo (firstDigit (startAt (j.val + 1)) - firstDigit (startAt j.val)) fun d => D (firstDigit (startAt j.val) + d)) ∧
      nats r.2.val = upTo (startAt (j.val + 1) - startAt j.val) fun c => (v.weigh U (startAt j.val + c) (target (startAt j.val + c))).2.val ⦄ := by
  have ts := starts_tab ht; have ls := ts.1
  have tc := claims_tab ht.1; have lc := tc.1
  obtain ⟨s1, s2, s3⟩ := starts_facts.2.2.2 j.val hj
  unfold claims.Tables.sums
  simp only [moulin_core.secret.Secret.new, bind_tc_ok]
  step as ⟨a, ha⟩
  have ea : a.val = startAt j.val := ha ▸ ts.2 _ _
  step with halves_spec h ht hp a (by omega) as ⟨hv, hh⟩
  step as ⟨a', ha'⟩
  step as ⟨j', hj'⟩
  step as ⟨b, hb⟩
  have ea' : a'.val = startAt j.val := ha' ▸ ts.2 _ _
  have eb : b.val = startAt (j.val + 1) := by rw [hb, ← hj']; exact ts.2 _ _
  generalize startAt j.val = A at *
  generalize startAt (j.val + 1) = B at *
  unfold claims.Tables.sums_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × alloc.vec.Vec U64) => A ≤ k ∧
    Holding s.1.val (upTo (firstDigit k - firstDigit A) fun d => D (firstDigit A + d)) ∧
    nats s.2.val = upTo (k - A) fun c => (v.weigh U (A + c) (target (A + c))).2.val) _ _ _ _ (by omega)
    (by simp [ea', Holding, nats, upTo]) ?_ ?_
  · rintro k it it' ⟨s, tot⟩ hk en ⟨h1, h2, h3⟩
    dsimp only at h2 h3
    have f1 := first_mono h1; have f2 := first_le (c := k.val + 1) (by omega); have f3 := first_succ k.val
    obtain ⟨e1, e2⟩ := s3 k.val (by omega) h1
    unfold claims.Tables.sums_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with drawn_spec h ht hp hm hv.deref k (by omega) (fun c => by rw [deref_val, e1, ← ea]; exact hh (ea ▸ e2 c)) as ⟨w, total, hw, htot⟩
    step as ⟨c, hc⟩
    step with digit_sums_spec c k.val (hc ▸ tc.2 _ _) (by omega) w.deref values _ z (by rw [deref_val]; exact hw) hz as ⟨x, hx⟩
    simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have l2 := (tab_holding.2 h2).1; have lx := (tab_holding.2 hx).1
    have l3 : tot.val.length = k.val - A := (tab_nats.2 h3).1
    have := usize_big
    step with secret_extend moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes (fun _ => rfl) s x.deref (by rw [deref_val]; omega) as ⟨s', hs'⟩
    step as ⟨tot', ht'⟩
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · dsimp only
      rw [hs', deref_val, show firstDigit (k.val + 1) - firstDigit A = firstDigit k.val - firstDigit A + (target k.val).digits by omega, upTo_add]
      rw [upTo_congr (g := fun i => D (firstDigit A + (firstDigit k.val - firstDigit A + i))) fun i hi => by
        rw [hD, show firstDigit A + (firstDigit k.val - firstDigit A + i) = firstDigit k.val + i by omega, ofDigit_first (by omega) hi]
        simp only [Public.digitAt]] at hx
      unfold Holding at h2 hx ⊢
      rw [nats_append, List.map_append, h2, hx]
    · dsimp only
      rw [ht', nats_append, h3, show k.val + 1 - A = k.val - A + 1 by omega, upTo_succ, show A + (k.val - A) = k.val by omega, ← htot]; rfl
  · rintro it it' ⟨s, tot⟩ en ⟨-, h2⟩
    unfold claims.Tables.sums_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, eb ▸ h2⟩
theorem factors_spec (forms : Slice moulin_core.field.F3) (g : ℕ → F) (hg : Tab Elt forms.val 4364 g) :
    claims.Tables.factors t p m forms j ⦃ r => Tab Elt r.val At.long fun i =>
      ∑ d ∈ Finset.Ico (firstDigit (startAt j.val)) (firstDigit (startAt (j.val + 1))),
        g d * MoulinUnaided.el (v.digitAt U (ofDigit d).1 (ofDigit d).2 i) ⦄ := by
  have ts := starts_tab ht; have ls := ts.1
  have tc := claims_tab ht.1; have lc := tc.1
  have lg := hg.1
  obtain ⟨s1, s2, s3⟩ := starts_facts.2.2.2 j.val hj
  have long : layout.LONG_MASKS.val = At.long := by unfold layout.LONG_MASKS; rfl
  unfold claims.Tables.factors
  step with f3_zeros layout.LONG_MASKS as ⟨sums, hsums⟩
  step as ⟨a₀, ha₀⟩
  have ea₀ : a₀.val = startAt j.val := ha₀ ▸ ts.2 _ _
  step as ⟨x, hx⟩
  step with digits_of_spec x 0 (startAt j.val) (by
    rw [hx, ← List.range_eq_range', ea₀]
    have := List.forall₂_take (startAt j.val) ht.1
    rwa [List.take_range, min_eq_left (by omega)] at this) (by omega) as ⟨first, hfirst⟩
  step as ⟨a, ha⟩
  have ea : a.val = startAt j.val := ha ▸ ts.2 _ _
  step with halves_spec h ht hp a (by omega) as ⟨hv, hh⟩
  step as ⟨a', ha'⟩
  step as ⟨j', hj'⟩
  step as ⟨b, hb⟩
  have ea' : a'.val = startAt j.val := ha' ▸ ts.2 _ _
  have eb : b.val = startAt (j.val + 1) := by rw [hb, ← hj']; exact ts.2 _ _
  have ef : first.val = firstDigit (startAt j.val) := by simpa [firstDigit] using hfirst
  generalize startAt j.val = A at *
  generalize startAt (j.val + 1) = B at *
  unfold claims.Tables.factors_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec moulin_core.field.F3 × Usize) => A ≤ k ∧ s.2.val = firstDigit k ∧
    Tab Elt s.1.val At.long fun i => ∑ d ∈ Finset.Ico (firstDigit A) (firstDigit k),
      g d * MoulinUnaided.el (v.digitAt U (ofDigit d).1 (ofDigit d).2 i)) _ _ _ _ (by omega)
    ⟨ea'.ge, ea' ▸ ef, by rw [hsums, long]; exact (Tab.replicate f3_zero).congr fun i _ => by simp [ea']⟩ ?_ ?_
  · rintro k it it' ⟨s, at'⟩ hk en ⟨h1, h2, h3⟩
    dsimp only at h2 h3
    have f1 := first_mono h1; have f2 := first_le (c := k.val + 1) (by omega); have f3 := first_succ k.val
    obtain ⟨e1, e2⟩ := s3 k.val (by omega) h1
    unfold claims.Tables.factors_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨c, hc⟩
    have ci : ClaimIs c k.val := hc ▸ tc.2 _ _
    have ed := ci.2.1
    step with drawn_spec h ht hp hm hv.deref k (by omega) (fun c => by rw [deref_val, e1, ← ea]; exact hh (ea ▸ e2 c)) as ⟨w, total, hw, _⟩
    step as ⟨e, he⟩
    step as ⟨y, hy, ly⟩
    simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    have ty : Tab Elt y.val (target k.val).digits fun i => g (firstDigit k.val + i) := by
      refine ⟨by simp at ly; omega, fun i hi => ?_⟩
      have := hg.2 (firstDigit k.val + i) (by simp at ly; omega)
      simpa only [hy, List.slice, List.getElem_take, List.getElem_drop, h2] using this
    step with add_factors_spec' c k.val ci (by omega) w.deref y _ _ _ _ (by rw [deref_val]; exact hw) ty h3 as ⟨s', hs'⟩
    step as ⟨at1, hat⟩
    refine ⟨_, rfl, by omega, by dsimp only; omega, hs'.congr fun i _ => ?_⟩
    rw [← Finset.sum_Ico_consecutive _ f1 (show firstDigit k.val ≤ firstDigit (k.val + 1) by omega), Finset.sum_Ico_eq_sum_range _ (firstDigit k.val),
      show firstDigit (k.val + 1) - firstDigit k.val = (target k.val).digits by omega]
    refine congrArg _ (Finset.sum_congr rfl fun d hd => ?_)
    rw [ofDigit_first (by omega) (Finset.mem_range.1 hd)]; rfl
  · rintro it it' ⟨s, at'⟩ en ⟨-, -, h2⟩
    unfold claims.Tables.factors_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, eb ▸ h2⟩
end

/-- The parts in a row hold all digit sums on z, and all totals. -/
theorem all_sums_spec (h : Lawful U) (hp : PublicIs p v) (hm : MatrixIs m (U.projection v.sid (v.coin 1))) (values : Slice U64) (z : ℕ → Fp)
    (hz : Holding values.val (upTo At.long z)) : claims.all_sums p m values ⦃ parts => parts.val.length = 41 ∧
      Holding (parts.val.flatMap fun x => alloc.vec.Vec.val x.1) (upTo 4364 fun d =>
        ∑ i ∈ Finset.range At.long, (v.digitAt U (ofDigit d).1 (ofDigit d).2 i : Fp) * z i) ∧
      nats (parts.val.flatMap (·.2.val)) = upTo 248 fun c => (v.weigh U c (target c)).2.val ⦄ := by
  unfold claims.all_sums
  step with tables_spec h p.rho as ⟨t, ht⟩
  rw [hp.rho] at ht
  have ls := (starts_tab ht).1
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have en' : n.val = 41 := by scalar_tac
  generalize hD : (fun d => ∑ i ∈ Finset.range At.long, (v.digitAt U (ofDigit d).1 (ofDigit d).2 i : Fp) * z i) = D
  unfold claims.all_sums_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U64 × alloc.vec.Vec U64)) => s.val.length = k ∧
    Holding (s.val.flatMap fun x => x.1.val) (upTo (firstDigit (startAt k)) D) ∧
    nats (s.val.flatMap (·.2.val)) = upTo (startAt k) fun c => (v.weigh U c (target c)).2.val) _ _ _ _ (by simp)
    (by simp [starts_facts.2.1, firstDigit, Holding, nats, upTo]) ?_ ?_
  · rintro k it it' s hk en ⟨h1, h2, h3⟩
    have hk' : k.val < 41 := en' ▸ hk
    obtain ⟨s1, -⟩ := starts_facts.2.2.2 k.val hk'
    have f1 := first_mono s1.le
    unfold claims.all_sums_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with sums_spec h ht hp hm k hk' values z hz D (fun d => (congrFun hD d).symm) as ⟨x, hx, hy⟩
    have := usize_big
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', h1], ?_, ?_⟩
    · rw [hs', List.flatMap_append, List.flatMap_singleton, ← Nat.add_sub_cancel' f1, upTo_add]
      unfold Holding at h2 hx ⊢
      rw [nats_append, List.map_append, h2, hx]
    · rw [hs', List.flatMap_append, List.flatMap_singleton, ← Nat.add_sub_cancel' s1.le, upTo_add, nats_append, h3, hy]
  · rintro it it' s en h2
    unfold claims.all_sums_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [en', starts_facts.2.2.1, firstDigit_end.2] at h2
    exact ⟨_, rfl, h2⟩
/-- The parts sum to the factors of all digit sums under the weights g. -/
theorem all_factors_spec (h : Lawful U) (hp : PublicIs p v) (hm : MatrixIs m (U.projection v.sid (v.coin 1)))
    (forms : Slice moulin_core.field.F3) (g : Fin 4364 → F) (hg : Elts forms.val g) : claims.all_factors p m forms ⦃ parts =>
      ∃ a : Fin 41 → Fin At.long → F, List.Forall₂ (fun (x : alloc.vec.Vec _) y => Elts x.val y) parts.val (List.ofFn a) ∧
        ∀ i, ∑ j, a j i = ∑ d, g d * MoulinUnaided.el (v.digitAt U (ofDigit d).1 (ofDigit d).2 i) ⦄ := by
  unfold claims.all_factors
  step with tables_spec h p.rho as ⟨t, ht⟩
  rw [hp.rho] at ht
  have ls := (starts_tab ht).1
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have en' : n.val = 41 := by scalar_tac
  let E (i d : ℕ) : F := anywhere g d * MoulinUnaided.el (v.digitAt U (ofDigit d).1 (ofDigit d).2 i)
  let A (j : ℕ) (i : Fin At.long) : F := ∑ d ∈ Finset.Ico (firstDigit (startAt j)) (firstDigit (startAt (j + 1))), E i d
  have total : ∀ (i : Fin At.long) k, k ≤ 41 → ∑ j ∈ Finset.range k, A j i = ∑ d ∈ Finset.range (firstDigit (startAt k)), E i d := by
    intro i k
    induction k with
    | zero => intro _; simp [starts_facts.2.1, firstDigit]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      exact Finset.sum_range_add_sum_Ico _ (first_mono (starts_facts.2.2.2 k (by omega)).1.le)
  unfold claims.all_factors_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3)) =>
    Tab (fun (x : alloc.vec.Vec _) y => Elts x.val y) s.val k A) _ _ _ _ (by simp) ⟨rfl, fun a ha => by simp at ha⟩ ?_ ?_
  · rintro k it it' s hk en h1
    have hk' : k.val < 41 := en' ▸ hk
    have l1 := h1.1
    unfold claims.all_factors_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step with factors_spec h ht hp hm k hk' forms _ (elts_tab hg) as ⟨x, hx⟩
    have := usize_big
    step as ⟨s', hs'⟩
    have e := tab_elts.1 hx
    refine ⟨_, rfl, ?_⟩
    rw [hs']; exact h1.push e
  · rintro it it' s en h2
    unfold claims.all_factors_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [en'] at h2
    have e := ofFn_upTo 41 A
    refine ⟨_, rfl, fun j => A j, e ▸ tab_iff.1 h2, fun i => ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun j => A j i), total i 41 le_rfl, starts_facts.2.2.1, firstDigit_end.2,
      ← Fin.sum_univ_eq_sum_range (E i)]
    exact Finset.sum_congr rfl fun d _ => by simp only [E, anywhere_fin]
omit X in theorem claim_joined_spec (c : upload.Claim) (n : ℕ) (hc : ClaimIs c n) (hn : n < 248) (x : Slice U64) (J : List Fp) (hJ : J.length = 4364)
    (hx : Holding x.val ((J.drop (firstDigit n)).take (target n).digits)) :
    claims.joined c x ⦃ r => r.val = ((Public.joinedAt J n : ℤ) : ZMod (target n).p).val ⦄ := by
  obtain ⟨h1, h2, h3, -, h5⟩ := target_facts hn
  have ep := hc.1
  have f2 := first_le (c := n + 1) (by omega); have f3 := first_succ n
  have : NeZero (target n).p := ⟨h1.ne_zero⟩
  let μ (i : ℕ) : Fp := J.getD (firstDigit n + i) 0
  have tx : Tab Word x.val (target n).digits μ := tab_holding.2 (hx.trans (congrArg _ (List.ext_getElem (by simp; omega) fun i a b => by
    simp only [List.getElem_take, List.getElem_drop, upTo_getElem, μ]
    rw [List.getD_eq_getElem])))
  have lx := tx.1
  have e : Public.joinedAt J n = ∑ j ∈ Finset.range (target n).digits, 3 ^ j * (μ j).valMinAbs :=
    Fin.sum_univ_eq_sum_range (fun j => (3 : ℤ) ^ j * (μ j).valMinAbs) _
  rw [e]
  generalize (target n).digits = d at *
  clear_value μ
  generalize (target n).p = N at *
  unfold claims.joined claims.joined_loop
  refine index_loop _ (fun k (s : U64) => s.val < N ∧
    (s.val : ZMod N) = (∑ j ∈ Finset.range k, 3 ^ j * (μ (d - k + j)).valMinAbs : ℤ)) _ _ _ _ (by simp) ⟨by simp; omega, by simp⟩ ?_ ?_
  · rintro k it it' s hk en ⟨a1, a2⟩
    have hk' : k.val < d := by simpa [lx] using hk
    unfold claims.joined_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨f, hf⟩
    have e3 : i3.val = d - (k.val + 1) := by scalar_tac
    step with fp_centred (show Word f (μ (d - (k.val + 1))) from by rw [hf, ← e3]; exact tx.2 _ _) as ⟨y, hy⟩
    step with UScalar.hcast_inBounds_spec as ⟨q', hq⟩
    step with Refine.Moulin.Fips.rem_euclid_spec y q' (by omega) as ⟨r, hr⟩
    have r0 := Int.emod_nonneg y.val (show q'.val ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos y.val (show 0 < q'.val by omega)
    step with IScalar.hcast_inBounds_spec as ⟨r', hr'⟩
    step as ⟨t, ht⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by rw [hs', ep]; exact Nat.mod_lt _ (by omega), ?_⟩
    have er : (r'.val : ZMod N) = ((μ (d - (k.val + 1))).valMinAbs : ℤ) := by
      rw [← Int.cast_natCast, hr', hr, hq, ep, ZMod.intCast_mod, hy]
    rw [hs', ep, ZMod.natCast_mod, ht, hu, Nat.cast_add, Nat.cast_mul, a2, er, Finset.sum_range_succ']
    push_cast
    rw [Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [show d - (k.val + 1) + (j + 1) = d - k.val + j by omega]; ring
    · simp
  · rintro it it' s en ⟨a1, a2⟩
    unfold claims.joined_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.len_val, Slice.length, lx, Nat.sub_self, zero_add] at a2
    rw [← a2, ZMod.val_cast_of_lt a1]
theorem digit_sums_hold_spec (h : Forms U) (x totals : Slice U64) (t : Usize) (J : List Fp) (hx : Holding x.val J) (hJ : J.length = 4364)
    (ht : t.val ≤ 128) (hs : nats totals.val = upTo 248 fun c => (v.weigh U c (target c)).2.val) :
    claims.digit_sums_hold x totals t ⦃ b => b ↔ v.K4 U t.val J ⦄ := by
  have tx : Tab Word x.val 4364 fun i => J.getD i 0 := tab_holding.2 (hx.trans (congrArg _ (List.ext_getElem (by simp [hJ]) fun i a b => by
    rw [upTo_getElem, List.getD_eq_getElem])))
  have lx := tx.1
  have tt := tab_nats.2 hs; have lt := tt.1
  unfold claims.digit_sums_hold
  step with UScalar.hcast_inBounds_spec as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨bound, hb⟩
  have eb : bound.val = 183 * 2 ^ 70 * t.val := by
    rw [hb, Int.shiftLeft_eq, hi1, hi, Int.bmod_eq_of_le] <;> scalar_tac
  refine spec_bind (Pₘ := fun b : Bool => b ↔ ∀ y ∈ J, y.valMinAbs ^ 2 ≤ 183 * 2 ^ 70 * (t.val : ℤ)) ?_ fun b₀ hb₀ => ?_
  · unfold claims.digit_sums_hold_loop0
    refine spec_mono (all_loop _ (fun k => (J.getD k 0).valMinAbs ^ 2 ≤ 183 * 2 ^ 70 * (t.val : ℤ)) _ _ _ (by simp) ?_ ?_) fun b hb' => ?_
    · rintro k it it' s - hk en
      have hk' : k.val < 4364 := by simpa [lx] using hk
      unfold claims.digit_sums_hold_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨f, hf⟩
      step with fp_centred (show Word f (J.getD k.val 0) from by rw [hf]; exact tx.2 _ _) as ⟨y, hy⟩
      step with IScalar.cast_inBounds_spec as ⟨z, hz⟩
      split
      · have b1 : -2 ^ 63 ≤ z.val ∧ z.val < 2 ^ 63 := by scalar_tac
        have b2 : z.val * z.val ≤ 2 ^ 126 := by nlinarith [b1.1, b1.2]
        have b3 := mul_self_nonneg z.val
        step as ⟨s2, hs2⟩
        refine ⟨_, rfl, ?_⟩
        rw [decide_eq_true_iff, IScalar.le_equiv, hs2, eb, hz, hy, sq]; simp [*]
      · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    · rintro it it' s en
      unfold claims.digit_sums_hold_loop0.body
      simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · rw [hb', List.forall_mem_iff_forall_getElem]
      simp only [true_and, Slice.len_val, Slice.length, lx, hJ]
      exact ⟨fun a i hi => by have := a i (by simp) hi; rwa [List.getD_eq_getElem] at this,
        fun a i _ hi => by rw [List.getD_eq_getElem _ _ (hJ ▸ hi)]; exact a i hi⟩
  step with claims_spec h as ⟨all, hall⟩
  have tc := claims_tab hall; have lc := tc.1
  unfold claims.digit_sums_hold_loop1
  refine index_loop _ (fun k (s : Bool × Usize) => s.2.val = firstDigit k ∧ (s.1 ↔ b₀ ∧
    ∀ c < k, c < 188 → ((Public.joinedAt J c : ℤ) : ZMod (target c).p) = (v.weigh U c (target c)).2)) _ _ _ _ (by simp)
    ⟨by simp [firstDigit], by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, at'⟩ hk en ⟨a1, a2⟩
    dsimp only at a1 a2
    have hk' : k.val < 248 := by simpa [lc] using hk
    have f2 := first_le (c := k.val + 1) (by omega); have f3 := first_succ k.val
    have step' : ∀ (Q : ℕ → Prop), (∀ c < k.val + 1, Q c) ↔ (∀ c < k.val, Q c) ∧ Q k.val := fun Q => Nat.forall_lt_succ_right
    unfold claims.digit_sums_hold_loop1.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨c, hc⟩
    have ci : ClaimIs c k.val := hc ▸ tc.2 _ _
    have ed := ci.2.1
    step as ⟨e, he⟩
    split
    · step as ⟨c2, hc2⟩
      have os : c2.on_shares = decide (188 ≤ k.val) := by rw [hc2, ← hc]; exact ci.2.2
      split
      · have : 188 ≤ k.val := by simpa [os] using ‹c2.on_shares = true›
        refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_⟩
        rw [step', ← and_assoc, ← a2]; simp [*]
      · have : k.val < 188 := by simpa [os] using ‹¬ c2.on_shares = true›
        step as ⟨c3, hc3⟩
        step as ⟨y, hy, ly⟩
        step with claim_joined_spec c3 k.val (by rw [hc3, ← hc]; exact ci) hk' y J hJ (by
          unfold Holding at hx ⊢
          rw [hy, List.slice, List.map_take, List.map_drop, ← hx, a1, show e.val - firstDigit k.val = (target k.val).digits by omega]
          simp [nats]) as ⟨r, hr⟩
        step as ⟨u, hu⟩
        have eu : u.val = (v.weigh U k.val (target k.val)).2.val := hu ▸ tt.2 _ _
        have : NeZero (target k.val).p := ⟨(target_facts hk').1.ne_zero⟩
        refine ⟨_, rfl, by dsimp only; omega, ?_⟩
        rw [step', ← and_assoc, ← a2, decide_eq_true_iff, UScalar.eq_equiv, hr, eu, (ZMod.val_injective _).eq_iff]; simp [*]
    · refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_⟩
      rw [step', ← and_assoc, ← a2]; simp [*]
  · rintro it it' ⟨s, at'⟩ en ⟨-, a2⟩
    unfold claims.digit_sums_hold_loop1.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, a2.trans (and_congr hb₀ ?_)⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lc]
    exact ⟨fun a c hc => a c (by omega) hc, fun a c _ hc => a c hc⟩
end Refine.GraupelKeygen
