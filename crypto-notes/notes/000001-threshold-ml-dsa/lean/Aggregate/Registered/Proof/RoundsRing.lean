import Aggregate.Registered.Proof.RoundsLate
open Aggregate.Flat Aggregate.Iop.Inner.FrontProof

/-! # The true claims on the ring rows and on the keys -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Flat Aggregate.Flat.DigestRing
open Aggregate.Circuit.Compact (W)

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G)
  (P : Pub) (L : Keys) (z : ℕ → ℕ → W)

/-- The groups of slots in use, the slots with all others cleared, and the keys as the flat form reads them. -/
def groups : ℕ := (P.slots + 2 ^ (P.n - 2) - 1) / 2 ^ (P.n - 2)
@[inherit_doc groups]
def live (j : ℕ) : ℕ → W := if j < 2 ^ (P.n - 2) * groups P then z j else 0
@[inherit_doc groups]
def whole : Digested := { P.flat L with r := P.n + 4, rounded := false, mat := 0, shown := 0 }

theorem slots_le : P.slots ≤ 2 ^ (P.n - 2) * groups P := Flat.Pub.le_used ⟨P.n, P.n + 2, P.slots, 0, 0, 0⟩
theorem live_eq {j : ℕ} (hj : j < P.slots) : live P z j = z j := if_pos (hj.trans_le (slots_le P))
theorem whole_used (hP : P.Ok) : (whole P L).all.used = 2 ^ P.n := by
  have h := (sizes hP).2.2.2.2.2.2
  have h1 := hP.2.1
  show 2 ^ P.n * ((P.s + 0 + 2 ^ P.n - 1) / 2 ^ P.n) = _
  rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), mul_one]
theorem plane_live {R : Type} [CommRing R] (j u : ℕ) (w : ℕ → R) : (if j < 2 ^ (P.n - 2) * groups P then
    ∑ π ∈ range 256, (Decode.plane (Decode.blk (z j)) π u : R) * w π else 0) =
    ∑ π ∈ range 256, (Decode.plane (Decode.blk (live P z j)) π u : R) * w π := by
  unfold live
  split_ifs
  · rfl
  · simp [Decode.plane, Decode.blk, Circuit.Compact.bit]
/-- The sums of the slot rows give the extension of the planes under the weights `w`. -/
theorem rows_sum {R : Type} [Field R] (hP : P.Ok) (xs xu w val : ℕ → R) (hval : ∀ l, val l = if l / 4 % 64 < 16 * groups P then
      eqZ 6 (cat 4 xu fun k => xs (P.n - 2 + k)) (l / 4 % 64) * w (l % 4 + 4 * (l / 256)) else 0) :
    ∑ y ∈ range (2 ^ (P.n + 2)), eqR (P.n + 2) (cat 4 (fun k => xu (4 + k)) xs) y *
      (∑ j ∈ range 256, ∑ l ∈ range 64, if (P.flat L).data z j y l then val (64 * j + l) else 0) =
    ∑ j ∈ range (2 ^ P.n), ∑ u ∈ range 256, eqZ P.n xs j * eqZ 8 xu u *
      ∑ π ∈ range 256, (Decode.plane (Decode.blk (live P z j)) π u : R) * w π := by
  have e2 : (P.flat L).high = 2 := by show P.n + 4 - (P.n + 2) = 2; omega
  have e3 : (P.flat L).wide = 8 := by rw [Flat.Pub.wide, e2]
  have := regrouped (P.flat L) (groups P) (by have := (sizes hP).2.2.1; show 4 ≤ P.n + 2; omega) (by show P.n + 2 ≤ P.n + 4; omega)
    z xs xu w val (by rw [e2, e3]; exact hval)
  rw [e3] at this
  simp only [← plane_live]
  exact this

set_option maxRecDepth 4000 in
theorem parts13 (Z : ℕ → W) (u : ℕ) (g : ℕ → F) : ∑ π ∈ range 256, (Decode.plane Z π u : F) *
    (if π < 252 then part π else some (12, 2 ^ (π - 252))).elim 0 (fun a => (a.2 : F) * g a.1) =
    ∑ m ∈ range 12, g m * (Flat.seg Z m u : F) + g 12 * (Decode.bits Z 252 4 u : F) := by
  rw [← parts_sum, show 256 = 252 + 4 from rfl, sum_range_add, sum_range_add,
    sum_congr (s₁ := range 252) rfl fun π h => by rw [if_pos (mem_range.1 h)]]
  rw [add_assoc]
  refine congrArg (_ + ·) ?_
  simp [sum_range_succ, part, Decode.bits]
  ring

/-- The extension of the nibbles in the last block. -/
def trExt (xs xu : ℕ → F) : F :=
  ∑ j ∈ range (2 ^ P.n), eqZ P.n xs j * ∑ u ∈ range 256, eqZ 8 xu u * (Decode.bits (Decode.blk (live P z j)) 252 4 u : F)
variable {A B P} in
theorem sums_left (hA : A.Ok 8380417 7) (dA : A.d = 9) (hP : P.Ok) (o : Mid F G) :
    ∑ y ∈ range (2 ^ (P.n + 2)), eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) y * A.of (sums A B P L z o y) =
      ∑ m ∈ range 12, o.weight m * segExt (whole P L) (live P z) m o.xs o.xu + o.weight 12 * trExt P z o.xs o.xu := by
  rw [sum_congr rfl fun y _ => by rw [of_sums A (V := sums A B P L z o y) fun t _ => rfl]]
  refine (rows_sum P L z hP o.xs o.xu (fun π => (if π < 252 then part π else some (12, 2 ^ (π - 252))).elim 0 fun a =>
    (a.2 : F) * o.weight a.1) (fun l => A.of (P.onSlots A B o l)) fun l => ?_).trans ?_
  · by_cases hx : l / 4 % 64 < 16 * groups P
    · rw [if_pos hx]
      unfold groups at hx
      generalize e : (if l % 4 + 4 * (l / 256) < 252 then part (l % 4 + 4 * (l / 256))
        else some (12, 2 ^ (l % 4 + 4 * (l / 256) - 252))) = a
      cases a with
      | none => exact (of_zero A fun t ht => by simp only [Pub.onSlots, if_pos hx, if_pos (dA ▸ ht), e, Option.elim_none]).trans (by simp)
      | some a =>
        refine (of_scaled A (hA.2.2.1 _) a.2 fun t ht => by
          simp only [Pub.onSlots, if_pos hx, if_pos (dA ▸ ht), e, Option.elim_some]; rfl).trans ?_
        simp only [Option.elim_some, eqR, eqZ]; ring
    · rw [if_neg hx]; exact of_zero A fun t _ => if_neg hx
  · simp only [segExt, trExt, mul_sum, parts13, whole_used P L hP, mul_add, sum_add_distrib]
    congr 1
    · symm
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun m _ => by
        rw [if_pos (show j < 2 ^ P.n from mem_range.1 hj), show (whole P L).n = P.n from rfl]; ring
    · exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring

variable (ρ : ℕ → F)
/-- The true values that the prover should send for the keys, and the true claim after the ring rounds. -/
def keyOf (xs xu : ℕ → F) (k : ℕ) : F := ∑ j ∈ range P.s, eqR P.n xs j * ∑ i ∈ range 256, onPlace ρ xu i *
  if k < 6 then ∑ a ∈ range 6, A.x ^ a * algebraMap _ F (L.row (P.index j) (if k < 5 then 5 * a + k else 30 + a) i)
  else algebraMap _ F (L.row (P.index j) 36 i)
@[inherit_doc keyOf]
def lastR (xs xu : ℕ → F) : F := last A (whole P L) (live P z) ρ xs xu +
  A.x ^ 6 * (eqZ 8 xu 0 * keyOf A P L ρ xs xu 6 - (∑ i ∈ range 256, onPlace ρ xu i) * trExt P z xs xu)
theorem keyOf_eq (xs xu : ℕ → F) {k : ℕ} (hk : k < 6) : (whole P L).weight A ρ xs xu k = keyOf A P L ρ xs xu k := by
  have side (j : ℕ) (f : ℕ → ℕ → ZMod 8380417) : ∑ a : Fin 6, A.x ^ a.val * ∑ i : Fin 256, onPlace ρ xu i * algebraMap _ F (f a i) =
      ∑ i ∈ range 256, onPlace ρ xu i * ∑ a ∈ range 6, A.x ^ a * algebraMap _ F (f a i) := by
    simp only [mul_sum]
    rw [sum_comm, sum_range]
    exact sum_congr rfl fun i _ => by rw [sum_range]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  simp only [Digested.weight, keyOf, if_pos hk]
  by_cases h : k < 5
  · simp only [dif_pos h, if_pos h]
    exact sum_congr rfl fun j _ => congrArg _ (side j fun a i => L.row (P.index j) (5 * a + k) i)
  · simp only [dif_neg h, if_neg h, if_pos (show k = 5 by omega), ← sum_neg_distrib, ← mul_neg]
    refine sum_congr rfl fun j _ => congrArg _ (Eq.trans ?_ (side j fun a i => L.row (P.index j) (30 + a) i))
    refine sum_congr rfl fun a _ => congrArg _ (sum_congr rfl fun i _ => congrArg _ ?_)
    exact (map_neg _ _).symm.trans (congrArg _ (neg_neg _))
theorem deg_lastR_xu (xs : ℕ → F) : Deg 2 (lastR A P L z ρ xs) := by
  have a : Deg 1 fun xu => keyOf A P L ρ xs xu 6 :=
    Deg.sum _ fun _ _ => (Deg.sum _ fun i _ => (deg_om ρ i).mul_const _).const_mul _
  have b : Deg 1 fun xu => ∑ i ∈ range 256, onPlace ρ xu i := Deg.sum _ fun i _ => deg_om ρ i
  have c : Deg 1 (trExt P z xs) := Deg.sum _ fun _ _ => (Deg.sum _ fun u _ => (Deg.eqZ 8 u).mul_const _).const_mul _
  exact (deg_last_xu A _ _ ρ xs).add ((((Deg.eqZ 8 0).mul a).sub (b.mul c)).const_mul _)
theorem deg_lastR_xs (xu : ℕ → F) : Deg 2 fun xs => lastR A P L z ρ xs xu := by
  have a : Deg 1 fun xs => keyOf A P L ρ xs xu 6 := Deg.sum _ fun j _ => (Deg.eqZ P.n j).mul_const _
  have c : Deg 1 fun xs => trExt P z xs xu := Deg.sum _ fun j _ => (Deg.eqZ P.n j).mul_const _
  exact (deg_last_xs A _ _ ρ xu).add ((((a.const_mul _).sub (c.const_mul _)).const_mul _).mono one_le_two)
/-- The seven rows of slot `j` at place `i`, as one element. -/
def rowsR (j : ℕ) (i : Fin 256) : F := rows A (whole P L) (live P z) j i + algebraMap _ F
  ((if j < P.s then L.row (P.index j) 36 i else 0) - transform (fun u => Decode.bits (Decode.blk (live P z j)) 252 4 u) i) * A.x ^ 6
variable {P} in
theorem lastR_bool (hP : P.Ok) {j : ℕ} (hj : j < 2 ^ P.n) :
    cube (lastR A P L z ρ (FrontProof.mix P.n j 0)) 8 0 = ∑ i : Fin 256, eqR 8 ρ i * rowsR A P L z j i := by
  have hs := (sizes hP).2.2.2.2.2.2
  have om (u : ℕ) (hu : u < 2 ^ 8) (i : ℕ) : onPlace ρ (FrontProof.mix 8 u 0) i = eqR 8 ρ i * algebraMap _ F (zeta i) ^ u := by
    simp only [onPlace, map_pow]
    exact congrArg _ (pw_mix (m := 8) hu _)
  simp only [rowsR, mul_add, sum_add_distrib]
  rw [← last_bool A (whole P L) (live P z) ρ hs hj, cube, cube]
  simp only [lastR, sum_add_distrib]
  refine congrArg (_ + ·) ?_
  have one : ∀ u ∈ range (2 ^ 8), A.x ^ 6 * (eqZ 8 (FrontProof.mix 8 u 0) 0 * keyOf A P L ρ (FrontProof.mix P.n j 0) (FrontProof.mix 8 u 0) 6 -
      (∑ i ∈ range 256, onPlace ρ (FrontProof.mix 8 u 0) i) * trExt P z (FrontProof.mix P.n j 0) (FrontProof.mix 8 u 0)) =
      ∑ i ∈ range 256, eqR 8 ρ i * (((if u = 0 then algebraMap _ F (if j < P.s then L.row (P.index j) 36 i else 0) else 0) -
        (Decode.bits (Decode.blk (live P z j)) 252 4 u : F) * algebraMap _ F (zeta i) ^ u) * A.x ^ 6) := fun u hu => by
    have hu := mem_range.1 hu
    rw [keyOf, pick hj hs, trExt, sum_eqZ_mix hj, show 256 = 2 ^ 8 from rfl, sum_eqZ_mix hu,
      eqZ_mix hu (by norm_num)]
    simp only [lt_irrefl, if_false, om u hu, sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum]
    congr 1
    · split_ifs with a b
      · subst a; rw [one_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      all_goals simp
    · exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl one, sum_comm, sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_ite_eq', Flat.transform_form, map_sub, map_sum, map_mul, map_pow, map_intCast]
  rfl
variable {A P} in
theorem rowsR_zero (hA : A.Ok 8380417 7) {j : ℕ} (hj : j < P.s) :
    (∀ i, rowsR A P L z j i = 0) ↔ (P.flat L).Ring j (z j) ∧ P.Tr L j (z j) := by
  have e : live P z j = z j := live_eq P z (hj.trans_le (Nat.le_add_right _ _))
  have form (i : Fin 256) : rowsR A P L z j i = ∑ k ∈ range 7, algebraMap _ F (if k < 6 then rowGap (whole P L) (live P z) j i k
      else L.row (P.index j) 36 i - transform (fun u => Decode.bits (Decode.blk (z j)) 252 4 u) i) * A.x ^ k := by
    rw [sum_range_succ, rowsR, rows_eq A (whole P L) _ hj, if_pos hj, e, if_neg (lt_irrefl _)]
    exact congrArg (· + _) (sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)])
  refine ⟨fun h => ⟨e ▸ (ring_iff (whole P L) (live P z) j).2 fun i k hk => ?_, fun i hi => ?_⟩, fun h i => ?_⟩
  · have := indep hA _ ((form i).symm.trans (h i)) k (by omega)
    rwa [if_pos hk] at this
  · have := indep hA _ ((form ⟨i, hi⟩).symm.trans (h ⟨i, hi⟩)) 6 (by omega)
    rwa [if_neg (lt_irrefl _), sub_eq_zero] at this
  · rw [form]
    refine sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · rw [(ring_iff (whole P L) (live P z) j).1 (e ▸ h.1) i k hk, map_zero, zero_mul]
    · rw [h.2 i i.2, sub_self, map_zero, zero_mul]

/-- The true claim of the rounds on the high bits of a place. -/
def onColumns (xs xu φ ph : ℕ → F) : F := ∑ j ∈ range P.s, eqR P.n xs j * ∑ l ∈ range 64,
  (∑ h ∈ range 4, eqR 2 ph h * onPlace ρ xu (l + 64 * h)) * ∑ c ∈ range 148, ((if c / 4 < 30 then φ (c / 4 % 5) * A.x ^ (c / 4 / 5)
    else if c / 4 < 36 then φ 5 * A.x ^ (c / 4 - 30) else φ 6) * eqR 2 ph (c % 4)) *
      algebraMap _ F (L.row (P.index j) (c / 4) (64 * (c % 4) + l))
theorem deg_onColumns (xs xu φ : ℕ → F) : Deg 2 (onColumns A P L ρ xs xu φ) :=
  Deg.sum _ fun _ _ => (Deg.sum _ fun _ _ => (Deg.sum _ fun h _ => (Deg.eqZ 2 h).mul_const _).mul
    (Deg.sum _ fun c _ => ((Deg.eqZ 2 (c % 4)).const_mul _).mul_const _)).const_mul _
theorem cube_onColumns (xs xu φ : ℕ → F) :
    cube (onColumns A P L ρ xs xu φ) 2 0 = ∑ k ∈ range 7, φ k * keyOf A P L ρ xs xu k := by
  have one : ∀ h ∈ range (2 ^ 2), onColumns A P L ρ xs xu φ (FrontProof.mix 2 h 0) = ∑ j ∈ range P.s, eqR P.n xs j * ∑ l ∈ range 64,
      onPlace ρ xu (l + 64 * h) * ∑ c ∈ range 37, (if c < 30 then φ (c % 5) * A.x ^ (c / 5) else if c < 36 then
        φ 5 * A.x ^ (c - 30) else φ 6) * algebraMap _ F (L.row (P.index j) c (l + 64 * h)) := fun h hh => by
    have hh := mem_range.1 hh
    refine sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun l _ => ?_)
    rw [show ∑ k ∈ range 4, eqR 2 (FrontProof.mix 2 h 0) k * onPlace ρ xu (l + 64 * k) = _ from sum_eqZ_mix hh _ _,
      show 148 = 4 * 37 from rfl, sum_split]
    refine congrArg _ (sum_congr rfl fun c _ => ?_)
    rw [sum_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [show (k + 4 * c) / 4 = c by omega, show (k + 4 * c) % 4 = k by omega, mul_assoc], ← mul_sum, add_comm l]
    exact congrArg _ (sum_eqZ_mix hh _ fun k => algebraMap _ F (L.row (P.index j) c (64 * k + l)))
  rw [cube, sum_congr rfl one, sum_comm]
  simp only [keyOf, mul_sum (s := range P.s)]
  rw [sum_comm (s := range 7)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, show 2 ^ 2 = 4 from rfl, ← sum_split 64 4 fun i => onPlace ρ xu i * ∑ c ∈ range 37, (if c < 30 then φ (c % 5) * A.x ^ (c / 5) else
    if c < 36 then φ 5 * A.x ^ (c - 30) else φ 6) * algebraMap _ F (L.row (P.index j) c i), show 64 * 4 = 256 from rfl]
  simp only [mul_sum (s := range 256)]
  rw [sum_comm (s := range 7)]
  refine sum_congr rfl fun i _ => ?_
  simp [sum_range_succ]
  ring

end Aggregate.Registered
