import CompressedOracle.EmulatorDefs
/-! The proof of Corollary 11. -/
open Finset Classical Matrix
open scoped BigOperators
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu]
  {M M' : Type} [Fintype M] [Fintype M']
set_option linter.unusedSectionVars false
theorem fetch_mulVec (T : C → M → Finset Cu) (H : Cu → Y) (v) (x : C × (Cu → Y) × M) :
    (fetch T H *ᵥ v) x = v (x.1, x.2.1 - only (T x.1 x.2.2) H, x.2.2) := by
  simp only [mulVec, dotProduct, fetch]
  rw [sum_eq_single (x.1, x.2.1 - only (T x.1 x.2.2) H, x.2.2) (fun y _ n => by
    rw [if_neg, zero_mul]; rintro rfl; exact n (by simp)) (by simp)]
  simp
theorem fetch_iso (T : C → M → Finset Cu) (H : Cu → Y) : (fetch T H)ᴴ * fetch T H = 1 := by
  ext ⟨c, s, m⟩ ⟨c', s', m'⟩
  simp only [mul_apply, conjTranspose_apply, fetch, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, one_apply, Prod.mk.injEq]
  by_cases a : c = c' <;> by_cases b : m = m'
  · subst a b; by_cases d : s = s' <;> simp [d, eq_comm]
  all_goals simp [a, b, eq_comm]
theorem fetch_step {q χ} (h : QRun Cu Y (C × (Cu → Y) × M) q χ) (T : C → M → Finset Cu) (s : Bool) {k} (hk : ∀ c m, #(T c m) ≤ k) :
    QRun Cu Y (C × (Cu → Y) × M) (q + k) fun H => fetch T (if s then -H else H) *ᵥ χ H :=
  .step (fun H => fetch T (if s then -H else H)) (fun x => T x.1 x.2.2) (fun x => T x.1 x.2.2) k h
    (fun H H' x y e => by
      have : only (T y.1 y.2.2) (if s then -H else H) = only (T y.1 y.2.2) (if s then -H' else H') := funext fun p => by
        unfold only; split_ifs with a b <;> simp [e p, *]
      simp only [fetch, this])
    (fun H x y n => by rw [show x = _ from by_contra fun e => n (if_neg e)])
    (fun H => by convert fetch_iso T _) fun x => hk _ _
theorem QRun.inst {M : Type} {i i' : Fintype M} {q χ} (h : @QRun Cu Y M i q χ) : @QRun Cu Y M i' q χ := Subsingleton.elim i i' ▸ h
theorem nn_inst {M : Type} {i i' : Fintype M} (v : M → ℂ) : @nn M i v = @nn M i' v := Subsingleton.elim i i' ▸ rfl
namespace Pic
variable (π : Pic F Cu Y C Pt) {G : F → Matrix M' M ℂ} {J S J' S'}
theorem el_hat (T c' m' c m) : π.el G T c' m' c m = π.hat G (c', fill id T, m') (c, fill id T, m) := (if_pos rfl).symm
theorem el_ne (h : π.Reads G J S J' S') {T c' m' c m} (n : π.el G T c' m' c m ≠ 0) : π.Near (J m) c c' ∧ J' m' = J m ∧ S' m' = S m :=
  let ⟨_, a, f, b⟩ := π.hat_ne h (π.el_hat T c' m' c m ▸ n)
  ⟨a, h.keep f _ _ b⟩
theorem mid_iso (h : π.Reads G J S J' S') (iso : ∀ f, (G f)ᴴ * G f = 1) (H) : (π.mid G S H)ᴴ * π.mid G S H = 1 := by
  ext ⟨c, s, m⟩ ⟨c', s', m'⟩
  simp only [mul_apply, conjTranspose_apply, mid, Fintype.sum_prod_type]
  by_cases a : s = s'
  swap
  · rw [one_apply_ne fun e => a (congrArg (·.2.1) e)]
    refine sum_eq_zero fun _ _ => sum_eq_zero fun t _ => sum_eq_zero fun _ _ => ?_
    by_cases x : t = s'
    · rw [if_neg fun e => a (e.symm.trans x), star_zero, zero_mul]
    · rw [if_neg x, mul_zero]
  subst a
  by_cases b : S m = S m'
  swap
  · rw [one_apply_ne fun e => b (congrArg (fun x => S x.2.2) e)]
    refine sum_eq_zero fun _ _ => sum_eq_zero fun t _ => sum_eq_zero fun _ _ => by_contra fun n => ?_
    split_ifs at n
    · exact b ((π.el_ne h (star_ne_zero.1 (left_ne_zero_of_mul n))).2.2.symm.trans (π.el_ne h (right_ne_zero_of_mul n)).2.2)
    · simp at n
  rw [b]
  generalize (fun p => if p ∈ S m' then H p else s p) = T
  have k : (π.hat (cl := id) G)ᴴ * π.hat (cl := id) G = 1 := by rw [hat_star, hat_mul]; simp only [iso]; exact π.hat_one
  have := congrFun (congrFun k (c, fill id T, m)) (c', fill id T, m')
  simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type] at this
  refine Eq.trans (sum_congr rfl fun c2 _ => ?_) (this.trans (by simp [one_apply]))
  rw [sum_eq_single s (fun t _ n => by simp [n]) (by simp), sum_eq_single (fill id T) (fun t _ n => by simp [hat, n]) (by simp)]
  simp only [if_true, el_hat]
/-- the amplitude at c of the states χ f, over the extensions f of H -/
def amp (H : Cu → Y) (χ : F → M → ℂ) (c : C) (m : M) : ℂ :=
  (Fintype.card C : ℂ)⁻¹ * ∑ f ∈ univ.filter fun f => π.r f = H, star (π.ch c f) * χ f m
theorem amp_step (H) (χ : F → M → ℂ) (c' m') :
    π.amp H (fun f => G f *ᵥ χ f) c' m' = ∑ c, ∑ m, π.el G H c' m' c m * π.amp H χ c m := by
  have : ∀ m, ∑ c, π.el G H c' m' c m * π.amp H χ c m =
      (Fintype.card C : ℂ)⁻¹ * ∑ f ∈ univ.filter fun f => π.r f = H, star (π.ch c' f) * (G f m' m * χ f m) := fun m => by
    simp only [el, mul_assoc, sum_mul, ← mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun f hf => ?_
    simp only [amp, ← mul_sum, mul_left_comm (π.ch _ f), π.resolve H (mem_filter.1 hf).2, inv_mul_cancel_left₀ π.cardC]
  rw [sum_comm, sum_congr rfl fun m _ => this m]
  simp only [amp, mulVec, dotProduct, mul_sum]
  rw [sum_comm]
theorem only_Kc {J : Finset Pt} {c a} (k : #(π.Bp J c \ π.B c) ≤ π.iota * a) (H : Cu → Y) :
    only (π.Bp J c) H = only (π.B c) H + only (π.Kc a J c) H := funext fun p => by
  have := π.sub J c (x := p)
  simp only [only, Kc, if_pos k, Pi.add_apply, mem_sdiff]
  by_cases a : p ∈ π.B c <;> by_cases b : p ∈ π.Bp J c <;> simp_all
theorem Kc_card (a) (J : Finset Pt) (c) : #(π.Kc a J c) ≤ π.iota * a := by unfold Kc; split_ifs with h <;> simp [h]
end Pic
namespace Prog
variable {π : Pic F Cu Y C Pt}
theorem emu_queries (P : Prog π M) : QRun Cu Y (C × (Cu → Y) × M) (P.cube + 2 * π.iota * P.off) fun H => P.emu H := by
  induction P with
  | start m0 => simpa only [cube, off, emu, mul_zero, add_zero] using by convert QRun.start (Cu := Cu) (Y := Y) (π.c0, (0 : Cu → Y), m0)
  | @step M M' _ _ P O J S J' S' a b rd iso ha hb ih =>
    have s1 := fetch_step ih (fun c m => π.Kc a (J m) c) false fun c m => π.Kc_card a _ c
    have s2 := QRun.step (π.mid O S) (fun x => S x.2.2) (fun x => S' x.2.2) b s1
      (fun H H' x y e => by
        have : (fun p => if p ∈ S y.2.2 then H p else y.2.1 p) = fun p => if p ∈ S y.2.2 then H' p else y.2.1 p :=
          funext fun p => by split_ifs with k; exacts [e p k, rfl]
        simp only [Pic.mid, this])
      (fun H x y n => by
        unfold Pic.mid at n; split_ifs at n
        exacts [(π.el_ne rd n).2.2, absurd rfl n]) (fun H => by convert π.mid_iso rd iso H) fun x => hb _
    have s3 := fetch_step s2 (fun c m => π.Kc a (J' m) c) true fun c m => π.Kc_card a _ c
    convert s3 using 1
    · simp only [cube, off]; ring
    · simp only [emu]; rfl
theorem emu_eq (P : Prog π M) (h : P.off ≤ π.n0) (H : Cu → Y) :
    (∀ x, P.emu H x = if x.2.1 = only (π.B x.1) H then π.amp H (fun f => P.run f) x.1 x.2.2 else 0) ∧
    ∀ c m, π.amp H (fun f => P.run f) c m ≠ 0 → π.uses P.off c := by
  induction P with
  | start m0 =>
    have o := fun c => π.orth' H π.c0 c
    simp only [π.ch0, mul_one] at o
    have e : ∀ c m, π.amp H (fun f => (start m0 : Prog π _).run f) c m = if c = π.c0 ∧ m = m0 then 1 else 0 := fun c m => by
      simp only [Pic.amp, run, ← sum_mul, o]
      by_cases a : c = π.c0 <;> by_cases b : m = m0 <;> simp [a, b, π.cardC]
    refine ⟨fun ⟨c, s, m⟩ => ?_, fun c m n => ?_⟩
    · have z : only (π.B π.c0) H = 0 := funext fun p => by simp [only, π.B0]
      simp only [emu, e, Prod.mk.injEq]
      by_cases a : c = π.c0 <;> by_cases b : m = m0 <;> simp [a, b, z]
    · rw [e] at n
      split_ifs at n with a
      exacts [a.1 ▸ π.uses0, absurd rfl n]
  | @step M M' _ _ P O J S J' S' a b rd iso ha hb ih =>
    have h : P.off + a ≤ π.n0 := h
    obtain ⟨i1, i2⟩ := ih (by omega)
    have few : ∀ c m c', π.amp H (fun f => P.run f) c m ≠ 0 → π.Near (J m) c c' → #(π.Bp (J m) c' \ π.B c') ≤ π.iota * a :=
      fun c m c' n k => (π.few _ _ c c' (i2 c m n) (by have := ha m; omega) k).trans (Nat.mul_le_mul_left _ (ha m))
    have src : ∀ c' m', π.amp H (fun f => O f *ᵥ P.run f) c' m' ≠ 0 →
        ∃ c m, π.amp H (fun f => P.run f) c m ≠ 0 ∧ π.Near (J m) c c' ∧ J' m' = J m := fun c' m' n => by
      rw [π.amp_step] at n
      obtain ⟨c, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
      obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
      have := π.el_ne rd (left_ne_zero_of_mul n)
      exact ⟨c, m, right_ne_zero_of_mul n, this.1, this.2.1⟩
    have v1 : ∀ x, (fetch (fun c m => π.Kc a (J m) c) H *ᵥ P.emu H) x =
        if x.2.1 = only (π.Bp (J x.2.2) x.1) H then π.amp H (fun f => P.run f) x.1 x.2.2 else 0 := fun x => by
      rw [fetch_mulVec, i1]
      by_cases n : π.amp H (fun f => P.run f) x.1 x.2.2 = 0
      · simp [n]
      · simp only [π.only_Kc (few _ _ _ n fun _ _ _ => rfl), sub_eq_iff_eq_add]
    have v2 : ∀ x, (π.mid O S H *ᵥ (fetch (fun c m => π.Kc a (J m) c) H *ᵥ P.emu H)) x =
        if x.2.1 = only (π.Bp (J' x.2.2) x.1) H then π.amp H (fun f => O f *ᵥ P.run f) x.1 x.2.2 else 0 := fun ⟨c', s, m'⟩ => by
      rw [mulVec, dotProduct]
      simp only [v1, Fintype.sum_prod_type, Pic.mid, π.amp_step]
      rw [← boole_mul, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_eq_single s (fun t _ n => by simp [n.symm]) (by simp), mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have eq : π.el O H c' m' c m ≠ 0 → π.Bp (J' m') c' = π.Bp (J m) c := fun n => by
        rw [(π.el_ne rd n).2.1]; exact (π.Bp_eq _ _ _ (π.el_ne rd n).1).symm
      by_cases x : s = only (π.Bp (J m) c) H
      · have l : π.el O (fun p => if p ∈ S m then H p else s p) c' m' c m = π.el O H c' m' c m := by
          rw [π.el_hat, π.el_hat]
          refine π.hat_local rd _ _ _ _ fun p hp => ?_
          simp only [Pic.tab_fill, x, only]
          rcases mem_union.1 hp with k | k <;> simp [k]
        rw [if_pos rfl, l, if_pos x]
        by_cases n : π.el O H c' m' c m = 0
        · simp [n]
        · rw [eq n, if_pos x, one_mul]
      · by_cases n : π.el O H c' m' c m = 0
        · simp [n, x]
        · rw [eq n]; simp [x]
    refine ⟨fun x => ?_, fun c' m' n => ?_⟩
    · simp only [emu, run]
      rw [fetch_mulVec, v2]
      by_cases n : π.amp H (fun f => O f *ᵥ P.run f) x.1 x.2.2 = 0
      · simp [n]
      · obtain ⟨c, m, n0, k, e⟩ := src _ _ n
        have ng : ∀ T : Finset Cu, only T (-H) = -only T H := fun T => funext fun p => by unfold only; simp only [Pi.neg_apply]; split_ifs <;> simp
        simp only [π.only_Kc (e ▸ few _ _ _ n0 k), ng, sub_neg_eq_add, add_left_inj]
    · obtain ⟨c, m, n0, k, -⟩ := src _ _ n
      exact π.uses_mono _ _ _ (add_le_add le_rfl (ha m)) (π.uses_step _ _ c c' (i2 c m n0) k)
/-- Under H, the emulator's memory has the law that it has under a uniform extension f of H. -/
theorem emu_law (P : Prog π M) (h : P.off ≤ π.n0) (H : Cu → Y) (E : M → Prop) :
    nn (cut (fun x => E x.2.2) (P.emu H)) = 𝔼 f ∈ univ.filter fun f => π.r f = H, nn (cut E (P.run f)) := by
  have pos : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast π.cardC
  simp only [expect_eq_sum_div_card, π.card_fib, nn, Fintype.sum_prod_type, cut, (P.emu_eq h H).1]
  rw [sum_congr rfl fun c _ => sum_eq_single (only (π.B c) H) (fun s _ n => by simp [n]) (by simp), sum_comm,
    sum_comm (s := univ.filter _), sum_div]
  refine sum_congr rfl fun m _ => ?_
  by_cases e : E m
  · simp only [e, if_true]
    rw [← π.pars2 H fun f => P.run f m, sum_div]
    refine sum_congr rfl fun c _ => ?_
    simp only [Pic.amp, norm_mul, mul_pow, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _)]
    field_simp
  · simp [e]
end Prog
end QueryPcd
