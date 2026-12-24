import ClassicalCalls.SecondLocator
import ClassicalCalls.CallRuns
import CompressedOracle.Core
/-! The vectors χ_ξ of the proof of Theorem 14. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L T Ω : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] [Fintype Ω] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η2 : ℝ} {M M' : Type} [Fintype M] [Fintype M']
lemma nn_disj {I : Type} [Fintype I] {u v : I → ℂ} (h : ∀ i, u i ≠ 0 → v i ≠ 0 → False) :
    nn (u + v) = nn u + nn v ∧ nn (u - v) = nn u + nn v := by
  constructor <;> rw [nn, nn, nn, ← sum_add_distrib] <;> refine sum_congr rfl fun i _ => ?_ <;> by_cases a : u i = 0 <;>
    by_cases b : v i = 0 <;> first | exact (h i a b).elim | simp [a, b]
lemma nn_cut_not {I : Type} [Fintype I] (E : I → Prop) (v : I → ℂ) : nn v = nn (cut E v) + nn (cut (fun i => ¬ E i) v) := by
  rw [nn_cut, nn_cut, nn, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by by_cases E i <;> simp [*]
def wt {I : Type} [Fintype I] (g : I → ℝ) (v : I → ℂ) : ℝ := ∑ i, g i * ‖v i‖ ^ 2
section wt
variable {I I' : Type} [Fintype I] [Fintype I'] {g g' : I → ℝ} {v : I → ℂ}
lemma wt_mono (h : ∀ i, v i ≠ 0 → g i ≤ g' i) : wt g v ≤ wt g' v := sum_le_sum fun i _ => by
  by_cases z : v i = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (h i z) (by positivity)
lemma wt_add : wt (fun i => g i + g' i) v = wt g v + wt g' v := by simp [wt, add_mul, sum_add_distrib]
lemma wt_const (a : ℝ) : wt (fun _ => a) v = a * nn v := by simp [wt, nn, mul_sum]
lemma wt_nn (h : ∀ i, v i ≠ 0 → 0 ≤ g i) : wt g v = nn fun i => (√(g i) : ℝ) * v i := sum_congr rfl fun i _ => by
  by_cases z : v i = 0
  · simp [z]
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h i z)]
lemma wt_lin {A : Matrix I' I ℂ} (con : ∀ u, nn (A *ᵥ u) ≤ nn u) {g' : I' → ℝ} (h0 : ∀ i, v i ≠ 0 → 0 ≤ g i)
    (h : ∀ x y, A x y ≠ 0 → v y ≠ 0 → g' x = g y) : wt g' (A *ᵥ v) ≤ wt g v := by
  rw [wt_nn h0, wt_nn fun x z => by obtain ⟨y, a, b⟩ := mulVec_ne z; rw [h x y a b]; exact h0 y b]
  refine le_trans (le_of_eq (congrArg nn (funext fun x => ?_))) (con _)
  simp only [mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : A x y = 0
  · simp [a]
  by_cases b : v y = 0
  · simp [b]
  rw [h x y a b]; ring
lemma cut_wt {E : T → I → Prop} (s : I → Finset T) (h : ∀ i, v i ≠ 0 → ∀ t, E t i → t ∈ s i) :
    ∑ t, nn (cut (E t) v) ≤ wt (fun i => #(s i)) v := by
  simp only [nn_cut]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases z : v i = 0
  · simp [z]
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun t a => h i z t (mem_filter.1 a).2)) (by positivity)
end wt
namespace Ana
variable (A : Ana π cl L T n ε η η2) (Λ : Second π) (μ : Mem M L Pt Cu)
def locs (_A : Ana π cl L T n ε η η2) (Λ : Second π) (μ : Mem M L Pt Cu) (m : M) : Finset ι := (Λ.R (μ.Q m) ∪ μ.S m).image cl
def EF (ξ : ι) (c : C) (m : M) : Prop := ξ ∉ A.out (μ.log m) ∧ ξ ∉ A.locs Λ μ m ∧ ∀ p ∈ Λ.B (μ.Q m) c, cl p ≠ ξ
def Fq (ξ : ι) (v : Ix C cl Y M → ℂ) := proj ξ (A.EF Λ μ ξ) (fun c m => Λ.z (μ.Q m) c ξ) v
def In (log : M → L) (ξ : ι) (v : Ix C cl Y M → ℂ) := cut (fun y => ξ ∉ A.out (log y.2.2)) v
def chi (v : Ix C cl Y M → ℂ) (r : ι → Ix C cl Y M → ℂ) (ξ : ι) := A.In μ.log ξ v - A.Fq Λ μ ξ v + A.Fq Λ μ ξ (r ξ)
def WP (log : M → L) (x : ι × T) (u : Ix C cl Y M → ℂ) := π.hat (A.Wm x) *ᵥ til π (A.o log) (fun y => A.tr x.1 y.2.1 = x.2) u
def Ok (log : M → L) (j : ℕ) (u : Ix C cl Y M → ℂ) : Prop :=
  ∀ y, u y ≠ 0 → (∀ i, y.2.1 i ≠ none) ∧ π.uses j y.1 ∧ A.app ∈ A.out (log y.2.2)
variable {A Λ μ} {log : M → L} {j : ℕ} {u v : Ix C cl Y M → ℂ}
lemma Ok.add (a : A.Ok log j u) (b : A.Ok log j v) : A.Ok log j (u + v) := fun y z => by
  by_cases e : u y = 0
  · exact b y (by simpa [e] using z)
  · exact a y e
lemma Ok.sub (a : A.Ok log j u) (b : A.Ok log j v) : A.Ok log j (u - v) := fun y z => by
  by_cases e : u y = 0
  · exact b y (by simpa [e] using z)
  · exact a y e
lemma Ok.cut (a : A.Ok log j u) (E) : A.Ok log j (cut E u) := fun y z => a y (cut_ne z).2
lemma Ok.proj (a : A.Ok log j u) (ξ E z) : A.Ok log j (proj ξ E z u) := fun y h => by
  obtain ⟨-, b, o, c⟩ := proj_ne h
  refine ⟨fun i => ?_, (a _ c).2⟩
  by_cases e : i = ξ
  · rw [e]; exact b
  · simpa [upd, e] using (a _ c).1 i
lemma Ok.chi (a : A.Ok μ.log j v) {r} (b : ∀ ξ, A.Ok μ.log j (r ξ)) (ξ) : A.Ok μ.log j (A.chi Λ μ v r ξ) :=
  ((a.cut _).sub (a.proj _ _ _)).add ((b ξ).proj _ _ _)
lemma Ok.real (a : A.Ok log j u) : π.Real (A.o log) (π.comp (A.o log) *ᵥ u) := fun x z => by
  rw [π.comp_comp] at z; exact (a x z).1
lemma Ok.comp (a : A.Ok log j u) {x} (z : (π.comp (A.o log) *ᵥ u) x ≠ 0) :
    π.Fil (A.o log) x ∧ π.uses j x.1 ∧ A.app ∈ A.out (log x.2.2) := by
  refine ⟨a.real.fil x z, ?_⟩
  obtain ⟨y, p, q⟩ := mulVec_ne z
  rw [(ctl_ne p).1, (ctl_ne p).2.1]; exact (a y q).2
lemma Inv.ok {a b} {χ : Ix C cl Y M → ℂ} (h : A.Inv log j a b χ) : A.Ok log j (π.comp (A.o log) *ᵥ χ) := fun x z => by
  refine ⟨h.real x z, ?_⟩
  obtain ⟨y, p, q⟩ := mulVec_ne z
  rw [(ctl_ne p).1, (ctl_ne p).2.1]; exact ⟨(h.sup y q).1, (h.sup y q).2.2⟩
lemma WP_add (x) : A.WP log x (u + v) = A.WP log x u + A.WP log x v := by
  have : ∀ (E : Ix C cl Y M → Prop) u v, cut E (u + v) = cut E u + cut E v := fun E u v => funext fun i => by
    simp only [cut, Pi.add_apply]; split_ifs <;> simp
  simp only [WP, til, mulVec_add, this]
lemma WP_sub (x) : A.WP log x (u - v) = A.WP log x u - A.WP log x v := by simp only [WP, til, mulVec_sub, cut_sub]
lemma WP_cW (x) : π.comp (A.o log) *ᵥ A.WP log x u = A.cW log x (cut (fun y => A.tr x.1 y.2.1 = x.2) (π.comp (A.o log) *ᵥ u)) := rfl
lemma WP_ne {x y} (h : A.WP log x u y ≠ 0) : ∃ y', u y' ≠ 0 ∧ y'.2.2 = y.2.2 := by
  obtain ⟨y1, p1, q⟩ := mulVec_ne h
  obtain ⟨y2, p2, q⟩ := mulVec_ne q
  obtain ⟨y3, p3, q⟩ := mulVec_ne (cut_ne q).2
  obtain ⟨-, -, f, g⟩ := π.hat_ne (W_reads log x) p1
  exact ⟨y3, q, by rw [Pic.dg_ne g, (ctl_ne p2).2.1, (ctl_ne p3).2.1]⟩
lemma til_sum (ξ) : ∑ t, nn (til π (A.o log) (fun y => A.tr ξ y.2.1 = t) u) = nn u := by
  simp only [til, π.nn_comp, cut_fibres]
lemma tr_upd (ξ t) (x : Ix C cl Y M) (o) : A.tr ξ (upd x ξ o).2.1 = t ↔ A.tr ξ x.2.1 = t := by rw [upd, A.tr_self]
/-- a correction in the range of a projector F^Q costs √ε times its norm -/
lemma WP_proj (ε0 : 0 ≤ ε) (Q : M → Finset Pt) {E : ι → C → M → Prop}
    (hE : ∀ ξ c m, E ξ c m → ∀ p, cl p = ξ → p ∉ Λ.R (Q m) ∧ p ∉ Λ.B (Q m) c) (u : ι → Ix C cl Y M → ℂ) :
    ∑ x : ι × T, nn (A.WP log x (proj x.1 (E x.1) (fun c m => Λ.z (Q m) c x.1) (u x.1))) ≤
      ε * ∑ ξ, nn (proj ξ (E ξ) (fun c m => Λ.z (Q m) c ξ) (u ξ)) := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [← A.til_sum (log := log) ξ, mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [WP, ← proj_til _ (tr_upd ξ t)]
  exact Λ.fresh Q ξ _ (A.Bad ξ t) (A.Bad_inv _ _) (A.Bad_far _ _) (A.Bad_den _ _) (hE ξ) _
lemma EF.far {ξ c m} (h : A.EF Λ μ ξ c m) (p) (e : cl p = ξ) : p ∉ Λ.R (μ.Q m) ∧ p ∉ Λ.B (μ.Q m) c :=
  ⟨fun k => h.2.1 (mem_image.2 ⟨p, mem_union_left _ k, e⟩), fun k => h.2.2 p k e⟩
section step
variable {log' : M' → L} {O : F → Matrix M' M ℂ} {J S J' S'} {k : ℕ} (rd : π.Reads O J S J' S') (iso : ∀ f, (O f)ᴴ * O f = 1)
  (keep : ∀ f m' m, O f m' m ≠ 0 → log' m' = log m) (w : ∀ m, π.weight cl (A.out (log m)) (J m) (S m) ≤ k)
include w in
lemma J_le (m) : #(J m) ≤ k := by
  have := w m; have := Nat.le_mul_of_pos_left (#(J m)) π.iota_pos
  unfold Pic.weight at *; omega
include rd keep w in
lemma Ok.step (a : A.Ok log j u) : A.Ok log' (j + k) (π.hat O *ᵥ u) := fun x z => by
  obtain ⟨y, p, q⟩ := mulVec_ne z
  obtain ⟨e, nr, f, g⟩ := π.hat_ne rd p
  exact ⟨e ▸ (a y q).1, π.uses_mono _ _ _ (by have := J_le w y.2.2; omega) (π.uses_step _ _ _ _ (a y q).2.1 nr),
    keep f _ _ g ▸ (a y q).2.2⟩
include rd iso keep w in
lemma WP_step (s : η ≤ 1 / 1000) (room : j + k ≤ π.n0) (u : ι → Ix C cl Y M → ℂ) (ok : ∀ ξ, A.Ok log j (u ξ)) (nu : ∑ ξ, nn (u ξ) ≤ n) :
    nf (fun x => A.WP log' x (π.hat O *ᵥ u x.1) - π.hat O *ᵥ A.WP log x (u x.1)) ≤ k * (4.2 * √η * √n) := by
  have ko : ∀ f m' m, O f m' m ≠ 0 → A.o log' m' = A.o log m := fun f m' m z => by simp only [o, keep f m' m z]
  refine nf_le_of_sq (by positivity) ?_
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (g := fun ξ => (2 * k * (2.1 * √η)) ^ 2 * nn (u ξ)) fun ξ _ => ?_).trans ?_
  · have := sq_le_of_nf (Pic.comm_cmp (a := A.app) (b := Fintype.card ι + k) (k := k) rd ko (fun u => (π.nn_hat iso u).le)
      (fun t _ D => A.tr ξ D = t) (fun t _ D => A.tr ξ D = t) (fun _ _ _ _ _ => rfl) (α := 2.1 * √η) (by positivity)
      (fun m D i a c _ => one_fib (g := fun o => A.tr ξ (Function.update D i o)) (A.tr_thin ξ D i fun e => c (e ▸ a)) s)
      (fun m D i a c _ => one_fib (g := fun o => A.tr ξ (Function.update D i o)) (A.tr_thin ξ D i fun e => c (e ▸ a)) s)
      (π.comp (A.o log) *ᵥ u ξ) fun y z => Pic.pre_of ((ok ξ).comp z).2.2 ((ok ξ).comp z).1 ((ok ξ).comp z).2.1
        (card_le_univ _) (by have := J_le w y.2.2; omega) (w _) le_rfl)
    rw [mul_pow _ (nr _), nr_sq, π.nn_comp] at this
    refine le_trans (sum_le_sum fun t _ => ?_) this
    have c : ∀ v : Ix C cl Y M → ℂ, π.hat O *ᵥ (π.hat (A.Wm (ξ, t)) *ᵥ v) = π.hat (A.Wm (ξ, t)) *ᵥ (π.hat O *ᵥ v) := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, π.hat_mul, π.hat_mul]
      congr 2; funext f; ext m' m
      simp [Wm, Pic.dg, diagonal_mul, mul_diagonal]
    rw [WP, WP, c, ← mulVec_sub]
    refine (π.nn_dg _ _).trans_eq ?_
    rw [← π.nn_comp (A.o log'), mulVec_sub]
    simp only [til, Pic.cmp, π.comp_comp]
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left nu (by positivity)).trans_eq ?_
    rw [mul_pow _ (_ * √n), mul_pow _ √n, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
end step
/-- The invariant. X bounds the vectors W P_τ χ_ξ, up to the parts b₁ and b₂ on histories that have located ξ. -/
structure Inv2 (A : Ana π cl L T n ε η η2) (Λ : Second π) (μ : Mem M L Pt Cu) (j jq jc T' : ℕ) (X Lr β : ℝ) (v : Ix C cl Y M → ℂ)
    (r : ι → Ix C cl Y M → ℂ) (b1 b2 : ι × T → Ix C cl Y M → ℂ) : Prop where
  ok : A.Ok μ.log j v
  norm : nn v ≤ 1
  main : nf (fun x => A.WP μ.log x (A.chi Λ μ v r x.1) - b1 x - b2 x) ≤ X
  s1 : ∀ x y, b1 x y ≠ 0 → x.1 ∈ A.locs Λ μ y.2.2
  s2 : ∀ x y, b2 x y ≠ 0 → x.1 ∈ A.locs Λ μ y.2.2
  n1 : ∑ x, nn (b1 x) + ε * wt (fun y => T' - #(A.locs Λ μ y.2.2)) v ≤ ε * T'
  n2 : ∑ x, nn (b2 x) + ε * ∑ ξ, nn (r ξ) ≤ ε * Lr
  rok : ∀ ξ, A.Ok μ.log j (r ξ)
  rs : ∀ ξ y, r ξ y ≠ 0 → ξ ∉ A.locs Λ μ y.2.2 ∧ ∀ p ∈ Λ.B (μ.Q y.2.2) y.1, cl p ≠ ξ
  tied : wt (fun y => #(Λ.B (μ.Q y.2.2) y.1)) v ≤ β
  unl : ∑ ξ, nn (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.chi Λ μ v r ξ)) ≤ jq
  cnt : ∀ y, v y ≠ 0 → #(μ.Q y.2.2) + #(μ.S y.2.2) ≤ T' ∧ #(μ.Q y.2.2) + #((μ.S y.2.2).image cl \ A.out (μ.log y.2.2)) ≤ jc
lemma locs_card {m T' jc} (h0 : T' ≤ Λ.T0) (a : #(μ.Q m) + #(μ.S m) ≤ T' ∧ #(μ.Q m) + #((μ.S m).image cl \ A.out (μ.log m)) ≤ jc) :
    #(A.locs Λ μ m) ≤ T' ∧ #(A.locs Λ μ m \ A.out (μ.log m)) ≤ jc := by
  have := Λ.R_card (μ.Q m) (by omega)
  refine ⟨card_image_le.trans ((card_union_le _ _).trans (by omega)), ?_⟩
  rw [locs, image_union, union_sdiff_distrib]
  exact (card_union_le _ _).trans (le_trans (add_le_add ((card_le_card sdiff_subset).trans (card_image_le.trans this)) le_rfl) a.2)
lemma cut_Fq (ξ) (u : Ix C cl Y M → ℂ) : cut (fun y => ξ ∈ A.locs Λ μ y.2.2) (A.Fq Λ μ ξ u) = 0 :=
  funext fun y => by_contra fun n => (proj_ne (cut_ne n).2).1.2.1 (cut_ne n).1
/-- the norms: located cells, and the others -/
lemma norms {T' jc : ℕ} {a : ℝ} (h0 : T' ≤ Λ.T0) (nv : nn v ≤ 1) (cnt : ∀ y, v y ≠ 0 → #(μ.Q y.2.2) + #(μ.S y.2.2) ≤ T' ∧
      #(μ.Q y.2.2) + #((μ.S y.2.2).image cl \ A.out (μ.log y.2.2)) ≤ jc) {r}
    (unl : ∑ ξ, nn (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.chi Λ μ v r ξ)) ≤ a) : ∑ ξ, nn (A.chi Λ μ v r ξ) ≤ a + jc := by
  have : ∀ ξ, nn (A.chi Λ μ v r ξ) = nn (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.chi Λ μ v r ξ)) +
      nn (cut (fun y => ξ ∈ A.locs Λ μ y.2.2 ∧ ξ ∉ A.out (μ.log y.2.2)) v) := fun ξ => by
    have e : cut (fun y => ξ ∈ A.locs Λ μ y.2.2) (A.chi Λ μ v r ξ) = cut (fun y => ξ ∈ A.locs Λ μ y.2.2 ∧ ξ ∉ A.out (μ.log y.2.2)) v := by
      rw [chi, sub_add, cut_sub, cut_sub, cut_Fq, cut_Fq, sub_zero, sub_zero, In, cut_cut]
    rw [← e, add_comm]; exact nn_cut_not _ _
  rw [sum_congr rfl fun ξ _ => this ξ, sum_add_distrib]
  refine add_le_add unl ((cut_sum' (v := v) (b := jc)
    (E := fun ξ (y : Ix C cl Y M) => ξ ∈ A.locs Λ μ y.2.2 ∧ ξ ∉ A.out (μ.log y.2.2)) id (fun y => A.locs Λ μ y.2.2 \ A.out (μ.log y.2.2)) fun y z =>
    ⟨(locs_card h0 (cnt y z)).2, fun _ h => mem_sdiff.2 h, fun _ _ _ _ e => e⟩).trans (mul_le_of_le_one_right (by positivity) nv))
lemma chi_cut (ξ) (r) : cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.chi Λ μ v r ξ) =
    (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.In μ.log ξ v) - A.Fq Λ μ ξ (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.In μ.log ξ v))) +
      A.Fq Λ μ ξ (r ξ) := by
  have e : ∀ u, cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.Fq Λ μ ξ u) = A.Fq Λ μ ξ u := fun u => by
    simpa [cut_Fq] using cut_add_not (fun y => ξ ∈ A.locs Λ μ y.2.2) (A.Fq Λ μ ξ u)
  have e2 : A.Fq Λ μ ξ (A.In μ.log ξ v) = A.Fq Λ μ ξ v := by
    rw [In, Fq, proj_cut fun _ _ => Iff.rfl, cut_proj (E' := fun _ m => ξ ∉ A.out (μ.log m))]
    exact proj_congr fun _ _ _ => ⟨⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩, fun _ => rfl⟩
  rw [chi, sub_add, cut_sub, cut_sub, e, e, Fq, Fq, Fq, proj_cut fun _ _ => Iff.rfl, ← Fq, ← Fq, ← Fq, e2, e]; abel
lemma chi_orth (ξ) (r) : nn (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.chi Λ μ v r ξ)) =
    nn (cut (fun y => ξ ∉ A.locs Λ μ y.2.2) (A.chi Λ μ v (fun _ => 0) ξ)) + nn (A.Fq Λ μ ξ (r ξ)) := by
  rw [chi_cut, chi_cut, Fq, Fq, Fq, proj_zero, add_zero, proj_orth]
/-- the end of a run of calls -/
lemma Inv2.flush (ε0 : 0 ≤ ε) {jq jc T' X Lr β r b1 b2} (h : A.Inv2 Λ μ j jq jc T' X Lr β v r b1 b2) :
    A.Inv2 Λ μ j jq jc T' (X + √(ε * Lr)) 0 β v (fun _ => 0) b1 fun _ => 0 := by
  refine ⟨h.ok, h.norm, ?_, h.s1, fun _ _ z => absurd rfl z, h.n1, by simp [nn], fun _ _ z => absurd rfl z, fun _ _ z => absurd rfl z,
    h.tied, le_trans (sum_le_sum fun ξ _ => ?_) h.unl, h.cnt⟩
  · have : nf (fun x => b2 x - A.WP μ.log x (A.Fq Λ μ x.1 (r x.1))) ≤ √(ε * Lr) := by
      refine Real.sqrt_le_sqrt (le_trans ?_ h.n2)
      rw [sum_congr rfl fun x _ => (nn_disj fun y a b => by
        obtain ⟨y', p, e⟩ := WP_ne b
        exact (proj_ne p).1.2.1 (e ▸ h.s2 x y a)).2, sum_add_distrib]
      exact add_le_add le_rfl ((WP_proj ε0 μ.Q (fun ξ c m e => e.far) r).trans
        (mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ => proj_le.trans (cut_le _ _)) ε0))
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans (add_le_add h.main this))
    congr 1; funext x
    simp only [chi, WP_add, Fq, proj_zero, add_zero]; abel
  · rw [chi_orth ξ r]; exact le_add_of_nonneg_right (nn0 _)
end Ana
end QueryPcd
