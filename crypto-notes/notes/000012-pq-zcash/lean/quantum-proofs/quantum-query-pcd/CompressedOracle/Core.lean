import CompressedOracle.Measure
import CompressedOracle.Program
/-! The bound of Theorem 13 for any format. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L Ω T : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω] [Fintype T] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η1 η2 : ℝ}
lemma Ana.start (A : Ana π cl L T n ε η η2) {M : Type} [Fintype M] (m0 : M) : A.Inv (fun _ : M => A.l0) 0 0 0
    (π.comp (A.o fun _ => A.l0) *ᵥ π.plain fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0) := by
  have sup : ∀ x : Ix C cl Y M, (π.comp (A.o fun _ => A.l0) *ᵥ π.plain fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0) x ≠ 0 →
      x.1 = π.c0 ∧ dom A.app x.2.1 = ∅ := by
    rintro ⟨c, D, m⟩ z
    rw [Pic.comp, ctl_apply] at z
    simp only [π.plain_start] at z
    by_cases e : c = π.c0 ∧ m = m0
    swap; · simp [e, mulVec, dotProduct] at z
    refine ⟨e.1, filter_eq_empty_iff.2 fun i _ ⟨a, b⟩ => z ?_⟩
    have f : i ∈ π.free cl (A.o (fun _ : M => A.l0) m) c := π.mem_free.2 ⟨by simpa [A.out0] using a, by simp [e.1, π.B0]⟩
    simp only [e, and_self, if_true, mulVec, dotProduct, swS, ← prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i o => (if i ∈ π.free cl (A.o (fun _ : M => A.l0) m0) π.c0
      then sw _ (D i) o else if D i = o then 1 else 0) * o.elim 0 fun _ => (((√(Fintype.card (Val cl Y i)))⁻¹ : ℝ) : ℂ)]
    refine prod_eq_zero (mem_univ i) ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 b
    rw [e.1, e.2] at f
    have := chi_sq (V := Val cl Y i)
    simp only [f, if_true, show D i = some v from hv, Fintype.sum_option, sw, chi0, Option.elim, mul_zero, zero_add, sub_mul,
      sum_sub_distrib, Option.some.injEq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, sum_const, card_univ, nsmul_eq_mul,
      Complex.ofReal_inv]
    rw [← mul_assoc, this, one_mul, sub_self]
  have z : ∀ (E : Ix C cl Y M → Prop) (v : Ix C cl Y M → ℂ), (∀ x, v x ≠ 0 → ¬ E x) → cut E v = 0 := fun E v h =>
    funext fun x => by_contra fun n => h x (cut_ne n).2 (cut_ne n).1
  refine ⟨fun x n => ?_, fun x n => ⟨(sup x n).1 ▸ π.uses0, by simp [(sup x n).2], by simp [A.out0]⟩, ?_, le_of_eq ?_, le_of_eq ?_⟩
  · rw [π.comp_comp] at n
    unfold Pic.plain at n; split_ifs at n with a
    exacts [a, absurd rfl n]
  · have := π.plain_law (cl := cl) (fun x : F × M => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0) fun _ _ => True
    rw [cut_true, cut_true] at this
    rw [π.nn_comp, this, nn, Fintype.sum_prod_type]
    simp [apply_ite norm]
  · unfold Ana.Psi nf
    rw [sum_eq_zero fun x _ => ?_, Real.sqrt_zero]
    beta_reduce
    rw [z (fun y => A.Pb (fun _ => A.l0) x y.2.2 y.2.1) _ fun y n k => filter_eq_empty_iff.1 (sup y n).2 (mem_univ x.1) ⟨fun e => k.1 (by simp [e, A.out0]), k.2.1⟩]
    simp [Ana.cW, Pic.cmp, nn]
  · rw [z _ _ fun y n => A.unc0 _ (sup y n).2]; simp [nr, nn]
lemma Run.inv (A : Ana π cl L T n ε η η2) {ok : L → Req cl Y L Ω → ℕ → Prop} (hok : ∀ l q k, ok l q k → A.OK l q k)
    (room : n + A.u ≤ π.n0) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (η20 : 0 ≤ η2) (s : η ≤ 1 / 1000)
    {M : Type} [Fintype M] {log : M → L} {j N : ℕ} {t : ℝ} {v} (run : Run π cl A.out A.l0 ok M log j t N v) (hn : j ≤ n) :
    ∃ χ, A.Inv log j (2 * t * √ε + j * (4.2 * √η * √n) + N * √(n * (π.iota * A.u + 1 : ℕ) * η)) (2 * j * √(2 * η2)) χ ∧
      nr (v - π.comp (A.o log) *ᵥ χ) ≤ N * √(n * η) := by
  have mono : ∀ {M : Type} [Fintype M] {log : M → L} {j a b a' b' χ}, A.Inv log j a b χ → a ≤ a' → b ≤ b' → A.Inv log j a' b' χ :=
    fun h p q => ⟨h.real, h.sup, h.norm, h.psi.trans p, h.unc.trans q⟩
  induction run with
  | start m0 => exact ⟨_, mono (A.start m0) (by simp) (by simp), by rw [π.comp_comp]; simp [nr, nn]⟩
  | step O k _ rd iso keep wt ih =>
    obtain ⟨χ, h, d⟩ := ih (by omega)
    refine ⟨_, mono (h.step ε0 s rd iso keep wt hn (by omega)) (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring)), ?_⟩
    rw [Pic.cmp, π.comp_comp, ← mulVec_sub, nr, π.nn_hat iso]; exact d
  | @sim M _ log j t N v q k _ ok ih =>
    obtain ⟨χ, h, d⟩ := ih (by omega)
    replace ok := fun m => hok _ _ _ (ok m)
    have k1 : √(k : ℝ) ≤ k := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast Nat.le_self_pow two_ne_zero k⟩
    refine ⟨_, mono (h.sim ok hn room η0 η20) ?_ ?_, (nr_tri _ (prog q v - prog q (π.comp (A.o log) *ᵥ χ))).trans ?_⟩
    · rw [Real.sqrt_mul' (n * k : ℝ) η0, Real.sqrt_mul (Nat.cast_nonneg n) k]
      have : √(n : ℝ) * √k * √η ≤ √n * k * √η := by gcongr
      have : 0 ≤ √(n : ℝ) * k * √η := by positivity
      push_cast; linarith
    · rw [Real.sqrt_mul (Nat.cast_nonneg k)]
      have : √(k : ℝ) * √η2 ≤ k * √(2 * η2) := by gcongr; linarith
      have : 0 ≤ k * √(2 * η2) := by positivity
      push_cast; linarith
    · have e : prog q v - prog q (π.comp (A.o log) *ᵥ χ) = prog q (v - π.comp (A.o log) *ᵥ χ) := by
        funext ⟨c, D, m, ω, z⟩; simp only [prog, Pi.sub_apply]; split_ifs <;> ring
      rw [sub_sub_sub_cancel_left, e, nr, Ana.nn_prog ok, nr]
      push_cast; rw [add_mul, one_mul]
      exact add_le_add d (Real.sqrt_le_sqrt (h.near ok (by omega) η0))
lemma Run.nonneg {out l0} {ok : L → Req cl Y L Ω → ℕ → Prop} {M : Type} [Fintype M] {log : M → L} {j N : ℕ} {t : ℝ} {v}
    (run : Run π cl out l0 ok M log j t N v) : 0 ≤ t := by
  induction run with
  | start => exact le_rfl
  | step _ _ _ _ _ _ _ ih => positivity
  | sim _ _ _ _ ih => exact ih
theorem finish (A : Ana π cl L T n ε η η2) {M M' R : Type} [Fintype M] [Fintype M'] [Fintype R] {log : M → L} {log' : M' → L}
    {Top : M' → F → Prop} (ρ : A.Record log' Top R η1) {j N k0 : ℕ} {t a b : ℝ} {v χ} {O : F → Matrix M' M ℂ} {J S J' S'}
    (h : A.Inv log j a b χ) (h' : A.Inv log' (j + k0) (2 * t * √ε + (j + k0 : ℕ) * (4.2 * √η * √n) + N * √(n * (π.iota * A.u + 1 : ℕ) * η))
      (2 * (j + k0 : ℕ) * √(2 * η2)) (π.cmp O (A.o log) (A.o log') χ)) (d : nr (v - π.comp (A.o log) *ᵥ χ) ≤ N * √(n * η))
    (rd : π.Reads O J S J' S') (iso : ∀ f, (O f)ᴴ * O f = 1) (keep : ∀ f m' m, O f m' m ≠ 0 → log' m' = log m)
    (wt : ∀ m, π.weight cl (A.out (log m)) (J m) (S m) ≤ k0) (hn : j + k0 ≤ n) (room : n + A.u ≤ π.n0) (room0 : n + k0 ≤ π.n0)
    (top : ∀ f m' m, O f m' m ≠ 0 → Top m' f)
    (topr : ∀ m f g, g ∈ π.van (J' m) → (∀ p ∈ S' m, π.r g p = 0) → Top m f → Top m (f + g)) (t0 : 0 ≤ t)
    (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (η20 : 0 ≤ η2) (h1 : η ≤ η1) (h2 : η1 ≤ 1 / 1000) :
    nn (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1) ∨ n < #(dom A.app x.2.1)) (π.comp (fun m => A.out (log' m)) *ᵥ (π.hat O *ᵥ v))) ≤
      (N * √(n * η) + √(kappa t n N k0 (π.iota * A.u + 1) ε η η1 η2)) ^ 2 := by
  have ko : ∀ f m' m, O f m' m ≠ 0 → A.o log' m' = A.o log m := fun f m' m z => by simp only [Ana.o, keep f m' m z]
  have fin := ρ.final h' hn room (J := J') (S := S') (k0 := k0) (fun x z => by
    have s := h'.sup x z
    have w : π.weight cl (A.o log' x.2.2) (J' x.2.2) (S' x.2.2) ≤ k0 := by
      obtain ⟨y, p, q⟩ := mulVec_ne z
      obtain ⟨y', p', -⟩ := mulVec_ne q
      obtain ⟨-, -, f, g⟩ := π.hat_ne rd p'
      rw [(ctl_ne p).2.1, ko f _ _ g, (rd.keep f _ _ g).1, (rd.keep f _ _ g).2]; exact wt _
    have g := (Pic.cmp_good rd ko (h.pre wt hn (by omega))).2 x z
    refine ⟨⟨g.1, g.2.1.trans hn, g.2.2⟩, h'.real.fil x z, w, _, s.1, ?_⟩
    have := Nat.le_mul_of_pos_left (#(J' x.2.2)) π.iota_pos
    unfold Pic.weight at w; omega) topr (by
      simp only [Pic.cmp, π.comp_comp]
      rw [mulVec_mulVec _ (π.hat _) (π.hat _), π.hat_mul]
      have : (π.hat (cl := cl) fun f => Pic.dg (fun m f => ¬ Top m f) f * O f) = 0 := by
        ext x y
        simp only [Pic.hat, Pic.dg, diagonal_mul, Matrix.zero_apply]
        split_ifs
        · refine mul_eq_zero_of_right _ (sum_eq_zero fun f _ => mul_eq_zero_of_right _ ?_)
          by_cases z : O f x.2.2 y.2.2 = 0
          · simp [z]
          · simp [top f _ _ z]
        · rfl
      rw [this, zero_mulVec, mulVec_zero]) η0 h1 h2
  have η10 := η0.trans h1
  have jn : (j : ℝ) + k0 ≤ n := by exact_mod_cast hn
  have bd : nn (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1)) (π.cmp O (A.o log) (A.o log') χ)) ≤
      kappa t n N k0 (π.iota * A.u + 1) ε η η1 η2 := by
    refine fin.trans ?_
    unfold kappa
    have e1 : √((n : ℝ) ^ 3 * η) = n * (√η * √n) := by
      rw [Real.sqrt_mul' _ η0, pow_succ, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]; ring
    have e2 : √((n : ℝ) * η1) = √η1 * √n := by rw [Real.sqrt_mul' _ η10, mul_comm]
    have a1 : (2 * k0 * (2.1 * √η1)) ^ 2 ≤ 18 * k0 ^ 2 * η1 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt η10]; nlinarith [mul_nonneg (sq_nonneg (k0 : ℝ)) η10]
    have a2 : (2 * ((j : ℝ) + k0) * √(2 * η2)) ^ 2 ≤ 8 * n ^ 2 * η2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : ((j : ℝ) + k0) ^ 2 ≤ n ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right this η20]
    push_cast
    rw [e1, e2]
    have p1 : ((j : ℝ) + k0) * (√η * √n) ≤ n * (√η * √n) := by gcongr
    have p2 : 0 ≤ N * √(n * (π.iota * A.u + 1) * η) := by positivity
    have a3 : (2 * t * √ε + (j + k0) * (4.2 * √η * √n) + N * √(n * (π.iota * A.u + 1) * η) +
        2 * (π.iota * A.u + 1) * (2.1 * √η1) * √n) ^ 2 ≤ (2 * (t * √ε + 2.1 * (n * (√η * √n)) +
        2.1 * (π.iota * A.u + 1) * (√η1 * √n) + N * √(n * (π.iota * A.u + 1) * η))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [mul_pow 2 (t * √ε + 2.1 * (n * (√η * √n)) + 2.1 * (π.iota * A.u + 1) * (√η1 * √n) +
      N * √(n * (π.iota * A.u + 1) * η)) 2]
  rw [← nr_sq]
  refine pow_le_pow_left₀ (nr0 _) ((nr_tri _ (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1) ∨ n < #(dom A.app x.2.1))
    (π.cmp O (A.o log) (A.o log') χ))).trans ?_) 2
  rw [add_comm, ← cut_sub]
  refine add_le_add ((nr_le ((cut_le _ _).trans_eq ?_)).trans d) (Real.sqrt_le_sqrt (le_trans (cut_mono fun x z k =>
    k.resolve_right (not_lt.2 ((h'.sup x z).2.1.trans hn))) bd))
  rw [Pic.cmp, ← mulVec_sub, ← mulVec_sub, π.nn_comp, π.nn_hat iso]
theorem core_dom (A : Ana π cl L T n ε η η2) {ok : L → Req cl Y L Ω → ℕ → Prop} (hok : ∀ l q k, ok l q k → A.OK l q k)
    {M M' R : Type} [Fintype M] [Fintype M'] [Fintype R] {log : M → L} {log' : M' → L} {j N k0 : ℕ} {t : ℝ} {v}
    (run : Run π cl A.out A.l0 ok M log j t N v) (O : F → Matrix M' M ℂ) {J S J' S'} (rd : π.Reads O J S J' S')
    (iso : ∀ f, (O f)ᴴ * O f = 1) (keep : ∀ f m' m, O f m' m ≠ 0 → log' m' = log m)
    (wt : ∀ m, π.weight cl (A.out (log m)) (J m) (S m) ≤ k0) (hn : j + k0 ≤ n) (room : n + A.u ≤ π.n0) (room0 : n + k0 ≤ π.n0)
    (Top : M' → F → Prop) (top : ∀ f m' m, O f m' m ≠ 0 → Top m' f)
    (topr : ∀ m f g, g ∈ π.van (J' m) → (∀ p ∈ S' m, π.r g p = 0) → Top m f → Top m (f + g))
    (ρ : A.Record log' Top R η1) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (η20 : 0 ≤ η2) (h1 : η ≤ η1) (h2 : η1 ≤ 1 / 1000) :
    nn (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1) ∨ n < #(dom A.app x.2.1)) (π.comp (fun m => A.out (log' m)) *ᵥ (π.hat O *ᵥ v))) ≤
      (N * √(n * η) + √(kappa (t + √k0) n N k0 (π.iota * A.u + 1) ε η η1 η2)) ^ 2 := by
  obtain ⟨χ, h, d⟩ := run.inv A hok room ε0 η0 η20 (h1.trans h2) (by omega)
  have h' := h.step ε0 (h1.trans h2) rd iso keep wt hn (by omega)
  have t0 := run.nonneg
  exact finish A ρ h { h' with psi := h'.psi.trans_eq (by push_cast; ring), unc := h'.unc.trans_eq (by push_cast; ring) } d rd iso keep wt
    hn room room0 top topr (by positivity) ε0 η0 η20 h1 h2
theorem core (A : Ana π cl L T n ε η η2) {ok : L → Req cl Y L Ω → ℕ → Prop} (hok : ∀ l q k, ok l q k → A.OK l q k)
    {M M' R : Type} [Fintype M] [Fintype M'] [Fintype R] {log : M → L} {log' : M' → L} {j N k0 : ℕ} {t : ℝ} {v}
    (run : Run π cl A.out A.l0 ok M log j t N v) (O : F → Matrix M' M ℂ) {J S J' S'} (rd : π.Reads O J S J' S')
    (iso : ∀ f, (O f)ᴴ * O f = 1) (keep : ∀ f m' m, O f m' m ≠ 0 → log' m' = log m)
    (wt : ∀ m, π.weight cl (A.out (log m)) (J m) (S m) ≤ k0) (hn : j + k0 ≤ n) (room : n + A.u ≤ π.n0) (room0 : n + k0 ≤ π.n0)
    (Top : M' → F → Prop) (top : ∀ f m' m, O f m' m ≠ 0 → Top m' f)
    (topr : ∀ m f g, g ∈ π.van (J' m) → (∀ p ∈ S' m, π.r g p = 0) → Top m f → Top m (f + g))
    (ρ : A.Record log' Top R η1) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (η20 : 0 ≤ η2) (h1 : η ≤ η1) (h2 : η1 ≤ 1 / 1000) :
    nn (cut (fun x => ρ.fail (ρ.ϖ x.2.2 x.2.1)) (π.comp (fun m => A.out (log' m)) *ᵥ (π.hat O *ᵥ v))) ≤
      (N * √(n * η) + √(kappa (t + √k0) n N k0 (π.iota * A.u + 1) ε η η1 η2)) ^ 2 :=
  (cut_mono fun _ _ k => .inl k).trans (core_dom A hok run O rd iso keep wt hn room room0 Top top topr ρ ε0 η0 η20 h1 h2)
end QueryPcd
