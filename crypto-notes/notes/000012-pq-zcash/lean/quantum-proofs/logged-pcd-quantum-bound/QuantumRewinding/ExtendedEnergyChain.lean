import QuantumRewinding.ProofPlaces
/-! The energy chain with an added energy K and any final payment. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Run
open Classical
variable {Ω Tb M : Type} [Fintype Ω] [Fintype M] {R : Run E Ω Tb M}
  {fill : ℕ → (ℕ → Tb) → (ℕ → M) → Prog E E Tb} {adv : ℕ → (ℕ → Tb) → (ℕ → M) → E → ℝ}
theorem advT_sum (k : ℕ) (tb : ℕ → Tb) (ms : ℕ → M) (x : E) : R.advT fill adv k 0 tb ms x
    = ∑ i ∈ range k, (R.prog fill i 0 tb ms).ex (fun s y => adv i s.1 s.2 y) x := by
  rw [advT_lin R fill adv (range k) 1 (fun i j tb ms x => if j = i then adv j tb ms x else 0) k
    (fun j hj tb ms x => by simp [hj]) k 0 tb ms x (by omega), one_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [advT_at (i := i) (fun j ne _ _ _ => if_neg ne) i k 0 tb ms x (Nat.zero_add i) (mem_range.1 hi)]
  simp only [if_true]
variable (h : R.Ok) {K : E →ₗ[ℂ] E} (cPK : R.Pu * K = K * R.Pu) (cNK : ∀ i < R.r, ∀ m, R.N i m * K = K * R.N i m)
include h cPK cNK
theorem fill_mem {i : ℕ} (hi : i ≤ R.r) {tb : ℕ → Tb} {ms : ℕ → M} {s : Finset Ω} {ζ : ℝ} {p : Prog E E Tb} {a : E → ℝ}
    (f : FillSpec (R.H i tb + K) R.V s (R.full i) ζ p a) : ∀ k, ∀ x ∈ R.𝒦 i ms, p.K k x ∈ R.𝒦 i ms :=
  f.inv (R.𝒦 i ms) (mem_of_comm (Commute.add_right (H_comm tb h.PV fun j _ _ => h.PG j) cPK) fun l hl =>
      Commute.add_right (H_comm tb (h.NV l (by omega) _) fun j h1 h2 => h.NG l j _ (by omega) h2) (cNK l (by omega) _))
    fun ω _ => mem_of_comm (h.PV ω) fun l hl => h.NV l (by omega) _ ω
theorem chainK (ζ : ℕ → ℝ) (hζ : ∀ i, 0 ≤ ζ i)
    (hf : ∀ i < R.r, ∀ tb ms, FillSpec (R.H i tb + K) R.V (R.sup i tb ms) (R.full i) (ζ i) (fill i tb ms) (adv i tb ms))
    (post : (ℕ → Tb) × (ℕ → M) → E → ℝ) (base : ∀ tb ms, ∀ x ∈ R.𝒦 R.r ms,
      (if ∀ j < R.r, ¬ R.bad j tb ms then ‖x‖ ^ 2 else 0) ≤ post (tb, ms) x + ev (R.H R.r tb + K) x)
    (k : ℕ) : ∀ i tb ms, i + k = R.r → ∀ x ∈ R.𝒦 i ms,
    (if ∀ j < i, ¬ R.bad j tb ms then ‖x‖ ^ 2 else 0) ≤ (R.prog fill k i tb ms).ex post x
        + ev (R.H i tb + K) x + (∑ j ∈ Ico i R.r, (ζ j + R.η j)) * ‖x‖ ^ 2 + R.advT fill adv k i tb ms x := by
  induction k with
  | zero =>
    rintro i tb ms rfl x hx
    simpa only [prog, advT, Prog.ex_one, Module.End.one_apply, Ico_self, sum_empty, Nat.add_zero, zero_mul, add_zero]
      using base tb ms x hx
  | succ k ih =>
    intro i tb ms hik x hx
    have hi : i < R.r := by omega
    have f := hf i hi tb ms
    have cP : ∀ m, R.Pu * R.N i m = R.N i m * R.Pu := fun m =>
      h.Nsum i ▸ Commute.sum_left _ _ _ fun m' _ => h.NN i i m' m
    have mem := fun a => fill_mem h cPK cNK hi.le f a x hx
    set c : ℝ := if ∀ j < i, ¬ R.bad j tb ms then 1 else 0 with hc
    set e' := ∑ j ∈ Ico (i + 1) R.r, (ζ j + R.η j) with he
    have e0 : 0 ≤ e' + R.η i := add_nonneg (Finset.sum_nonneg fun j _ => add_nonneg (hζ j) (h.η0 j)) (h.η0 i)
    have key : ∀ t, ∀ y ∈ R.𝒦 i ms, c * ‖y‖ ^ 2 ≤
        ∑ m, (R.prog fill k (i + 1) (Function.update tb i t) (Function.update ms i m)).ex post (R.N i m y)
        + ev (R.H i tb + K + ∑ ω ∈ R.sup i tb ms, R.V ω - ∑ ω ∈ (R.sup i tb ms).filter (R.full i t), R.V ω) y
        + (e' + R.η i) * ‖y‖ ^ 2
        + ∑ m, R.advT fill adv k (i + 1) (Function.update tb i t) (Function.update ms i m) (R.N i m y) := by
      intro t y hy
      have s := h.step i hi (Function.update tb i t) ms y hy
      have n1 : ∑ m, ‖R.N i m y‖ ^ 2 = ‖y‖ ^ 2 := by
        simpa using h.split (X := 1) i (fun m => Commute.one_right _) hy.1
      have n2 := h.split i (fun m => H_comm (i := i + 1) (Function.update tb i t) (h.NV i hi m)
        fun j h1 h2 => h.NG i j m (by omega) h2) hy.1
      have n3 := h.split i (cNK i hi) hy.1
      have hs := h.H_step hi tb ms t hy
      have t1 := Finset.sum_le_sum fun m (_ : m ∈ univ) =>
        ih (i + 1) (Function.update tb i t) (Function.update ms i m) (by omega) (R.N i m y) (by
          have := mem_of_comm (cP m) (fun l _ => h.NN l i (ms l) m) y hy
          refine ⟨this.1, Nat.forall_lt_succ_right.2 ⟨fun l hl => ?_, ?_⟩⟩
          · rw [Function.update_of_ne hl.ne]; exact this.2 l hl
          · rw [Function.update_self]; exact ((h.North i).proj m).ap y)
      have t2 : c * ‖y‖ ^ 2 ≤ ∑ m, (if ∀ j < i + 1, ¬ R.bad j (Function.update tb i t) (Function.update ms i m)
          then ‖R.N i m y‖ ^ 2 else 0) + ∑ m ∈ univ.filter fun m =>
            R.bad i (Function.update tb i t) (Function.update ms i m), ‖R.N i m y‖ ^ 2 := by
        rw [← n1, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have : 0 ≤ ‖R.N i m y‖ ^ 2 := by positivity
        rw [hc]
        split_ifs with a b d <;> try linarith
        exact absurd (Nat.forall_lt_succ_right.2 ⟨fun j hj => by rw [h.loc j i _ _ _ _ hj]; exact a j hj, by assumption⟩) b
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, n1, ev_add, n2, n3] at t1
      simp only [ev_add, ev_sub] at hs ⊢
      simp only [he, Finset.sum_add_distrib] at *
      linarith
    have t3 := Prog.ex_mono_on (fill i tb ms) x (R.𝒦 i ms) mem key
    have b := f.bound x
    have w := f.wt_le x
    simp only [Prog.ex_plus, Prog.ex_cmul] at t3
    simp only [Prog.wt] at b w
    have c1 : c * ‖x‖ ^ 2 - c * (fill i tb ms).ex (fun _ y => ‖y‖ ^ 2) x
        ≤ ‖x‖ ^ 2 - (fill i tb ms).ex (fun _ y => ‖y‖ ^ 2) x := by rw [hc]; split_ifs <;> linarith
    have c2 : (if ∀ j < i, ¬ R.bad j tb ms then ‖x‖ ^ 2 else 0) = c * ‖x‖ ^ 2 := by rw [hc]; split_ifs <;> simp
    simp only [prog, advT, Prog.ex_bind, Prog.ex_meas, c2, Finset.sum_eq_sum_Ico_succ_bot hi, ← he]
    nlinarith [mul_le_mul_of_nonneg_left w e0]
/-- Along a history the state stays in K_i, and a property Q of the tables is kept. -/
theorem prog_invK {ζ : ℕ → ℝ}
    (hf : ∀ i tb ms, FillSpec (R.H i tb + K) R.V (R.sup i tb ms) (R.full i) (ζ i) (fill i tb ms) (adv i tb ms))
    (Q : ℕ → Tb → (ℕ → M) → Prop) (loc : ∀ k i t ms m, k ≤ i → Q k t ms → Q k t (Function.update ms i m))
    (hQ : ∀ i tb ms a x, (fill i tb ms).K a x ≠ 0 → Q i ((fill i tb ms).out a) ms) (n : ℕ) :
    ∀ i tb ms, i + n = R.r → ∀ x ∈ R.𝒦 i ms, (∀ k < i, Q k (tb k) ms) → ∀ a, (R.prog fill n i tb ms).K a x ≠ 0 →
      (R.prog fill n i tb ms).K a x ∈ R.𝒦 R.r ((R.prog fill n i tb ms).out a).2 ∧
      ∀ k < R.r, Q k (((R.prog fill n i tb ms).out a).1 k) ((R.prog fill n i tb ms).out a).2 := by
  induction n with
  | zero => rintro i tb ms rfl x hx q a _; exact ⟨hx, q⟩
  | succ n ih =>
    rintro i tb ms e x hx q ⟨a, m, a'⟩ ne
    change M at m
    have cP : R.Pu * R.N i m = R.N i m * R.Pu := h.Nsum i ▸ Commute.sum_left _ _ _ fun m' _ => h.NN i i m' m
    have mem := fill_mem h cPK cNK (by omega) (hf i tb ms) a x hx
    have n0 : (fill i tb ms).K a x ≠ 0 := fun z => ne (by
      show (R.prog fill n (i + 1) _ _).K a' (R.N i m ((fill i tb ms).K a x)) = 0
      rw [z, map_zero, map_zero])
    refine ih (i + 1) (Function.update tb i ((fill i tb ms).out a)) (Function.update ms i m) (by omega)
      (R.N i m ((fill i tb ms).K a x)) ?_ (Nat.forall_lt_succ_right.2 ⟨fun l hl => ?_, ?_⟩) a' ne
    · have := mem_of_comm cP (fun l _ => h.NN l i (ms l) m) _ mem
      refine ⟨this.1, Nat.forall_lt_succ_right.2 ⟨fun l hl => ?_, ?_⟩⟩
      · rw [Function.update_of_ne hl.ne]; exact this.2 l hl
      · rw [Function.update_self]; exact ((h.North i).proj m).ap _
    · rw [Function.update_of_ne hl.ne]; exact loc _ _ _ _ _ hl.le (q l hl)
    · rw [Function.update_self]; exact loc _ _ _ _ _ le_rfl (hQ i tb ms a x n0)
omit cPK cNK in
/-- At the end, with no D_i and no good pair, H_r + V_≠ = 1. -/
theorem end_eq {tb : ℕ → Tb} {ms : ℕ → M} (c : ∀ j < R.r, ¬ R.bad j tb ms) {x : E} (hx : x ∈ R.𝒦 R.r ms)
    (w : ¬ R.wit tb ms) : ev (R.H R.r tb) x + ev (R.Vne tb) x = ‖x‖ ^ 2 := by
  have : ev (R.Vne tb) x = ev (∑ ω ∈ R.cov R.r tb, R.V ω) x := by
    rw [Vne, ev_sum, ev_sum]
    exact Finset.sum_filter_of_ne fun ω _ ne a => w (h.fin tb ms c x hx ω a fun z => ne (by rw [ev, z]; simp))
  simp [H, this]
end Run

end QuantumRewinding
