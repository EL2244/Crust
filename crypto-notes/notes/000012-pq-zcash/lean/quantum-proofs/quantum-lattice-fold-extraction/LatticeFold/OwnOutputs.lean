import LatticeFold.FoldPins
import LatticeFold.EarlySteps
/-! The computational hypotheses for provers whose own outputs do not collide, under any commitment and any digests. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

section
variable {E F X Lb O : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype X]
theorem worlds_single {V : Lb → X → Prop} (g : Game E F X Lb) (u : ∀ k m m', V (g.out k).dig m → V (g.out k).dig m' →
    (g.out k).B m ≠ 0 → (g.out k).B m' ≠ 0 → m = m') (ψ : E) : world0 V g ψ = world1 V g ψ :=
  sum_congr rfl fun k _ => by
    by_cases h : ∃ m ∈ univ.filter (V (g.out k).dig), (g.out k).B m ≠ 0
    · obtain ⟨m, hm, ne⟩ := h
      have z : ∀ m' ∈ univ.filter (V (g.out k).dig), m' ≠ m → (g.out k).B m' = 0 := fun m' a n =>
        by_contra fun e => n (u k _ _ (mem_filter.1 a).2 (mem_filter.1 hm).2 e ne)
      beta_reduce
      rw [keep, sum_eq_single_of_mem m hm fun m' a n => by simp [z m' a n],
        sum_eq_single_of_mem m hm fun m' a n => by simp [z m' a n, ev]]
      simp
    · push Not at h
      beta_reduce
      rw [keep, sum_eq_zero fun m a => by simp [h m a], sum_eq_zero fun m a => by simp [h m a, ev]]
      simp [ev]
theorem finder_none {Q : X → Prop} : ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E) (C : Fin n → X → E →ₗ[ℂ] E),
    (∀ j m, Q m → C j m = 0) → ∀ x, (finder P C).pr Q x = 0
  | 0, _, _, _, x => by simp [finder, Prog.pr]
  | _ + 1, P, C, h, x => by
    have := finder_none (Fin.tail P) (Fin.tail C) (fun j => h j.succ) (P 0 x)
    rw [Prog.pr] at this ⊢
    rw [finder_succ, this, add_zero]
    exact sum_eq_zero fun m _ => by split_ifs with q; exacts [by simp [h 0 m q], rfl]
theorem viewer_within [Fintype O] (I : Submodule ℂ E) (Z : X → Prop) (T₀ T₁ : E →ₗ[ℂ] E) (V : Lb → X → Prop) (g : ℕ → X → O) :
    ∀ {n : ℕ} (P : Fin n → E →ₗ[ℂ] E) (u : Fin n → Lb) (B : Fin n → X → E →ₗ[ℂ] E), (∀ j, ∀ x ∈ I, P j x ∈ I) →
      (∀ j o, ∀ x ∈ I, B j o x ∈ I) → (∀ j o, ¬ Z o → ∀ x ∈ I, B j o x = 0) → ∀ x ∈ I,
      (viewer T₀ T₁ P u B).val V g x = (viewer T₀ T₁ P u B).val (fun l o => V l o ∧ Z o) g x
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, P, u, B, hP, hB, hZ, x, hx => by
    simp only [viewer, Adv.val, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    congr 1
    refine sum_congr rfl fun o _ => ?_
    have y := hP 0 x hx
    have e : proj (B 0) (fun z => V (u 0) z ∧ g n z = o) (P 0 x)
        = proj (B 0) (fun z => (V (u 0) z ∧ Z z) ∧ g n z = o) (P 0 x) := by
      simp only [proj, LinearMap.sum_apply, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases k : Z z
      · split_ifs <;> simp_all
      · split_ifs <;> simp [hZ 0 z k _ y]
    rw [← e]
    refine viewer_within I Z T₀ T₁ V g _ _ _ (fun j => hP j.succ) (fun j => hB j.succ) (fun j => hZ j.succ) _ ?_
    rw [proj, LinearMap.sum_apply]
    exact I.sum_mem fun z _ => hB 0 z _ y
end

variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A K : Type} [Fintype A] [Fintype K]
theorem Run.diag_none (𝔯 : Run 𝕊 μ0 ε A) {p : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ s b, ¬ p s b) : 𝔯.diag p = 0 := by
  rw [show p = fun _ _ => False from funext₂ fun s b => eq_false (h s b), diag_false]
theorem one_seed {Ω T : Type} [Fintype Ω] [Nonempty Ω] [Fintype T] (s : Finset (Ω × T)) (h : ∀ v ∈ s, ∀ v' ∈ s, v.1 = v'.1) :
    (s.card : ℝ) ≤ 1 / Fintype.card Ω * Fintype.card (Ω × T) := by
  rw [Fintype.card_prod, Nat.cast_mul, one_div,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_le]
  exact card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) fun v p v' q e => Prod.ext (h v p v' q) e
theorem fiber_card {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] (φ : G →+ H)
    (s : Function.Surjective φ) (b : H) : (univ.filter fun g => φ g = b).card * Fintype.card H = Fintype.card G := by
  rw [← card_univ (α := G), card_eq_sum_card_fiberwise (f := φ) (s := univ) (t := univ) fun _ _ => mem_univ _,
    sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range φ (s y) (s b), sum_const, card_univ, smul_eq_mul, mul_comm]
theorem seq_none {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    ∀ {n : ℕ} {f : Fin n → E →ₗ[ℂ] E} (j), f j = 0 → seq f = 0
  | _ + 1, f, j, h => by
    cases j using Fin.cases with
    | zero => rw [seq, h, mul_zero]
    | succ j => rw [seq, seq_none (f := Fin.tail f) j h, zero_mul]
/-- The extractor's copy is an output of the prover. -/
theorem Run.extract_out (𝔯 : Run 𝕊 μ0 ε A) {a W x} (ne : 𝔯.extract a W x ≠ 0) : ∃ y, 𝔯.out y = a := by_contra fun k =>
  ne (by rw [extract, show 𝔯.holds a = 0 from 𝔯.diag_none fun _ b e => k ⟨_, e.2⟩, mul_zero]; rfl)
/-- If the prover's responses differ by elements of S, then the views lie in S. -/
theorem Run.extract_within (𝔯 : Run 𝕊 μ0 ε A) {S : Submodule 𝕊.Rg 𝕊.Zm} (hS : ∀ a a', (𝔯.out a).2.2 - (𝔯.out a').2.2 ∈ S)
    {a W x} (ne : 𝔯.extract a W x ≠ 0) (j) : W j ∈ S := by_contra fun k => by
  obtain ⟨y, rfl⟩ := 𝔯.extract_out ne
  refine ne ?_
  rw [extract, seq_none (f := fun j => 𝔯.fork j _ fun s b => 𝔯.Same _ b ∧ viewOf (𝔯.pair _ j s b) = W j) j (by
    rw [fork, 𝔯.diag_none (p := fun s b => 𝔯.Same _ b ∧ viewOf (𝔯.pair _ j s b) = W j) fun s b e =>
      k (e.2 ▸ S.smul_mem _ (hS y b.1)), mul_zero, mul_zero, zero_mul]), mul_zero, zero_mul]
  rfl
/-- If w is the only witness that the extractor can output, then it outputs w whenever it succeeds. -/
theorem Run.found (𝔯 : Run 𝕊 μ0 ε A) (w : Fin 𝕊.k → 𝕊.Zm)
    (h : ∀ a W, 𝔯.P.Wit a.1.1 (a.2.1 0) W → 𝔯.extract a W (𝔯.start 1) ≠ 0 → W = w) :
    𝔯.w0 - 𝔯.fail ≤ ∑ a, ‖𝔯.extract a w (𝔯.start 1)‖ ^ 2 := by
  rw [Run.fail, w0, sub_sub_cancel]
  refine sum_le_sum fun a _ => ?_
  rw [sum_eq_single w (fun W _ ne => ?_) (by simp)]
  · split_ifs; exacts [le_rfl, sq_nonneg _]
  · split_ifs with k; swap; rfl
    rw [by_contra fun z => ne (h a W k z), norm_zero, zero_pow two_ne_zero]
theorem game_single {wK : K → ℝ} {𝔯 : K → Run 𝕊 μ0 ε A} {L Lb Y : Type} [Fintype L] [Fintype Y] {V : K → Lb → Y → Prop}
    {f : ∀ κ, (𝔯 κ).Bs → L} {lab : K → L → Lb} (h : ∀ κ, (𝔯 κ).Bs → Y) {T : ∀ κ, L → (𝔯 κ).X →ₗ[ℂ] (𝔯 κ).X}
    (u : ∀ κ l b b', V κ l (h κ b) → V κ l (h κ b') → h κ b = h κ b') :
    gap wK V (fun κ => (𝔯 κ).game (f κ) (lab κ) (h κ) (T κ)) 1 = 0 :=
  abs_eq_zero.2 (sum_eq_zero fun κ _ => by
    have r : ∀ m, ((𝔯 κ).diag fun _ b => h κ b = m) ≠ 0 → ∃ b, h κ b = m := fun m ne =>
      by_contra fun k => ne ((𝔯 κ).diag_none fun _ b e => k ⟨b, e⟩)
    beta_reduce
    rw [worlds_single _ fun k m m' p q x y => ?_, sub_self, mul_zero]
    obtain ⟨b, rfl⟩ := r m x
    obtain ⟨b', rfl⟩ := r m' y
    exact u κ _ _ _ p q)

theorem own_core (wK : K → ℝ) (𝔯 : K → Run 𝕊 μ0 ε A) (S : K → Submodule 𝕊.Rg 𝕊.Zm)
    (hv : ∀ κ t d a a', (𝔯 κ).P.valid t d (((𝔯 κ).out a).2.1 t) → (𝔯 κ).P.valid t d (((𝔯 κ).out a').2.1 t) →
      ((𝔯 κ).out a).2.1 t = ((𝔯 κ).out a').2.1 t)
    (hS : ∀ κ a a', ((𝔯 κ).out a).2.2 - ((𝔯 κ).out a').2.2 ∈ S κ) (hc : ∀ κ, ∀ z ∈ S κ, (𝔯 κ).P.Com z = 0 → z = 0)
    {Ah Az CR α φ : ℝ} (a : 0 ≤ Ah) (b : 0 ≤ Az) (c : 0 ≤ CR) (d : 0 ≤ α) (e : 0 ≤ φ) : Hard wK 𝔯 Ah Az CR α φ := by
  have off : ∀ κ a, (¬ ∃ x, (𝔯 κ).out x = a) → (𝔯 κ).holds a = 0 := fun κ a k =>
    (𝔯 κ).diag_none fun _ b e => k ⟨_, e.2⟩
  have vw : ∀ κ T₀ T₁, (𝔯 κ).viewGame T₀ T₁ viewOf = (𝔯 κ).viewGame T₀ T₁ fun _ => () := fun κ T₀ T₁ =>
    sum_congr rfl fun l _ => by
      let I : Submodule ℂ (Reg 𝕊.Prf (𝔯 κ).X) :=
        { carrier := {x | ∀ a, (¬ ∃ y, (𝔯 κ).out y = a) → x a = 0}
          add_mem' := fun p q a k => by rw [PiLp.add_apply, p a k, q a k, add_zero]
          zero_mem' := fun _ _ => rfl
          smul_mem' := fun c _ p a k => by rw [PiLp.smul_apply, p a k, smul_zero] }
      have hb : ∀ (f : 𝕊.Prf → (𝔯 κ).X →ₗ[ℂ] (𝔯 κ).X), ∀ x ∈ I, blk f x ∈ I := fun f x p a k => by
        rw [blk_ap, p a k, map_zero]
      have w := fun {V : Type} [Fintype V] (g : 𝕊.Zm × 𝕊.Rg → V) => viewer_within I (fun o => o.1 ∈ S κ) T₀ T₁
        (𝔯 κ).P.opens (fun _ => g) (fun j => blk fun a => (𝔯 κ).forkEq a j) ((𝔯 κ).P.U l.2.2) (fun j o => blk fun a =>
          ((𝔯 κ).Amp j a.1)† * ((𝔯 κ).diag fun s b => (𝔯 κ).pair a j s b = o) * (𝔯 κ).Amp j a.1)
        (fun _ => hb _) (fun _ _ => hb _) (fun j o n x p => PiLp.ext fun a => by
          by_cases k : ∃ y, (𝔯 κ).out y = a
          · obtain ⟨y, rfl⟩ := k
            rw [blk_ap, (𝔯 κ).diag_none (p := fun s b => (𝔯 κ).pair _ j s b = o) fun s b e => n (e ▸ hS κ y b.1),
              mul_zero, zero_mul]; rfl
          · rw [blk_ap, p a k, map_zero]; rfl)
        (col (fun a => if (a.1.1, a.1.2 0, a.2.1 0) = l then (𝔯 κ).holds a else 0) ((𝔯 κ).start 1))
        (fun a k => by rw [col_ap, off κ a k, ite_self]; rfl)
      refine (w viewOf).trans (Eq.trans ?_ (w fun _ => ()).symm)
      refine Adv.congr _ (fun j _ u x y p q => iff_of_true (sub_eq_zero.1 (hc κ _
        ((S κ).sub_mem ((S κ).smul_mem _ p.2) ((S κ).smul_mem _ q.2)) ?_)) rfl) _
      rw [map_sub, sub_eq_zero]
      exact ((𝔯 κ).P.com_view p.1).trans ((𝔯 κ).P.com_view q.1).symm
  have up : ∀ x : ℝ, √x ≤ √(x + α) + φ := fun x => (Real.sqrt_le_sqrt (le_add_of_nonneg_right d)).trans (le_add_of_nonneg_right e)
  refine ⟨fun t => ?_, ?_, fun j t _ _ => ?_, ?_, ?_, ?_, ?_⟩
  · exact (game_single (fun κ b => ((𝔯 κ).out b.1).2.1 t) fun κ l _ _ => hv κ t l _ _).trans_le a
  · exact (game_single (fun κ b => ((𝔯 κ).out b.1).2.1 0) fun κ l _ _ => hv κ 0 l _ _).trans_le a
  · exact (game_single (fun κ b => ((𝔯 κ).out b.1).2.1 t) fun κ l _ _ => hv κ t l _ _).trans_le a
  · exact (game_single (fun κ b => ((𝔯 κ).out b.1).2.2) fun κ l _ _ p q =>
      sub_eq_zero.1 (hc κ _ (hS κ _ _) (by rw [map_sub, p.2, q.2, sub_self]))).trans_le b
  · refine le_of_eq_of_le (sum_eq_zero fun κ _ => mul_eq_zero_of_right _ (sum_eq_zero fun x _ => ?_)) c
    by_cases k : ∃ y, (𝔯 κ).out y = x
    · obtain ⟨y, rfl⟩ := k
      refine finder_none _ _ (fun j m q => ?_) _
      rw [fork, (𝔯 κ).diag_none fun s b e => ?_, mul_zero, mul_zero, zero_mul]
      obtain ⟨-, rfl⟩ := e
      exact q.elim (fun h => h.2.2 (hv κ _ _ _ _ h.2.1 h.1)) fun h => h.2.2 (hv κ _ _ _ _ h.2.1 h.1)
    · simp [off κ x k, Prog.pr, Prog.ex]
  · simp only [viewStop, vw]; exact up _
  · simp only [viewStale, vw]; exact up _
end LatticeFold
