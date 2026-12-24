import OneRun.Model
/-! An attacker acts as one random strategy. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical
variable {Q A O α β : Type}

namespace Law
theorem ex_const (μ : Law α) (c : ℝ) : μ.ex (fun _ => c) = c := by
  simp only [ex, ← Finset.sum_mul, μ.prob.2, one_mul]
theorem ex_mono (μ : Law α) {f g : α → ℝ} (h : ∀ i, f (μ.val i) ≤ g (μ.val i)) : μ.ex f ≤ μ.ex g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.prob.1 i)
theorem ex_congr (μ : Law α) {f g : α → ℝ} (h : ∀ i, f (μ.val i) = g (μ.val i)) : μ.ex f = μ.ex g :=
  Finset.sum_congr rfl fun i _ => by rw [h i]
theorem ex_add (μ : Law α) (f g : α → ℝ) : μ.ex (fun a => f a + g a) = μ.ex f + μ.ex g := by
  simp only [ex, mul_add, Finset.sum_add_distrib]
theorem ex_sub (μ : Law α) (f g : α → ℝ) : μ.ex (fun a => f a - g a) = μ.ex f - μ.ex g := by
  simp only [ex, mul_sub, Finset.sum_sub_distrib]
theorem ex_cmul (μ : Law α) (c : ℝ) (f : α → ℝ) : μ.ex (fun a => c * f a) = c * μ.ex f := by
  simp only [ex, Finset.mul_sum, mul_left_comm]
theorem ex_sum {ι : Type} (s : Finset ι) (μ : Law α) (f : ι → α → ℝ) :
    μ.ex (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.ex (f i) := by
  simp only [ex, Finset.mul_sum]; exact Finset.sum_comm
theorem ex_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    μ.ex (fun a => ν.ex (f a)) = ν.ex fun b => μ.ex fun a => f a b := by
  simp only [ex, Finset.mul_sum]; rw [Finset.sum_comm]; simp only [mul_left_comm]
end Law

theorem Game.Turns.mono {G : Game Q A O} : ∀ {n m}, G.Turns n → n ≤ m → G.Turns m := by
  induction G with
  | done o => intros; trivial
  | coin μ k ih => exact fun h e i => ih _ (h i) e
  | ask q k ih => exact fun h e => ⟨h.1.trans_le e, fun a => ih a (h.2 a) (Nat.sub_le_sub_right e 1)⟩

/-- With finitely many messages, every game has a bound on its turns. -/
theorem Game.exists_turns [Finite A] (G : Game Q A O) : ∃ n, G.Turns n := by
  induction G with
  | done o => exact ⟨0, trivial⟩
  | coin μ k ih =>
    choose n hn using ih
    obtain ⟨m, hm⟩ := (Set.finite_range fun i => n (μ.val i)).bddAbove
    exact ⟨m, fun i => (hn _).mono (hm ⟨i, rfl⟩)⟩
  | ask q k ih =>
    choose n hn using ih
    obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
    exact ⟨m + 1, Nat.succ_pos _, fun a => (hn _).mono (hm ⟨a, rfl⟩)⟩

/-- Every point at which the attacker is asked, from the conversation c on, lies in I. -/
def Game.Inside (I : Finset (Conv Q A × Q)) : Game Q A O → Conv Q A → Prop
  | done _, _ => True
  | coin μ k, c => ∀ i, (k (μ.val i)).Inside I c
  | ask q k, c => (c, q) ∈ I ∧ ∀ a, (k a).Inside I ((q, a) :: c)

/-- Every point at which the attacker was asked in the conversation lies in I. -/
def Passed (I : Finset (Conv Q A × Q)) : Conv Q A → Prop
  | [] => True
  | (q, _) :: c => (c, q) ∈ I ∧ Passed I c

theorem Game.Inside.mono {I J : Finset (Conv Q A × Q)} (e : I ⊆ J) {G : Game Q A O} : ∀ {c}, G.Inside I c → G.Inside J c := by
  induction G with
  | done o => intros; trivial
  | coin μ k ih => exact fun h i => ih _ (h i)
  | ask q k ih => exact fun h => ⟨e h.1, fun a => ih a (h.2 a)⟩

theorem Game.exists_inside [Fintype A] (G : Game Q A O) : ∀ c, ∃ I, G.Inside I c := by
  induction G with
  | done o => exact fun _ => ⟨∅, trivial⟩
  | coin μ k ih =>
    intro c
    choose I hI using fun i => ih (μ.val i) c
    exact ⟨univ.biUnion I, fun i => (hI i).mono (subset_biUnion_of_mem I (mem_univ i))⟩
  | ask q k ih =>
    intro c
    choose I hI using fun a => ih a ((q, a) :: c)
    exact ⟨insert (c, q) (univ.biUnion I), mem_insert_self _ _, fun a =>
      (hI a).mono ((subset_biUnion_of_mem I (mem_univ a)).trans (subset_insert _ _))⟩

/-- The points after fewer than n turns. -/
def early (Q A : Type) [Fintype Q] [Fintype A] (n : ℕ) : Finset (Conv Q A × Q) :=
  (List.finite_length_lt (Q × A) n).toFinset ×ˢ univ

theorem Game.Turns.inside [Fintype Q] [Fintype A] {n : ℕ} {G : Game Q A O} :
    ∀ {k} {c : Conv Q A}, G.Turns k → c.length + k ≤ n → G.Inside (early Q A n) c := by
  induction G with
  | done o => intros; trivial
  | coin μ g ih => exact fun h l i => ih _ (h i) l
  | ask q g ih =>
    intro k c h l
    have := h.1
    exact ⟨by simp [early]; omega, fun a => ih a (h.2 a) (by simp; omega)⟩

/-- σ would have sent the messages of the conversation. -/
def Fits (σ : Strategy Q A) : Conv Q A → Prop
  | [] => True
  | (q, a) :: c => σ c q = a ∧ Fits σ c

theorem fits_congr {σ τ : Strategy Q A} : ∀ c : Conv Q A, (∀ c' q, c'.length < c.length → σ c' q = τ c' q) →
    (Fits σ c ↔ Fits τ c)
  | [], _ => Iff.rfl
  | (q, a) :: c, h => by
    simp only [Fits, h c q (by simp), fits_congr c fun c' q' l => h c' q' (by simp; omega)]

/-- Independent coordinates: an event on coordinate i and a function of the others. -/
theorem pi_split {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (p : ι → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (i : ι) (a : A)
    (F : (ι → A) → ℝ) (hF : ∀ t b, F (Function.update t i b) = F t) :
    ∑ t : ι → A, (∏ j, p j (t j)) * ((if t i = a then 1 else 0) * F t) = p i a * ∑ t : ι → A, (∏ j, p j (t j)) * F t := by
  have key : ∀ g : A → ℝ, ∑ t : ι → A, (∏ j, p j (t j)) * (g (t i) * F t) =
      (∑ b, p i b * g b) * ∑ r : {j // j ≠ i} → A, (∏ j : {j // j ≠ i}, p j (r j)) *
        F ((Equiv.funSplitAt i A).symm (a, r)) := by
    intro g
    rw [← (Equiv.funSplitAt i A).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
    have e1 : (Equiv.funSplitAt i A).symm (b, r) i = b := by simp
    have e2 : ∀ j : {j // j ≠ i}, (Equiv.funSplitAt i A).symm (b, r) j = r j := fun j => by simp [j.2]
    have e3 : (Equiv.funSplitAt i A).symm (a, r) = Function.update ((Equiv.funSplitAt i A).symm (b, r)) i a := by
      ext j; by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [e3, hF, Fintype.prod_eq_mul_prod_subtype_ne _ i, e1]
    simp only [e2]; ring
  have k1 := key fun _ => 1
  simp only [one_mul, mul_one, hp] at k1
  rw [key fun b => if b = a then 1 else 0, k1]; simp

namespace Attacker
variable (𝒜 : Attacker Q A)

/-- The sum of f over the attacker's histories that produce the conversation. -/
def after : Conv Q A → (𝒜.M → 𝒜.E → ℝ) → ℝ
  | [], f => 𝒜.start.ex f 1
  | (q, a) :: c, f => after c fun m ψ => (𝒜.step m q).ex (fun r φ => if r.2 = a then f r.1 φ else 0) ψ

/-- The probability that the attacker sends its part of the conversation, given the partner's part. -/
def mass (c : Conv Q A) : ℝ := 𝒜.after c fun _ ψ => ‖ψ‖ ^ 2

theorem after_sum {ι : Type} (s : Finset ι) (w : ι → ℝ) : ∀ (c : Conv Q A) (f : ι → 𝒜.M → 𝒜.E → ℝ),
    𝒜.after c (fun m ψ => ∑ i ∈ s, w i * f i m ψ) = ∑ i ∈ s, w i * 𝒜.after c (f i)
  | [], f => by simp only [after, Prog.ex, Finset.mul_sum]; exact Finset.sum_comm
  | (q, a) :: c, f => by
    simp only [after, ← after_sum s w c]
    congr 1; ext m ψ
    simp only [Prog.ex, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> simp
theorem after_nonneg : ∀ (c : Conv Q A) (f : 𝒜.M → 𝒜.E → ℝ), (∀ m ψ, 0 ≤ f m ψ) → 0 ≤ 𝒜.after c f
  | [], _, h => Finset.sum_nonneg fun _ _ => h _ _
  | (q, a) :: c, f, h => after_nonneg c _ fun m ψ => Finset.sum_nonneg fun i _ => by
    dsimp only; split_ifs; exacts [h _ _, le_rfl]
theorem mass_nonneg (c : Conv Q A) : 0 ≤ 𝒜.mass c := 𝒜.after_nonneg c _ fun _ _ => sq_nonneg _
theorem mass_nil : 𝒜.mass [] = 1 := 𝒜.unit

variable [Fintype A]
theorem after_ask (c : Conv Q A) (q : Q) (f : A → 𝒜.M → 𝒜.E → ℝ) :
    𝒜.after c (fun m ψ => (𝒜.step m q).ex (fun r φ => f r.2 r.1 φ) ψ) = ∑ a, 𝒜.after ((q, a) :: c) (f a) := by
  have := 𝒜.after_sum univ (fun _ : A => 1) c
    fun a m ψ => (𝒜.step m q).ex (fun r φ => if r.2 = a then f a r.1 φ else 0) ψ
  simp only [one_mul] at this
  simp only [after, ← this]
  congr 1; ext m ψ
  simp only [Prog.ex]; rw [Finset.sum_comm]; simp
theorem mass_sum (c : Conv Q A) (q : Q) : ∑ a, 𝒜.mass ((q, a) :: c) = 𝒜.mass c := by
  unfold mass; rw [← 𝒜.after_ask c q fun _ _ ψ => ‖ψ‖ ^ 2]
  congr 1; ext m ψ; exact 𝒜.whole m q ψ

variable [Nonempty A]
/-- The distribution of the next message, given the conversation so far. -/
def next (c : Conv Q A) (q : Q) (a : A) : ℝ :=
  if 𝒜.mass c = 0 then (Fintype.card A : ℝ)⁻¹ else 𝒜.mass ((q, a) :: c) / 𝒜.mass c

theorem next_prob (c : Conv Q A) (q : Q) : 𝒜.next c q ∈ stdSimplex ℝ A := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold next; split_ifs
    · positivity
    · exact div_nonneg (𝒜.mass_nonneg _) (𝒜.mass_nonneg _)
  · unfold next; split_ifs with h
    · simp
    · rw [← Finset.sum_div, mass_sum, div_self h]
theorem next_mul (c : Conv Q A) (q : Q) (a : A) : 𝒜.next c q a * 𝒜.mass c = 𝒜.mass ((q, a) :: c) := by
  unfold next; split_ifs with h
  · have := Finset.single_le_sum (f := fun a => 𝒜.mass ((q, a) :: c)) (fun a _ => 𝒜.mass_nonneg _) (mem_univ a)
    rw [mass_sum, h] at this
    rw [h, mul_zero]; exact le_antisymm (𝒜.mass_nonneg _) this
  · exact div_mul_cancel₀ _ h

/-- The random strategy: one message for every point of I, drawn independently. -/
def mixture (I : Finset (Conv Q A × Q)) : Law (Strategy Q A) where
  I := I → A
  w t := ∏ i : I, 𝒜.next i.1.1 i.1.2 (t i)
  prob := ⟨fun _ => Finset.prod_nonneg fun _ _ => (𝒜.next_prob _ _).1 _, by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]; simp [(𝒜.next_prob _ _).2]⟩
  val t c q := if h : (c, q) ∈ I then t ⟨_, h⟩ else Classical.arbitrary A

theorem mixture_fits (I : Finset (Conv Q A × Q)) : ∀ c : Conv Q A, Passed I c →
    (𝒜.mixture I).ex (fun σ => if Fits σ c then 1 else 0) = 𝒜.mass c
  | [], _ => by simp [Fits, Law.ex_const, mass_nil]
  | (q, a) :: c, l => by
    rw [← next_mul, ← mixture_fits I c l.2]
    refine Eq.trans ?_ (pi_split (fun i : I => 𝒜.next i.1.1 i.1.2)
      (fun i => (𝒜.next_prob _ _).2) ⟨_, l.1⟩ a (fun t => if Fits ((𝒜.mixture I).val t) c then 1 else 0) ?_)
    · refine Finset.sum_congr rfl fun t _ => ?_
      have : (𝒜.mixture I).val t c q = t ⟨_, l.1⟩ := dif_pos l.1
      simp only [Fits, this, ite_and]
      congr 1; split_ifs <;> simp
    · intro t b
      refine if_congr (fits_congr c fun c' q' h => ?_) rfl rfl
      simp only [mixture]
      split_ifs with h'
      · exact Function.update_of_ne (fun e => by simp at e; rw [e.1] at h; omega) _ _
      · rfl

theorem after_play (I : Finset (Conv Q A × Q)) (f : O → ℝ) (G : Game Q A O) : ∀ c : Conv Q A, Passed I c → G.Inside I c →
    𝒜.after c (fun m ψ => mean (𝒜.play G m) (fun r => f r.1) ψ) =
      (𝒜.mixture I).ex fun σ => (if Fits σ c then 1 else 0) * G.val σ c f := by
  induction G with
  | done o =>
    intro c l _
    have := 𝒜.after_sum {()} (fun _ => f o) c fun _ _ ψ => ‖ψ‖ ^ 2
    simp only [Finset.sum_singleton] at this
    simp only [play, mean_one, Game.val, mul_comm _ (f o), this, Law.ex_cmul, 𝒜.mixture_fits I c l, mass]
  | coin μ g ih =>
    intro c l t
    simp only [play, toss_bind, Game.val, ← Law.ex_cmul]
    rw [Law.ex_comm]
    exact (𝒜.after_sum univ μ.w c _).trans (Finset.sum_congr rfl fun i _ => by rw [ih _ c l (t i)])
  | ask q g ih =>
    intro c l t
    simp only [play, mean_bind]
    rw [𝒜.after_ask c q fun a m φ => mean (𝒜.play (g a) m) (fun r => f r.1) φ,
      Finset.sum_congr rfl fun a _ => ih a ((q, a) :: c) ⟨t.1, l⟩ (t.2 a), ← Law.ex_sum]
    refine Law.ex_congr _ fun i => ?_
    generalize (𝒜.mixture I).val i = σ
    rw [Finset.sum_eq_single (σ c q) (fun b _ hb => by simp [Fits, hb.symm]) (by simp)]
    by_cases h : Fits σ c <;> simp [Fits, h, Game.val]

theorem pr_mixture (I : Finset (Conv Q A × Q)) (G : Game Q A O) (h : G.Inside I []) (P : O → Prop) :
    𝒜.pr G P = (𝒜.mixture I).ex fun σ => σ.pr G P := by
  have := 𝒜.after_play I (fun o => if P o then 1 else 0) G [] trivial h
  rw [pr, pr_eq, mean_bind]
  exact this.trans (Law.ex_congr _ fun i => by simp [Fits, Strategy.pr])
end Attacker

end OneRun
