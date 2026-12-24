import OneRun.Mixture
/-! Linear relations, reductions, chains of steps and extractors. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical
variable {Q A O O' Q' A' W : Type}

namespace Game
theorem val_const (σ : Strategy Q A) (G : Game Q A O) (x : ℝ) : ∀ c, G.val σ c (fun _ => x) = x := by
  induction G with
  | done o => intro; rfl
  | coin μ k ih => intro c; simp only [val, ih, Law.ex_const]
  | ask q k ih => intro c; exact ih _ _
theorem val_mono (σ : Strategy Q A) (G : Game Q A O) {f g : O → ℝ} (h : ∀ o, f o ≤ g o) :
    ∀ c, G.val σ c f ≤ G.val σ c g := by
  induction G with
  | done o => intro; exact h o
  | coin μ k ih => exact fun c => μ.ex_mono fun i => ih _ c
  | ask q k ih => intro c; exact ih _ _
theorem val_add (σ : Strategy Q A) (G : Game Q A O) (f g : O → ℝ) :
    ∀ c, G.val σ c (fun o => f o + g o) = G.val σ c f + G.val σ c g := by
  induction G with
  | done o => intro; rfl
  | coin μ k ih => intro c; simp only [val, ih, Law.ex_add]
  | ask q k ih => intro c; exact ih _ _
theorem val_bind (σ : Strategy Q A) (G : Game Q A O) (g : O → Game Q A O') (f : O' → ℝ) :
    ∀ c, (G.bind g).val σ c f = (G.log c).val σ c fun r => (g r.2).val σ r.1 f := by
  induction G with
  | done o => intro; rfl
  | coin μ k ih => intro c; simp only [bind, log, val, ih]
  | ask q k ih => intro c; exact ih _ _
theorem val_log (σ : Strategy Q A) (G : Game Q A O) (f : O → ℝ) :
    ∀ c c', (G.log c').val σ c (fun r => f r.2) = G.val σ c f := by
  induction G with
  | done o => intros; rfl
  | coin μ k ih => intro c c'; simp only [log, val, ih]
  | ask q k ih => intro c c'; exact ih _ _ _
theorem val_map (σ : Strategy Q A) (G : Game Q A O) (g : O → O') (f : O' → ℝ) :
    ∀ c, (G.bind fun o => done (g o)).val σ c f = G.val σ c fun o => f (g o) := by
  induction G with
  | done o => intro; rfl
  | coin μ k ih => intro c; simp only [bind, val, ih]
  | ask q k ih => intro c; exact ih _ _
theorem Turns.log {G : Game Q A O} : ∀ {n} (c : Conv Q A), G.Turns n → (G.log c).Turns n := by
  induction G with
  | done o => intros; trivial
  | coin μ k ih => exact fun c h i => ih _ c (h i)
  | ask q k ih => exact fun c h => ⟨h.1, fun a => ih a _ (h.2 a)⟩
end Game

/-- The indicator of p. -/
def ind (p : Prop) : ℝ := if p then 1 else 0
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬p) : ind p = 0 := if_neg h
@[simp] theorem ind_true : ind True = 1 := ind_pos trivial
@[simp] theorem ind_false : ind False = 0 := ind_neg id
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; positivity
theorem ind_le {p q r : Prop} (h : p → ¬q → r) : ind p ≤ ind q + ind r := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> simp_all

namespace Strategy
variable (σ : Strategy Q A) (G : Game Q A O)
theorem pr_ind (P : O → Prop) : σ.pr G P = G.val σ [] fun o => ind (P o) := rfl
theorem pr_mono {P S : O → Prop} (h : ∀ o, P o → S o) : σ.pr G P ≤ σ.pr G S :=
  G.val_mono σ (fun o => by by_cases p : P o <;> by_cases s : S o <;> simp_all) _
theorem pr_split (P F : O → Prop) : σ.pr G P = σ.pr G (fun o => P o ∧ ¬F o) + σ.pr G fun o => P o ∧ F o := by
  unfold pr; rw [← Game.val_add]; congr 1; ext o
  by_cases p : P o <;> by_cases s : F o <;> simp [p, s]
theorem pr_true : σ.pr G (fun _ => True) = 1 := by simp [pr, Game.val_const]
end Strategy

namespace Attacker
variable (𝒜 : Attacker Q A)
theorem play_bind (G : Game Q A O) (g : O → Game Q A O') (f : O' × 𝒜.M → ℝ) : ∀ m ψ,
    mean (𝒜.play (G.bind g) m) f ψ = (𝒜.play G m).ex (fun r φ => mean (𝒜.play (g r.1) r.2) f φ) ψ := by
  induction G with
  | done o => intro m ψ; exact (Fintype.sum_unique (ι := Unit) fun _ => mean (𝒜.play (g o) m) f ψ).symm
  | coin μ k ih => intro m ψ; simp only [Game.bind, play, mean_bind, ih, Prog.ex_bind]
  | ask q k ih => intro m ψ; simp only [Game.bind, play, mean_bind, ih, Prog.ex_bind]
theorem pr_mean (G : Game Q A O) (P : O → Prop) :
    𝒜.pr G P = 𝒜.start.ex (fun m ψ => mean (𝒜.play G m) (fun r => if P r.1 then 1 else 0) ψ) 1 := by
  rw [pr, pr_eq, mean_bind]
/-- The mean of f on the outcome of G, from the memory m and the vector ψ. -/
def v (G : Game Q A O) (f : O → ℝ) (m : 𝒜.M) (ψ : 𝒜.E) : ℝ := mean (𝒜.play G m) (fun r => f r.1) ψ
theorem v_done (o : O) (f : O → ℝ) (m ψ) : 𝒜.v (.done o) f m ψ = ‖ψ‖ ^ 2 * f o := mean_one _ _ _
theorem v_coin {X : Type} (μ : Law X) (k : X → Game Q A O) (f : O → ℝ) (m ψ) :
    𝒜.v (.coin μ k) f m ψ = μ.ex fun x => 𝒜.v (k x) f m ψ := toss_bind _ _ _ _
theorem v_ask (q : Q) (k : A → Game Q A O) (f : O → ℝ) (m ψ) : 𝒜.v (.ask q k) f m ψ =
    ∑ h, 𝒜.v (k ((𝒜.step m q).out h).2) f ((𝒜.step m q).out h).1 ((𝒜.step m q).K h ψ) := mean_bind _ _ _ _
theorem pr_v (G : Game Q A O) (P : O → Prop) :
    𝒜.pr G P = ∑ h, 𝒜.v G (fun o => if P o then 1 else 0) (𝒜.start.out h) (𝒜.start.K h 1) := 𝒜.pr_mean G P
theorem pr_true (G : Game Q A O) : 𝒜.pr G (fun _ => True) = 1 := by
  simp only [pr_mean, if_true, ← wt_eq, play_whole]; exact 𝒜.unit
theorem pr_coin {X : Type} (μ : Law X) (k : X → Game Q A O) (P : O → Prop) :
    𝒜.pr (.coin μ k) P = μ.ex fun x => 𝒜.pr (k x) P := by
  simp only [pr_mean, play, toss_bind, Law.ex, Prog.ex, Finset.mul_sum]; exact Finset.sum_comm
theorem pr_done (o : O) (P : O → Prop) : 𝒜.pr (.done o) P = if P o then 1 else 0 := by
  have : ∑ h, ‖𝒜.start.K h 1‖ ^ 2 = 1 := 𝒜.unit
  simp only [pr_mean, play, mean_one]
  exact (Finset.sum_mul _ _ (if P o then 1 else 0)).symm.trans (by rw [this, one_mul])
theorem pr_log (G : Game Q A O) (c : Conv Q A) (P : O → Prop) : 𝒜.pr (G.log c) (fun r => P r.2) = 𝒜.pr G P := by
  have : ∀ c m ψ, mean (𝒜.play (G.log c) m) (fun r => if P r.1.2 then 1 else 0) ψ =
      mean (𝒜.play G m) (fun r => if P r.1 then 1 else 0) ψ := by
    induction G with
    | done o => intros; simp only [Game.log, play, mean_one]
    | coin μ k ih => intros; simp only [Game.log, play, mean_bind, ih]
    | ask q k ih => intros; simp only [Game.log, play, mean_bind, ih]
  simp only [pr_mean, this]
end Attacker

theorem Trial.qu_nonneg (T : Trial Q A) (𝒜 : Attacker Q A) : 0 ≤ T.qu 𝒜 :=
  Finset.sum_nonneg fun _ _ => by dsimp only; positivity
@[simp] theorem never_cl (σ : Strategy Q A) : Trial.never.cl σ = 0 := by simp [Trial.never, Trial.cl, Strategy.pr, Game.val]
@[simp] theorem never_qu (𝒜 : Attacker Q A) : Trial.never.qu 𝒜 = 0 := by simp [Trial.never, Trial.qu, Attacker.pr_done]

theorem Reduction.play_around (R : Reduction Q A Q' A') (𝒜 : Attacker Q A) (f : O → ℝ) (C : Game Q' A' O) :
    ∀ s m (ψ : 𝒜.E), (R.around 𝒜).v C f (s, m) ψ = 𝒜.v (R.inside C s) f m ψ := by
  induction C with
  | done o => intro s m ψ; exact (Attacker.v_done _ _ _ _ _).trans (𝒜.v_done o f m ψ).symm
  | coin μ k ih =>
    intro s m ψ
    exact (Attacker.v_coin _ _ _ _ _ _).trans ((μ.ex_congr fun i => ih _ s m ψ).trans (𝒜.v_coin μ _ f m ψ).symm)
  | ask q k ih =>
    intro s m ψ
    exact (Attacker.v_ask _ _ _ _ _ _).trans ((Finset.sum_congr rfl fun h _ => ih _ _ _ _).trans
      (𝒜.play_bind (R.step s q) (fun r => R.inside (k r.2) r.1) (fun r => f r.1) m ψ).symm)

theorem Reduction.around_qu (R : Reduction Q A Q' A') (𝒜 : Attacker Q A) (C : Trial Q' A') :
    C.qu (R.around 𝒜) = (R.on C).qu 𝒜 :=
  (Attacker.pr_v _ _ _).trans ((Finset.sum_congr rfl fun _ _ => R.play_around 𝒜 _ _ _ _ _).trans (𝒜.pr_v _ _).symm)

section lift
variable [Fintype A] [Nonempty A]

theorem mixture_family {ι : Type} [Fintype ι] (T : ι → Trial Q A) (𝒜 : Attacker Q A) :
    ∃ μ : Law (Strategy Q A), ∀ i, (T i).qu 𝒜 = μ.ex (T i).cl := by
  choose I hI using fun i => (T i).G.exists_inside []
  exact ⟨𝒜.mixture (univ.biUnion I), fun i => 𝒜.pr_mixture _ _ ((hI i).mono (subset_biUnion_of_mem I (mem_univ i))) _⟩

theorem linear_le {ι : Type} [Fintype ι] (T : ι → Trial Q A) (c : ι → ℝ) (b : ℝ)
    (h : ∀ σ, ∑ i, c i * (T i).cl σ ≤ b) (𝒜 : Attacker Q A) : ∑ i, c i * (T i).qu 𝒜 ≤ b := by
  obtain ⟨μ, hμ⟩ := mixture_family T 𝒜
  simp only [hμ, ← Law.ex_cmul, ← Law.ex_sum]
  exact (μ.ex_mono fun i => h _).trans_eq (μ.ex_const b)

theorem pair_le (T T' : Trial Q A) (b : ℝ) (h : ∀ σ, T.cl σ ≤ T'.cl σ + b) (𝒜 : Attacker Q A) :
    T.qu 𝒜 ≤ T'.qu 𝒜 + b := by
  have := linear_le ![T, T'] ![1, -1] b (fun σ => by have := h σ; simp; linarith) 𝒜
  simp at this; linarith

theorem Chain.lift {T T' : Trial Q A} {B} (h : Chain T T' B) (𝒜 : Attacker Q A) : T.qu 𝒜 ≤ T'.qu 𝒜 + B 𝒜 := by
  induction h with
  | near G G' P δ h => exact pair_le ⟨G, P⟩ ⟨G', P⟩ δ (fun σ => h σ P) 𝒜
  | flag G G' P F h _ ih =>
    have := linear_le ![⟨G, P⟩, ⟨G', P⟩, ⟨G', F⟩] ![1, -1, -1] 0 (fun σ => by
      have e1 := σ.pr_split G P F
      have e2 := σ.pr_split G' P F
      have e3 := σ.pr_split G (fun _ => True) F
      have e4 := σ.pr_split G' (fun _ => True) F
      have e5 := σ.pr_mono G (P := fun o => P o ∧ F o) (S := fun o => True ∧ F o) fun o h => ⟨trivial, h.2⟩
      have e6 := σ.pr_mono G' (P := fun o => True ∧ F o) (S := F) fun o h => h.2
      have e7 := σ.pr_mono G' (P := fun o => P o ∧ ¬F o) (S := P) fun o h => h.1
      rw [σ.pr_true] at e3 e4
      have := h σ P
      have := h σ fun _ => True
      simp only [Fin.sum_univ_three, Trial.cl, Matrix.cons_val]; linarith) 𝒜
    simp only [Fin.sum_univ_three, Matrix.cons_val, never_qu] at this ih; linarith
  | last T δ h => exact pair_le _ _ δ (fun σ => by simpa using h σ) 𝒜
  | reduce R C C' =>
    simp only [← R.around_qu, Trial.adv]; linarith [le_abs_self (C.qu (R.around 𝒜) - C'.qu (R.around 𝒜))]
  | assume T T' => simp only [Trial.adv]; linarith [le_abs_self (T.qu 𝒜 - T'.qu 𝒜)]
  | @linear ι _ T T' U U' c d B hc h _ ih =>
    have := linear_le (ι := Fin 2 ⊕ ι ⊕ ι) (Sum.elim ![T, T'] (Sum.elim U U'))
      (Sum.elim ![1, -1] (Sum.elim (fun i => -c i) c)) d (fun σ => by
        have := h σ
        simp only [mul_sub, Finset.sum_sub_distrib] at this
        simp; linarith) 𝒜
    have s : ∑ i, c i * (U i).qu 𝒜 ≤ ∑ i, (c i * (U' i).qu 𝒜 + c i * B i 𝒜) :=
      Finset.sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (ih i) (hc i)
    rw [Finset.sum_add_distrib] at s
    simp at this; linarith
  | trans _ _ ih ih' => linarith
end lift

theorem Extends.pr {𝒳 : Attacker Q (A × W)} {𝒜 : Attacker Q A} {G : Game Q A O} (h : Extends 𝒳 𝒜 G) (P : O → Prop) :
    𝒜.pr G P = 𝒳.pr (G.beside W) P := by
  rw [← 𝒜.pr_log G [], h, 𝒳.pr_log]

/-- The attacker that follows the strategy σ. Its memory is the conversation. -/
def Strategy.attacker (σ : Strategy Q A) : Attacker Q A where
  E := ℂ
  M := Conv Q A
  start := .one [] 1
  unit := by rw [wt_eq, mean_one]; simp
  step c q := .one ((q, σ c q) :: c, σ c q) 1
  whole c q ψ := by rw [wt_eq, mean_one]; simp

theorem Strategy.attacker_pr (σ : Strategy Q A) (G : Game Q A O) (P : O → Prop) : σ.attacker.pr G P = σ.pr G P := by
  have : ∀ (f : O → ℝ) c (ψ : ℂ), σ.attacker.v G f c ψ = ‖ψ‖ ^ 2 * G.val σ c f := by
    intro f
    induction G with
    | done o => intro c ψ; exact Attacker.v_done _ _ _ _ _
    | coin μ k ih =>
      intro c ψ; exact (Attacker.v_coin _ _ _ _ _ _).trans ((μ.ex_congr fun i => ih _ c ψ).trans (μ.ex_cmul _ _))
    | ask q k ih =>
      intro c ψ; exact (Attacker.v_ask _ _ _ _ _ _).trans ((Fintype.sum_unique (ι := Unit) _).trans (ih _ _ ψ))
  refine (Attacker.pr_v _ _ _).trans ((Fintype.sum_unique (ι := Unit) _).trans ((this _ [] 1).trans ?_))
  simp [Strategy.pr]

/-- The attacker 𝒳 with its witnesses dropped. -/
def Attacker.strip (𝒳 : Attacker Q (A × W)) : Attacker Q A :=
  { 𝒳 with step := fun m q => relabel (𝒳.step m q) fun r => (r.1, r.2.1), whole := 𝒳.whole }

/-- The attacker 𝒜 with the extractor that computes each witness from the message. -/
def Attacker.mark (𝒜 : Attacker Q A) (g : A → W) : Attacker Q (A × W) :=
  { 𝒜 with step := fun m q => relabel (𝒜.step m q) fun r => (r.1, r.2, g r.2), whole := 𝒜.whole }

theorem Attacker.strip_extends (𝒳 : Attacker Q (A × W)) (G : Game Q A O) : Extends 𝒳 𝒳.strip G := by
  intro S
  have : ∀ (f : Conv Q A × O → ℝ) (c : Conv Q (A × W)) (m : 𝒳.M) (ψ : 𝒳.E),
      𝒳.strip.v (G.log (c.map fun e => (e.1, e.2.1))) f m ψ =
      𝒳.v ((G.beside W).log c) (fun r => f (r.1.map fun e => (e.1, e.2.1), r.2)) m ψ := by
    intro f
    induction G with
    | done o => intro c m ψ; exact (v_done _ _ _ _ _).trans (𝒳.v_done (c, o)
        (fun r : Conv Q (A × W) × O => f (r.1.map fun e : Q × A × W => (e.1, e.2.1), r.2)) m ψ).symm
    | coin μ k ih =>
      intro c m ψ
      exact (v_coin _ _ _ _ _ _).trans ((μ.ex_congr fun i => ih _ c m ψ).trans (𝒳.v_coin μ _ _ m ψ).symm)
    | ask q k ih =>
      intro c m ψ
      exact (v_ask _ _ _ _ _ _).trans ((Finset.sum_congr rfl fun h _ => ih _ ((q, ((𝒳.step m q).out h).2) :: c) _ _).trans
        (𝒳.v_ask q (fun a => ((k a.1).beside W).log ((q, a) :: c)) _ m ψ).symm)
  exact (pr_v _ _ _).trans ((Finset.sum_congr rfl fun _ _ => this _ [] _ _).trans (𝒳.pr_v _ _).symm)

end OneRun
