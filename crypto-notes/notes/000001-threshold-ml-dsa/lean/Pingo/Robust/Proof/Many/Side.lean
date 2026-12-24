import Pingo.Robust.Statement.Many
import Pingo.Robust.Proof.Owner.Uniform
import Common.Tools.LatticeSum

/-! # Hosts side by side

A bound that holds for each call of each host, given all that the run has shown, holds for each call of the hosts side by side.
So the costs of all calls add up, whichever host they name, and the number of hosts does not enter. -/
noncomputable section
namespace Pingo.Robust.Proof.Many
open Finset Function Classical Common Common.Subgaussian Seeds.Proof Proof.Owner
open scoped ENNReal
variable {ι Q σ T Ω ρ τ α β : Type} {R : Q → Type}

lemma indep_eq_pi [Fintype ι] (p : ι → PMF α) : indep p = pi p := PMF.ext fun y => (indep_apply p y).trans (pi_apply p y).symm

/-! ## Rare events on a hidden tape -/

/-- One call on a hidden tape adds at most `c` to the chance of an event, if the rest of the run has chance at most `ε` on fitting states. -/
def Rare (h : (x : Q) → Ω → ρ → R x × ρ) (Fit : ρ → PMF Ω → Prop) (x : Q) (r : ρ) (μ : PMF Ω) (c : ℝ≥0∞) : Prop :=
  ∀ (Φ : R x → ρ → Ω → ℝ≥0∞) (ε : ℝ≥0∞), (∀ a r' ω, Φ a r' ω ≤ 1) → (∀ a r' μ', Fit r' μ' → mean μ' (Φ a r') ≤ ε) →
    mean μ (fun ω => Φ (h x ω r).1 (h x ω r).2 ω) ≤ c + ε

section Rare
variable {h : (x : Q) → Ω → ρ → R x × ρ} {Fit : ρ → PMF Ω → Prop} {x : Q} {r : ρ} {μ : PMF Ω} {c : ℝ≥0∞}

lemma Rare.mono {c' : ℝ≥0∞} (s : Rare h Fit x r μ c) (e : c ≤ c') : Rare h Fit x r μ c' :=
  fun Φ ε o H => (s Φ ε o H).trans (add_le_add_left e _)

/-- The host gives one answer, off an event of chance at most `c`. -/
lemma Rare.of_bad {a : R x} {r' : ρ} (bad : Ω → Prop) (hb : mean μ (fun ω => ind (bad ω)) ≤ c)
    (e : ∀ ω ∈ μ.support, ¬ bad ω → h x ω r = (a, r')) (f : Fit r' μ) : Rare h Fit x r μ c := fun Φ ε o H =>
  (mean_le_add_bad _ (fun _ => o ..) fun ω hω b => by rw [e ω hω b]).trans ((add_le_add (H a r' μ f) hb).trans_eq (add_comm ..))

/-- An event that no fitting state meets has at most the chance that the calls add. -/
theorem rare_run {p q : Q → Bool} {δ γ : ℝ≥0∞} (step : ∀ x r μ, Fit r μ → Rare h Fit x r μ ((p x).toNat * δ + (q x).toNat * γ))
    (bad : ρ → Prop) (fine : ∀ r μ, Fit r μ → ¬ bad r) (A : Prog Q R α) :
    ∀ n m : ℕ, Law.Calls p A n → Law.Calls q A m → ∀ r μ, Fit r μ →
      mean μ (fun ω => mean (lawWith (fun x r => .pure (h x ω r)) A r) fun z => ind (bad z.2)) ≤ n * δ + m * γ := by
  induction A with
  | ret a =>
    intro n m _ _ r μ f
    simp [lawWith, fine r μ f]
  | draw l k ih =>
    intro n m hn hm r μ f
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b n m (hn b hb) (hm b hb) r μ f
  | ask x k ih =>
    intro n m hn hm r μ f
    simp only [lawWith, PMF.pure_bind]
    refine (step x r μ f (fun a r ω => mean (lawWith (fun x r => .pure (h x ω r)) (k a) r) fun z => ind (bad z.2))
      ((n - (p x).toNat : ℕ) * δ + (m - (q x).toNat : ℕ) * γ) (fun _ _ _ => mean_ind_le_one _ _)
      fun a r' μ' f' => ih a _ _ (hn.2 a) (hm.2 a) r' μ' f').trans (le_of_eq ?_)
    rw [add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' hn.1,
      Nat.add_sub_cancel' hm.1]
end Rare

/-! ## One tape for each name -/

/-- Hosts that read tapes, side by side. -/
def tapes (h : ι → (x : Q) → Ω → ρ → R x × ρ) (x : ι × Q) (ω : ι → Ω) (r : ι → ρ) : R x.2 × (ι → ρ) :=
  ((h x.1 x.2 (ω x.1) (r x.1)).1, update r x.1 (h x.1 x.2 (ω x.1) (r x.1)).2)

variable [Fintype ι] {h : ι → (x : Q) → Ω → ρ → R x × ρ} {l : ι → PMF Ω} {i : ι} {x : Q} {r : ι → ρ} {c : ℝ≥0∞}

/-- The tapes are independent, and each fits the state of its host. -/
def Each (Fit : ι → ρ → PMF Ω → Prop) (r : ι → ρ) (μ : PMF (ι → Ω)) : Prop := ∃ l : ι → PMF Ω, μ = pi l ∧ ∀ i, Fit i (r i) (l i)

/-- The tape of one name may be drawn first. -/
lemma bind_first (l : ι → PMF Ω) (i : ι) (ν : PMF Ω) (Φ : (ι → Ω) → PMF β) :
    (pi (update l i ν)).bind Φ = ν.bind fun a => (pi l).bind fun ω => Φ (update ω i a) := by
  simp only [pi_update, PMF.bind_bind, PMF.bind_map, comp_def]

lemma mean_first (l : ι → PMF Ω) (i : ι) (ν : PMF Ω) (Φ : (ι → Ω) → ℝ≥0∞) :
    mean (pi (update l i ν)) Φ = mean ν fun a => mean (pi l) fun ω => Φ (update ω i a) := by
  simp only [pi_update, mean_bind, mean_map]

/-- **A rare event, side by side.** A call costs what it costs at the host that it names. -/
theorem Rare.side {Fit : ι → ρ → PMF Ω → Prop} (f : ∀ i, Fit i (r i) (l i)) (s : Rare (h i) (Fit i) x (r i) (l i) c) :
    Rare (R := fun x : ι × Q => R x.2) (tapes h) (Each Fit) (i, x) r (pi l) c := by
  intro Φ ε o H
  refine le_of_eq_of_le ?_ (s (fun a r' z => mean (pi l) fun ω => Φ a (update r i r') (update ω i z)) ε
    (fun _ _ _ => mean_le _ fun _ _ => o ..) fun a r' μ' f' => ?_)
  · conv_lhs => rw [← update_eq_self i l, mean_first]
    simp only [tapes, update_self]
  · rw [← mean_first]
    refine H _ _ _ ⟨_, rfl, fun j => ?_⟩
    by_cases e : j = i
    · subst e; simpa only [update_self] using f'
    · simpa only [update_of_ne e] using f j

/-- **A simulator, side by side.** A call costs what it costs at the two hosts that it names. -/
theorem step_side {h' : ι → (x : Q) → τ → PMF (R x × τ)} {Fit : ι → ρ → τ → PMF Ω → Prop} {t : ι → τ} (start : ι → PMF τ)
    (f : ∀ i, Fit i (r i) (t i) (l i)) (s : Step (h i) (h' i) (Fit i) β x (r i) (t i) (l i) c) :
    Step (R := fun x : ι × Q => R x.2) (tapes h) (sideBySide start h').answer
      (fun r t => Each (fun i (u : ρ × τ) => Fit i u.1 u.2) fun i => (r i, t i)) β (i, x) r t (pi l) c := by
  intro Φ Ψ ε H
  refine le_of_eq_of_le ?_ (s (fun a r' z => (pi l).bind fun ω => Φ a (update r i r') (update ω i z))
    (fun a t' => Ψ a (update t i t')) ε fun a r' t' μ' f' => ?_)
  · congr 1
    · conv_lhs => rw [← update_eq_self i l, bind_first]
      simp only [tapes, update_self]
    · exact PMF.bind_map ..
  · rw [← bind_first]
    refine H _ _ _ _ ⟨_, rfl, fun j => ?_⟩
    by_cases e : j = i
    · subst e; simpa only [update_self] using f'
    · simpa only [update_of_ne e] using f j

lemma side_start {start : ι → PMF σ} (answer : ι → (x : Q) → σ → PMF (R x × σ)) {ν : PMF T} {f : T → σ} (hs : ∀ i, start i = ν.map f) :
    (sideBySide start answer).start = (Subgaussian.pi fun _ => ν).map fun t i => f (t i) :=
  (indep_eq_pi _).trans (funext hs ▸ pi_map (fun _ => ν) fun _ => f)

lemma side_pure {start : ι → PMF σ} (answer : ι → (x : Q) → σ → PMF (R x × σ)) {s : ι → σ} (hs : ∀ i, start i = .pure (s i))
    (A : Prog (ι × Q) (fun x => R x.2) α) : (sideBySide start answer).law A = (lawWith (sideBySide start answer).answer A s).map Prod.fst :=
  (congrArg (PMF.bind · _) ((indep_eq_pi start).trans (funext hs ▸ pi_pure s))).trans (PMF.pure_bind ..)

/-- Hosts that keep a string `t` in their state and read it through `view` alone run on the views. The strings of all names have the joint distribution `ν`. -/
lemma tapes_run {answer : ι → (x : Q) → σ → PMF (R x × σ)} (start : ι → PMF σ) (ν : PMF (ι → T)) (put : T → ρ → σ) (view : ι → T → Ω) (r₀ : ρ)
    (ha : ∀ i x t r, answer i x (put t r) = .pure ((h i x (view i t) r).1, put t (h i x (view i t) r).2))
    (A : Prog (ι × Q) (fun x => R x.2) α) (out : α × (ι → σ) → β) (out' : α → (ι → ρ) → β)
    (ho : ∀ a (t : ι → T) r, out (a, fun i => put (t i) (r i)) = out' a r) :
    ((ν.map fun t i => put (t i) r₀).bind fun u => (lawWith (sideBySide start answer).answer A u).map out) =
      (ν.map fun t i => view i (t i)).bind fun ω =>
        (lawWith (fun x r => .pure (tapes h x ω r)) A fun _ => r₀).map fun z => out' z.1 z.2 := by
  rw [PMF.bind_map, PMF.bind_map]
  congr 1
  funext t
  refine (congrArg (PMF.map _) (lawWith_abs (h := fun x r => .pure (tapes h x (fun i => view i (t i)) r))
    (h' := (sideBySide start answer).answer) (fun r i => put (t i) (r i)) (fun x s => ?_) A fun _ => r₀).symm).trans ?_
  · simp only [sideBySide, ha, PMF.pure_map, tapes]
    congr 2
    funext j
    by_cases e : j = x.1
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
  · simp only [PMF.map_comp, comp_def, ho]

end Pingo.Robust.Proof.Many
