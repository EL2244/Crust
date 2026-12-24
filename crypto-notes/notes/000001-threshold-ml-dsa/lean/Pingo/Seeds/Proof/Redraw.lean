import Pingo.Seeds.Statement.Sharing
import Common.Tools.StatDistBind
import Common.Tools.Law

/-! # Cells that may be drawn again

A host reads a hidden tape. Given all that a program has seen, some cells of the tape may be drawn again along a direction
that keeps what was seen. A linear form that moves along such a direction is then as close to uniform as the cell is,
and the other directions can be bent so that they keep the new value too. -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds
open scoped ENNReal

lemma bind_congr_support {β γ : Type} (p : PMF β) {f g : β → PMF γ} (h : ∀ b ∈ p.support, f b = g b) :
    p.bind f = p.bind g := ext_mean fun φ => by
  rw [mean_bind, mean_bind]
  exact mean_congr p fun b hb => by rw [h b hb]

section Run
variable {Q Ω ρ τ α β : Type} {R : Q → Type}

/-- One call, with any rest of the run that is within `ε` on fitting states. -/
def Step (h : (x : Q) → Ω → ρ → R x × ρ) (h' : (x : Q) → τ → PMF (R x × τ)) (Fit : ρ → τ → PMF Ω → Prop) (β : Type)
    (x : Q) (r : ρ) (t : τ) (μ : PMF Ω) (c : ℝ≥0∞) : Prop :=
  ∀ (Φ : R x → ρ → Ω → PMF β) (Ψ : R x → τ → PMF β) (ε : ℝ≥0∞),
    (∀ a r' t' μ', Fit r' t' μ' → excess (μ'.bind (Φ a r')) (Ψ a t') ≤ ε) →
    excess (μ.bind fun ω => Φ (h x ω r).1 (h x ω r).2 ω) ((h' x t).bind fun u => Ψ u.1 u.2) ≤ c + ε

variable {h : (x : Q) → Ω → ρ → R x × ρ} {h' : (x : Q) → τ → PMF (R x × τ)} {Fit : ρ → τ → PMF Ω → Prop}

theorem excess_run {p q : Q → Bool} {δ γ : ℝ≥0∞}
    (step : ∀ x r t μ, Fit r t μ → Step h h' Fit β x r t μ ((p x).toNat * δ + (q x).toNat * γ))
    (out : α → ρ → β) (out' : α → τ → β) (hout : ∀ a r t μ, Fit r t μ → out a r = out' a t) (A : Prog Q R α) :
    ∀ n m : ℕ, Law.Calls p A n → Law.Calls q A m → ∀ r t μ, Fit r t μ →
      excess (μ.bind fun ω => (lawWith (fun x r => .pure (h x ω r)) A r).map fun u => out u.1 u.2)
        ((lawWith h' A t).map fun u => out' u.1 u.2) ≤ n * δ + m * γ := by
  induction A with
  | ret a =>
    intro n m _ _ r t μ f
    simp only [lawWith, PMF.pure_map, PMF.bind_const, hout a r t μ f, excess_self, zero_le]
  | draw l k ih =>
    intro n m hn hm r t μ f
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm]
    exact (excess_bind_right _ _ _).trans (mean_le _ fun b hb => ih b n m (hn b hb) (hm b hb) r t μ f)
  | ask x k ih =>
    intro n m hn hm r t μ f
    simp only [lawWith, PMF.map_bind, PMF.pure_bind]
    refine (step x r t μ f (fun a r ω => (lawWith (fun x r => .pure (h x ω r)) (k a) r).map fun u => out u.1 u.2)
      (fun a t => (lawWith h' (k a) t).map fun u => out' u.1 u.2)
      ((n - (p x).toNat : ℕ) * δ + (m - (q x).toNat : ℕ) * γ)
      fun a r' t' μ' f' => ih a _ _ (hn.2 a) (hm.2 a) r' t' μ' f').trans (le_of_eq ?_)
    rw [add_add_add_comm, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' hn.1,
      Nat.add_sub_cancel' hm.1]

variable {x : Q} {r : ρ} {t : τ} {μ : PMF Ω} {c : ℝ≥0∞}

lemma Step.mono {c' : ℝ≥0∞} (s : Step h h' Fit β x r t μ c) (e : c ≤ c') : Step h h' Fit β x r t μ c' :=
  fun Φ Ψ ε H => (s Φ Ψ ε H).trans (add_le_add_left e _)

/-- Both hosts give one answer, off an event of chance at most `c`. -/
lemma Step.of_bad {a : R x} {r' : ρ} {t' : τ} (bad : Ω → Prop) (hb : mean μ (fun ω => ind (bad ω)) ≤ c)
    (e : ∀ ω ∈ μ.support, ¬ bad ω → h x ω r = (a, r')) (e' : h' x t = .pure (a, t')) (f : Fit r' t' μ) :
    Step h h' Fit β x r t μ c := by
  intro Φ Ψ ε H
  rw [e', PMF.pure_bind]
  refine (excess_triangle _ (μ.bind (Φ a r')) _).trans (add_le_add ?_ (H a r' t' μ f))
  refine (excess_bind_of_bad μ {ω | bad ω} fun ω hω b => by rw [e ω hω b]).trans ?_
  rwa [← mean_ind]

/-- Both hosts give one answer. -/
lemma Step.same {a : R x} {r' : ρ} {t' : τ} (e : ∀ ω ∈ μ.support, h x ω r = (a, r')) (e' : h' x t = .pure (a, t'))
    (f : Fit r' t' μ) : Step h h' Fit β x r t μ c :=
  Step.of_bad (fun _ => False) (by simp) (fun ω hω _ => e ω hω) e' f

/-- The answer is read from a value `obs ω` whose joint distribution with the tape is within `c` of a draw from `l` followed by
a tape from `next`. -/
lemma Step.fresh {Y : Type} (obs : Ω → Y) (l : PMF Y) (next : Y → PMF Ω) (a : Y → R x) (r' : Y → ρ) (t' : Y → τ)
    (near : ∀ Φ : Y → Ω → PMF β, excess (μ.bind fun ω => Φ (obs ω) ω) (l.bind fun y => (next y).bind (Φ y)) ≤ c)
    (e : ∀ ω ∈ μ.support, h x ω r = (a (obs ω), r' (obs ω))) (e' : h' x t = l.map fun y => (a y, t' y))
    (f : ∀ y, Fit (r' y) (t' y) (next y)) : Step h h' Fit β x r t μ c := by
  intro Φ Ψ ε H
  rw [e', PMF.bind_map, bind_congr_support μ (g := fun ω => Φ (a (obs ω)) (r' (obs ω)) ω) fun ω hω => by rw [e ω hω]]
  refine (excess_triangle _ _ _).trans (add_le_add (near fun y => Φ (a y) (r' y)) ?_)
  exact (excess_bind_right _ _ _).trans (mean_le _ fun y _ => H _ _ _ _ (f y))

/-- A tape that lies in the state of the host may stand outside it. -/
lemma law_tape (ω : Ω) (A : Prog Q R α) (r : ρ) :
    (lawWith (σ := Ω × ρ) (fun x u => .pure ((h x u.1 u.2).1, u.1, (h x u.1 u.2).2)) A (ω, r)).map Prod.fst =
      (lawWith (fun x r => .pure (h x ω r)) A r).map fun u => u.1 := by
  rw [← lawWith_abs (h := fun x r => .pure (h x ω r)) (fun r => (ω, r)) (fun x s => PMF.pure_map _ _) A r, PMF.map_comp]
  rfl

lemma calls_false (A : Prog Q R α) : Law.Calls (fun _ => false) A 0 := by
  induction A with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩
end Run

lemma eq_of_excess {β : Type} {p p' : PMF β} (h : excess p p' ≤ 0) : p = p' :=
  statDist_eq_zero.1 (by rw [statDist_eq_excess, le_zero_iff.1 h]; rfl)

section Cells
variable {I F α : Type} [Field F]

/-- The distribution `μ` of the tape is kept when the cell `c` is drawn again from `ν`, along the direction `d`. -/
def Redraw (ν : PMF F) (μ : PMF (I → F)) (c : I) (d : I → F) : Prop :=
  (μ.bind fun ω => ν.map fun a => ω + (a - ω c) • d) = μ

lemma add_single [DecidableEq I] (ω : I → F) (c : I) (a : F) : ω + (a - ω c) • Pi.single c (1 : F) = update ω c a := by
  funext i
  by_cases e : i = c
  · subst e; simp
  · simp [e]

lemma unif_update {I B : Type} [DecidableEq I] [Fintype I] [Fintype B] [Nonempty B] (c : I) :
    ((unif (I → B)).bind fun s => (unif B).map fun b => update s c b) = unif (I → B) := by
  let e : (I → B) × B ≃ (I → B) × B := Function.Involutive.toPerm (fun u => (update u.1 c u.2, u.1 c)) fun u => by simp
  refine ext_mean fun g => ?_
  have := mean_unif_equiv e fun u => g u.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  simp only [mean_bind, mean_map]
  exact this

lemma redraw_start [DecidableEq I] [Fintype I] {B : Type} [Fintype B] [Nonempty B] (fe : B → F) (c : I) :
    Redraw (piece fe) ((unif (I → B)).map (fe ∘ ·)) c (Pi.single c 1) := by
  unfold Redraw
  conv_rhs => rw [← unif_update c, PMF.map_bind]
  rw [PMF.bind_map]
  congr 1
  funext s
  simp only [Function.comp_apply, add_single, piece, PMF.map_comp]
  congr 1
  funext b
  exact (comp_update fe s c b).symm

variable {ν : PMF F} {μ : PMF (I → F)} {c c₀ : I} {d d₀ : I → F}

/-- The tape moved along `d₀` so that the form `b + ℓ` takes the value `a`. -/
def move (ℓ : (I → F) →ₗ[F] F) (d₀ : I → F) (b a : F) (ω : I → F) : I → F := ω + ((a - (b + ℓ ω)) / ℓ d₀) • d₀

lemma move_value {ℓ : (I → F) →ₗ[F] F} (h : ℓ d₀ ≠ 0) (b a : F) (ω : I → F) : b + ℓ (move ℓ d₀ b a ω) = a := by
  rw [move, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  ring

/-- The direction `d`, bent along `d₀` so that it keeps the form `ℓ`. -/
def bend (ℓ : (I → F) →ₗ[F] F) (d₀ d : I → F) : I → F := d - (ℓ d / ℓ d₀) • d₀

lemma bend_value {ℓ : (I → F) →ₗ[F] F} (h : ℓ d₀ ≠ 0) (d : I → F) : ℓ (bend ℓ d₀ d) = 0 := by
  rw [bend, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

lemma bend_of_zero {ℓ : (I → F) →ₗ[F] F} (h : ℓ d = 0) : bend ℓ d₀ d = d := by
  rw [bend, h, zero_div, zero_smul, sub_zero]

lemma bend_apply {ℓ : (I → F) →ₗ[F] F} {i : I} (h : d₀ i = 0) : bend ℓ d₀ d i = d i := by simp [bend, h]

lemma bend_keeps {ℓ ℓ' : (I → F) →ₗ[F] F} (h : ℓ' d = 0) (h₀ : ℓ' d₀ = 0) : ℓ' (bend ℓ d₀ d) = 0 := by
  rw [bend, map_sub, map_smul, h, h₀, smul_zero, sub_zero]

lemma move_keeps {ℓ ℓ' : (I → F) →ₗ[F] F} (h₀ : ℓ' d₀ = 0) (b a : F) (ω : I → F) : ℓ' (move ℓ d₀ b a ω) = ℓ' ω := by
  rw [move, map_add, map_smul, h₀, smul_zero, add_zero]

lemma Redraw.fresh [Fintype F] (h : Redraw ν μ c₀ d₀) {ℓ : (I → F) →ₗ[F] F} (hℓ : ℓ d₀ ≠ 0) (b : F)
    (Φ : F → (I → F) → PMF α) :
    excess (μ.bind fun ω => Φ (b + ℓ ω) ω) ((unif F).bind fun a => (μ.map (move ℓ d₀ b a)).bind (Φ a)) ≤
      excess ν (unif F) := by
  have left : (μ.bind fun ω => Φ (b + ℓ ω) ω) =
      ν.bind fun a => μ.bind fun ω => Φ (b + ℓ (ω + (a - ω c₀) • d₀)) (ω + (a - ω c₀) • d₀) := by
    conv_lhs => rw [← h, PMF.bind_bind]
    rw [PMF.bind_comm]
    simp only [PMF.bind_map, Function.comp_def]
  have right : ((unif F).bind fun a => (μ.map (move ℓ d₀ b a)).bind (Φ a)) =
      (unif F).bind fun a => μ.bind fun ω => Φ (b + ℓ (ω + (a - ω c₀) • d₀)) (ω + (a - ω c₀) • d₀) := by
    simp only [PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm, PMF.bind_comm (unif F)]
    congr 1
    funext ω
    let e : F ≃ F := ((Equiv.subRight (ω c₀)).trans (Equiv.mulRight₀ _ hℓ)).trans (Equiv.addLeft (b + ℓ ω))
    conv_lhs => rw [← unif_map_equiv e, PMF.bind_map]
    congr 1
    funext a
    simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.subRight_apply, Equiv.mulRight₀_apply, Equiv.coe_addLeft,
      move, add_sub_cancel_left, mul_div_cancel_right₀ _ hℓ, map_add, map_smul, smul_eq_mul, ← add_assoc]
  rw [left, right]
  exact excess_bind_left _ _ _

lemma Redraw.keep (h : Redraw ν μ c d) (h₀ : d₀ c = 0) (ℓ : (I → F) →ₗ[F] F) (b a : F) :
    Redraw ν (μ.map (move ℓ d₀ b a)) c (bend ℓ d₀ d) := by
  unfold Redraw
  conv_rhs => rw [← h, PMF.map_bind]
  rw [PMF.bind_map]
  congr 1
  funext ω
  simp only [Function.comp_apply, PMF.map_comp]
  congr 1
  funext z
  funext i
  simp only [Function.comp_apply, move, bend, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h₀, smul_eq_mul, map_add, map_smul]
  ring

lemma Redraw.guess (h : Redraw ν μ c₀ d₀) {ℓ : (I → F) →ₗ[F] F} (hℓ : ℓ d₀ = 1) {γ : ℝ≥0∞} (hν : ∀ x, ν x ≤ γ) (b x : F) :
    mean μ (fun ω => ind (b + ℓ ω = x)) ≤ γ := by
  rw [← h, mean_bind]
  refine mean_le _ fun ω _ => ?_
  rw [mean_map]
  refine le_trans (mean_ind_mono _ fun a _ e => ?_) ((mean_ind_eq ν (x - b - ℓ ω + ω c₀)).le.trans (hν _))
  rw [map_add, map_smul, hℓ, smul_eq_mul] at e
  linear_combination e

lemma Redraw.reveal [DecidableEq I] (h : Redraw ν μ c (Pi.single c 1)) (Φ : F → (I → F) → PMF α) :
    (μ.bind fun ω => Φ (ω c) ω) = ν.bind fun a => (μ.map (update · c a)).bind (Φ a) := by
  conv_lhs => rw [← h, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, add_single, update_self]
  exact PMF.bind_comm _ _ _

lemma Redraw.revealed [DecidableEq I] (h : Redraw ν μ c (Pi.single c 1)) (e : c ≠ c₀) (a : F) :
    Redraw ν (μ.map (update · c₀ a)) c (Pi.single c 1) := by
  unfold Redraw
  conv_rhs => rw [← h, PMF.map_bind]
  rw [PMF.bind_map]
  congr 1
  funext ω
  simp only [Function.comp_apply, PMF.map_comp, add_single]
  congr 1
  funext z
  exact (update_comm e _ _ _).symm
end Cells

end Pingo.Seeds.Proof
