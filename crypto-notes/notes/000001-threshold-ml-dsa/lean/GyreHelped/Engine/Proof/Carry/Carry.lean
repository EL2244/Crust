import GyreHelped.Engine.Proof.Carry.Sum
import Gyre.Engine.Proof.Carry
/-! # Carrying one cell from the game to the middle game

For a final state `π` of the game, suppose that a bijection `Θ` of the middle game's draws links the game's table `(Θ x).1` to
the draws `x` (`Linked`), that under the link each move of the game, with the hand-off's streams shifted by a value that the link
fixes, answers as the middle game does while the game can still end in `π` (the step), that the start is linked (`Beside`), and
that a win in `π` is a win of the middle game. Then `Carries` holds for `π`. The step and the link are the subject of other files;
this one only joins them, as in the proof of Gyre's engine. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {p : Setup} {L : Layer.LockField}

/-! ## The game with shifted streams -/

/-- The answers of the private oracles, each hand-off stream moved by `sh` and the others kept. -/
def shiftReply (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) : (z : Oracle p L) → z.Reply ≃ z.Reply
  | .stream lab g a j => Equiv.addRight (sh lab g a j)
  | .coin _ => Equiv.refl _
  | .g _ => Equiv.refl _
  | .pad1 _ => Equiv.refl _
  | .pad2 _ => Equiv.refl _
  | .pad3 _ => Equiv.refl _
theorem shiftReply_law (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (z : Oracle p L) :
    (Oracle.law z).map (shiftReply sh z) = Oracle.law z := by
  cases z <;> simp only [shiftReply, Oracle.law, Equiv.coe_refl, PMF.map_id]
  exact unif_map_equiv _

section Host
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The game's host with the hand-off's streams shifted by `sh`. -/
def hostReal (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (ω : Table p L) (mv : Move p L) (s : State p L) :
    Act p L Empty (fun _ => Unit) (mv.Reply × State p L) :=
  (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω mv s).via fun
    | .inl e => e.elim
    | .inr z => shiftReply sh z <$> call (R := Two (fun _ : Empty => Unit) Oracle.Reply) (.inr z)
/-- Shifting the streams leaves the game's law alone. -/
theorem law_real_shift (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (𝒜 : Adversary p L) (ω : Table p L) :
    Env.closed.law (real H expandA sl 𝒜 ω) =
      Env.closed.law (aside Oracle.law (𝒜.serve (hostReal H expandA sl sh ω) State.empty)) := by
  refine (Gyre.Engine.law_aside_via _ (shiftReply sh) (shiftReply_law sh) (fun
    | .inl e => e.elim
    | .inr z => shiftReply sh z <$> call (R := Two (fun _ : Empty => Unit) Oracle.Reply) (.inr z))
    (fun _ => rfl) _).trans ?_
  rw [via_serve]
  rfl
/-- Each result of a move of the shifted host is a state that one move of the game reaches. -/
theorem hostReal_next (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (ω : Table p L) (mv : Move p L)
    (s : State p L) : Leaves (fun y => Next H expandA sl ω s y.2) (hostReal H expandA sl sh ω mv s) :=
  Gyre.Engine.leaves_via _ (Gyre.Engine.leaves_mono (fun y h => ⟨mv, y.1, h⟩) (Gyre.Engine.leaves_self _))
end Host

/-- Each state at the end of a run of the game is reachable. -/
theorem real_reached (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (𝒜 : Adversary p L) (ω : Table p L) :
    ∀ y ∈ (Env.closed.law (real H expandA sl 𝒜 ω)).support, Reached H expandA sl ω y.2 := by
  intro y hy
  rw [real, Gyre.Engine.law_aside, PMF.mem_support_map_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  refine lawWith_serve_inv (Inv := fun (s : State p L) _ => Reached H expandA sl ω s) (fun x s t hs r hr => ?_) 𝒜
    Relation.ReflTransGen.refl r hr
  exact hs.tail ⟨x, r.1.1, fun hl => lawWith_leaves hl t r hr rfl⟩

/-! ## The join -/

/-- **Carrying a cell**, from a link, a shift, a relation of states and the facts about them. For each cell `π`:
`hT` a bijection of the draws whose table is linked to its draws; `hS` while the game can still end in `π`, each move of the game
with shifted streams and of the middle game are twins that keep the relation; `h0` the start is related; `hE` a win that ends in
`π` is a win of the middle game with its state at `π`. -/
theorem carries_of
    (Linked : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (g n : ℕ),
      State p L → Table p L → Draws p L n → Prop)
    (sh : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (g n : ℕ),
      State p L → Table p L → Draws p L n → Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N)
    (Beside : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (g n : ℕ),
      State p L → Table p L → Draws p L n → State p L → MidState p L → Prop)
    (Cell : ∀ (p : Setup) (L : Layer.LockField), State p L → Prop)
    (hCell : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) H expandA (𝒜 : Adversary p L) (ω : Table p L), p.Ok →
      ∀ y ∈ (Env.closed.law (real H expandA sl 𝒜 ω)).support, Cell p L y.2)
    (hT : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) H expandA (g n : ℕ) (π : State p L), p.Ok →
      L.ℓ * sl.d ≤ 3124 → (∃ ω, Reached H expandA sl ω π ∧ ∃ b, WonAt H expandA sl g n ω (b, π)) → Cell p L π →
      ∃ Θ : Draws p L n ≃ Draws p L n, ∀ x, Reached H expandA sl (Θ x).1 π → (∃ b, WonAt H expandA sl g n (Θ x).1 (b, π)) →
        Linked p L sl H expandA g n π (Θ x).1 x)
    (hS : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) H expandA (g n : ℕ) (π : State p L) ω x, p.Ok →
      Linked p L sl H expandA g n π ω x → ∀ mv s w, Reached H expandA sl ω s → Later H expandA sl ω s π →
      Beside p L sl H expandA g n π ω x s w →
      TwinD (fun y y' => Later H expandA sl ω y.2 π → y.1 = y'.1 ∧ Beside p L sl H expandA g n π ω x y.2 y'.2)
        (hostReal H expandA sl (sh p L sl H expandA g n π ω x) ω mv s)
        (midAnswer H expandA sl g n (x.2.1, expandA x.2.1) x.2.2.1.secret x.2.2.2.1 (fun k => toBareDraw (x.2.2.2.2 k)) x.1 mv w))
    (h0 : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) H expandA (g n : ℕ) (π : State p L) ω x, p.Ok →
      Linked p L sl H expandA g n π ω x → Beside p L sl H expandA g n π ω x State.empty MidState.start)
    (hE : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) H expandA (g n : ℕ) (π : State p L) ω x, p.Ok →
      Linked p L sl H expandA g n π ω x → ∀ b w, Reached H expandA sl ω π → WonAt H expandA sl g n ω (b, π) →
      Beside p L sl H expandA g n π ω x π w → MidWon H expandA n x (b, w) ∧ w.1.s = π) :
    Carries := by
  intro p L sl H expandA 𝒜 g n Qc QG Qb Rk π hp hld hb
  by_cases hw : (∃ ω, Reached H expandA sl ω π ∧ ∃ b, WonAt H expandA sl g n ω (b, π)) ∧ Cell p L π
  swap
  · refine ⟨Equiv.refl _, fun x => le_trans (le_of_eq ?_) (Env.pr_nonneg _ _)⟩
    rw [closed_pr_map, (mean_ind_eq_zero _ _).2 ?_]
    · rfl
    rintro ⟨b, s⟩ hy ⟨hwon, rfl⟩
    exact hw ⟨⟨_, real_reached H expandA sl 𝒜 _ _ hy, b, hwon⟩, hCell p L sl H expandA 𝒜 _ hp _ hy⟩
  obtain ⟨Θ, hΘ⟩ := hT p L sl H expandA g n π hp hld hw.1 hw.2
  refine ⟨Θ, fun x => ?_⟩
  by_cases hx : Reached H expandA sl (Θ x).1 π ∧ ∃ b, WonAt H expandA sl g n (Θ x).1 (b, π)
  swap
  · refine le_trans (le_of_eq ?_) (Env.pr_nonneg _ _)
    rw [closed_pr_map, (mean_ind_eq_zero _ _).2 fun y hy (h : WonAt H expandA sl g n (Θ x).1 y ∧ y.2 = π) =>
      hx ⟨h.2 ▸ real_reached H expandA sl 𝒜 _ y hy, y.1, h.2 ▸ h.1⟩]
    rfl
  have hL := hΘ x hx.1 hx.2
  generalize (Θ x).1 = ω₁ at hL ⊢
  rw [closed_pr_map, law_real_shift H expandA sl (sh p L sl H expandA g n π ω₁ x), ← closed_pr_map]
  refine oneSidedD Oracle.law (hostReal H expandA sl (sh p L sl H expandA g n π ω₁ x) ω₁)
    (midAnswer H expandA sl g n (x.2.1, expandA x.2.1) x.2.2.1.secret x.2.2.2.1 (fun k => toBareDraw (x.2.2.2.2 k)) x.1)
    (fun s w => Reached H expandA sl ω₁ s ∧ Beside p L sl H expandA g n π ω₁ x s w)
    (fun s => Later H expandA sl ω₁ s π) _ _ ?_ ?_ ?_ 𝒜 _ _ ⟨.refl, h0 p L sl H expandA g n π ω₁ x hp hL⟩
  · intro mv s hs
    exact Gyre.Engine.leaves_mono (fun y hy h => hs (.head hy h)) (hostReal_next H expandA sl _ ω₁ mv s)
  · rintro mv s w hg ⟨hr, hbs⟩
    refine (hS p L sl H expandA g n π ω₁ x hp hL mv s w hr hg hbs).with_leaves
      (hostReal_next H expandA sl _ ω₁ mv s) fun a b hn hab ha => ?_
    exact ⟨(hab ha).1, hr.tail hn, (hab ha).2⟩
  · rintro b s ⟨hwon, rfl⟩
    refine ⟨.refl, fun w ⟨hr, hbs⟩ => hE p L sl H expandA g n _ ω₁ x hp hL b w hr hwon hbs⟩
end GyreHelped.Engine
