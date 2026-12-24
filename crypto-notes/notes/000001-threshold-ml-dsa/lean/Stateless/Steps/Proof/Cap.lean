import Stateless.Steps.Statement.Game
import Common.Tools.Law
import Common.Tools.Mean
/-! # Conditions on the run, compared

Each event of the real game reads one `Outcome`, so a union bound passes from one condition on the run to another. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Nunatak (NoncePiece)
open Stateless.Sessions (Index Item Session TagKey Pieces label keyTags IsSignature settledCount)
open scoped ENNReal
variable {P : Setup}

set_option synthInstance.maxSize 2048 in
/-- The outcome of a run. -/
def outcome (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger P) :
    (World.plain H expandA).Prog Outcome := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s; let pk := PK.of a t
  let (n, held, x) ← sample (B.first (a, t))
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  let ((m, σ), z) ← aside (Own.law P) ((B.rest x fun W => keyTags (κ J W) (key W)).serve
    (host H a.2 pk J (Hook.real H a.2 pk t J held key F κ)) ⟨∅, ∅, ∅⟩)
  pure
    { valid := ← accepts (World.plain H expandA).hash 55 pk m σ
      new := ¬ z.Approved (label (muOf H pk m)) ∨ m ∉ z.asked ∨ ¬ IsSignature H a.2 s J F (muOf H pk m) σ
      count := settledCount H a.2 pk s F ⟨z.started, ∅, ∅⟩
      labels := ((fun S : Session => S.label H pk) '' z.started).ncard
      reach := reachCount H a.2 pk s F z.started }

set_option maxRecDepth 100000 in
/-- One label has `2^20` attempts. -/
theorem count_le_labels (H : Bytes → Out) (A : Mat) (pk : PK) (s : Pair) (F : Pieces) (T : Set Session) :
    settledCount H A pk s F ⟨T, ∅, ∅⟩ ≤ 2 ^ 20 * ((fun S : Session => S.label H pk) '' T).ncard := by
  have e : 2 ^ 20 * ((fun S : Session => S.label H pk) '' T).ncard =
      (((fun S : Session => S.label H pk) '' T) ×ˢ (Set.univ : Set Item)).ncard := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, show Fintype.card Item = 2 ^ 20 by simp, mul_comm]
  rw [e]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
  obtain ⟨S, hS, hl, -⟩ := hx
  exact ⟨⟨S, hS, hl⟩, Set.mem_univ _⟩

section
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger P)

theorem gameOn_eq (ev : Outcome → Prop) : gameOn ev H expandA J B = ev <$> outcome H expandA J B := by
  unfold gameOn outcome
  simp only [map_bind, map_pure]

theorem gameOn_capped (ev : Outcome → Prop) :
    gameOn ev H expandA J B = gameOn (fun o => ev o ∧ o.count ≤ 2 ^ 20 * o.labels) H expandA J B := by
  unfold gameOn
  simp only [count_le_labels, and_true]

theorem law_gameOn (ev : Outcome → Prop) : (World.plain H expandA).env.law (gameOn ev H expandA J B) True =
    mean ((World.plain H expandA).env.law (outcome H expandA J B)) fun r => ind (ev r) := by
  rw [gameOn_eq, Env.law_map, ← mean_ind_true, mean_map]

/-- The union bound on events of a run. -/
theorem gameOn_union {e e₁ e₂ : Outcome → Prop} (h : ∀ o, e o → e₁ o ∨ e₂ o) :
    (World.plain H expandA).Pr (gameOn e H expandA J B) ≤
      (World.plain H expandA).Pr (gameOn e₁ H expandA J B) + (World.plain H expandA).Pr (gameOn e₂ H expandA J B) := by
  show ((World.plain H expandA).env.law (gameOn e H expandA J B) True).toReal ≤
    ((World.plain H expandA).env.law (gameOn e₁ H expandA J B) True).toReal +
      ((World.plain H expandA).env.law (gameOn e₂ H expandA J B) True).toReal
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  rw [law_gameOn, law_gameOn, law_gameOn, ← mean_add]
  exact mean_mono _ fun r _ => (ind_mono (h r)).trans (ind_or_le _ _)

theorem gameOn_mono {e e' : Outcome → Prop} (h : ∀ o, e o → e' o) :
    (World.plain H expandA).Pr (gameOn e H expandA J B) ≤ (World.plain H expandA).Pr (gameOn e' H expandA J B) := by
  show ((World.plain H expandA).env.law (gameOn e H expandA J B) True).toReal ≤
    ((World.plain H expandA).env.law (gameOn e' H expandA J B) True).toReal
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_gameOn, law_gameOn]
  exact mean_mono _ fun r _ => ind_mono (h r)
end

theorem uniqueTail65_of (h : Unique65) : UniqueTail65 := by
  intro P H expandA J N c n L B hB hL
  have h1 := h P H expandA J N c n L B hB hL
  have h2 := gameOn_union H expandA J B (e := fun o => o.valid ∧ o.new) (e₁ := fun o => o.valid ∧ o.new ∧ o.count ≤ N)
    (e₂ := fun o => N < o.count) fun o ho => (le_or_gt o.count N).imp (fun hc => ⟨ho.1, ho.2, hc⟩) id
  unfold game at h1
  unfold uncapped
  linarith

theorem uniqueReach65_of (h : Unique65) (hr : StaysInReach) : UniqueReach65 := by
  intro P H expandA J N c n L B hB hL
  have h1 := h P H expandA J N c n L B hB hL
  have h2 := hr P H expandA J c n B hB
  have h3 := gameOn_union H expandA J B (e := fun o => o.valid ∧ o.new ∧ o.reach ≤ N)
    (e₁ := fun o => o.valid ∧ o.new ∧ o.count ≤ N) (e₂ := fun o => o.reach < o.count)
    fun o ho => (le_or_gt o.count o.reach).imp (fun hc => ⟨ho.1, ho.2.1, hc.trans ho.2.2⟩) id
  unfold game at h1
  linarith

theorem uniqueLabels65_of (h : Unique65) : UniqueLabels65 := by
  intro P H expandA J m c n L B hB hL
  refine le_trans ?_ (h P H expandA J (2 ^ 20 * m) c n L B hB hL)
  rw [gameOn_capped]
  exact gameOn_mono H expandA J B fun o ho => ⟨ho.1.1, ho.1.2.1, ho.2.trans (Nat.mul_le_mul_left _ ho.1.2.2)⟩
end Stateless.Steps
