import Pingo.Witness.Signs.Follow
import Pingo.Witness.Signs.Counts
import Pingo.Game.Honest.Witness.Keyed

/-! # Pingo: the game with the engine reaches a signature -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest Game.Engine
open Pingo.Coin (Row rows)
variable {Γ : Family} (κ : Arith Γ) (J : Job Γ)

/-- The goal `Job.needs` in this game: the first signature is valid, `t₁` and the summed nonce of its block are not zero, and Combine gives nothing
on this block if the responses hold the nonces alone and the public vector is still taken off. -/
def needed : Goal (whole κ) (Report Γ) := fun r c => do
  let p := c.log.pub; let y := fun b => J.nonce b fun i => (c.state i).state
  pure ((← first κ J r c) ∧ p.key.pk.t1 ≠ 0 ∧ ∃ b u k x v, (b, .answered u k x v) ∈ r.tried ∧
    J.signature p b (.answered u k x v) = some (J.output p r) ∧ y b k ≠ 0 ∧
    J.signature p b (.answered u k x { v with sum := modq (y b k).1 }) = none)
variable {κ J}

section Tables
variable {Q : Type} {R : Q → Type} {ν : (x : Q) → PMF (R x)} {p : Prog Q R Prop}
theorem pos_iff : 0 < (Env.random ν).Pr p ↔ ∃ g : (x : Q) → R x, (∀ x, g x ∈ (ν x).support) ∧ Can (fix g) p () True () := by
  refine ⟨fun h => ?_, fun ⟨g, hg, c⟩ => ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (to_random hg (mem_fixed.2 c))) (PMF.apply_ne_top _ _)⟩
  obtain ⟨_, h₀, m⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff ..).2 (ENNReal.toReal_pos_iff.1 h).1.ne')
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₀
  obtain ⟨⟨_, T⟩, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have k : ∀ z v, T z = some v → v ∈ (ν z).support := (mem_lawWith.1 (show _ ∈ (lawWith (ro ν) p _).support from m')).keeps (I := fun T => ∀ z v, T z = some v → v ∈ (ν z).support)
    (fun x s r t i k => by
      rcases e : s x with _ | w
      · rw [ro_none ν e, PMF.mem_support_map_iff] at k
        obtain ⟨v, hv, q⟩ := k
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
        intro z w e
        by_cases a : z = x
        · subst a; rw [update_self] at e; exact Option.some.inj e ▸ hv
        · rw [update_of_ne a] at e; exact i z w e
      · rw [ro_some ν e, PMF.mem_support_pure_iff] at k
        exact (Prod.mk.inj k).2 ▸ i) nofun
  refine ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z => ?_, mem_fixed.1 (of_random m' fun z v e => by simp only [e, Option.getD_some])⟩
  dsimp only
  rcases e : T z with _ | v
  exacts [Set.Nonempty.some_mem _, k z v e]
end Tables

theorem can_left {α : Type} {g : (z : κ.Ora) → κ.Ans z} {p : Prog (Ora Γ) Ora.Ans α} {a} (c : Can (fix (left g)) p () a ()) :
    Can (fix g) (onOracles (Ans := fun _ : κ.Chain => Dig × κ.bare.Coins) p) () a () :=
  (follow_via (H' := fix g) (k := fun x => call (R := κ.Ans) (.inl x)) (S := fun _ _ => True) (u := ()) (fun _ _ _ _ _ _ _ k => ⟨(), can_call.2 k, trivial⟩) (Within.any p) c trivial).elim fun _ k => k.1
/-- **A goal that the printed network can reach with ideal coins is reached with the engine**, if it reads the report, the public values and
the states outside the engine. The two chances are not compared. -/
theorem reaches (h : κ.Runs J.L ∅) (win : Report Γ → Public Γ.X → (Party Γ → State Γ) → Prog (Ora Γ) Ora.Ans Prop)
    (pos : 0 < (Game.Engine.model (scheme Γ)).adv (rom Γ) ∅ (fun r c => win r.1 c.log.pub fun i => (r.2 i).getD (c.state i)) J.network) :
    0 < (Game.Engine.model (whole κ)).adv κ.rom ∅ (fun r c => onOracles (win r c.log.pub fun i => (c.state i).state)) (network κ J) := by
  obtain ⟨g₀, m, c⟩ := pos_iff.1 pos
  obtain ⟨r, _, c₁, c₂⟩ := can_bind.1 c
  obtain ⟨x, hx⟩ := off_nodes h.2.1
  let g : (z : κ.Ora) → κ.Ans z := Sum.rec g₀ fun _ => (J.dig, fun _ => x)
  obtain ⟨r', m', e₁, e₂, e₃⟩ := follows (g := g) h (fun _ _ => hx) (fun _ => rfl) (mem_fixed.2 c₁)
  refine pos_iff.2 ⟨g, fun z => ?_, can_bind.2 ⟨r', (), mem_fixed.1 m', can_left ?_⟩⟩
  · cases z
    exacts [m _, PMF.mem_support_uniformOfFintype _]
  · rw [e₁, e₂, funext e₃]; exact c₂
theorem needed_pos (h : κ.Runs J.L ∅) (pos : 0 < (static Γ).adv (rom Γ) ∅ J.needs J.network) :
    0 < (Game.Engine.model (whole κ)).adv κ.rom ∅ (needed κ J) (network κ J) ∧ 0 < (Game.Engine.model (whole κ)).adv κ.rom ∅ (first κ J) (network κ J) := by
  have a := reaches h (fun r p s => J.needs (r, fun _ => none) ⟨⟨p, []⟩, s, ⟨default, default, fun _ _ _ => False, fun _ _ _ => none⟩⟩) pos
  have e : needed κ J = fun r c => onOracles (J.needs (r, fun _ => none) ⟨⟨c.log.pub, []⟩, fun i => (c.state i).state,
      ⟨default, default, fun _ _ _ => False, fun _ _ _ => none⟩⟩) := by
    funext r c; simp only [needed, Job.needs, onOracles, via_bind, via_pure]; rfl
  rw [← e] at a
  refine ⟨a, ?_⟩
  obtain ⟨g, m, c⟩ := pos_iff.1 a
  obtain ⟨r, _, c₁, c₂⟩ := can_bind.1 c
  obtain ⟨v, _, c₃, c₄⟩ := can_bind.1 c₂
  exact pos_iff.2 ⟨g, m, can_bind.2 ⟨r, (), c₁, eq_true ((can_pure.1 c₄).1 ▸ trivial : _ ∧ _).1 ▸ c₃⟩⟩
end Pingo.Witness.Signs
