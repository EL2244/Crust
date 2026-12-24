import Refine.GlazeJoined.Statement.Calls
import Refine.GlazeJoined.Statement.Model
/-! # Three tests of a signer are those of the model Glaze/Joined, and what a tested proof binds -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Rust glaze_joined Classical
open _root_.Glaze.Game.Joined (lines before Bounded)

/-- **The window.** On a group at the row of a line, the sizes that the steps read are those of the line, the layout is that of 192 bits, and scores pass the test of Prove just if their sum lies in the model's window. -/
def Window : Prop := ∀ L ∈ lines, ∀ (g : keys.Group) A Φ, Names L g.row → let Γ := setting g A Φ
  (Γ.T, Γ.n, Γ.signers, Γ.per) = (L.T, L.N, L.T', L.K) ∧ Γ.L = narrow ∧ ∀ x, InWindow Γ x ↔ L.InWindow x.sum
/-- **The bound on z.** At 192 bits the verifier refuses z for its length just if the model's verifier does. -/
def Length : Prop := narrow.rows = 70 ∧ ∀ z : Fin 70 → ℤ, narrow.bound < Glaze.sq (List.ofFn z) ↔ ¬ Bounded z
/-- **The verifiers.** In a rising set of T or more members, a member tests the proof at the place of another just if the model's Answer checks that member. -/
def Tested : Prop := ∀ (Γ : Glaze.Game.Joined.Setting) (l : List (Glaze.Game.Party Γ.ρ)), l.Pairwise (· < ·) → Γ.ρ.T ≤ l.length → ∀ i ∈ l, ∀ j ∈ l,
  let set := l.map Fin.val
  set.idxOf j.val ∈ verified (set.idxOf i.val) set.length Γ.ρ.T ↔ j ∈ before l.toFinset i
/-- **What a tested proof binds.** This speaks of the text alone. A reply that passes holds a proof that the verifier accepts on the content, the challenge, and the score, link and tie of the member at this place, and that opens to the node which this member listed. -/
def Binds : Prop := ∀ H Γ (p : Pool) b (c : Called) l link reply, (p.holds H Γ b c l link reply).run = some (.ok ()) →
  let r := p.ready; let n := Γ.L.block.hash; let d := Glaze.depth Γ.per; let ctx := context r.sid r.set[l]! b
  ∃ (s : Input) (y : _), verify H Γ.L s (reply.drop (n * d)) = some (some y) ∧
    (s.context, s.attempt, s.c, s.score, s.link, s.tie) = (ctx, b * Γ.per + c.attempt, Glaze.Steering.challenge Γ.S c.ct, c.scores[l]!, link, r.ties[l]!) ∧
    s.binding = Glaze.digest H "glaze-joined/statement" [c.content, Glaze.two r.set[l]!, Glaze.two c.attempt, c.ct.take Γ.hb,
      packF (c.scores[l]! :: List.ofFn link ++ List.ofFn r.ties[l]!), Γ.record] ∧
    blockNode H n ctx y.1 (climb (leafNode H n ctx) y.2 c.attempt (cut n d reply)) = (r.nodes[l]!.drop (n * b)).take n
def Tests : Prop := Window ∧ Length ∧ Tested ∧ Binds

end Refine.GlazeJoined.Model
