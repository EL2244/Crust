import Glaze.Game.Statement.EngineKeys
import MoulinUnaided.Witness.EnginePlayed
/-! # A relay for the game on keys -/
noncomputable section
namespace Glaze.Game.OnKeys.Witness
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (Setup Face Crs Digest nth)
open MoulinUnaided (EngineWire.Move EngineWire.Small)
open MoulinUnaided.EngineWire (Suite Wider Asking nameOf)
variable {G : Setup} {F : Face G} {Φ : Suite G} {Ψ : Wider Φ} (Ξ : Widest Ψ)

/-- The zero-share of party `i` on the view `d`, if each key is the default one. These shares cancel too. -/
def guessed (i : Fin G.n) (d : Digest G) : Veil := (((d.1.old.erase i).sort (· ≤ ·)).map fun j =>
  let y := (Ξ.F default (.inr (d.2.length + 1, min i j, max i j, chain (Φ.hash ∘ .inl) (nameOf d) d.2))).2; if i < j then y else -y).sum
/-- Passes each move on, and takes these shares off the opened values. A round in which all members answer keeps its sums. -/
def unveil : (x : EngineWire.Move F Φ ⊕ EngineWire.Small Φ) → Notes F →
    Prog ((EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G) (Two (Asking F Φ) (Ora₆.Ans F Φ)) (Asking F Φ x × Notes F)
  | .inl (.start j t), b => .ask (.inl (.inl (.start j t))) fun r => .ret (r, if r then { b with views := b.views ++ [(j, t, [])] } else b)
  | .inl (.begin c ns), b => .ask (.inl (.inl (.begin c ns))) fun r => .ret (r, if r.isSome then { b with nonces := update b.nonces c ns } else b)
  | .inl (.reply c r held sum tags), b => .ask (.inl (.inl (.reply c r held sum tags))) fun y => .ret <| match b.views[c]?, y with
    | some (i, d), some m => let d := (d.1, MoulinUnaided.EngineWire.bare { r with nonces := if d.2 = [] then b.nonces c else r.nonces } :: d.2)
      (some { m with body.vals := m.body.vals.mapIdx fun n v => v - nth (guessed Ξ i d) n }, { b with views := b.views.set c (i, d) })
    | _, _ => (y, b)
  | x, b => .ask (.inl x) fun r => .ret (r, b)
/-- The relay of one session on the task `t`, with `n` rounds of replies. It then reads the name of the pool at the last digest of the first run. -/
def relay (t : Moulin.Engine.Task G) (s : Crs G) (ρ : Moulin.Engine.Rules G) (n : ℕ) (v : F.W) :
    Prog ((EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G) (Two (Asking F Φ) (Ora₆.Ans F Φ)) F.W := do
  let r ← (MoulinUnaided.EngineWire.Played.session Ψ t 0 s ρ n fun _ => v).serve (unveil Ξ) ⟨[], fun _ _ => .inr 0, [], False⟩
  r.2.views[0]?.elim (pure v) fun d => .ask (.inr (.name (last d.2))) .ret

end Glaze.Game.OnKeys.Witness
