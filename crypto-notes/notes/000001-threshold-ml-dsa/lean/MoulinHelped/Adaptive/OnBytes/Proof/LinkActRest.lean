-- Counterpart under static corruption: `MoulinHelped.Proof.LinkActRest`.
import MoulinHelped.Adaptive.OnBytes.Statement
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G)
def openRest (s : Wires G) (j : Party G) (parts : List Bytes) (t : Task G) (keys : Party G → ℕ) : W G Bytes := do
  let c ← down .count
  let .sent b ← down (.start j t) | failure
  let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
  down (.sec (.source (k.host j)))
  let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
    let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568
    need' (k.K.key key)
    let some y ← down (.sec (.enc (if i ∈ s.fallen then .inr key else .inl (k.host i)))) | failure
    pure (i, y)
  if t.attempts = 0 then down (.sec (.source (k.host j)))
  let nonce ← down (.sec .nonce)
  let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => down (.sec .seed)
  let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  modify fun s => { s with links := s.links ++ [l] }
  l.put s.links.length (.sent b)
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
