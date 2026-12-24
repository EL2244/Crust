import Coordinator.PhaseCoord
import Coordinator.Stage
import Moulin.Refines
/-! What the join asks of the programs of the coordinator. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Lang Classical
noncomputable section

/-- No fault, the one reply r, and a store with the property Q. -/
def Did (s : Store) (l : Events) (r : Bytes) (Q : Store → Prop) : Prop := Ev.fault ∉ l ∧ orderly l ∧ replies l = [(r, [])] ∧ Q ((stored l).getD s)
/-- The inputs of the start hold the sheet s: request, M', the public values with the holders, and the public parts of the nonces. -/
structure Reads (s : Sheet) (req M pub yp : Bytes) : Prop where
  req : s.ms.length = 32 ∧ req = s.ms ++ s.I.flatMap (le 2) ∧ Shape s.I ∧ phNo s.I < 24 ∧ M = s.M ∧ M ≠ []
  pub : ∃ num N b, num.length = 8 ∧ 1 ≤ s.f ∧ 2 * s.f < s.S.length ∧ N ≤ 128 ∧ s.S.Pairwise (· < ·) ∧ (∀ i ∈ s.S, i.val < N) ∧
    s.need = max (max s.T (2 * s.f + 1)) ((s.S.length + b + 1) / 2) ∧
    pub = s.k.pk ++ (num ++ [s.T, 192 + s.f, N, b]) ++ (bytesOf s.rid ++ bytesOf s.th) ++
      (List.range s.n).flatMap (fun j => (tab 2048 fun m => le 4 (s.w j m).val).flatten) ++ s.S.map (·.val)
  yp : yp = encQ (tab 5376 fun m => s.yp (m / 1792) (m % 1792))
/-- The place at position k; no holder has place 255. -/
def Sheet.at (s : Sheet) (k : Nat) : Place := s.S.getD k 255
/-- The coordinator follows PhaseCoord. Without a sheet it reports the end. -/
structure Serves (R : Coordinator) (ask : Lang.Proc) (Rep : Ops → Option (Sheet × PhaseCoord) → Store → Prop) : Prop where
  «open» : ∀ O o, Tied O o → ∀ req M pub yp, IsBytes req → IsBytes M → IsBytes pub → IsBytes yp →
    let z : Store := (.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0); let l := marks O R.open [z.1, z.2, req, M, pub, yp]
    (∀ s, Reads s req M pub yp → Did z l [] (Rep o (some (s, {})))) ∧ ((¬ ∃ s, Reads s req M pub yp) → Did z l [] (Rep o none))
  take : ∀ O o, Tied O o → ∀ x z a k, Rep o x z → IsBytes a → k < 256 →
    Did z (marks O R.take [z.1, z.2, a, [k], [], []]) [] (Rep o (x.map fun x => (x.1, take o x.1 x.2 (x.1.at k) a)))
  next : ∀ O o, Tied O o → ∀ x z b, Rep o x z → b < 256 → let y := x.map fun x => (x.1, next o x.1 x.2 (b = 1))
    Did z (marks O R.next [z.1, z.2, [b], [], [], []]) (y.elim [0, 0, 1] fun y => report y.1 y.2) (Rep o y)
  call : ∀ O o, Tied O o → ∀ x z k lk, Rep o x z → k < 128 → lk < 256 → (∀ y, x = some y → k < y.1.S.length) →
    Did z (marks O R.call [z.1, z.2, [k, lk], [], [], []]) (x.elim [] fun x => (dial x.1 x.2 (x.1.at k) lk).2)
      (Rep o (x.map fun x => (x.1, (dial x.1 x.2 (x.1.at k) lk).1)))
  claim : ∀ O o, Tied O o → ∀ x z i u k, Rep o x z → i < 256 → u < 256 → k < 256 →
    Did z (marks O ask [z.1, z.2, [i, u, k], [], [], []]) (x.elim [] fun x => claim o x.1 x.2 (x.1.at i) (x.1.at u) k) (· = z)
  bytes : ∀ o x z, Rep o (some x) z → ∀ i ∈ x.1.S, ∀ lk, IsBytes (dial x.1 x.2 i lk).2
  /-- the store fixes the state at the holders -/
  one : ∀ o o' s D s' D' z, Rep o (some (s, D)) z → Rep o' (some (s', D')) z → s.S = s'.S ∧ D.chalIx = D'.chalIx ∧ ∀ i ∈ s.S,
    (D.partySlot i).sum = (D'.partySlot i).sum ∧ (D.partySlot i).keys = (D'.partySlot i).keys ∧ (D.partySlot i).keys.length ≤ 3 ∧ ∀ j, j < 3 → (D.partySlot i).ent (2 + j) = (D'.partySlot i).ent (2 + j) ∧
      val D (2 + j) (ptP i) = val D' (2 + j) (ptP i)
  cost : ∀ p ∈ [R.open, R.take, R.next, R.call, ask], ∃ n, n < 2 ^ 24 ∧ p.cost = some n
end
end Threshold.Moulin.Out
