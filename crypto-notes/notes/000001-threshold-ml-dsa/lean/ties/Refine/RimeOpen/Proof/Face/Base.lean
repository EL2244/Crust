import Refine.RimeOpen.Statement.Face
import Refine.Rime.Proof.Host
import Refine.RimeOpen.Proof.Fair
/-! # link.rs: how the desk of the code holds a table -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} (O : Oracles φ κ) (g : Group (G φ κ))

/-- An entry of the code holds what stands for signer j. A Reveal request leaves room for the values that the order for two signers joins to it. -/
def IsWait (a : link.Asked) (j : Fin ℓ.n) : Wait → Prop
  | .due step q => a.due = true ∧ a.step = step ∧ bytes a.bytes.val = q ∧ bytes a.head.val = Host.head O g.gid (j.val + 1) step q ∧ q ≠ [] ∧
      (step = .Reveal → Room (q.length + 8192))
  | .held v => a.due = false ∧ a.step ≠ .Pair ∧ bytes a.bytes.val = v
structure IsDesk (d : link.Desk) (u : Table ℓ) : Prop where
  gid : dig d.gid = g.gid
  t : d.t.val = ℓ.t
  perm : u.order.Perm (List.finRange _)
  order : nats d.order.val = u.order.map (·.val + 1)
  handles : d.handles.val.length = 2 * ℓ.n ∧ ∀ j : Fin ℓ.n, bytes (d.handles.val[2 * j.val]!).val = u.handle j
  whole : ∀ j, u.handle j = [] ∨ (u.handle j).length = 64
  gone : parts ℓ d.gone = u.gone
  suspects : d.suspects.val = setNo u.suspects
  asked : u.waits.elim (d.asked.val = []) fun w => List.Forall₂ (fun a j => IsWait O g a j (w j)) d.asked.val (listOf u.signers)
  one : ∀ j j', u.Peer j → u.Peer j' → j = j'
/-- The desk does not read the batch or the counts. -/
theorem IsDesk.with {O : Oracles φ κ} {g d} {u : Table ℓ} (h : IsDesk O g d u) (b c) : IsDesk O g d { u with batch := b, counts := c } :=
  ⟨h.gid, h.t, h.perm, h.order, h.handles, h.whole, h.gone, h.suspects, h.asked, h.one⟩
theorem line_sizes (hℓ : ℓ ∈ lines) : 2 ≤ ℓ.t ∧ ℓ.t ≤ ℓ.n ∧ ℓ.n ≤ 16 := by have := line_facts ℓ hℓ; omega
end Rime.Tie.OpenTie.Face
