import LargeRobust.Witness.Wire

/-! # On messages: what the messages of honest signers open

Under fixed tables, the messages of Number on the true coin open the wraps, and those of Release at a pass open the locks. With bundles_open the points
under the locks give the response. The messages are those of the code, and the run around them is not played. -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeRobust.Wire
open LargeTables (Profile)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} (g : (z : Table R) → z.Val)

/-- The end of code that reads tables only, under the tables g. -/
def under {α : Type} : With R Empty Empty.elim α → Option α
  | .ret a => some a
  | .ask (.inr z) k => under (k (g z))
  | _ => none
/-- The message of j on the view v, from its points on the values x. -/
def sentOn (C C' : Finset p.Party) (N : Names W) (v : View W) (x : Values W) (j : p.Party) : Sent W := (under g (send C v (points R C' N v x j) j)).getD {}

/-- **On the true coin the messages of Number give each key and the point under its wrap, and at a pass those of Release give each key and the point under its lock.**
The sum for l takes the padded terms of honest signers and the true bare terms of the others. -/
theorem messages_open (ok : Bounded W C C') (v : View W) (hS : #v.list.signers = p.T) (N : Names W) (x : Values W) (hc : v.chal ≠ none)
    {l : p.Party} (hl : l ∈ v.list.signers) : ∀ t ∈ v.toss,
    let sum u := ∑ j ∈ v.list.signers \ C, (sentOn g C C' N v x j).terms l + ∑ j ∈ v.list.signers ∩ C, term R u v (points R C' N v x j) (g (.key v j)) j l
    (v.poly = none → x.coin = R.enc t → sum .number = g (.key v l) ∧
      (sentOn g C C' N v x l).wrap - g (.hash (.wrap v l (sum .number))) = (points R C' N v x l).number) ∧
    (v.poly ≠ none → x.bit → sum .release = g (.key v l) ∧
      (sentOn g C C' N v x l).lock - g (.hash (.lock v l (sum .release))) = (points R C' N v x l).response) := by
  intro t ht sum
  have ht' : v.toss ≠ none := by rw [Option.mem_def.1 ht]; nofun
  refine ⟨fun hp hx => ?_, fun hp hx => ?_⟩
  · have e (j) : (sentOn g C C' N v x j).terms = padded C .number v (g (.pads .number v)) (term R .number v (points R C' N v x j) (g (.key v j)) j) j ∧
        (sentOn g C C' N v x j).wrap = (points R C' N v x j).number + g (.hash (.wrap v j (g (.key v j)))) := by
      unfold sentOn send
      rw [if_neg ht', if_neg hc]
      simp only [if_pos hp]
      exact ⟨rfl, rfl⟩
    have s : sum .number = g (.key v l) := by
      simp only [sum, (e _).1]
      rw [sums_show R ok .number v hS N x (fun j => g (.key v j)) _ hl]
      simp [shows, hx, Option.mem_def.1 ht]
    exact ⟨s, by rw [s, (e l).2]; exact add_sub_cancel_right _ _⟩
  · have e (j) : (sentOn g C C' N v x j).terms = padded C .release v (g (.pads .release v)) (term R .release v (points R C' N v x j) (g (.key v j)) j) j ∧
        (sentOn g C C' N v x j).lock = (points R C' N v x j).response + g (.hash (.lock v j (g (.key v j)))) := by
      unfold sentOn send
      rw [if_neg ht', if_neg hc]
      simp only [if_neg hp]
      exact ⟨rfl, rfl⟩
    have s : sum .release = g (.key v l) := by
      simp only [sum, (e _).1]
      rw [sums_show R ok .release v hS N x (fun j => g (.key v j)) _ hl]
      simp [shows, hx]
    exact ⟨s, by rw [s, (e l).2]; exact add_sub_cancel_right _ _⟩

end LargeRobust.Witness
