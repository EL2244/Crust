import Refine.MoulinMajorityFull.Proof.LinkSend
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof
variable {G : Setup}

theorem sizeOf'_cons (x : Form × ℕ) (l : List (Form × ℕ)) : sizeOf' (x :: l) = x.1.size + x.2 + sizeOf' l := by
  simp [sizeOf']
theorem sizeOf'_tags (l : List (Party G)) : sizeOf' (l.map fun _ => (([] : Form), 32)) = 32 * l.length := by
  induction l with
  | nil => simp [sizeOf']
  | cons a l ih => rw [List.map_cons, sizeOf'_cons, ih]; simp [Form.size]; ring

theorem sentForm_size (l : Link G) (j : Party G) (f : MoulinMajority.Field G) (hj : j ∈ f.senders l.task) (hc : ∀ a b, f ≠ .ciphertexts a b) :
    sizeOf' (sentForm l j f) = entrySize l j f + 32 * tagCount l.task j f := by
  have hj' : ¬ j ∉ f.senders l.task := not_not.2 hj
  cases f with
  | ciphertexts a b => exact absurd rfl (hc a b)
  | echo w s to' x more =>
    have e : sizeOf' (sentForm l j (.echo w s to' x more)) =
        (Field.entry l.task j (.echo w s to' x more)).size + 32 * ((Field.echo w s to' x more).targets l.task j).length := by
      unfold sentForm; rw [if_neg hj']; simp only; rw [sizeOf'_cons, sizeOf'_tags]; simp
    simp only [entrySize, tagCount]; omega
  | batched w x =>
    have e : sizeOf' (sentForm l j (.batched w x)) =
        Form.size [x] + 32 * ((Field.batched w x : MoulinMajority.Field G).targets l.task j).length := by
      unfold sentForm; rw [if_neg hj']; simp only; rw [sizeOf'_cons, sizeOf'_tags]; simp
    simp only [entrySize, tagCount]; omega
  | _ => simp only [entrySize, tagCount]; omega
end Refine.MoulinMajorityFull
