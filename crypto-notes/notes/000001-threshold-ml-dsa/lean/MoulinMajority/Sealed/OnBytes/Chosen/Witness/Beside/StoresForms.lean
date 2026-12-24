import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.StoresFormsRead
/-! # The run beside a corrupt member: StoresForms -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Beside
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (zeros)
open MoulinMajority.Beside.ByteMove.Run (Tri Sit commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.Byte
open MoulinMajority.ByteMove.Run.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_ps on_zero pieceAt private_eq ps_find s0 s1 s2 shape sit sorted spreads
open MoulinMajority.Beside.ByteMove.Run.Walk
theorem fields_of {f : Face Tri} (j) (ht : f.task = tK) (hq : ∀ r ∈ f.past, r.request.1 = []) : linkOf f j = plainLink f.past.length j := by
  have : f.depth = f.past.length := List.findIdx_eq_length.2 fun r m => by simp [hq r m]
  simp [linkOf, this, ht, plainLink]
theorem tagged_eq {f : Face Tri} (j e) (ht : f.task = tK) (hn : f.past.length < 27) (hq : ∀ r ∈ f.past, r.request.1 = []) :
    W.tagged f j e = ((tagForm f.past.length).1, MoulinMajority.pack (tagForm f.past.length).2 e) := by
  show taggedAt f j e = _
  unfold taggedAt; rw [fields_of j ht hq]
  have d := kind.dealers j
  generalize f.past.length = n at hn
  interval_cases n <;> simp [plainLink, Link.fields, Task.rounds, checkRounds, tagForm, Field.entry, Field.piece, groups, kind.k, d, MoulinMajority.pack]
theorem entry_cut (b : Sit → Message Tri) (i j : Sit) {n e} (hn : n < 27) (ne : j ≠ i)
    (h : e = listOf tK (F n) b j ∧ (((F n).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 23 ≤ n) ∨ e = handOf tK (F n) b i false j ∧ 23 ≤ n) :
    cut (Form.span (tagForm n).2) e = e := by
  have d := kind.dealers j; have o := kind.olds j
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · interval_cases n <;>
      simp [F, MoulinMajority.Beside.ByteMove.Run.at', Task.rounds, checkRounds, MoulinMajority.Linking.Field.Tags, listOf, MoulinMajority.Beside.ByteMove.Run.listed, Field.senders, Field.entry, tagForm, groups, kind.k, d, o,
        cut_cut, cut_nil, Form.span] at h ⊢
  · interval_cases n <;>
      simp [F, MoulinMajority.Beside.ByteMove.Run.at', Task.rounds, checkRounds, handOf, ne, tagForm, cut_nil, Field.piece, groups, List.find?_cons]
    split <;> simp [groups, cut_cut, cut_nil]
theorem formPart : FormPart := ⟨shape_of_parts, reads_first, reads_later, fun f b i j e ht hn hq ne h => by
  obtain ⟨c, l₁, l₂⟩ := form_back hn
  have u := entry_cut b i j hn ne h
  have len : (MoulinMajority.pack (tagForm f.past.length).2 e).length = (tagForm f.past.length).2.size := pack_length ..
  refine ⟨_, if_pos ?_, ?_⟩ <;> rw [tagged_eq j e ht hn hq]
  · show MoulinMajority.unpack (OnBytes.formOf _ (List.length _)) _ = e
    dsimp only; rw [len]
    rcases c with c | c
    · rw [c] at u ⊢
      have z : ∀ g : MoulinMajority.Form, MoulinMajority.unpack g [] = 0 := fun g => by
        induction g with
        | nil => rfl
        | cons x l ih => funext n; simp [MoulinMajority.unpack, cat, ih, integer]
      rw [show MoulinMajority.pack [] e = [] from rfl, z, ← u]; exact (cut_zero _).symm
    · rw [c, MoulinMajority.Byte.unpack_pack, u]
  · exact ⟨l₁, len ▸ l₂⟩⟩
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Beside
