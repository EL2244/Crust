import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresFormsRead
/-! # What the tags of the run that stores cover -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Two.Walk MoulinHelped.Byte

theorem fields_of {f : Face Tri} (j) (ht : f.task = tK) (hq : ∀ r ∈ f.past, r.request.1 = []) : linkOf f j = plainLink f.past.length j := by
  have : f.depth = f.past.length := List.findIdx_eq_length.2 fun r m => by simp [hq r m]
  simp [linkOf, this, ht, plainLink]
/-- The name and the form of the entry that a tag of round n + 1 covers. -/
def tagForm (n : ℕ) : Bytes × MoulinHelped.Form :=
  if n = 2 then (text "dealt", []) else if n = 21 then (text "gate", [(false, 8), (true, 16), (false, 24), (false, 8)]) else if n = 22 then (text "locked", [])
  else if n = 24 then (text "omega", [(false, 12)]) else if n = 25 then (text "Tz", [(false, 768)])
  else if n = 26 then (text "T", [(false, 768), (false, 2), (false, 21), (true, 21)]) else if n = 27 then (text "coin", [(false, 8), (true, 16)])
  else if n = 28 then (text "tag key", [(false, 8), (true, 16), (false, 8), (true, 16)]) else if n = 29 then (text "tag gap", [(false, 8), (true, 16)])
  else if n = 30 then (text "tag test", [(false, 8), (true, 16)]) else ([], [])
theorem tagged_eq {f : Face Tri} (j e) (ht : f.task = tK) (hn : f.past.length < 31) (hq : ∀ r ∈ f.past, r.request.1 = []) :
    W.tagged f j e = ((tagForm f.past.length).1, MoulinHelped.pack (tagForm f.past.length).2 e) := by
  show taggedAt f j e = _
  unfold taggedAt; rw [fields_of j ht hq]
  have d := kind.dealers j
  generalize f.past.length = n at hn
  interval_cases n <;> simp [plainLink, Link.fields, Task.rounds, checkRounds, tagTestRounds, tagForm, Field.entry, Field.piece, groups, kind.k, d, MoulinHelped.pack]
theorem form_back {n} (hn : n < 31) : let x := tagForm n
    (x.2 = [] ∨ OnBytes.formOf x.1 x.2.size = x.2) ∧ x.1.length < 2 ^ 64 ∧ x.2.size < 2 ^ 64 := by
  interval_cases n <;> decide +kernel
theorem cut_zero (v : Vals) : cut (0, 0) v = 0 := by funext i; simp [cut]
theorem cut_cut (n) (v : Vals) : cut n (cut n v) = cut n v := by funext i; simp only [cut]; split_ifs <;> rfl
theorem cut_nil (n) : cut n (0 : Vals) = 0 := by funext i; simp [cut]
theorem entry_cut (b : Sit → Message Tri) (i j : Sit) {n e} (hn : n < 31) (ne : j ≠ i)
    (h : e = listOf tK (F n) b j ∧ (((F n).find? MoulinHelped.Linking.Field.Tags).isSome ∨ 23 ≤ n) ∨ e = handOf tK (F n) b i false j ∧ 23 ≤ n) :
    cut (Form.span (tagForm n).2) e = e := by
  have d := kind.dealers j; have o := kind.olds j
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · interval_cases n <;>
      simp [F, MoulinHelped.ByteMove.Two.at', Task.rounds, checkRounds, tagTestRounds, MoulinHelped.Linking.Field.Tags, listOf, MoulinHelped.ByteMove.Two.listed, Field.senders, Field.entry, tagForm, groups, kind.k, d, o,
        cut_cut, cut_nil, Form.span] at h ⊢
  · interval_cases n <;>
      simp [F, MoulinHelped.ByteMove.Two.at', Task.rounds, checkRounds, tagTestRounds, handOf, ne, tagForm, cut_nil, Field.piece, groups, List.find?_cons]
    split <;> simp [groups, cut_cut, cut_nil]
theorem formPart : FormPart := ⟨shape_of_parts, reads_first, reads_later, fun f b i j e ht hn hq ne h => by
  obtain ⟨c, l₁, l₂⟩ := form_back hn
  have u := entry_cut b i j hn ne h
  have len : (MoulinHelped.pack (tagForm f.past.length).2 e).length = (tagForm f.past.length).2.size := pack_length ..
  refine ⟨_, if_pos ?_, ?_⟩ <;> rw [tagged_eq j e ht hn hq]
  · show MoulinHelped.unpack (OnBytes.formOf _ (List.length _)) _ = e
    dsimp only; rw [len]
    rcases c with c | c
    · rw [c] at u ⊢
      have z : ∀ g : MoulinHelped.Form, MoulinHelped.unpack g [] = 0 := fun g => by
        induction g with
        | nil => rfl
        | cons x l ih => funext n; simp [MoulinHelped.unpack, cat, ih, integer]
      rw [show MoulinHelped.pack [] e = [] from rfl, z, ← u]; exact (cut_zero _).symm
    · rw [c, Byte.unpack_pack, u]
  · exact ⟨l₁, len ▸ l₂⟩⟩
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
