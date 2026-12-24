import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Beside.StoresFormsRead
/-! # The move beside a corrupt member: StoresForms -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (zeros keyTask handTask)
open MoulinMajority.Moved.ByteMove.Hand (Tri Sit tK tH Kind commonOf privateOf listOf handOf sumOf Plain)
open MoulinMajority.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_act mem_ps pieceAt private_eq ps_find shape sort0 sort1 spreads st
open MoulinMajority.Moved.ByteMove.Hand.Walk hiding shape
open MoulinMajority.Byte
variable {t : Task Tri}
theorem fields_of {f : Face Tri} (j) (ht : f.task = t) (hq : ∀ r ∈ f.past, r.request.1 = []) : linkOf f j = plainLink t f.past.length j := by
  have : f.depth = f.past.length := List.findIdx_eq_length.2 fun r m => by simp [hq r m]
  simp [linkOf, this, ht, plainLink]
/-- The name and the form of the entry that a tag of round n + 1 covers. -/
def tagForm : Task Tri → ℕ → Bytes × MoulinMajority.Form
  | .keygen _, n => if n = 2 then (text "dealt", []) else if n = 21 then (text "gate", [(false, 8), (true, 16), (false, 24), (false, 8)]) else if n = 22 then (text "locked", [])
    else if n = 24 then (text "omega", [(false, 12)]) else if n = 25 then (text "Tz", [(false, 768)])
    else if n = 26 then (text "T", [(false, 768), (false, 2), (false, 21), (true, 21)]) else ([], [])
  | _, n => if n = 2 then (text "dealt", []) else if n = 4 then (text "coin", [(false, 16), (true, 32)]) else if n = 5 then (text "rows", [(false, 16), (true, 32)]) else ([], [])
theorem six {key i n} (h : n < takesOf (tH key) i) : n < 6 := by unfold takesOf at h; dsimp only at h; split_ifs at h <;> omega
theorem tagged_eq (k : Kind t) {f : Face Tri} {i j x} (e) (ht : f.task = t) (hn : f.past.length < takesOf t i) (hq : ∀ r ∈ f.past, r.request.1 = [])
    (hx : (F t f.past.length).find? MoulinMajority.Linking.Field.Tags = some x) (hj : j ∈ x.senders t) :
    W.tagged f j e = ((tagForm t f.past.length).1, MoulinMajority.pack (tagForm t f.past.length).2 e) := by
  show taggedAt f j e = _
  unfold taggedAt; rw [fields_of j ht hq]
  generalize f.past.length = n at hn hx
  rcases k with rfl | ⟨key, -, rfl⟩
  · have hn : n < 27 := hn
    have d := kind.dealers j; have o := kind.olds j
    interval_cases n <;> simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, checkRounds, MoulinMajority.Linking.Field.Tags] at hx <;> subst hx <;>
      simp only [Field.senders, o] at hj <;>
      simp [plainLink, Link.fields, Task.rounds, checkRounds, tagForm, Field.entry, Field.piece, groups, kind.k, d, hj, MoulinMajority.pack]
  · have hn := six hn
    interval_cases n <;> simp [plainLink, Link.fields, Task.rounds, tagForm, Field.entry, MoulinMajority.pack]
theorem form_back (k : Kind t) {i n} (hn : n < takesOf t i) : let x := tagForm t n
    (x.2 = [] ∨ OnBytes.formOf x.1 x.2.size = x.2) ∧ x.1.length < 2 ^ 64 ∧ x.2.size < 2 ^ 64 := by
  rcases k with rfl | ⟨key, -, rfl⟩
  · have hn : n < 27 := hn
    interval_cases n <;> decide +kernel
  · have hn := six hn
    rw [show tagForm (tH key) n = tagForm (tH ⟨0, 0, 0, 0, 0⟩) n from rfl]
    interval_cases n <;> decide +kernel
/-- The entry of j that party i tests under the field x. -/
def entryOf (t : Task Tri) (n : ℕ) (b : Sit → Message Tri) (i : Sit) (x : Field Tri) (j : Sit) : Vals :=
  if x matches .batched .. then handOf t (F t n) b i false j else listOf t (F t n) b j
theorem entry_cut (k : Kind t) (b : Sit → Message Tri) {i j : Sit} {n x} (hn : n < takesOf t i) (ne : j ≠ i)
    (hx : (F t n).find? MoulinMajority.Linking.Field.Tags = some x) (hj : j ∈ x.senders t) :
    j ∈ seats t ∧ cut (Form.span (tagForm t n).2) (entryOf t n b i x j) = entryOf t n b i x j := by
  unfold entryOf
  rw [← mem_act]
  rcases k with rfl | ⟨key, -, rfl⟩
  · have hn : n < 27 := hn
    have d := kind.dealers j; have o := kind.olds j
    interval_cases n <;> simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, checkRounds, MoulinMajority.Linking.Field.Tags] at hx <;> subst hx <;>
      simp only [Field.senders, o] at hj <;> refine ⟨List.mem_append_left _ (o.2 hj), ?_⟩
    case _ | _ | _ | _ => simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, checkRounds, listOf, MoulinMajority.Moved.ByteMove.Hand.listed, Field.senders, Field.entry, tagForm, kind.k, d, o, hj, cut_cut, Form.span]
    · simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, checkRounds, handOf, ne, tagForm, Field.piece, List.find?_cons]
      split <;> simp [groups, cut_cut, cut_nil]
    · simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, checkRounds, listOf, MoulinMajority.Moved.ByteMove.Hand.listed, Field.senders, Field.entry, tagForm, groups, o, hj, cut_cut, Form.span]
  · have hn := six hn
    interval_cases n <;> simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, MoulinMajority.Linking.Field.Tags] at hx <;> subst hx <;> simp only [Field.senders] at hj <;>
      refine ⟨by first | exact hj | exact List.mem_append_left _ hj, ?_⟩ <;>
      simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, listOf, MoulinMajority.Moved.ByteMove.Hand.listed, Field.senders, Field.entry, tagForm, hj, cut_cut, Form.span, -List.mem_append]
theorem formPart : FormPart := fun t k => ⟨shape_of_parts k, got_fits k, fun a b i _ => reads_first k a b i, fun a b n i _ => reads_later k a b n i, fun f b j x i _ ht hn hq ne hx hj => by
  obtain ⟨c, l₁, l₂⟩ := form_back k hn
  obtain ⟨m, u⟩ := entry_cut k b hn ne hx hj
  refine ⟨m, ?_⟩
  show ∃ y, W.said f j (entryOf t f.past.length b i x j) = .inl y ∧ _
  generalize entryOf t f.past.length b i x j = e at u ⊢
  have len : (MoulinMajority.pack (tagForm t f.past.length).2 e).length = (tagForm t f.past.length).2.size := pack_length ..
  refine ⟨_, if_pos ?_, ?_⟩ <;> rw [tagged_eq k e ht hn hq hx hj]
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
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside
