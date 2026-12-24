import MoulinMajority.Sealed.Adaptive.Moves.Witness.ShownStatement
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Forms
/-! # The tags of the key runs cover bytes -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Byte Forms
variable {G : Setup} {t : Task G} {d : ℕ} {j : Party G} {x : Field G} {y : String × MoulinMajority.Form}

theorem form_tags (h : y ∈ tagForm t j x) : Forms.Tags x := by cases x <;> first | trivial | cases h
theorem form_tz (g : ℕ) : OnBytes.formOf (text "Tz") (MoulinMajority.Form.size [(false, g)]) = [(false, g)] := by
  have e : MoulinMajority.Form.size [(false, g)] = (g * 44 + 7) / 8 := by simp [MoulinMajority.Form.size, width]
  rw [e, OnBytes.formOf, if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by omega), show 8 * ((g * 44 + 7) / 8) / 44 = g by omega]
theorem form_t (g : ℕ) : OnBytes.formOf (text "T") (MoulinMajority.Form.size [(false, g), (false, 2), (false, 21), (true, 21)]) = [(false, g), (false, 2), (false, 21), (true, 21)] := by
  have e : MoulinMajority.Form.size [(false, g), (false, 2), (false, 21), (true, 21)] = (g * 44 + 7) / 8 + 188 := by simp [MoulinMajority.Form.size, width]
  rw [e, OnBytes.formOf, if_pos rfl, show 8 * ((g * 44 + 7) / 8 + 188 - 188) / 44 = g by omega]
/-- The name and the length give the form back. -/
theorem form_back (k : Kind t) (m : x ∈ fieldsAt t d) (h : y ∈ tagForm t j x) : (y.2 = [] ∨ OnBytes.formOf (text y.1) y.2.size = y.2) ∧ (text y.1).length ≤ 8 := by
  obtain rfl | ⟨key, -, rfl⟩ := k
  · by_cases c : d < 28
    swap; · rw [show fieldsAt (born G) d = [] from List.getD_eq_default _ _ (show 28 ≤ d by omega)] at m; cases m
    interval_cases d <;> simp [fieldsAt, Task.rounds, Adaptive.OnBytes.checkRounds] at m <;> rcases m with rfl | rfl <;> cases h <;>
      simp only [Adaptive.OnBytes.Field.entry, Adaptive.OnBytes.Field.piece, ite_self, List.append_nil] <;> refine ⟨?_, by decide +kernel⟩ <;>
      first | exact .inl trivial | exact .inl rfl | exact .inr (form_tz _) | exact .inr (form_t _) | (split_ifs <;> exact .inr (by decide +kernel)) | exact .inr (by decide +kernel)
  · by_cases c : d < 7
    swap; · rw [show fieldsAt (handed G key) d = [] from List.getD_eq_default _ _ (show 7 ≤ d by omega)] at m; cases m
    interval_cases d <;> simp [fieldsAt, Task.rounds] at m <;> rcases m with rfl | rfl | rfl <;> cases h <;>
      simp only [Adaptive.OnBytes.Field.entry, ite_self, List.append_nil] <;> refine ⟨?_, by decide +kernel⟩ <;>
      first | exact .inl trivial | exact .inl rfl | exact .inr (by decide +kernel)
theorem past_pos (k : Kind t) (m : x ∈ fieldsAt t d) (h : Forms.Tags x) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · obtain rfl | ⟨_, _, rfl⟩ := first_fields k x m <;> exact h.elim
  · exact pos
theorem form_size (k : Kind t) (m : x ∈ fieldsAt t d) (h : y ∈ tagForm t j x) : y.2.size ≤ 2 ^ 14 := by
  have fine := (fields_fine k (past_pos k m (form_tags h))).2.1 x m
  cases x <;> cases h
  · exact entry_size fine
  · exact one_size ((ceil_le ..).trans fine.2.2.2)
theorem tagged_at {f : Face G} (k : Kind f.task) (q : ∀ r ∈ f.past, r.request.1 = []) (m : x ∈ fieldsAt f.task f.past.length) (h : y ∈ tagForm f.task j x) (e) :
    taggedAt f j e = (text y.1, pack y.2 e) := by
  have one := (fields_fine k (past_pos k m (form_tags h))).2.2 x m
  unfold taggedAt; rw [link_quiet q]
  dsimp only
  cases u : List.findSome? _ _ with
  | none => have := List.findSome?_eq_none_iff.1 u x m; cases x <;> cases h <;> cases this
  | some z =>
    obtain ⟨x', m', v⟩ := List.exists_of_findSome?_eq_some u
    obtain rfl : x = x' := one x' m' (form_tags h) (by cases x' <;> first | trivial | cases v)
    cases x <;> cases h <;> cases v <;> exact Prod.ext (List.append_nil _) rfl
theorem unpack_nil : ∀ g : MoulinMajority.Form, unpack g [] = 0
  | [] => rfl
  | x :: l => by funext n; simp [unpack, cat, unpack_nil l, integer]
theorem tagsOnBytes : TagsOnBytes := fun G _ K f k q x m j _ y h e back => by
  have tg : (gear K G).tagged f j e = (text y.1, pack y.2 e) := tagged_at k q m h e
  have len : (pack y.2 e).length = y.2.size := pack_length ..
  obtain ⟨fb, short⟩ := form_back k m h
  have size := form_size k m h
  refine ⟨?_, fun T pk key n v u => ?_⟩
  · unfold Wire.said
    rw [tg, if_pos]
    show unpack (OnBytes.formOf (text y.1) (pack y.2 e).length) (pack y.2 e) = e
    rcases fb with c | c
    · rw [c] at back ⊢
      exact (unpack_nil _).trans back
    · rw [len, c, back]
  · have b : Brief [text y.1, pack y.2 e] := ⟨by simp, List.forall_mem_cons.2 ⟨by omega, List.forall_mem_singleton.2 (by omega)⟩⟩
    rw [show T.input pk (.keyed key (.echo n v (.inl (text y.1, pack y.2 e)))) = (inParts n).map _ from if_pos b, Option.isSome_map]; exact u
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
