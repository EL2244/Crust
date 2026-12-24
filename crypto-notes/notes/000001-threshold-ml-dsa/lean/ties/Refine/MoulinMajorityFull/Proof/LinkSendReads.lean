import Refine.MoulinMajorityFull.Proof.LinkSendBadCut
import Refine.MoulinMajorityFull.Proof.LinkSendCut
import Refine.MoulinMajorityFull.Proof.LinkSendListParts
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

structure CutReads (x : Cut G) (t : MoulinMajority.Task G) (F : List (MoulinMajority.Field G)) (common : Bytes) : Prop where
  (fits : CommonFitsAt t F common)
  (listed : ∀ j i (h : i < F.length), ListsAt t j F[i] = true → (∀ i' (h' : i' < F.length), i' < i → ListsAt t j F[i'] = false) →
    x.listed j = some (F[i], pieceAt (fieldForms (·.common t) F i) ((F[i].senders t).idxOf j) (bytesOf (commonAt t) F i common)))
  (none : ∀ j, (∀ f ∈ F, ListsAt t j f = false) → x.listed j = none)
structure PrivReads (x : Cut G) (t : MoulinMajority.Task G) (s : Party G) (F : List (MoulinMajority.Field G)) (private' : Bytes) : Prop where
  (fits : PrivateFits t s F private')
  (ps : x.ps = (keysOf t s F).zip (pieces (sizes (formsOf (privateForms t s) F)) private'))

variable {bare : Bool} {l : Link G} {common private' : Bytes} {x : Cut G}

theorem listed_first (h : cutAt bare l common private' = some x) (j : Party G) (i : ℕ) (hi : i < l.fields.length)
    (hA : ListsAt l.task j l.fields[i] = true) (hu : ∀ i' (h' : i' < l.fields.length), i' < i → ListsAt l.task j l.fields[i'] = false) :
    x.listed j = some (l.fields[i], pieceAt (fieldForms (·.common l.task) l.fields i) ((l.fields[i].senders l.task).idxOf j)
      (bytesOf (·.common l.task) l.fields i common)) := by
  have hcs := cutAt_cs h
  generalize l.fields = F at *
  generalize l.task = t at *
  have hl : Listed F[i] = true ∧ j ∈ F[i].senders t := by simpa [ListsAt] using hA
  have hk : (F[i].senders t).idxOf j < (F[i].common t).length := by
    have e1 := fieldSlots_length t F[i]
    rw [fieldSlots_listed t _ hl.1, List.length_map] at e1
    rw [← e1]; exact List.idxOf_lt_length_of_mem hl.2
  have hff : fieldForms (·.common t) F i = F[i].common t := by simp [fieldForms, List.getElem?_eq_getElem hi]
  have hm : (formsOf (·.common t) (F.take i)).length + (F[i].senders t).idxOf j < (formsOf (·.common t) F).length := by
    rw [formsOf_split (·.common t) F i hi, List.length_append, List.length_append, hff]; omega
  rw [listed_find, hcs, find_slots_some t j F _ i hi (by rw [pieces_length, sizes, List.length_map, slots_length_eq]) hA hu,
    pieceAt_bytesOf (·.common t) F i hi _ (by rw [hff]; exact hk), slots_length_eq, pieceAt_pieces _ _ hm,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pieces_length, sizes, List.length_map]; exact hm)]
  rfl

theorem cutReads_of (h : cutAt bare l common private' = some x) (c : Cleared l.task l.fields) :
    CutReads x l.task (codeFields l.fields) common := by
  obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 ((cutAt_isSome_iff bare l common private').1 (by rw [h]; rfl)).1
  refine ⟨(congrArg formsSize c.common).trans (Check.cutBy_pieces hpc).2, fun j i hi hA hu => ?_, fun j hn => ?_⟩
  · have first := listed_first h j
    rcases c with ⟨e, p⟩ | ⟨rest, e, e', p⟩
    · simp only [e] at hi hA hu ⊢
      rw [bytesOf_commonAt p]
      exact first i hi hA hu
    ·
      have e₁ : codeFields l.fields = .packed 11 :: rest := by
        rw [e, show codeFields (_ :: _ :: rest) = .packed 11 :: codeFields rest from rfl, e']
      simp only [e₁] at hi hA hu ⊢
      simp only [e] at first
      obtain _ | i := i
      · cases hA
      have hi' : i < rest.length := by simpa using hi
      refine (first (i + 2) (by simpa using hi') hA fun i' h' lt => ?_).trans ?_
      · obtain _ | _ | i' := i'
        · rfl
        · rfl
        · exact hu (i' + 1) (by simpa using h') (by omega)
      · have a : commonAt l.task rest[i] = rest[i].common l.task := commonAt_eq fun z => p (z ▸ List.getElem_mem hi')
        simp only [List.getElem_cons_succ, fieldForms, bytesOf, List.getElem?_cons_succ, List.getElem?_eq_getElem hi',
          Option.map_some, Option.getD_some, a, List.take_succ_cons, formsOf, List.flatMap_cons,
          flatMap_commonAt fun m => p (List.mem_of_mem_take m), show commonAt l.task (.packed 11) = _ from if_pos rfl]
        rfl
  · rw [listed_find, cutAt_cs h, find_slots_none l.task j l.fields _ fun f m => ?_]
    · rfl
    · by_contra z
      have z' : Listed f = true ∧ j ∈ f.senders l.task := by simpa [ListsAt] using z
      exact z (hn f (mem_codeFields_sent m z'.2))

theorem Cleared.first {t : MoulinMajority.Task G} {F : List (MoulinMajority.Field G)} (c : Cleared t F)
    (h : ∀ (i : ℕ) (f : MoulinMajority.Field G), F[i]? = some f → Tagged f = true → ∀ i' < i, ∀ f' : MoulinMajority.Field G, F[i']? = some f' → Listed f' = false) :
    ∀ (i : ℕ) (f : MoulinMajority.Field G), (codeFields F)[i]? = some f → Tagged f = true →
      ∀ i' < i, ∀ f' : MoulinMajority.Field G, (codeFields F)[i']? = some f' → Listed f' = false := by
  rcases c with ⟨e, -⟩ | ⟨rest, rfl, e, -⟩
  · rwa [e]
  · rw [show codeFields (_ :: _ :: rest) = .packed 11 :: codeFields rest from rfl, e]
    rintro (_ | i) f a b (_ | i') lt f' a'
    · omega
    · omega
    · cases a'; rfl
    · exact h (i + 2) f a b (i' + 2) (by omega) f' a'

theorem privReads_of (h : cutAt false l common private' = some x) : PrivReads x l.task l.party (codeFields l.fields) private' := by
  obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 ((cutAt_isSome_iff false l common private').1 (by rw [h]; rfl)).2
  have e : formsOf (privateForms l.task l.party) (codeFields l.fields) = formsOf (privateForms l.task l.party) l.fields :=
    flatMap_codeFields _ (fun _ => rfl) _
  refine ⟨(congrArg formsSize e).trans (Check.cutBy_pieces hpc).2, ?_⟩
  rw [e, keysOf, flatMap_codeFields _ fun _ => rfl]
  exact cut_ps (cutAt_false l common private' ▸ h)
end Refine.MoulinMajorityFull
