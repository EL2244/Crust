import Refine.MoulinMajorityFull.Proof.ReshareDealPartyTake
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable {G : Setup}

theorem received_deal_rest (l : Link G) (hk0 : l.task.slots = 0) {rest : List (MoulinMajority.Field G)} (hF : l.fields = .deal false :: .deal true :: rest)
    (hrest : ∀ f ∈ rest, f.sources l.task l.party = []) {common private' : Bytes} {x : Cut G}
    (hx : l.cut common private' = some x) (b : Bool) {d : Party G} (hd : d ∈ (Field.deal b).sources l.task l.party)
    (hnd : ∀ b', ((Field.deal b').sources l.task l.party).Nodup) (hne : d ≠ l.party) :
    l.received x b d = receivedVals l.task l.party (.deal false :: .deal true :: rest) (if b then 1 else 0)
      (((Field.deal b).sources l.task l.party).idxOf d) b private' := by
  have hps : (l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)) =
      ((Field.deal false : MoulinMajority.Field G).sources l.task l.party).map (Field.deal false, ·) ++
        ((Field.deal true : MoulinMajority.Field G).sources l.task l.party).map (Field.deal true, ·) := by
    rw [hF]; simp; exact hrest
  obtain ⟨z, hz, hxz⟩ : ∃ z, cutBy ((l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)).map
      (fun y => y.1.pieceAt l.task y.2)) private' = some z ∧ x.ps = (l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)).zip z := by
    unfold Link.cut at hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨z1, -, z2, h2, hx⟩ := hx
    exact ⟨z2, h2, by rw [← hx]⟩
  have hzp := cutBy_eq_pieces hz
  rw [hps] at hxz hzp
  subst hzp
  unfold Link.received receivedVals
  rw [if_neg (not_not.2 hk0), if_neg hne, hxz]
  have hnF := hnd false
  have hnT := hnd true
  have hφ : formsOf (privateForms l.task l.party) (Field.deal false :: Field.deal true :: rest) =
      (((Field.deal false : MoulinMajority.Field G).sources l.task l.party).map (Field.deal false, ·) ++
        ((Field.deal true : MoulinMajority.Field G).sources l.task l.party).map (Field.deal true, ·)).map
        (fun y : MoulinMajority.Field G × Party G => y.1.pieceAt l.task y.2) := by
    simp [formsOf, privateForms, Function.comp_def]; exact hrest
  have hkl : ((Field.deal b).sources l.task l.party).idxOf d < ((Field.deal b).sources l.task l.party).length :=
    List.idxOf_lt_length_of_mem hd
  have hkd : ((Field.deal b).sources l.task l.party)[((Field.deal b).sources l.task l.party).idxOf d] = d :=
    List.getElem_idxOf hkl
  have hfk : ((Field.deal b).sources l.task l.party).idxOf d <
      (fieldForms (privateForms l.task l.party) (Field.deal false :: Field.deal true :: rest) (if b then 1 else 0)).length := by
    cases b <;> simpa [fieldForms, privateForms] using hkl
  rw [pieceAt_bytesOf _ _ _ (by cases b <;> simp) _ hfk, hφ]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    generalize ((Field.deal false : MoulinMajority.Field G).sources l.task l.party) = sF at *
    generalize ((Field.deal true : MoulinMajority.Field G).sources l.task l.party) = sT at *
    generalize hk : sF.idxOf d = k at *
    have e0 : (formsOf (privateForms l.task l.party) ((Field.deal false :: Field.deal true :: rest).take 0)).length = 0 := by
      simp [formsOf]
    rw [e0, Nat.zero_add, pieceAt_pieces _ _ (by simp; omega)]
    have hget : (sF.map ((Field.deal false : MoulinMajority.Field G), ·) ++ sT.map ((Field.deal true : MoulinMajority.Field G), ·))[k]'(by simp; omega) =
        ((Field.deal false : MoulinMajority.Field G), d) := by
      rw [List.getElem_append_left (by simpa using hkl)]; simp [hkd]
    rw [find_zip_elim _ _ _ k (by simp; omega) (by rw [pieces_length]; simp [sizes]; omega) ?_ ?_]
    · simp [hget, Field.piece, Function.comp_def]
    · simp [hget]
    · intro j hj
      have hj' : j < sF.length := by omega
      have hne' : sF[j] ≠ d := fun e => by
        have := hnF.idxOf_getElem j hj'
        rw [e, hk] at this; omega
      rw [List.getElem_append_left (by simpa using hj')]
      simp [hne']
  | true =>
    simp only [↓reduceIte] at *
    have e1 : (formsOf (privateForms l.task l.party) ((Field.deal false :: Field.deal true :: rest).take 1)).length =
        ((Field.deal false : MoulinMajority.Field G).sources l.task l.party).length := by
      simp [formsOf, privateForms]
    generalize ((Field.deal false : MoulinMajority.Field G).sources l.task l.party) = sF at *
    generalize ((Field.deal true : MoulinMajority.Field G).sources l.task l.party) = sT at *
    generalize hk : sT.idxOf d = k at *
    rw [e1, pieceAt_pieces _ _ (by simp; omega)]
    have hget : (sF.map ((Field.deal false : MoulinMajority.Field G), ·) ++ sT.map ((Field.deal true : MoulinMajority.Field G), ·))[sF.length + k]'(by simp; omega) =
        ((Field.deal true : MoulinMajority.Field G), d) := by
      rw [List.getElem_append_right (by simp)]; simp [hkd]
    rw [find_zip_elim _ _ _ (sF.length + k) (by simp; omega) (by rw [pieces_length]; simp [sizes]; omega) ?_ ?_]
    · simp [hget, Field.piece, Function.comp_def]
    · simp [hget]
    · intro j hj
      by_cases hjF : j < sF.length
      · rw [List.getElem_append_left (by simpa using hjF)]; simp
      · have hj' : j - sF.length < sT.length := by omega
        have hne' : sT[j - sF.length] ≠ d := fun e => by
          have := hnT.idxOf_getElem (j - sF.length) hj'
          rw [e, hk] at this; omega
        rw [List.getElem_append_right (by simpa using hjF)]
        simp [hne']

end Refine.MoulinMajorityFull
