import Refine.ChainRelay.Proof.Bounded
/-! The wanted slots stand in rising order, on which the search by halving rests. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State}

def Rising (s : State) : Prop := (s.wants.map (·.slot)).Pairwise (·.below ·)

theorem Inv.rising (h : Inv C s) : Rising s := List.pairwise_map.2 h.2.wants.1
theorem Rising.of {t : State} (h : Rising s) (e : t.wants.map (·.slot) = s.wants.map (·.slot)) : Rising t := by
  unfold Rising; rwa [e]
theorem lower_trans {a b c : Slot} (h : a.below b) (h' : b.below c) : a.below c := by
  simp only [Slot.below, decide_eq_true_eq] at *; omega
theorem lower_irrefl (a : Slot) : ¬a.below a := by simp [Slot.below]
theorem lower_total {a b : Slot} (h : ¬a.below b) (h' : a ≠ b) : b.below a := by
  obtain ⟨v, k⟩ := a
  obtain ⟨w, l⟩ := b
  cases k <;> cases l <;> simp [Slot.below, Kind.rank] at * <;> omega

theorem Rising.shrinks {t : State} {c : ℕ} (h : Rising s) (g : Shrinks c s t) : Rising t := h.of <| by
  simpa [List.map_map, Function.comp_def, wantKey] using congrArg (List.map (·.1)) g.wants
theorem Rising.pursue (h : Rising s) (f : C.Fits) (ok : Ok C s) (now w : ℕ) : Rising (pursue C s now w) :=
  h.shrinks (Shrinks.pursue f le_rfl ok (.refl _ s) w)
theorem Rising.markLate (h : Rising s) (now : ℕ) : Rising (markLate C s now) := h.shrinks (Shrinks.refl 0 s).markLate
theorem Rising.close (h : Rising s) (now w : ℕ) : Rising (close C s now w) := h.shrinks ((Shrinks.refl 0 s).close w)
theorem Rising.parkDue (h : Rising s) (now : ℕ) : Rising (parkDue C s now).2 :=
  foldl_keeps (P := fun r : List ℕ × State => Rising r.2)
    (fun _ w _ ht => ht.shrinks ((Shrinks.refl 0 _).park w)) _ h
/-- A slot comes back to its place. -/
theorem Rising.set (h : Rising s) {t : State} {w : ℕ} {a x : Want} (e : t.wants = s.wants.set w a)
    (hx : x.slot = (s.want w).slot) : Rising { t with wants := t.wants.set w x } := h.of <| by
  dsimp only
  rw [e, List.set_set, List.map_set, hx]
  by_cases hw : w < s.wants.length
  · simp [State.want, List.getD_eq_getElem?_getD, hw, ← List.map_set]
  · exact List.set_eq_of_length_le (by simpa using hw)
theorem again_slots (l : List (ℕ × Bytes)) (r : State × Want) :
    (l.foldl giveAgain r).1.wants = r.1.wants ∧ (l.foldl giveAgain r).2.slot = r.2.slot :=
  foldl_keeps (P := fun x : State × Want => x.1.wants = r.1.wants ∧ x.2.slot = r.2.slot) (f := giveAgain)
    (fun _ _ _ h => h) _ ⟨rfl, rfl⟩

/-- A place below which all slots are lower, and from which none is, finds the slot or its place. -/
theorem Rising.found (h : Rising s) (x : Slot) {w : ℕ} (hw : w ≤ s.wants.length)
    (low : ∀ i (hi : i < s.wants.length), i < w → s.wants[i].slot.below x)
    (high : ∀ hi : w < s.wants.length, ¬s.wants[w].slot.below x) :
    s.wanted x = (if w < s.wants.length ∧ (s.want w).slot = x then some w else none) ∧
      (s.wanted x = none → s.wants.findIdx (x.below ·.slot) = w) := by
  have up : ∀ i j (hi : i < s.wants.length) (hj : j < s.wants.length), i < j → s.wants[i].slot.below s.wants[j].slot :=
    fun i j hi hj c => List.pairwise_iff_getElem.1 (List.pairwise_map.1 h) i j hi hj c
  have ne : ∀ i (hi : i < s.wants.length), i < w → s.wants[i].slot ≠ x := fun i hi c e => lower_irrefl x (e ▸ low i hi c)
  have wv : ∀ hi : w < s.wants.length, s.want w = s.wants[w] := fun hi => by simp [State.want, hi]
  constructor
  · unfold State.wanted
    split
    · rename_i c
      exact List.findIdx?_eq_some_iff_getElem.2 ⟨c.1, by simpa [wv c.1] using c.2, fun i hi => by simpa using ne i _ hi⟩
    · rename_i c
      refine List.findIdx?_eq_none_iff.2 fun y hy => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp only [decide_eq_false_iff_not]
      rcases Nat.lt_trichotomy i w with d | rfl | d
      · exact ne i hi d
      · exact fun e => c ⟨hi, by rw [wv hi, e]⟩
      · exact fun e => high (by omega) (e ▸ up w i (by omega) hi d)
  · intro none
    have absent : ∀ i (hi : i < s.wants.length), s.wants[i].slot ≠ x := fun i hi => by
      simpa using List.findIdx?_eq_none_iff.1 none _ (List.getElem_mem hi)
    have before : ∀ i (hi : i < s.wants.length), i < w → ¬x.below s.wants[i].slot :=
      fun i hi c d => lower_irrefl x (lower_trans d (low i hi c))
    rcases Nat.lt_or_eq_of_le hw with c | rfl
    · exact (List.findIdx_eq c).2 ⟨lower_total (high c) (absent w c), fun j hj => by simpa using before j (by omega) hj⟩
    · refine List.findIdx_eq_length.2 fun y hy => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simpa using before i hi hi

end Refine.ChainRelay.Spec
