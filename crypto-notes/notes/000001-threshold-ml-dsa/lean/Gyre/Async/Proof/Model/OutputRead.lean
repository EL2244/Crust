import Gyre.Async.Proof.Model.OutputList

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P)

theorem newShare_length (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (x : Wire → A) (j : ℕ) :
    (c.newShare s η vals x j).length = s.chunks' := by simp [Ctx.newShare]

theorem comsVals_none (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (acks : Acks A) (x : Wire → A) :
    c.comsVals Faults.none s η vals acks x =
      (s.positions'.flatMap fun j => flat ((c.newShare s η vals x j).map c.com)) ++
        (unacked s acks).flatMap fun j => flat (c.newShare s η vals x j) := by
  simp [Ctx.comsVals, Ctx.shareWires_none, Faults.none]

theorem positions'_get {s : Sid P A} {j : ℕ} (hj : j ∈ s.positions') : ∃ h : j - 1 < s.positions'.length, s.positions'[j - 1] = j := by
  have hj' := List.mem_range'_1.1 hj
  have hl : s.positions'.length = s.n' := List.length_range' ..
  refine ⟨by omega, ?_⟩
  simp only [Sid.positions', List.getElem_range']
  omega

variable {F : Faults} {s : Sid P A} {η : Shape} {vals : List (Step × List A)} {acks : Acks A} {x : Wire → A}
  {cs rho pb : List A}

theorem coms_length : (s.positions'.flatMap fun j => flat ((c.newShare s η vals x j).map c.com)).length =
    s.positions'.length * (2 * s.chunks') :=
  length_flatMap_const _ _ _ fun j _ => by rw [flat_length, List.length_map, newShare_length]

theorem mkOut_com (hcs : cs = padded s.f (c.comsVals Faults.none s η vals acks x)) {j : ℕ} (hj : j ∈ s.positions') :
    (c.mkOut F s acks cs rho pb).body.coms[j - 1]? = some ((c.newShare s η vals x j).map c.com) := by
  obtain ⟨hl, hg⟩ := positions'_get hj
  have e := pairsAt_parts s.positions' (fun j => (c.newShare s η vals x j).map c.com) (m := s.chunks')
    (fun j _ => by rw [List.length_map, newShare_length]) hl (cs := cs) (k := 0) fun u hu => by
      rw [hcs, padded_getD, comsVals_none, Nat.zero_add, getD_append_left _ _ _ (by rw [coms_length]; exact hu)]
  rw [Nat.zero_add, hg] at e
  unfold Ctx.mkOut
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, hg, Option.map_some, e]

theorem mkOut_slot (hcs : cs = padded s.f (c.comsVals Faults.none s η vals acks x)) {j : ℕ} (hj : j ∈ s.positions') :
    (c.mkOut F s acks cs rho pb).body.slots[j - 1]? = some (match acks.lookup j with
      | some y => .encrypted y.1 y.2
      | none => .shown (c.newShare s η vals x j)) := by
  obtain ⟨hl, hg⟩ := positions'_get hj
  unfold Ctx.mkOut
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, hg, Option.map_some]
  cases hj2 : acks.lookup j with
  | some y => rfl
  | none =>
    have hu : j ∈ unacked s acks := List.mem_filter.2 ⟨hj, by simp [hj2]⟩
    have hi : (unacked s acks).idxOf j < (unacked s acks).length := List.idxOf_lt_length_of_mem hu
    have hsl : s.positions'.length = s.n' := List.length_range' ..
    have e := pairsAt_parts (unacked s acks) (fun j => c.newShare s η vals x j) (m := s.chunks')
      (fun j _ => newShare_length c s η vals x j) hi (cs := cs) (k := 2 * s.chunks' * s.n') fun u _ => by
        rw [hcs, padded_getD, comsVals_none, getD_append_right _ _ _ (by rw [coms_length, hsl]; nlinarith),
          coms_length, hsl, show 2 * s.chunks' * s.n' + u - s.n' * (2 * s.chunks') = u by
            rw [Nat.mul_comm s.n']; omega]
    rw [List.getElem_idxOf hi] at e
    simp only [e]

theorem decrypt_encrypt (p : P) (s : Sid P A) (j r : ℕ) (y : Share A) :
    c.decryptShare p s j r (c.encryptShare p s j r y) = y := by
  apply List.ext_getElem (by simp [Ctx.decryptShare, Ctx.encryptShare])
  intro k h1 h2
  simp [Ctx.decryptShare, Ctx.encryptShare]

theorem sharePass_spec {o : Out P A} {j : ℕ} {y : Share A} (h : c.sharePass Faults.none o j y = true) :
    y.length = o.body.chunks ∧ ∀ k < o.body.chunks, (y.getD k 0).2 * (y.getD k 0).2 = (y.getD k 0).2 ∧
      (o.body.coms[j - 1]?).bind (·[k]?) = some (c.com (y.getD k 0)) := by
  simp only [Ctx.sharePass, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, binaryOpenings,
    List.all_eq_true] at h
  obtain ⟨⟨hl, hb⟩, hc⟩ := h
  refine ⟨hl, fun k hk => ?_⟩
  have hk' : k < y.length := hl ▸ hk
  rw [List.getD_eq_getElem _ _ hk', hc]
  exact ⟨hb _ (List.getElem_mem hk'), by simp [hk']⟩

end Output

end Gyre.Async
