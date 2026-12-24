import Gyre.Erasure.Witness.Steps
/-! # The premises hold for histories of the toy world -/
noncomputable section
namespace Gyre.Erasure.Witness
open Common Classical Polynomial Gyre.Party
variable {w v : Bool} {lab : Fin 256} {h : History}

/-- What a digest binds: all of its input, but for the record in a receipt (`w`) and the parent in a purpose (`v`). -/
def bound (w v : Bool) (k : ℕ) (a : Bytes) : Bytes :=
  if w ∧ k = 25 then a.take 64 else if v ∧ k = 1 then a.take 96 ++ a.drop 160 else a
def agree (w v : Bool) (k : ℕ) (a a' : Bytes) : Prop := bound w v k a = bound w v k a'
theorem agree_eq : agree false false = fun _ => Eq := by funext k a a'; simp [agree, bound]
def pin (c : Committee) : Bytes := c.label ++ c.origin ++ c.parent ++ [byte c.f, byte c.T, byte c.keys.length] ++ c.keys.flatten
def nin (w : Bool) (c : Committee) : Bytes := c.purpose (toy w) ++ c.all.flatMap c.linkKey
def kin : Bytes := List.ofFn (0 : Rho) ++ pack (List.ofFn (0 : Vec 6 Fq))
def tin (w : Bool) (lab : Fin 256) : Bytes := [byte 2, byte 0, byte 0, byte 0] ++ (task lab).who.name (toy w) ++
  (D (table lab).1 ++ keyName (toy w) 0 0) ++ (recd lab).name (toy w)
/-- The one input with a given digest. -/
def back (w : Bool) (k : ℕ) (d : Bytes) : Bytes := let a := d.getD 0 0
  if k = 1 then pin (recd a) else if k = 2 then nin w (recd a) else if k = 4 then kin else if k = 5 then D a ++ D 0 ++ D 0
  else if k = 7 then tin w a else if k = 22 then given (toy w) (task a) (D (sid a) ++ D 0) (rep 192 (val a))
  else if k = 23 then parcel a else if w then d else D a ++ D (d.getD 32 0)
def Norm (w v : Bool) (x : ℕ × Bytes) : Prop :=
  (x.1 = 2 → (toy w).digest x.1 x.2 ≠ zeros 64) ∧ agree w v x.1 x.2 (back w x.1 ((toy w).digest x.1 x.2))
theorem D0 (a) : (D a).getD 0 0 = a := rep_getD (by norm_num) a
theorem norm_of {k a} (h2 : k ≠ 2) (e : back w k ((toy w).digest k a) = a) : Norm w v (k, a) := ⟨fun x => absurd x h2, by rw [e]; rfl⟩
theorem norm_nin {o p b} (h0 : lab ≠ 0) : Norm w v (2, nin w (record lab o p b)) := by
  have e : (toy w).digest 2 (nin w (record lab o p b)) = D lab := record_name
  exact ⟨fun _ => by simpa [e] using h0, by simp only [e, back, D0]; simp [agree, nin, recd]⟩
theorem norm_record (h0 : lab ≠ 0) : ∀ x ∈ recordCalls (toy w) (recd lab), Norm w v x := by
  have e : (toy w).digest 1 (pin (recd lab)) = D lab := record_purpose
  show ∀ x ∈ [(1, pin (recd lab)), (2, nin w (recd lab))], _
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨norm_of (by decide) (by simp only [e, back, D0, if_true]), norm_nin h0⟩
/-- The root's record with another parent. -/
theorem norm_false : ∀ x ∈ recordCalls (toy w) (record 1 0 4 0), Norm w true x := by
  have e : (toy w).digest 1 (pin (record 1 0 4 0)) = D 1 := record_purpose
  show ∀ x ∈ [(1, pin (record 1 0 4 0)), (2, nin w (record 1 0 4 0))], _
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨by simp, ?_⟩, norm_nin (by decide)⟩
  have cutp (p : Fin 256) : bound w true 1 (pin (record 1 0 p 0)) =
      rep 32 1 ++ D 0 ++ ([byte 1, byte 3, byte 3] ++ (record 1 0 0 0).keys.flatten) := by
    have : pin (record 1 0 p 0) = rep 32 1 ++ D 0 ++ (D p ++ ([byte 1, byte 3, byte 3] ++ (record 1 0 0 0).keys.flatten)) := by
      simp only [pin, List.append_assoc]; rfl
    rw [bound, if_neg (by simp), if_pos (by simp), this, List.take_left' (by simp), ← List.append_assoc _ (D p), List.drop_left' (by simp)]
  simp only [e, back, D0, if_true, agree]
  exact (cutp 4).trans (cutp 0).symm
def Moves (lab : Fin 256) : Prop := lab ≠ 0 ∧ (table lab).2.1 ≠ 0
theorem norm_task (m : Moves lab) : ∀ x ∈ taskCalls (toy w) (task lab), Norm w v x := by
  have e : (toy w).digest 7 (tin w lab) = D lab := task_name
  show ∀ x ∈ recordCalls _ (recd _) ++ recordCalls _ (recd lab) ++ [(4, kin)] ++ [(7, tin w lab)], _
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨⟨norm_record m.2, norm_record m.1⟩, norm_of (by decide) (by simp [back])⟩, norm_of (by decide) (by simp only [e, back, D0]; simp)⟩
theorem norm_given : Norm w v (22, given (toy w) (task lab) (D (sid lab) ++ D 0) (rep 192 (val lab))) :=
  norm_of (by decide) (by simp only [dig_given, back, D0]; simp)
theorem norm_parcel (a) : Norm w v (23, parcel a) := norm_of (by decide) (by simp only [dig_parcel, back, D0]; simp)
theorem norm_made (a) : Norm w v (5, D a ++ D 0 ++ D 0) :=
  norm_of (by decide) (by rw [dig_head (by decide), List.append_assoc, head_rep (by norm_num)]; simp only [back, D0]; simp)
theorem norm_receipt (a b) : Norm w v (25, D a ++ D b) := by
  cases w
  · refine norm_of (by decide) ?_
    have e : (rep 32 a ++ rep 32 b).getD 32 0 = b := by rw [getD_right (j := 0) (by simp), rep_getD (by norm_num)]
    simp only [dig_receipt, back, head_rep (n := 32) (by norm_num), e, Bool.false_eq_true, if_false]; simp
  · refine ⟨by simp, ?_⟩
    simp only [dig_receipt, back, agree, bound, if_true]; simp
theorem norm_head {r} : ∀ x ∈ ((task lab).sharing.elim [] fun old => (5, (D (sid lab) ++ (D 0 ++ r)).take 64 ++ cut (D (sid lab) ++ (D 0 ++ r)) 64 64 ++
    keyName (toy w) old.rho old.t) :: (task lab).target.elim [] fun c => [(25, receipt (toy w) (made (toy w) ((D (sid lab) ++ (D 0 ++ r)).take 64)
      (cut (D (sid lab) ++ (D 0 ++ r)) 64 64) old.rho old.t).name c)]), Norm w v x := by
  simp only [task, Option.elim, head64, view64, made_eq, keyName_eq, receipt, recd, record_name, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, forall_const]
  exact ⟨norm_made _, norm_receipt _ _⟩
theorem norm_body : ∀ x ∈ bodyCalls (toy w) (task lab) (body lab) (giftSize (task lab)), Norm w v x := by
  have hp : parties (body lab) 128 (task lab).who.all = some [1, 2, 3] := body_parties
  rw [bodyCalls, List.forall_mem_append, hp]
  refine ⟨fun x hx => norm_head x hx, fun x hx => ?_⟩
  obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
  have hk : k < 3 := List.mem_range.1 hk
  have e1 := body_digests (lab := lab) hk; have e2 := body_parcel (lab := lab) hk
  have e3 : (body lab).take 128 = D (sid lab) ++ D 0 := head128 _ _
  simp only [place, giftSize_eq, proofSize_eq, task_count, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    e1, e2, e3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [norm_given, norm_parcel _]
theorem norm_proof : ∀ x ∈ (bodyCalls (toy w) (task lab) (proof lab) (proofSize (task lab))).filter (·.1 ≠ 23), Norm w v x := by
  have hp : parties (proof lab) 128 (task lab).who.all = some [1, 2] := proof_parties
  intro x hx
  obtain ⟨hx, ne⟩ := List.mem_filter.1 hx
  rw [bodyCalls, List.mem_append, hp] at hx
  rcases hx with hx | hx
  · exact norm_head x hx
  obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
  have hk : k < 2 := List.mem_range.1 hk
  have e1 := proof_digests (lab := lab) hk
  have e3 : (proof lab).take 128 = D (sid lab) ++ D 0 := head128 _ _
  simp only [place, proofSize_eq, task_count, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul,
    e1, e3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact norm_given
  · simp at ne
theorem parcels_eq (j a b) : parcels (toy w) (share 9 1 j 1) (task lab) a b 0 = [parcel 1, parcel 1, parcel 1] := by
  have g (i) : gift 1 (share 9 1 j 1).s1 0 i = vec 1 := vec_ext (List.length_ofFn) fun i hi => by
    simp only [gift, List.getElem_ofFn, share, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have get (i) (hi : i < 3840) : (vec 1 ++ (vec 1 ++ vec 1)).getD i 0 = ((1 : Fin 256).val : Fq) := by
    by_cases a : i < 1280
    · rw [List.getD_append _ _ _ _ (by rwa [vec_length]), vec_getD 1 a]
    rw [List.getD_append_right _ _ _ _ (by rw [vec_length]; omega), vec_length]
    by_cases b : i - 1280 < 1280
    · rw [List.getD_append _ _ _ _ (by rwa [vec_length]), vec_getD 1 b]
    · rw [List.getD_append_right _ _ _ _ (by rw [vec_length]; omega), vec_length, vec_getD 1 (by omega)]
  have one (i) (hi : i ≤ 3) : (List.range 1280).map (fun c => (0 : Fq) + (vec 1 ++ (vec 1 ++ vec 1)).getD (1280 * (i - 1) + c) 0) = vec 1 :=
    vec_ext (by rw [List.length_map, List.length_range]) fun c hc => by
      rw [List.length_map, List.length_range] at hc
      rw [List.getElem_map, List.getElem_range, zero_add, get _ (by omega)]
  show [1, 2, 3].map (fun i => rep 1568 0 ++ pack ((List.range 1280).map fun c =>
    (0 : Fq) + ([1, 2, 3].flatMap (gift 1 (share 9 1 j 1).s1 0)).getD (1280 * (i - 1) + c) 0)) = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, g, List.map_cons, List.map_nil]
  rw [one 1 (by norm_num), one 2 (by norm_num), one 3 (by norm_num)]; rfl
/-- The events that the histories below use. `fit` says that givers give to honest parties alone. -/
inductive Form (v fit : Bool) : Event → Prop
  | made {j} : j ∈ [1, 2, 3] → Form v fit (made' j)
  | gave {lab j} : Moves lab → val lab = 1 → (fit → (table lab).2.2 = 0) → Form v fit (gave' lab j)
  | took {lab j} : Moves lab → Form v fit (took' lab j)
  | old {lab s} : Moves lab → Form v fit (erased' s none lab)
  | left {lab s l} : Moves lab → l ≠ 0 → Form v fit (erased' s (some (recd l)) lab)
  | posed {lab s} : Moves lab → v → Form v fit (erased' s (some (record 1 0 4 0)) lab)
theorem Form.norm {fit e} (f : Form v fit e) : ∀ x ∈ e.calls (toy w), Norm w v x := by
  cases f with
  | made => exact norm_record (by decide)
  | gave m e _ =>
    simp only [gave', Event.calls, digests, parcels_eq, List.flatMap_cons, List.flatMap_nil, dig_parcel, List.append_nil, rep_add,
      List.forall_mem_append, List.forall_mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨norm_task m, by rw [← e]; exact norm_given, norm_parcel _, norm_parcel _, norm_parcel _⟩
  | took m => exact List.forall_mem_append.2 ⟨norm_task m, norm_body⟩
  | old m => exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨by simp, norm_task m⟩, norm_proof⟩
  | left m l => exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨norm_record l, norm_task m⟩, norm_proof⟩
  | posed m e => subst e; exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨norm_false, norm_task m⟩, norm_proof⟩
theorem premises_of {fit} {honest : Bytes → Prop} (f : ∀ e ∈ h, Form v fit e) (base : Fit honest root.record)
    (care : ∀ vk s x sid V τ, .gave vk s x sid V τ ∈ h → Tree (toy w) root h s.sharing.name s.committee → ∀ c ∈ x.target, Fit honest c) :
    Premises (toy w) honest root (agree w v) h := by
  have all : ∀ x ∈ recordCalls (toy w) root.record ++ h.flatMap (·.calls (toy w)), Norm w v x :=
    List.forall_mem_append.2 ⟨norm_record (lab := 1) (by decide), fun x hx => by
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx; exact (f e he).norm x hx⟩
  refine ⟨⟨⟨record_valid, base, fun _ => ⟨by simp [root], rfl⟩⟩, record_sized, (zeros_eq 64).symm, fun vk s c he _ _ => ?_⟩, care,
    ⟨0, fun vk s x a V τ he _ m _ => ?_⟩, ?_, long, fun k a ha => ⟨(all _ ha).1, fun a' ha' e => ?_⟩⟩
  · have := f _ he
    generalize hx : Event.made vk s c = e at this
    cases this <;> cases hx
    have hj := ‹_ ∈ [1, 2, 3]›
    exact ⟨rfl, rfl, rfl, record_name.symm, hj, key_eq hj, (kemKey_eq _).trans (link_eq hj).symm, fun _ => by simp [share, root]⟩
  · have := f _ he
    generalize hx : Event.gave vk s x a V τ = e at this
    cases this <;> cases hx
    simp
  · rintro vk s x a V τ me y j link b t - - _ - - r ⟨⟩
    exact ⟨rep_length _ _, rfl⟩
  · exact (all _ ha).2.trans (e ▸ (all _ ha').2.symm)
theorem premises (f : ∀ e ∈ h, Form v true e) : Premises (toy w) honest root (agree w v) h :=
  premises_of f record_fit fun vk s x a V τ he _ => by
    have := f _ he
    generalize hx : Event.gave vk s x a V τ = e at this
    cases this <;> cases hx
    have e := ‹true = true → (table _).2.2 = 0› rfl
    rintro _ ⟨⟩; rw [recd, e]; exact record_fit
end Gyre.Erasure.Witness
