import ExactSeeds.Robust.Proof.ReduceLinkBatch
/-! # The link at Shift and at Mark -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Reduce
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn Sim simValues)
open ExactSeeds.Proof.Reduce
variable {X : Ctx} {ad : Bytes → Prop} {C : Finset (Fin (prof X ad).N)} {cap : ℕ}

theorem chalOf_eq {r : Request (prof X ad)} {a : ℕ} (l : a < r.attempts.length) (w : ℕ → Tops) :
    chalOf X.H X.pk r (some (.tops w)) a = X.chal r.msg (w a) := if_pos l
theorem name_at {Γ : Profile} {r : Request Γ} {a : ℕ} (l : a < r.attempts.length) : r.attempts[a]? = some (r.name a) := getD_at l
theorem name_of {Γ : Profile} {r : Request Γ} {a : ℕ} {x : Name} (e : r.attempts[a]? = some x) : r.name a = x := getD_of e

variable {st : State (prof X ad) (Ledger X)} (F : Facts C cap (hints X ad) topOf st) {r : Request (prof X ad)} {v u : List Reply} {a : ℕ}
  {x : Name} {w : ℕ → Tops} {side : Bool}
include F in
/-- Views that all honest online parties have sent on one attempt lie on one chain, at one position of one request. -/
theorem one_chain {r' v'} {a' : ℕ} (o : 2 * X.Γ.f + 1 ≤ #r.O) (o' : 2 * X.Γ.f + 1 ≤ #r'.O) (s : Sent C st r v) (s' : Sent C st r' v')
    (e : r.attempts[a]? = some x) (e' : r'.attempts[a']? = some x) : r = r' ∧ a = a' ∧ (v <+: v' ∨ v' <+: v) := by
  obtain ⟨rfl, p, n⟩ := F.chain r r' v v' x o o' s s' (List.mem_of_getElem? e) (List.mem_of_getElem? e')
  exact ⟨rfl, (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 n).1 (e.trans e'.symm), p⟩
variable (h : Link C st)
include F h
theorem Link.settled_on (o : 2 * X.Γ.f + 1 ≤ #r.O) (s : Sent C st r v) (e : r.attempts[a]? = some x) :
    st.values.settled x = some (r.msg, topOf x st.values) := by
  have := (h.settled x).trans (F.settled r v o s x (List.mem_of_getElem? e))
  rcases q : st.values.settled x with _ | ⟨m, w⟩ <;> simp_all [topOf]
/-- Shift runs under one challenge. -/
theorem Link.same_chal (o : 2 * X.Γ.f + 1 ≤ #r.O) (s : Sent C st r (.tops w :: u)) (e : r.attempts[a]? = some x) {c δ y}
    (q : st.values.shift x side = some (c, δ, y)) : c = (X.chal r.msg (w a)).2 := by
  obtain ⟨r', w', a', o', s', e', rfl⟩ := h.shift x side c δ y q
  obtain ⟨rfl, rfl, p⟩ := one_chain F o o' s s' e e'
  obtain rfl : w = w' := by
    rcases p with p | p
    · exact Reply.tops.inj (List.cons_prefix_cons.1 p).1
    · exact (Reply.tops.inj (List.cons_prefix_cons.1 p).1).symm
  rfl
theorem Link.allowed_shift (l : MayLook C st r v a) (e : r.attempts[a]? = some x)
    (m : side = true → ∃ y, (r, v.take 2, a, .marks y) ∈ st.seen ∧ (v.take 2).length = 2) (n : st.values.shift x side = none)
    (c δ) : st.values.Allowed (.shift x side c δ) := by
  refine ⟨by simp [h.settled_on F l.1 l.2.1 e], ?_, fun s => ?_, n⟩
  · obtain ⟨y, o⟩ := l.2.2.2
    exact ⟨y, by rw [h.owner, o, name_of e]⟩
  · obtain ⟨y, s, k⟩ := m s
    obtain ⟨x', _, _, _, e', q⟩ := h.seenMark _ _ _ _ s
    obtain rfl := Option.some.inj (e.symm.trans e')
    rw [k] at q
    exact fun n => nomatch n.symm.trans q
omit F in
theorem Link.shift_new (o : 2 * X.Γ.f + 1 ≤ #r.O) (s : Sent C st r (.tops w :: u)) (e : r.attempts[a]? = some x)
    (k : ((Reply.tops w :: u).length == 3) = side) (n : st.values.shift x side = none) (δ y) : Link C { st with
      seen := (r, .tops w :: u, a, .shifts y) :: st.seen, errors := update st.errors x (update (st.errors x) side (some δ))
      values := st.values.record (.shift x side (X.chal r.msg (w a)).2 δ) y } :=
  { h with
    errors := fun a' side' => by
      simp only [Ledger.record, update₂_apply]; split_ifs
      · rfl
      · exact h.errors a' side'
    shift := fun x' side' c δ' y' q => by
      simp only [Ledger.record, update₂_apply] at q; split_ifs at q with k
      · obtain ⟨rfl, rfl⟩ := k
        exact ⟨r, w, a, o, sent_prefix s (by simp), e, by simp_all⟩
      · exact h.shift x' side' c δ' y' q
    seenShift := fun r' v' a' y' q => by
      rcases List.mem_cons.1 q with q | q
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : r' = r ∧ v' = .tops w :: u ∧ a' = a ∧ y' = y := by simpa using q
        exact ⟨x, (X.chal r'.msg (w a')).2, δ, e, by rw [k]; simp [Ledger.record]⟩
      · obtain ⟨x', c, δ', e', q⟩ := h.seenShift r' v' a' y' q
        exact ⟨x', c, δ', e', update_keeps₂ n q⟩
    seenMark := fun r' v' a' y' q => h.seenMark r' v' a' y' (by simpa using q)
    seenLow := fun r' v' a' y' x' q => h.seenLow r' v' a' y' x' (by simpa using q) }
omit F in
theorem Link.shift_again (e : r.attempts[a]? = some x) (k : (v.length == 3) = side) {c δ y}
    (q : st.values.shift x side = some (c, δ, y)) : Link C { st with
      seen := (r, v, a, .shifts y) :: st.seen, errors := update st.errors x (update (st.errors x) side (some δ)) } :=
  { h with
    errors := fun a' side' => by
      simp only [update₂_apply]; split_ifs with k
      · rw [k.1, k.2, q]; rfl
      · exact h.errors a' side'
    seenShift := fun r' v' a' y' s => by
      rcases List.mem_cons.1 s with s | s
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : r' = r ∧ v' = v ∧ a' = a ∧ y' = y := by simpa using s
        exact ⟨x, c, δ, e, k ▸ q⟩
      · exact h.seenShift r' v' a' y' s
    seenMark := fun r' v' a' y' q => h.seenMark r' v' a' y' (by simpa using q)
    seenLow := fun r' v' a' y' x' q => h.seenLow r' v' a' y' x' (by simpa using q) }

theorem Link.allowed_mark (l : MayLook C st r (.tops w :: u) a) (e : r.attempts[a]? = some x)
    (m : st.errors x side ≠ none) (n : st.values.mark x side = none) (y) :
    st.values.Allowed (.mark x side (w a) (X.chal r.msg (w a)).2 y) := by
  refine ⟨⟨_, _, h.settled_on F l.1 l.2.1 e, rfl⟩, ?_, ?_, n⟩
  · obtain ⟨y, o⟩ := l.2.2.2
    exact ⟨y, by rw [h.owner, o, name_of e]⟩
  · rcases q : st.values.shift x side with _ | ⟨c, δ, z⟩
    · exact absurd (by rw [h.errors, q]; rfl) m
    · exact ⟨δ, z, by rw [h.same_chal F l.1 l.2.1 e q]⟩
/-- Mark runs on one view. -/
theorem Link.same_mark (W : st.values.Wf) (o : 2 * X.Γ.f + 1 ≤ #r.O) (s : Sent C st r v) (e : r.attempts[a]? = some x) {y}
    (m : MarkOn v a y side) {w' c y' φ} (q : st.values.mark x side = some (w', c, y', φ)) :
    w' = topsIn v a ∧ c = (X.chal r.msg (topsIn v a)).2 ∧ y' = y := by
  obtain ⟨r', v', a', o', s', e', rfl, m'⟩ := h.mark x side w' c y' φ q
  obtain ⟨rfl, rfl, p⟩ := one_chain F o o' s s' e e'
  obtain ⟨rfl, rfl⟩ := markOn_unique m m' p
  obtain ⟨m, w1, _, _, e1, rfl, -⟩ := W.mark _ _ _ _ _ _ q
  rw [h.settled_on F o s e] at e1
  exact ⟨rfl, by rw [(Prod.mk.inj (Option.some.inj e1)).1], rfl⟩
omit F in
theorem Link.mark_new (o : 2 * X.Γ.f + 1 ≤ #r.O) (s : Sent C st r v) (e : r.attempts[a]? = some x) {y}
    (m : MarkOn v a y side) (n : st.values.mark x side = none) (c φ) : Link C { st with
      seen := (r, v, a, .marks φ) :: st.seen, values := st.values.record (.mark x side (topsIn v a) c y) φ } :=
  { h with
    mark := fun x' side' w' c' y' φ' q => by
      simp only [Ledger.record, update₂_apply] at q; split_ifs at q with k
      · obtain ⟨rfl, rfl⟩ := k
        obtain ⟨rfl, -, rfl, -⟩ : topsIn v a = w' ∧ c = c' ∧ y = y' ∧ φ = φ' := by simpa using q
        exact ⟨r, v, a, o, s, e, rfl, m⟩
      · exact h.mark x' side' w' c' y' φ' q
    seenMark := fun r' v' a' y' q => by
      rcases List.mem_cons.1 q with q | q
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : r' = r ∧ v' = v ∧ a' = a ∧ y' = φ := by simpa using q
        exact ⟨x, topsIn v' a', c, y, e, by rw [markOn_length m]; simp [Ledger.record]⟩
      · obtain ⟨x', w', c', s', e', q⟩ := h.seenMark r' v' a' y' q
        exact ⟨x', w', c', s', e', update_keeps₂ n q⟩
    seenShift := fun r' v' a' y' q => h.seenShift r' v' a' y' (by simpa using q)
    seenLow := fun r' v' a' y' x' q => h.seenLow r' v' a' y' x' (by simpa using q) }
omit F in
theorem Link.mark_again (e : r.attempts[a]? = some x) (k : (v.length == 4) = side) {w' c y φ}
    (q : st.values.mark x side = some (w', c, y, φ)) : Link C { st with seen := (r, v, a, .marks φ) :: st.seen } :=
  { h with
    seenMark := fun r' v' a' y' s => by
      rcases List.mem_cons.1 s with s | s
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : r' = r ∧ v' = v ∧ a' = a ∧ y' = φ := by simpa using s
        exact ⟨x, w', c, y, e, k ▸ q⟩
      · exact h.seenMark r' v' a' y' s
    seenShift := fun r' v' a' y' q => h.seenShift r' v' a' y' (by simpa using q)
    seenLow := fun r' v' a' y' x' q => h.seenLow r' v' a' y' x' (by simpa using q) }

/-! ## The two reads, in the form that the host gives them -/

variable {Q τ κ : Type} {R : Q → Type} {val : Values Q R X.Γ.N X.ρ τ} {g : (y : Q) → κ → PMF (R y × κ)}
  {Ag : Ledger X → τ × κ → Prop} (S : Stable val g Ag) {t : τ × κ} (W : st.values.Wf) (A : Ag st.values t)
include S W A
theorem tracks_shift (l : MayLook C st r (.tops w :: u) a) (e : r.attempts[a]? = some x)
    (k : ((Reply.tops w :: u).length == 3) = side)
    (m : side = true → ∃ y, (r, (Reply.tops w :: u).take 2, a, .marks y) ∈ st.seen ∧ ((Reply.tops w :: u).take 2).length = 2)
    (named : PerSlot (ℕ → Fp)) :
    let δ := (st.errors x side).getD named
    let err := update st.errors x (update (st.errors x) side (some δ))
    Tracks C val g ((freeValues univ).shift x side (X.chal r.msg (w a)).2 δ st.values >>= fun y => pure
        (Answer.value (ρ := X.ρ) (.shifts y.1),
          { st with errors := err, seen := (r, .tops w :: u, a, .shifts y.1) :: st.seen, values := y.2 }))
      (val.shift x side (X.chal r.msg (w a)).2 δ t.1 >>= fun y => pure (Answer.value (.shifts y.1),
        withValues { st with errors := err, seen := (r, .tops w :: u, a, .shifts y.1) :: st.seen } y.2)) st.values t := by
  intro δ err
  simp only [freeValues, bind_map_left]
  rcases q : st.values.shift x side with _ | ⟨c, δ', y⟩
  · refine tracks_call _ (h.allowed_shift F l e m q _ δ) _ id (id_map _).symm fun y _ => ?_
    have ey : ((st.values.record (.shift x side (X.chal r.msg (w a)).2 δ) y.1.1).shift x side).elim 0 (·.2.2) = y.1.1 := by
      simp [Ledger.record]
    simp only [id_eq, ey]
    exact tracks_pure rfl (h.shift_new l.1 l.2.1 e k q δ y.1.1)
  · obtain rfl := h.same_chal F l.1 l.2.1 e q
    obtain rfl : δ = δ' := by simp only [δ, h.errors, q]; rfl
    refine tracks_skip _ (fun a => by simp [a.2.2.2] at q) _ (y, t.1) (S.shift _ t _ _ _ _ _ W A q) ?_
    simp only [q, Option.elim_some]
    exact tracks_pure rfl (h.shift_again e k q)
theorem tracks_mark (l : MayLook C st r (.tops w :: u) a) (e : r.attempts[a]? = some x) {s}
    (k : MarkOn (.tops w :: u) a s side) (m : st.errors x side ≠ none) :
    Tracks C val g ((freeValues univ).mark x side (w a) (X.chal r.msg (w a)).2 s st.values >>= fun y => pure
        (Answer.value (ρ := X.ρ) (.marks y.1), { st with seen := (r, .tops w :: u, a, .marks y.1) :: st.seen, values := y.2 }))
      (val.mark x side (w a) (X.chal r.msg (w a)).2 s t.1 >>= fun y => pure (Answer.value (.marks y.1),
        withValues { st with seen := (r, .tops w :: u, a, .marks y.1) :: st.seen } y.2)) st.values t := by
  simp only [freeValues, bind_map_left]
  rcases q : st.values.mark x side with _ | ⟨w', c, s', φ⟩
  · refine tracks_call _ (h.allowed_mark F l e m q s) _ id (id_map _).symm fun y _ => ?_
    have ey : ((st.values.record (.mark x side (w a) (X.chal r.msg (w a)).2 s) y.1.1).mark x side).elim 0 (·.2.2.2) =
        y.1.1 := by simp [Ledger.record]
    simp only [id_eq, ey]
    exact tracks_pure rfl (h.mark_new l.1 l.2.1 e k q (X.chal r.msg (w a)).2 y.1.1)
  · obtain ⟨rfl, rfl, rfl⟩ := h.same_mark F W l.1 l.2.1 e k q
    refine tracks_skip _ (fun a => by simp [a.2.2.2] at q) _ (φ, t.1) (S.mark _ t _ _ _ _ _ _ W A q) ?_
    simp only [q, Option.elim_some]
    exact tracks_pure rfl (h.mark_again e (markOn_length k) q)
end ExactSeeds.Robust.Proof.Reduce
