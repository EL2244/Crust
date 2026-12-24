import KeyMoves.Proof.LoadsMark

/-! # The test of Verdict rarely passes on a false reply -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)} {p v : ℕ}
  {K : Com T} {name : T.Name} {F : T.A → T.V} {a own : T.B} {e : T.V} {l : Load T} {x : Act T}

/-- The true terms vanish on `C`, and they sum to the check of the reply. -/
theorem terms_true (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (load : (st.place p).loads name = some l)
    (seat : (st.place p).seat = some (K, v)) (hF : Lies D k (st :: tr) l.order F) (e : T.V) :
    (∀ j ∈ l.order.preparers, j ∈ K.bad D → Mark.term D C t ⟨st.blank, name, v, F⟩ e j = 0) ∧
    ∑ j ∈ l.order.preparers.toFinset, Mark.term D C t ⟨st.blank, name, v, F⟩ e j = st.check D k t (name, e) := by
  obtain ⟨rfl, rfl, nd, -, -, y, ey, ha, hk, sub, size, -⟩ := h.load_ok hD.names (.head _) load seat
  have H := h.held hD.names (.head _) ey ha seat
  obtain ⟨u, b, c, d⟩ := H.family hC hk
  rw [H.com] at size
  simp only [Mark.term, State.check, State.miss, D.orderOf_H hD.names]
  refine ⟨fun j hj hb => by rw [Rings.off_mem _ (b (mem_inter.2 ⟨hb, sub j hj⟩)), zero_smul, smul_zero], ?_⟩
  have deg := (((D.ring l.order.K).deg_offAt (starOf D C l.order.su)).mono (d _ u).2.le).smul ((((hF.1.mono c).sub
    (H.deg (t := t) (use := .mask (D.H (.order l.order))) (part := (·.1.1)) hC hk)).sub (Deg.const _ e)).map
      ((D.ring l.order.K).weigh (t (weightsAt D (D.H (.order l.order), e))).2))
  refine ((hD.rings _).through_deg (H.adm.1.lines fun j hj => H.lines (sub j (List.mem_toFinset.1 hj))).points
    (by rw [List.toFinset_card_of_nodup nd]; omega) deg 0).trans ?_
  rw [Design.ring, (hD.rings _).offAt_zero (H.adm.1.lines (d _ u).1), one_smul, hF.2.1]

theorem compat_blind (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (H : At D C k t st tr s pre x) (load : (st.place p).loads name = some l)
    (last : l.last = some (D.H (.chain name e), own)) (seat : (st.place p).seat = some (K, v)) (hF : Lies D k (st :: tr) l.order F) :
    Compat D C { own := fun q n => if q = p ∧ n = name then a * st.check D k t (name, e) else 0 } k t (Mark.delta D C t ⟨st.blank, name, v, F⟩ a) s x := by
  have hH := hD.names
  have h := H.trace
  obtain ⟨nm, rfl, -, me, -⟩ := h.load_ok hH (.head _) load seat
  have once {s₁} {l₁ : Load T} (h₁ : s₁ ∈ st :: tr) (sp : s₁.Spent p l₁.order) (n : name = D.H (.order l₁.order)) :
      ∃ l₀, (s₁.place p).loads name = some l₀ ∧ (l₀.last ≠ none → l = l₀) := n ▸ h.load_once hH h₁ sp (n ▸ load)
  refine compat_quiet (fun key w hw => Mark.delta_zero hH ?_) Mark.delta_vec fun hx => ?_
  · unfold Mark.factor; split <;> first | rfl | cases hw
  cases x <;> simp only [Act.late, reduceCtorEq] at hx
  case look key w =>
    intro acc
    obtain ⟨o, s', c, -⟩ := H.taken acc
    cases c.did with | look knows => exact Mark.delta_known ((h.before H.mem).knows knows)
  case weights => exact fun _ => Mark.delta_known rfl
  case stream q su U use =>
    intro acc y ey
    obtain ⟨o, s', c, -⟩ := H.taken acc
    cases c.did with | stream ad _ _ rd =>
    cases ey.symm.trans ad.setup
    refine Mark.delta_zero hH ?_
    cases use <;> first | rfl | exact if_neg fun n => rd (n.1.trans (star_eq hH h H.mem ey ad.admitted))
  case testVerdict q n sum =>
    intro acc
    refine if_neg ?_
    rintro ⟨rfl, rfl⟩
    obtain ⟨o, s', c, m⟩ := H.taken acc
    have d := c.did
    have gone : (s'.place q).loads n = none ∧ ∃ l₁, (s.place q).loads n = some l₁ := by cases d <;> exact ⟨by simp, _, ‹_›⟩
    obtain ⟨gone, l₁, e₁⟩ := gone
    obtain ⟨l₀, e₀, -⟩ := once m (d.spent (h.load_spent hH H.mem e₁)) (h.load_born hH H.mem _ e₁).1
    cases gone.symm.trans e₀
  case sendVerdict q n e' =>
    intro acc l' hl y ey K' j hK R g α y' z P
    refine ⟨by rw [Mark.delta_known rfl]; rfl, fun v' _ => ?_⟩
    intro b b'
    obtain ⟨nm', rfl, nd, me', -, y₁, ey', ha, hk, sub, -⟩ := h.load_ok hH H.mem hl hK
    cases ey.symm.trans ey'
    have A := h.held hH H.mem ey ha hK
    have hR : R = D.ring l'.order.K := ring_eq h H.mem hK
    have ord (c : n = name) : l'.order = l.order := Word.order.inj (hH (nm'.symm.trans (c.trans nm)))
    have hb : b' = _ := A.com ▸ A.drawn_blind (t := t) (a := a) (name := name) (v := v) (F := F) (name' := n) (v' := v') hH hC hk R
    rw [hb, A.padding_blind hH nd sub rfl fun c => by
      rw [ord c]; exact ⟨me, h.seat_outside (.head _) seat, (terms_true hD hC h load seat hF e').1⟩]
    simp only [Pi.zero_apply, map_zero, add_zero, add_mul, add_sub_cancel_left]
    have later := (h.before H.mem).seat _ _ hK
    by_cases c : n = name ∧ v' = v
    swap
    · simp only [c, if_false, zero_mul, smul_zero, add_zero]
      split_ifs with c₁ c₂
      · obtain ⟨rfl, rfl⟩ := c₂
        exact (c ⟨rfl, c₁.trans (Prod.mk.inj (Option.some.inj (later.symm.trans seat))).2⟩).elim
      all_goals rfl
    obtain ⟨rfl, rfl⟩ := c
    have own : R.weight P.toFinset j 0 • ((R.off (starOf D C l'.order.su) j • a) * z) = a * Mark.term D C t ⟨st.blank, n, v', F⟩ e' j := by
      simp only [z, H.course.wire_true hH H.mem hl hK (ord rfl ▸ hF), hR, Mark.term, nm' ▸ D.orderOf_H hH l'.order, smul_mul_assoc, mul_smul_comm]
      rfl
    simp only [and_self, if_true, and_true, own]
    by_cases hj : j = v'
    swap; · simp [hj, Ne.symm hj]
    subst hj
    obtain rfl : q = p := by
      have := (h.seat_ok H.mem hK).2.1
      rw [ord rfl, (h.seat_ok (.head _) seat).2.1] at this; cases this; rfl
    obtain rfl : e' = e := by
      obtain ⟨o, s', c, m⟩ := H.taken acc
      obtain ⟨l₁, own₁, e₂, e₃⟩ : ∃ l₁ own₁, (s'.place q).loads n = some l₁ ∧ l₁.last = some (D.H (.chain n e'), own₁) := by
        cases c.did; exact ⟨_, _, by rw [State.put_self]; exact update_self .., rfl⟩
      obtain ⟨l₀, e₀, same⟩ := once m (h.load_spent hH m e₂) (h.load_born hH m _ e₂).1
      cases e₀.symm.trans e₂
      rw [same (by simp [e₃]), e₃] at last
      exact (Word.chain.inj (hH (Prod.mk.inj (Option.some.inj last)).1)).2
    simp only [if_true]
    rw [← (terms_true (t := t) hD hC h load seat hF e').2, mul_sum, ← ord rfl, add_sum_erase _ (fun i => a * Mark.term D C t ⟨st.blank, n, j, F⟩ e' i)
      (List.mem_toFinset.2 me')]

end KeyMoves
