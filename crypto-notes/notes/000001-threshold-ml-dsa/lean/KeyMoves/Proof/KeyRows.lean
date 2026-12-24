import KeyMoves.Proof.KeyDeal

/-! # The move of the keys: resharings -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {κ k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

theorem State.runs_putRun {x} : ((st.putRun p n x).place p).runs n = x := by simp
theorem loaded_iff (h : Trace D C k tr) (a : Was tr p n r) : (signOf tr).loaded p n ↔ (∃ old new, r.Rows old new) ∧ r.me.new = false := by
  refine ⟨fun ⟨r', old, new, b, e, m⟩ => ?_, fun ⟨⟨old, new, e⟩, m⟩ => ⟨r, old, new, a, e, m⟩⟩
  have : r.invite = r'.invite ∧ r.me = r'.me := by
    rcases le_total r.step r'.step with c | c
    exacts [⟨(h.grows a b c).invite.symm, (h.grows a b c).me.symm⟩, ⟨(h.grows b a c).invite, (h.grows b a c).me⟩]
  exact ⟨⟨old, new, by simpa only [Run.Rows, this.1] using e⟩, this.2 ▸ m⟩
theorem mask_eq (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) : ((signOf tr).plan D C κ).mask p n =
    (if r.me.new then 0 else scale D C r.rid r.me 0) • (signOf tr).cell D κ r.rid := by
  simp only [Sign.plan, role_eq h a h2]; split_ifs <;> simp
theorem row_eq (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) : ((signOf tr).plan D C κ).row p n =
    fun i => scale D C r.rid r.me i • (signOf tr).cell D κ r.rid := by simp only [Sign.plan, role_eq h a h2]
theorem scale_bad (hH : Injective D.H) (hC : C.Ok D) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) {l} (hl : ¬ r.Good D l) (i : ℕ) :
    scale D C r.rid l i = 0 := by
  have := hid_bad hC ((h.fine a).sides l.new) (not_not.1 hl)
  rw [scale, (names_eq hH h a h2).2]
  cases e : l.new <;> simp_all
/-- In a run that has passed, the cell moves by the key of each place that takes part. -/
theorem own_passed (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step) (e : r.Rows old new)
    (hp : Passed (st :: tr) r.rid) : (signOf (st :: tr)).own D C κ p =
      hid D C (r.invite.side r.me.new) r.me.index • ((signOf (st :: tr)).cell D κ r.rid).1 := by
  obtain ⟨g, P, ta, -⟩ := h.rows_task a h2 e
  obtain ⟨G, hG, rfl⟩ := h.run_key a ta
  have : D.taskOf r.rid = _ := Option.some.inj ((names_eq hH h a h2).1.symm.trans ta)
  rw [own_eq hH h (by simp) (h.seat_of_run a), kappa_eq hH h (by simp) (h.seat_of_run a) hG, cell_fst hp, this]; rfl
theorem row_poly (hH : Injective D.H) (hC : C.Ok D) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) (e : r.Rows old new) (me : r.me.new = true) :
    poly ((List.range (new.f + 1)).map (((signOf tr).plan D C κ).row p n)) ((D.at p).pt u) =
      (hid D C new r.me.index * hid D C new u) • (signOf tr).cell D κ r.rid := by
  have an : new.Admissible D := e.side.2 ▸ (h.fine a).sides true
  simp only [row_eq h a h2, poly_range, scale, me, if_true, (names_eq hH h a h2).2, e.side.2, (h.fine a).ring, smul_smul, ← sum_smul, ← hid_sum hC an u,
    mul_sum, mul_left_comm]
theorem point_mask (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (e : r.Rows old new) (h8 : 8 ≤ r.step) :
    ((signOf (st :: tr)).plan D C κ).point p n = (((signOf (st :: tr)).plan D C κ).mask p n).1 := by
  have me := (h.passed hH a e h8).1
  rw [mask_eq h a (by omega)]
  simp only [Sign.plan, (loaded_iff h a).2 ⟨⟨_, _, e⟩, me⟩, if_true, own_passed hH h a (by omega) e ⟨p, n, r, old, new, a, e, rfl, h8⟩, scale, me,
    (names_eq hH h a (by omega)).2]
  rfl

theorem planned_invite (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {v b} (H : At D C k t st tr s pre (.invite p v b)) :
    Planned D C κ k t st tr s (.invite p v b) := by
  intro acc
  obtain ⟨o, s', c, m⟩ := H.taken acc
  cases c.did with
  | invite _ _ _ _ _ _ run =>
    have := loaded_iff H.trace (p := p) (n := (s.place p).count) ⟨_, m, by simp; exact run⟩
    simp only [Sign.plan, this]
    cases v <;> cases b <;> simp [Local.fresh, Run.Rows]
theorem planned_roots (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {y} (H : At D C k t st tr s pre (.roots p n y)) :
    Planned D C κ k t st tr s (.roots p n y) := by
  intro acc
  obtain ⟨o, s', c, m⟩ := H.taken acc
  cases c.did with
  | roots live next => cases next with
    | roots step invite =>
      have a : Was (st :: tr) p n _ := ⟨s, H.mem, live.run⟩
      refine ⟨?_, rfl⟩
      rw [mask_eq H.trace a (by omega), cell_unpassed, smul_zero]
      rintro ⟨q, m, r', old, new, b, e, ri, h8⟩
      exact (H.trace.twin hD.names a (by omega) b e h8 ri.symm).1.not_setup invite
theorem planned_deal (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (H : At D C k t st tr s pre (.deal p n)) : Planned D C κ k t st tr s (.deal p n) := by
  intro acc r hr old new e l hl
  obtain ⟨o, s', c, -⟩ := H.taken acc
  have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
  obtain ⟨h2, me⟩ : 2 ≤ r.step ∧ r.me.new = false := by
    cases c.did with
    | deal live next => cases next with
      | deal step _ me => cases live.run.symm.trans hr; exact ⟨step.ge, me⟩
  have hl' : l ∈ r.cast ∧ l ≠ r.me := by
    simp only [Run.others, Run.cast, List.mem_append, List.mem_filter, mem_roles] at hl ⊢
    obtain ⟨_ | _, i⟩ := l <;> simp_all
    exact fun c => by simp [← c] at me
  have := pads_move (t := t) (κ := κ) (st := st) (tr := tr) (r := r) hD.names (l := l) (i := r.me) (j := l) (if l.new then new.f + 1 else 1) fun kn i => by
    by_contra z
    have g : r.Good D l := by_contra fun g => z (by rw [scale_bad hD.names hC H.trace a h2 g, zero_smul])
    exact H.trace.key_hidden hD.names a h2 (H.trace.shut hD.names a h2 (dealer_ne (right_ne_zero_of_smul z)).1) hl'.1
      (mem_peers.2 ⟨(H.trace.cast_line a h2 hl'.1).1, hl'.2, by simp [me]⟩) g kn
  simp only [dealt_move hD hC H.trace a h2 e, List.length_map, List.length_range, this, zipWith_map_same]
  simp
theorem planned_bind (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {x y} (H : At D C k t st tr s pre (.bind p n x y)) :
    Planned D C κ k t st tr s (.bind p n x y) := by
  intro acc r hr old new e R S w c clear row
  change r.Rows old new at e
  obtain ⟨o, s', d, -⟩ := H.taken acc
  have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
  have h2 : 2 ≤ r.step := by
    cases d.did with
    | bindNew live next | bindOld live next => cases next <;> (cases live.run.symm.trans hr; omega)
  have cl : ∀ i ∈ S, clear i = ((List.range c).map fun h => scale D C r.rid r.me h • (signOf (st :: tr)).dealer D C κ r.rid i, 0) := fun i hi => by
    simp only [clear]
    split_ifs with me
    · rw [dealt_move hD hC H.trace a h2 e, ← me]; simp only [c, ← me]
    · rw [pads_move hD.names c fun kn h => ?_]
      · simp
      by_contra z
      obtain ⟨pa, g⟩ := dealer_ne (right_ne_zero_of_smul z)
      have hi : (⟨false, i⟩ : Role) ∈ r.cast := mem_roles.2 hi
      rw [(names_eq hD.names H.trace a h2).2] at g
      exact H.trace.key_hidden hD.names a h2 (H.trace.shut hD.names a h2 pa) hi (mem_peers.2 ⟨(H.trace.cast_line a h2 hi).1, me, by simp⟩)
        (fun b => g ((hC.plus _ ((H.trace.fine a).sides false)).1 b)) kn
  have ro : ∀ h < c, row h = scale D C r.rid r.me h • (signOf (st :: tr)).cell D κ r.rid := fun h hh => by
    simp only [row]
    rw [R.outputs_congr w (x' := fun i => scale D C r.rid r.me h • (signOf (st :: tr)).dealer D C κ r.rid i) fun i hi => by
      simp [cl i hi, List.getD_eq_getElem?_getD, hh], R.outputs_smul, map_smul, dealer_joins hD hC H.trace a h2 e]
  split_ifs with me
  · refine ⟨fun h hh => by rw [ro h hh, row_eq H.trace a h2], by rw [mask_eq H.trace a h2, if_pos me, zero_smul], rfl, fun u _ => ?_⟩
    have li : new.line r.me.index = some (p, p) := by simpa only [me, e.side.2] using (H.trace.fine a).line
    have an : new.Admissible D := e.side.2 ▸ (H.trace.fine a).sides true
    simp only [c, if_pos me]
    rw [row_poly hD.names hC H.trace a h2 e me, ← index_eq an.1 li]
    simp only [Sign.plan, saltOf, Design.word_H hD.names]
    exact if_pos ⟨(H.trace.fine a).named, an⟩
  · refine ⟨by rw [ro 0 (by simp [c, me]), mask_eq H.trace a h2, if_neg me], ?_⟩
    rw [R.outputs_congr w (x' := 0) fun i hi => by rw [cl i hi]; rfl]
    exact ((congrArg _ (map_zero (R.outputsL _ _))).trans (map_zero _)).symm
theorem planned_openCoin (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {y} (H : At D C k t st tr s pre (.openCoin p n y)) :
    Planned D C κ k t st tr s (.openCoin p n y) := fun _ _ _ _ => rfl
theorem planned_combine (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {c} (H : At D C k t st tr s pre (.combine p n c)) :
    Planned D C κ k t st tr s (.combine p n c) := by
  refine fun r hr h5 => ⟨fun _ => rfl, fun acc => ?_⟩
  obtain ⟨o, s', d, m⟩ := H.taken acc
  cases d.did with
  | combine live next => cases next with
    | combine =>
      cases live.run.symm.trans hr
      have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
      have := cell_comb (κ := κ) (p := p) (n := n) hD.names H.trace ⟨_, m, State.runs_putRun⟩ le_rfl
      rw [mask_eq H.trace a (by omega), row_eq H.trace a (by omega)]
      exact ⟨fun h _ => this _, this _⟩
theorem planned_commit (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {c y} (H : At D C k t st tr s pre (.commit p n c y)) :
    Planned D C κ k t st tr s (.commit p n c y) := by
  intro r hr h6
  have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
  rw [mask_eq H.trace a (by omega), row_eq H.trace a (by omega)]
  exact ⟨fun h _ => cell_comb hD.names H.trace a h6.ge _, cell_comb hD.names H.trace a h6.ge _⟩
theorem planned_openShare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (H : At D C k t st tr s pre (.openShare p n)) :
    Planned D C κ k t st tr s (.openShare p n) := by
  intro acc
  obtain ⟨o, s', d, m⟩ := H.taken acc
  cases d.did with
  | openShare live next e => cases next with
    | openShare => exact point_mask hD.names H.trace (a := ⟨_, m, State.runs_putRun⟩) e le_rfl
theorem planned_echoShare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {c} (H : At D C k t st tr s pre (.echoShare p n c)) :
    Planned D C κ k t st tr s (.echoShare p n c) := by
  intro r hr h8
  have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
  obtain ⟨x, -, -, -, -, c⟩ := (H.trace.fine a).task (by omega)
  rcases e : r.invite with _ | _
  · rw [e] at c; cases x <;> simp_all
  · exact point_mask hD.names H.trace a ⟨_, _, _, _, e⟩ h8.ge
theorem planned_store (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {o Q} (H : At D C k t st tr s pre (.store p n o Q)) :
    Planned D C κ k t st tr s (.store p n o Q) := by
  intro acc r hr old new e G hG name
  change r.Rows old new at e
  obtain ⟨_, s', d, -⟩ := H.taken acc
  have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
  have ao : old.Admissible D := e.side.1 ▸ (H.trace.fine a).sides false
  have an : new.Admissible D := e.side.2 ▸ (H.trace.fine a).sides true
  obtain ⟨h7, me, pa⟩ : r.step = 7 ∧ r.me.new = true ∧ Passed (st :: tr) r.rid := by
    cases d.did with
    | store live step rows _ me _ size heard =>
      cases live.run.symm.trans hr
      obtain ⟨rfl, rfl⟩ := e.unique rows
      have := old.two_f (by have := ao.1.1; omega)
      obtain ⟨i, hi, g⟩ := exists_mem_notMem_of_card_lt_card (s := old.bad D) (t := Q) (by have := ao.2; omega)
      obtain ⟨q, m, r', b, -, ri, -, se, -⟩ := H.before.trace.hears hD.names hr (by omega) (l := ⟨false, i⟩) (by simpa only [Run.Good, e.side.1] using g)
        (heard i hi)
      refine ⟨step, me, q, m, r', ?_⟩
      rcases se with se | ⟨old', new', e', se⟩
      · simp at se
      · exact ⟨old', new', H.was b, e', ri, by simp at se; omega⟩
  have se := seat_eq hD.names H.trace (by simp) (H.trace.seat_of_run a)
  have ce (u) : ((signOf (st :: tr)).plan D C κ).cells p name u = (hid D C new r.me.index * hid D C new u) • (signOf (st :: tr)).cell D κ r.rid := by
    simp only [Sign.plan, se, name, Sign.cellMove, Design.word_H hD.names, me, e.side.2]
  refine ⟨fun u => by rw [ce, (H.trace.own_seals a e (by omega) me).2, row_poly hD.names hC H.trace a (by omega) e me], ?_⟩
  rw [ce, hid_zero hD hC an, mul_one]
  exact (own_passed hD.names H.trace a (by omega) e pa).trans (by rw [me, e.side.2]; rfl)

end KeyMoves
