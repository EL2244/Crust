import KeyMoves.Proof.KeyPlan
import KeyMoves.Proof.KeyOrigins

/-! # The move of the keys: how the sign reads a course -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {κ k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

theorem At.trace {x} (H : At D C k t st tr s pre x) : Trace D C k (st :: tr) := H.course.trace
theorem At.mem {x} (H : At D C k t st tr s pre x) : s ∈ st :: tr := H.suffix.subset (by simp)
theorem At.before {x} (H : At D C k t st tr s pre x) : TraceOn D C k t (s :: pre) := H.course.suffix H.suffix (by simp)
theorem At.was {x} (H : At D C k t st tr s pre x) (a : Was (s :: pre) p n r) : Was (st :: tr) p n r :=
  let ⟨s', h, e⟩ := a; ⟨s', H.suffix.subset h, e⟩
theorem At.taken {x} (H : At D C k t st tr s pre x) (acc : (val t (step D C k x s)).isSome = true) :
    ∃ o s', Can (step D C k x s) (o, s') ∧ s' ∈ st :: tr := by
  obtain ⟨⟨o, s'⟩, e⟩ := Option.isSome_iff_exists.1 acc
  exact ⟨o, s', .of_val e, H.next o s' e⟩

theorem delta_eq (hH : Injective D.H) {key w} (h : st.Knows D key → (signOf (st :: tr)).amount D C κ t key w = 0) :
    (signOf (st :: tr)).delta D C κ t (some key, D.H w) = (signOf (st :: tr)).amount D C κ t key w := by
  simp only [Sign.delta, Design.word_H hH]
  split_ifs with e
  exacts [(h e).symm, rfl]
theorem delta_known {key n} (h : st.Knows D key) : (signOf (st :: tr)).delta D C κ t (some key, n) = 0 := if_pos h
theorem seat_eq (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).seat = some (K, j)) :
    (signOf (st :: tr)).seat D p = (K, j) := by
  show ((st.place p).seat).getD _ = _
  rw [(h.earlier hH hs).seat p _ e]; rfl
theorem ring_eq (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).seat = some (K, j)) : D.at p = D.ring K := by
  rw [Design.at, ← (h.seat_ok hs e).2.2.1]; rfl
theorem kappa_eq (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).seat = some (K, j)) {G}
    (g : (s.place p).gen = some G) : (signOf (st :: tr)).kappa κ K = κ G.key := by
  have := (h.earlier hH hs).gens _ _ (h.gen_ok hs g).1
  rw [← (h.seat_ok hs e).2.2.1] at this
  show κ (((st.gens K.setting).map (·.key)).getD 0) = _
  rw [this]; rfl
theorem own_eq (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).seat = some (K, j)) :
    (signOf (st :: tr)).own D C κ p = hid D C K j • (signOf (st :: tr)).kappa κ K := by rw [Sign.own, seat_eq hH h hs e]
theorem index_eq (hK : K.Ok D) {x} (e : K.line j = some x) : K.index x.1 = j := by
  have h : ∃ j y, K.line j = some y ∧ y.1 = x.1 := ⟨j, x, e, rfl⟩
  obtain ⟨y, a, b⟩ := h.choose_spec
  rw [Com.index, dif_pos h]; exact hK.line_inj a e b
theorem hid_plus (hj : j ∈ C.plus K) : hid D C K j = 0 := Rings.off_mem _ hj
theorem hid_bad (hC : C.Ok D) (hK : K.Admissible D) (hj : j ∈ K.bad D) : hid D C K j = 0 := hid_plus ((hC.plus K hK).1 hj)
theorem hid_sum (hC : C.Ok D) (hK : K.Admissible D) (u : ℕ) : ∑ h ∈ range (K.f + 1), (D.ring K).pt u ^ h * hidCoef D C K h = hid D C K u := by
  rw [hid, Rings.off_eq, Rings.offAt_eq, (hC.plus K hK).2.2]; rfl
theorem hidCoef_zero (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (hK : K.Admissible D) : hidCoef D C K 0 = 1 :=
  (hD.rings _).offCoef_zero (hK.1.lines (hC.plus K hK).2.1)
theorem hid_zero (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (hK : K.Admissible D) : hid D C K 0 = 1 := by
  rw [hid, Rings.off_eq, Design.ring, (hD.rings _).zero]; exact (hD.rings _).offAt_zero (hK.1.lines (hC.plus K hK).2.1)
theorem absorb_spec {M : Type} [AddCommGroup M] {H : Finset ℕ} {z : ℕ → M} (hz : ∑ j ∈ H, z j = 0) (hj : j ∈ H) :
    z j + ∑ l ∈ H.erase j, (if j < l then absorb H z (min j l) (max j l) else - absorb H z (min j l) (max j l)) = 0 := by
  rw [← (pads_absorb H).choose_spec z hz j hj]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  have : min j l ∈ H ∧ max j l ∈ H := by
    have := mem_of_mem_erase hl
    rcases le_total j l with e | e <;> simp [e, *]
  simp only [absorb, this, and_self, if_true]

/-! ## Runs -/
theorem role_eq (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) : (signOf tr).role D p n = (r.rid, r.me) := by
  have e : ∃ y, (signOf tr).ran p n y := ⟨_, r, a, h2, rfl⟩
  obtain ⟨r', a', h2', e'⟩ := e.choose_spec
  rw [Sign.role, dif_pos e, ← e']
  rcases le_total r.step r'.step with c | c
  · have := h.grows a a' c; rw [this.me, (this.two h2).2]
  · have := h.grows a' a c; rw [this.me, (this.two h2').2]
theorem names_eq (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) :
    r.task = some (D.taskOf r.rid) ∧ D.sideOf r.rid = r.invite.side := by
  obtain ⟨x, e, e', -⟩ := (h.fine a).task h2
  refine ⟨by simp only [e, e', Design.taskOf, Design.word_H hH], funext fun b => by simp only [e', Design.sideOf, Design.word_H hH]⟩
theorem Run.Rows.side (e : r.Rows old new) : r.invite.side false = old ∧ r.invite.side true = new := by
  obtain ⟨_, _, _, _, e⟩ := e; simp [e, Invite.side]
theorem Run.Fine.ring (f : r.Fine D p n) : D.at p = D.ring (r.invite.side r.me.new) := by rw [Design.at, ← f.home]; rfl
/-- Each run under a name that has passed reaches the commit point, with the coin and the hashes of the run that passed. -/
theorem Trace.twin (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) (b : Was tr q m r') (e : r'.Rows old new)
    (h8 : 8 ≤ r'.step) (e' : r.rid = r'.rid) : r.Rows old new ∧ r.task = r'.task ∧ old.setting.profile = new.setting.profile ∧
      ∃ x, Was tr p n x ∧ x.step = 7 ∧ x.coin = r'.coin ∧ x.seals = r'.seals := by
  obtain ⟨i, -, ta, -⟩ := h.same_rid hH a b h2 (by omega) e'
  obtain ⟨-, pr, who, hw, -⟩ := h.passed hH b e h8
  obtain ⟨x, -, -, c, -⟩ := (h.fine a).task h2
  obtain ⟨w, me, s7, ri, th⟩ := hw r.me (by simpa only [Run.cast, Run.sets, ta] using c) (by simpa only [Run.Good, i] using (h.fine a).good)
  obtain ⟨rfl, rfl⟩ := (h.same_rid hH a w h2 (by omega) (e'.trans ri.symm)).2.2.2 me.symm
  have := (h.same_th hH w b (by omega) (by omega) th).2 (by omega)
  exact ⟨by simpa only [Run.Rows, i] using e, ta, pr, _, w, s7, this.2.2.1, this.2.1⟩
theorem cell_unpassed {rid} (h : ¬ Passed tr rid) : (signOf tr).cell D κ rid = 0 :=
  dif_neg fun ⟨_, p, n, r, old, new, a, b, c, d, _⟩ => h ⟨p, n, r, old, new, a, b, c, d⟩
theorem cell_fst {rid} (h : Passed tr rid) : ((signOf tr).cell D κ rid).1 = κ (D.taskOf rid).key := by
  obtain ⟨p, n, r, old, new, a, b, c, d⟩ := h
  rw [Sign.cell, dif_pos ⟨_, p, n, r, old, new, a, b, c, d, rfl⟩]
theorem passed_of_cell {rid} (h : (signOf tr).cell D κ rid ≠ 0) : Passed tr rid := by_contra fun n => h (cell_unpassed n)
theorem Trace.shut (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step) (hp : Passed (st :: tr) r.rid) :
    Shut D st tr p n r := by
  obtain ⟨q, m, r', old, new, b, e, e', h8⟩ := hp
  obtain ⟨-, -, -, x, w, s7, -⟩ := h.twin hH a h2 b e h8 e'.symm
  exact .inr (.inl ⟨x, w, s7.ge⟩)
/-- The move of the cell has the check zero under the coin of each run of this name. -/
theorem cell_comb (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (h6 : 6 ≤ r.step) (c : T.A) :
    (D.at p).Comb r.coin (c • (signOf tr).cell D κ r.rid) = 0 := by
  rw [← Rings.combL_apply, map_smul, Rings.combL_apply]
  refine (congrArg _ ?_).trans (smul_zero c)
  unfold Sign.cell
  split_ifs with e
  · obtain ⟨q, m, r', old, new, b, ro, e', h8, co⟩ := e.choose_spec
    obtain ⟨ro', -, pr, x, w, s7, c7, -⟩ := h.twin hH a (by omega) b ro h8 e'.symm
    have co' : r.coin = r'.coin := by
      rw [← c7]
      rcases le_total r.step x.step with c | c
      exacts [((h.grows a w c).six h6).symm, (h.grows w a c).six (by omega)]
    have : D.at p = D.ring old := by
      rw [(h.fine a).ring]; cases r.me.new
      · rw [ro'.side.1]
      · rw [ro'.side.2, Design.ring, ← pr]; rfl
    rw [← co, (names_eq hH h a (by omega)).2, ro'.side.1, this, co']
    simp [Rings.Comb]
  · simp [Rings.Comb]

end KeyMoves
