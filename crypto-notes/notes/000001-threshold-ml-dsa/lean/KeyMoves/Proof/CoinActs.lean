import KeyMoves.Proof.CoinPlan

/-! # The move of a coin keeps each reply until a share of the coin is sent -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {μ : T.Name → T.B} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T}
  {tr pre : List (State T)} {p n : ℕ} {r : Run T} {old new : Com T}

theorem shareMove_eq (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) : (signOf tr).shareMove D C μ p n =
    if r.me.new then 0 else hid D C (r.invite.side false) r.me.index • μ r.rid := by
  simp only [Sign.shareMove, role_eq h a h2, (names_eq hH h a h2).2]
theorem Closed.shut (cl : Closed μ st tr) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step) (z : μ r.rid ≠ 0) : Shut D st tr p n r :=
  .inr (.inr (.inr (cl p n r a h2 z).1))
theorem coin_dealt (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (cl : Closed μ st tr) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step)
    (e : r.Rows old new) (me : r.me.new = false) {l : Role} (hl : l.new = false) :
    (dealtV D ((signOf (st :: tr)).coinDelta D C μ) (D.at p) (.seed p n) old.f new.f l).2 = hid D C old l.index • coinDealer D C μ r.rid r.me.index := by
  have hH := hD.names
  have ro := role_eq h a h2
  have coin (i) : ((signOf (st :: tr)).coinDelta D C μ (some (.seed p n), D.H (.coin i))).1.2 = hidCoef D C old i • coinDealer D C μ r.rid r.me.index := by
    rw [coinDelta_eq hH fun c => ?_]
    · simp only [Sign.coinAmount, ro, (names_eq hH h a h2).2, e.side.1, ofCheck]
    · have : coinDealer D C μ r.rid r.me.index = 0 := by_contra fun z => h.seed_hidden hH a h2 (cl.shut a h2 (coinDealer_ne z).1) c
      simp only [Sign.coinAmount, ro, this, smul_zero]; rfl
  have ao : old.Admissible D := e.side.1 ▸ (h.fine a).sides false
  simp only [dealtV, hl, Bool.false_eq_true, if_false, coin, poly_range, smul_smul, ← sum_smul, (h.fine a).ring, me, e.side.1, hid_sum hC ao]
theorem coin_pad (hH : Injective D.H) (h : Trace D C k (st :: tr)) (cl : Closed μ st tr) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step)
    (e : r.Rows old new) {l i j : Role} (hl : l ∈ r.cast) (ne : l ≠ r.me) (old_ : l.new = false)
    (z : ¬ r.Good D l → hid D C old j.index • coinDealer D C μ r.rid i.index = 0) (c : ℕ) :
    (r.padsV D ((signOf (st :: tr)).coinDelta D C μ) l i j c).2 = - (hid D C old j.index • coinDealer D C μ r.rid i.index) := by
  have so : D.sideOf r.rid false = old := by rw [(names_eq hH h a h2).2, e.side.1]
  unfold Run.padsV
  rw [coinDelta_eq hH fun kn => ?_]
  · simp only [Sign.coinAmount, so, ofCheck]
  · have : hid D C old j.index • coinDealer D C μ r.rid i.index = 0 := by_contra fun c =>
      h.key_hidden hH a h2 (cl.shut a h2 (coinDealer_ne (right_ne_zero_of_smul c)).1) hl
        (mem_peers.2 ⟨(h.cast_line a h2 hl).1, ne, by simp [old_]⟩) (by_contra fun g => c (z g)) kn
    simp only [Sign.coinAmount, so, this, neg_zero]; rfl

theorem coin_compat (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (cl : Closed μ st tr) {x} (H : At D C k t st tr s pre x) :
    Compat D C { share := (signOf (st :: tr)).shareMove D C μ } k t ((signOf (st :: tr)).coinDelta D C μ) s x := by
  have hH := hD.names; have h := H.trace
  have quiet := coinDelta_other (C := C) (μ := μ) hH (signOf (st :: tr))
  have still {p n r'} (b : Was (st :: tr) p n r') (h5 : 5 ≤ r'.step) : (signOf (st :: tr)).shareMove D C μ p n = 0 := by
    rw [shareMove_eq hH h b (by omega)]
    split_ifs with me
    · rfl
    · have : μ r'.rid = 0 := by_contra fun z => by have := (cl p n r' b (by omega) z).2.2 (by simpa using me); omega
      rw [this, smul_zero]
  refine compat_coin quiet fun hx => ?_
  cases x <;> simp only [Act.ofCoin, reduceCtorEq] at hx
  case look => intro acc; obtain ⟨o, s', c, -⟩ := H.taken acc; cases c.did with | look knows => exact if_pos ((h.before H.mem).knows knows)
  case roots p n y =>
    intro acc
    obtain ⟨o, s', c, m⟩ := H.taken acc
    cases c.did with | @roots _ _ _ r _ live next =>
    cases next with | roots step invite =>
    have a : Was (st :: tr) p n r := ⟨s, H.mem, live.run⟩
    have : μ r.rid = 0 := by_contra fun z => let ⟨_, _, e⟩ := (cl p n r a (by omega) z).2.1; e.not_setup invite
    exact ⟨rfl, (shareMove_eq hH h a (by omega)).trans (by rw [this, smul_zero, ite_self])⟩
  case openCoin p n y =>
    intro acc r hr _
    obtain ⟨o, s', c, m⟩ := H.taken acc
    cases c.did with | openCoin live next =>
    cases next with | openCoin step => exact still ⟨_, m, State.runs_putRun⟩ le_rfl
  case combine p n c =>
    intro r hr h5
    exact ⟨fun _ => still ⟨s, H.mem, hr⟩ h5.ge, fun _ => by simp [Rings.Comb]⟩
  case deal p n =>
    intro acc r hr old new e l hl
    change r.Rows old new at e
    obtain ⟨o, s', c, -⟩ := H.taken acc
    have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
    obtain ⟨h2, me⟩ : 2 ≤ r.step ∧ r.me.new = false := by
      cases c.did with | deal live next =>
      cases next with | deal step _ me => cases live.run.symm.trans hr; exact ⟨step.ge, me⟩
    refine ⟨fun c hc => ?_, fun o => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      rw [List.getElem_zipWith, dealtV_cells quiet _ _ _ _ _ _ (List.getElem_mem _), padsV_cells quiet _ _ _ _ _ _ (List.getElem_mem _), add_zero]
    have hl' : l ∈ r.others := (List.mem_append.1 hl).resolve_right fun c => by simp [mem_roles, o] at c
    obtain ⟨-, l1, l2⟩ := mem_others.1 hl'
    rw [coin_dealt hD hC h cl a h2 e me o, coin_pad hH h cl a h2 e (mem_roles.2 (by simpa [o] using l1)) l2 o fun g => ?_, add_neg_cancel]
    rw [hid_bad hC (e.side.1 ▸ (h.fine a).sides false) (by simpa only [Run.Good, o, e.side.1, not_not] using g), zero_smul]
  case bind p n x y =>
    intro acc r hr old new e R S w c clear row
    change r.Rows old new at e
    obtain ⟨o, s', d, -⟩ := H.taken acc
    have a : Was (st :: tr) p n r := ⟨s, H.mem, hr⟩
    have h2 : 2 ≤ r.step := by
      cases d.did with
      | bindNew live next | bindOld live next => cases next <;> (cases live.run.symm.trans hr; omega)
    have cells (i) : ∀ a ∈ (clear i).1, a = 0 := by
      simp only [clear]; split
      · exact dealtV_cells quiet _ _ _ _ _
      · intro a ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; rw [padsV_cells quiet _ _ _ _ _ b hb, neg_zero]
    have b (h) : row h = 0 := by
      simp only [row, getD_zero (cells _)]
      exact (congrArg _ (map_zero (R.outputsL _ _))).trans (map_zero _)
    split_ifs with me
    · exact ⟨fun h _ => (b h).symm, rfl, (shareMove_eq hH h a h2).trans (if_pos me), fun u _ => (poly_zeros (by simp) _).symm⟩
    have me' : r.me.new = false := by simpa using me
    have ring : R = D.ring old := by rw [show R = _ from (h.fine a).ring, me', e.side.1]
    refine ⟨(b 0).symm, ?_⟩
    rw [R.outputs_congr w (x' := fun i => hid D C old r.me.index • coinDealer D C μ r.rid i) fun i hi => ?_, R.outputs_smul, map_smul, ring,
      coinDealer_joins hD hC h a h2 e]
    · exact (shareMove_eq hH h a h2).trans (by rw [if_neg me, e.side.1])
    simp only [clear]
    split_ifs with same
    · rw [coin_dealt hD hC h cl a h2 e me' me', ← same]
    · rw [coin_pad hH h cl a h2 e (l := ⟨false, i⟩) (mem_roles.2 hi) same rfl fun g => ?_, neg_neg]
      have : coinDealer D C μ r.rid i = 0 := by_contra fun z => (coinDealer_ne z).2 (by
        rw [(names_eq hH h a h2).2]; exact (hC.plus _ ((h.fine a).sides false)).1 (not_not.1 g))
      rw [this, smul_zero]

end KeyMoves
