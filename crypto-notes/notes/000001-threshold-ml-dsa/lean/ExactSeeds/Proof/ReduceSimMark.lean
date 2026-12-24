import ExactSeeds.Proof.ReduceSimShift
/-! # Mark, under the simulator -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
variable {X : Ctx}

theorem marks_low_zero (y : Vec 5 ℤ) (c : Chal) (v : PerSlot Fp) :
    X.marks y false c 0 v v = 0 ↔ X.Γ.σ.low.Clear (leakW (X.w y) (scale c X.s.2)) :=
  onSlots_low _ _ _ fun j => by simp only [sub_self]; rfl
theorem marks_nonce_zero (y : Vec 5 ℤ) (c : Chal) (v : PerSlot Fp) :
    X.marks y true c 0 v v = 0 ↔ X.Γ.σ.ClearY (leakY y (scale c X.s.1)) :=
  onSlots_nonce _ _ _ (fun j => by simp only [sub_self]; rfl) fun j => by simp only [sub_self]; rfl
theorem onSlots_zero (σ : Slots) (side : Bool) : onSlots σ side (0 : PerSlot (ZMod 2)) = 0 := by
  funext P j; simp [onSlots]

section Step
variable {L : Ledger X} {y : Nonces} {m : Name → Option Gate} {x : Sim X.ρ} {o : Online.State Online.Truth} {a : Name}
  {side : Bool} {w' w1 : Tops} {c : Chal} {v v' : PerSlot Fp} {δ : PerSlot (ℕ → Fp)} {msg : Bytes} {φ : PerSlot (ZMod 2)}
/-- After Mark, a side is clean exactly if no reply and no error was false and all marks are 0. -/
theorem clean_mark (h1 : L.settled a = some (msg, w1)) (h2 : L.shift a side = some (c, δ, v)) (hc : c = (X.chal msg w').2) :
    (L.record (.mark a side w' c v') φ).Clean a side ↔ (w' = w1 ∧ δ = 0 ∧ v' = v) ∧ φ = 0 := by
  have e : (L.record (.mark a side w' c v') φ).mark a side = some (w', c, v', φ) := by simp [Ledger.record]
  constructor
  · rintro ⟨m₀, w₀, v₀, e1, e2, e3⟩
    rw [e] at e3
    have e1' := h1.symm.trans e1
    have e2' := h2.symm.trans e2
    simp only [Option.some.injEq, Prod.mk.injEq] at e1' e2' e3
    exact ⟨⟨e3.1.trans e1'.2.symm, e2'.2.1, e3.2.2.1.trans e2'.2.2.symm⟩, e3.2.2.2⟩
  · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨msg, w', v', h1, hc ▸ h2, hc ▸ e⟩
/-- The relation after Mark, given the new stage. -/
theorem simRel_mark (w : L.Wf) (al : L.Allowed (.mark a side w' c v')) (R : SimRel L y m x o) {ct : Bytes} {c₀ : Chal}
    {msg₀ : Bytes} {s : Online.Stage}
    (hn : ∀ msg' w, L.settled a = some (msg', w) → msg₀ = msg' ∧ ct = (X.chal msg' w).1 ∧ c₀ = (X.chal msg' w).2)
    (hφ : φ = L.markAns y a side c v') (hs : s = (L.record (.mark a side w' c v') φ).stage a) :
    SimRel (L.record (.mark a side w' c v') φ) y m
      { x with marked := update x.marked a (update (x.marked a) side (some φ)) }
      (o.put (x.index a) ⟨⟨y a, ct, c₀⟩, s, msg₀⟩) := by
  have le := al.le φ
  obtain ⟨⟨msg, w1, h1, -⟩, ho, -, -⟩ := al
  refine ⟨R.next.trans (put_length ..).symm, R.inj, R.entry_put (L' := L.record (.mark a side w' c v') φ) (w.owns_att ho) rfl
    (fun a' h => ⟨stage_congr rfl rfl rfl rfl (update_of_ne h ..) rfl rfl, rfl⟩) hs hn _, R.owner, R.z, R.named, R.top,
    R.shifted, fun a' side' => ?_, ?_, R.shut, ?_, R.shown, ?_, R.response, covers_le le R.log⟩
  · simp only [Ledger.record, update₂_apply]
    split_ifs
    · rfl
    · exact R.marked a' side'
  · intro a' side' w₀ c' v₀ φ' h
    simp only [Ledger.record, update₂_apply] at h
    split_ifs at h with q
    · obtain ⟨rfl, rfl⟩ := q
      cases h; exact hφ
    · exact R.marks a' side' w₀ c' v₀ φ' h
  · intro a' g msg' w₀ h h'
    obtain ⟨mm, q1, q2⟩ := R.opened a' g msg' w₀ h h'
    refine ⟨mm, q1, q2.trans ?_⟩
    simp only [Ledger.window, le.clean_iff w (w.low a' g h).2.1]
    rfl
  · intro a' g msg' w₀ V mm h h' h''
    rw [le.doubtOf w (w.low a' g h).2.1]
    exact R.whole a' g msg' w₀ V mm h h' h''
end Step

theorem simStep_mark (e : Rho → Mat) (a : Name) (side : Bool) (w' : Tops) (c : Chal) (v' : PerSlot Fp) :
    SimStep X e (.mark a side w' c v') := by
  rintro L ⟨y, m⟩ ⟨x, o⟩ w al R
  change SimRel L y m x o at R
  obtain ⟨⟨msg, w1, h1, hc⟩, ho, ⟨δ, v, h2⟩, hn⟩ := id al
  obtain ⟨ct, c₀, msg₀, q, hq⟩ := R.entry a (w.owns_att ho)
  have x1 : x.marked a side = none := by rw [R.marked, hn]; rfl
  have x2 : x.shifted a side = some (v, δ) := by rw [R.shifted, h2]; rfl
  obtain rfl : x.w1 a = w1 := (R.top a msg w1 h1).1
  have sp : L.spoils a.1 = none := (w.settled_live (by simp [h1])).1
  have ans : L.markAns y a side c v' = X.marks (y a) side c δ v v' := by rw [Ledger.markAns, h2]; rfl
  have gc : (if w' = x.w1 a ∧ δ = 0 ∧ v' = v then none else some c : Option Chal).getD c₀ = c := by
    split_ifs with h
    · rw [hc, h.1]; exact (hq msg _ h1).2.2
    · rfl
  have nl : (if w' = x.w1 a ∧ δ = 0 ∧ v' = v then none else some c : Option Chal) = none ↔ (w' = x.w1 a ∧ δ = 0 ∧ v' = v) := by
    split_ifs with h <;> simp [h]
  have e1 : eager X (.mark a side w' c v') L (y, m) = .pure (L.markAns y a side c v', y, m) := PMF.pure_map _ _
  have cm := clean_mark (φ := L.markAns y a side c v') (v' := v') h1 h2 hc
  have ho' : (L.record (.mark a side w' c v') (L.markAns y a side c v')).Owns a := ho
  rw [e1]
  cases side with
  | false =>
    have n1 : L.mark a true = none := not_not.1 fun n => (w.shift a true (w.mark_shift n)).2 rfl hn
    have n2 : L.low a = none := Option.eq_none_iff_forall_ne_some.2 fun g h => (w.low a g h).2.1 n1
    have n3 : L.response a = none := not_not.1 fun n => (w.response a n).1.mark n1
    have st : L.stage a = .topped := by simp [Ledger.stage, sp, ho, n1, n2, n3, hn, h1]
    rw [st] at q
    have cl : (w' = x.w1 a ∧ δ = 0 ∧ v' = v) ∧ X.Γ.σ.low.Clear (leakW (X.w (y a)) (scale c X.s.2)) ↔
        (L.record (.mark a false w' c v') (L.markAns y a false c v')).Clean a false := by
      rw [cm, ans]
      exact and_congr_right fun ⟨_, h, h'⟩ => by rw [h, h', marks_low_zero]
    simp only [opOf, rawOp, simValues, x1, x2, Bool.false_eq_true, if_false, map_eq_pure_bind, bind_assoc, pure_bind]
    erw [lawWith_ask]
    simp only [online_low q, gc, nl, PMF.pure_bind, lawWith_pure, PMF.pure_map, Option.join_some]
    have φ : onSlots X.Γ.σ false ((if (w' = x.w1 a ∧ δ = 0 ∧ v' = v) ∧ X.Γ.σ.low.Clear (leakW (X.w (y a)) (scale c X.s.2))
        then none else some (leakW (X.w (y a)) (scale c X.s.2))).elim 0 fun l _ j =>
          markOf X.Γ.σ.low 64 l j (δ .low j) (v' .low j - v .low j)) = L.markAns y a false c v' := by
      rw [ans]
      split_ifs with h
      · obtain ⟨⟨-, rfl, rfl⟩, h⟩ := h
        rw [(marks_low_zero _ _ _).2 h]; exact onSlots_zero _ _
      · funext P j
        cases P <;> simp [Ctx.marks, onSlots, OnSide]
    rw [φ]
    refine Coupled.pure ⟨rfl, simRel_mark w al R hq rfl ?_⟩
    have n1' : (L.record (.mark a false w' c v') (L.markAns y a false c v')).mark a true = none := by
      simp [Ledger.record, n1]
    simp only [Ledger.stage, ho', n1', ← cl]
    simp only [Ledger.record, sp, n2, n3]
    by_cases h : (w' = x.w1 a ∧ δ = 0 ∧ v' = v) ∧ X.Γ.σ.low.Clear (leakW (X.w (y a)) (scale c X.s.2)) <;> simp [h]
  | true =>
    have n1 : L.mark a false ≠ none := (w.shift a true (by simp [h2])).2 rfl
    have n2 : L.low a = none := Option.eq_none_iff_forall_ne_some.2 fun g h => (w.low a g h).2.1 hn
    have n3 : L.response a = none := not_not.1 fun n => (w.response a n).1.mark hn
    have st : L.stage a = .low (decide (L.Clean a false)) := by simp [Ledger.stage, sp, ho, n1, n2, n3, hn]
    rw [st] at q
    have cl : (w' = x.w1 a ∧ δ = 0 ∧ v' = v) ∧ X.Γ.σ.ClearY (leakY (y a) (scale c X.s.1)) ↔
        (L.record (.mark a true w' c v') (L.markAns y a true c v')).Clean a true := by
      rw [cm, ans]
      exact and_congr_right fun ⟨_, h, h'⟩ => by rw [h, h', marks_nonce_zero]
    have cf := (al.le (L.markAns y a true c v')).clean_iff w n1
    simp only [opOf, rawOp, simValues, x1, x2, if_true, map_eq_pure_bind, bind_assoc, pure_bind]
    erw [lawWith_ask]
    simp only [online_nonce q, gc, nl, PMF.pure_bind, lawWith_pure, PMF.pure_map, Option.join_some, decide_eq_true_eq]
    have φ : onSlots X.Γ.σ true ((if L.Clean a false ∧ (w' = x.w1 a ∧ δ = 0 ∧ v' = v) ∧
        X.Γ.σ.ClearY (leakY (y a) (scale c X.s.1)) then none else some (leakY (y a) (scale c X.s.1))).elim 0 fun l => fun
          | .low, _ => 0
          | .kept, j => markOf X.Γ.σ.kept 32 (keptOf l) j (δ .kept j) (v' .kept j - v .kept j)
          | .fresh, j => markOf X.Γ.σ.fresh 32 (freshOf l) j (δ .fresh j) (v' .fresh j - v .fresh j)) =
        L.markAns y a true c v' := by
      rw [ans]
      split_ifs with h
      · obtain ⟨-, ⟨-, rfl, rfl⟩, h⟩ := h
        rw [(marks_nonce_zero _ _ _).2 h]; exact onSlots_zero _ _
      · funext P j
        cases P <;> simp [Ctx.marks, onSlots, OnSide]
    erw [φ]
    refine Coupled.pure ⟨rfl, simRel_mark w al R hq rfl ?_⟩
    simp only [Ledger.stage, ho', cf, ← cl]
    simp only [Ledger.record, sp, n2, n3]
    by_cases h : L.Clean a false ∧ (w' = x.w1 a ∧ δ = 0 ∧ v' = v) ∧ X.Γ.σ.ClearY (leakY (y a) (scale c X.s.1)) <;> simp [h]
end ExactSeeds.Proof.Reduce
