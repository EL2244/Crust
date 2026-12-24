import ExactSeeds.Proof.ReduceSimFrame
/-! # Settling and Shift, under the simulator -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
variable {X : Ctx}

/-- An attempt that has not settled has no later entry. -/
theorem unsettled {L : Ledger X} (w : L.Wf) {a : Name} (h : L.settled a = none) :
    (∀ side, L.shift a side = none) ∧ (∀ side, L.mark a side = none) ∧ L.low a = none ∧ L.response a = none :=
  ⟨fun side => not_not.1 fun n => (w.shift a side n).1 h, fun _ => not_not.1 fun n => w.mark_settled n h,
    not_not.1 fun n => w.low_settled n h, not_not.1 fun n => w.mark_settled (w.response a n).1.mark h⟩

theorem simStep_settle (e : Rho → Mat) (a : Name) (msg : Bytes) : SimStep X e (.settle a msg) := by
  rintro L ⟨y, m⟩ ⟨x, o⟩ w al R
  change SimRel L y m x o at R
  have le := al.le
  obtain ⟨ha, hs, ho, hn⟩ := al
  obtain ⟨n1, n2, n3, n4⟩ := unsettled w hn
  obtain ⟨ct, c, msg₀, q, -⟩ := R.entry a ha
  have st : L.stage a = .ready := by simp [Ledger.stage, hs, ho, n2, n3, n4, hn]
  rw [st] at q
  have e1 : eager X (.settle a msg) L (y, m) = .pure (tops (X.w (y a)), y, m) := PMF.pure_map _ _
  have e2 : opOf (X.sim e) X.online (.settle a msg) L (x, o) = .pure (tops (X.w (y a)),
      { x with w1 := update x.w1 a (tops (X.w (y a))) }, o.put (x.index a)
        ⟨⟨y a, (X.chal msg (tops (X.w (y a)))).1, (X.chal msg (tops (X.w (y a)))).2⟩, .topped, msg⟩ [(msg, none)]) := by
    simp only [opOf, rawOp, simValues, lawWith_map]
    erw [lawWith_ask]
    simp only [online_top q, PMF.pure_bind, lawWith_pure, PMF.pure_map, Option.getD_some, update_self]
  rw [e1, e2]
  refine Coupled.pure ⟨rfl, ?_⟩
  generalize ht : tops (X.w (y a)) = t
  change SimRel (L.record (.settle a msg) t) y m { x with w1 := update x.w1 a t }
    (o.put (x.index a) ⟨⟨y a, (X.chal msg t).1, (X.chal msg t).2⟩, .topped, msg⟩ [(msg, none)])
  have ne : ∀ a', a' ≠ a → (L.record (.settle a msg) t).settled a' = L.settled a' := fun a' h => update_of_ne h ..
  have self : (L.record (.settle a msg) t).settled a = some (msg, t) := update_self ..
  have old : ∀ {a' g}, L.low a' = some g → a' ≠ a := fun h e => by rw [e, n3] at h; cases h
  refine ⟨R.next.trans (put_length ..).symm, R.inj, R.entry_put (L' := L.record (.settle a msg) t) ha rfl
    (fun a' h => ⟨stage_congr rfl rfl rfl rfl rfl rfl (ne a' h), ne a' h⟩) ?_ ?_ _, R.owner, R.z, R.named, ?_, R.shifted,
    R.marked, R.marks, R.shut, ?_, R.shown, ?_, R.response, ?_⟩
  · have ho' : (L.record (.settle a msg) t).Owns a := ho
    simp only [Ledger.stage, self, ho']
    simp [Ledger.record, hs, n2, n3, n4]
  · intro msg' w' h
    rw [self] at h; cases h
    exact ⟨rfl, rfl, rfl⟩
  · intro a' msg' w' h
    by_cases q : a' = a
    · subst q; rw [self] at h; cases h
      exact ⟨update_self .., ht.symm⟩
    · rw [ne a' q] at h
      exact ⟨(update_of_ne q ..).trans (R.top a' msg' w' h).1, (R.top a' msg' w' h).2⟩
  · intro a' g msg' w' h h'
    rw [ne a' (old h)] at h'
    obtain ⟨mm, q1, q2⟩ := R.opened a' g msg' w' h h'
    refine ⟨mm, q1, q2.trans ?_⟩
    simp only [Ledger.window, (le t).clean_iff w (w.low a' g h).2.1]
    rfl
  · intro a' g msg' w' V mm h h' h''
    rw [ne a' (old h)] at h'
    rw [(le t).doubtOf w (w.low a' g h).2.1]
    exact R.whole a' g msg' w' V mm h h' h''
  · have c := covers_le (le t) R.log
    refine ⟨fun m' hm => ?_, fun m' σ hm => c.2 m' σ ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨a, t, self⟩
      · exact c.1 m' hm
    · simpa [put_log] using hm

/-- The masks of one side, under any host. -/
theorem lawWith_uniformSlots {Q κ : Type} {R : Q → Type} (g : (y : Q) → κ → PMF (R y × κ)) (σ : Slots) (S : Part → Prop)
    (k : κ) : lawWith g (uniformSlots σ S) k = (LowerBounds.Exact.law (uniformSlots σ S)).map (·, k) := by
  rw [← lawWith_via_empty g _ fun e => e.elim]
  simp only [uniformSlots, several, via_bind, via_map, via_each, via_sample, via_pure]

theorem simStep_shift (e : Rho → Mat) (a : Name) (side : Bool) (c : Chal) (δ : PerSlot (ℕ → Fp)) :
    SimStep X e (.shift a side c δ) := by
  rintro L ⟨y, m⟩ ⟨x, o⟩ w al R
  change SimRel L y m x o at R
  have le := al.le
  obtain ⟨hs, ho, hm, hn⟩ := al
  have xn : x.shifted a side = none := by rw [R.shifted, hn]; rfl
  have e1 : eager X (.shift a side c δ) L (y, m) = (LowerBounds.Exact.law (uniformSlots X.Γ.σ (OnSide side))).map fun v => (v, y, m) :=
    PMF.map_comp _ _ _
  have e2 : opOf (X.sim e) X.online (.shift a side c δ) L (x, o) = (LowerBounds.Exact.law (uniformSlots X.Γ.σ (OnSide side))).map fun v =>
      (v, { x with shifted := update x.shifted a (update (x.shifted a) side (some (v, δ))) }, o) := by
    simp only [opOf, rawOp, simValues, xn, lawWith_seq, lawWith_uniformSlots, PMF.bind_map, lawWith_pure, PMF.map_bind,
      PMF.pure_map, comp_def]
    rfl
  rw [e1, e2]
  refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
  rintro v _ rfl
  refine ⟨rfl, ?_⟩
  change SimRel (L.record (.shift a side c δ) v) y m
    { x with shifted := update x.shifted a (update (x.shifted a) side (some (v, δ))) } o
  have mn : L.mark a side = none := not_not.1 fun n => w.mark_shift n hn
  have cl : ∀ a' side', (L.record (.shift a side c δ) v).Clean a' side' ↔ L.Clean a' side' := fun a' side' =>
    ⟨fun h => ((le v).clean_iff w h.mark).1 h, (le v).clean⟩
  have st : ∀ a', (L.record (.shift a side c δ) v).stage a' = L.stage a' := fun a' => by
    have e1 : (L.record (.shift a side c δ) v).Clean a' = L.Clean a' := funext fun s => propext (cl a' s)
    unfold Ledger.stage
    rw [e1]; rfl
  refine ⟨R.next, R.inj, fun a' h => ?_, R.owner, R.z, R.named, R.top, fun a' side' => ?_, R.marked, ?_, R.shut, ?_, R.shown,
    ?_, R.response, covers_le (le v) R.log⟩
  · rw [st]; exact R.entry a' h
  · simp only [Ledger.record, update₂_apply]
    split_ifs
    · rfl
    · exact R.shifted a' side'
  · intro a' side' w' c' v' φ h
    obtain ⟨_, _, δ', v₀, -, -, q⟩ := w.mark a' side' w' c' v' φ h
    rw [R.marks a' side' w' c' v' φ h, Ledger.markAns, Ledger.markAns, (le v).shift q, q]
  · intro a' g msg' w' h h'
    obtain ⟨mm, q1, q2⟩ := R.opened a' g msg' w' h h'
    refine ⟨mm, q1, q2.trans ?_⟩
    simp only [Ledger.window, cl]
    rfl
  · intro a' g msg' w' V mm h h' h''
    rw [(le v).doubtOf w (w.low a' g h).2.1]
    exact R.whole a' g msg' w' V mm h h' h''
end ExactSeeds.Proof.Reduce
