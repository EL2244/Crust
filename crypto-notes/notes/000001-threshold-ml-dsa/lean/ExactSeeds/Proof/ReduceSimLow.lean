import ExactSeeds.Proof.ReduceSimRange
/-! # Low, under the simulator -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open LowerBounds.Exact (law fixedHash plainWorld)
variable {X : Ctx} {L : Ledger X} {y : Nonces} {m : Name → Option Gate} {x : Sim X.ρ} {o o' : Online.State Online.Truth}
  {a g : Name} {msg : Bytes} {w : Tops} {c : Chal} {P : Finset Place} {mm : Gate}

/-- The simulator once the attempt has opened its low part under the hidden summand `mm`. -/
abbrev openAt (L : Ledger X) (y : Nonces) (x : Sim X.ρ) (a g : Name) (w : Tops) (c : Chal) (mm : Gate) : Sim X.ρ :=
  { x with opened := update x.opened a (some (L.window y a g w c mm)) }
/-- The values at the new places. -/
abbrev newPlaces (L : Ledger X) (y : Nonces) (a g : Name) (c : Chal) (P : Finset Place) (mm : Gate) : Vec 6 Fq :=
  fun k => if k ∈ P ∧ L.shown a k = none then modq (L.openedV y a g c mm) k else 0
theorem lowAns_fst : (L.lowAns y a g w c P mm).1 = newPlaces L y a g c P mm := rfl
/-- Each place that has shown holds the opened value. -/
theorem merge_opened (hv : ∀ k V, L.shown a k = some V → modq (L.openedV y a g c mm) k = V) {k V}
    (h : L.merge a P (newPlaces L y a g c P mm) k = some V) : modq (L.openedV y a g c mm) k = V := by
  rcases e : L.shown a k with _ | V'
  · simp only [Ledger.merge, newPlaces, e, Option.none_or, and_true] at h
    split_ifs at h
    exact Option.some.inj h
  · simp only [Ledger.merge, e, Option.some_or] at h
    rw [← Option.some.inj h]
    exact hv k V' e
theorem merged_univ (hv : ∀ k V, L.shown a k = some V → modq (L.openedV y a g c mm) k = V) :
    L.merged a univ (newPlaces L y a g c univ mm) = modq (L.openedV y a g c mm) := by
  funext k
  rcases e : L.merge a univ (newPlaces L y a g c univ mm) k with _ | V
  · simp [Ledger.merge] at e
  · rw [Ledger.merged, e, merge_opened hv e]; rfl
/-- The band that the simulator shows is the opened value less `u`. -/
theorem band_opened (hn : x.named g = L.named g) (hl : lift (modq (L.openedV y a g c mm)) = L.openedV y a g c mm) :
    simBand (openAt L y x a g w c mm) a g (L.doubtOf a w c (modq (L.openedV y a g c mm))) = fun k =>
      if k ∈ L.doubtOf a w c (modq (L.openedV y a g c mm)) then modq (L.openedV y a g c mm) k - (X.u (y a) c k : ℤ) else 0 := by
  funext k
  rw [simBand]
  split_ifs with hk
  · rw [Ledger.doubtOf, hl] at hk
    split_ifs at hk with b
    · simp only [update_self, Ledger.window, if_pos b, Option.bind_some, if_pos hk, Option.elim, hn, modq, Ledger.openedV]
      push_cast
      ring
    · simp at hk
  · rfl
/-- The simulator's answer to Low. -/
theorem lowAns_eq (hn : x.named g = L.named g) (hl : lift (modq (L.openedV y a g c mm)) = L.openedV y a g c mm)
    (hv : ∀ k V, L.shown a k = some V → modq (L.openedV y a g c mm) k = V) :
    L.lowAns y a g w c P mm = (newPlaces L y a g c P mm, if P = univ ∧ L.whole a = none then
      simBand (openAt L y x a g w c mm) a g (L.doubtOf a w c (L.merged a P (newPlaces L y a g c P mm))) else 0) := by
  refine Prod.ext rfl ?_
  show (if P = univ ∧ L.whole a = none then fun k => if k ∈ L.doubtOf a w c (L.merged a P (newPlaces L y a g c P mm)) then
    L.merged a P (newPlaces L y a g c P mm) k - (X.u (y a) c k : ℤ) else 0 else 0) = _
  dsimp only
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    rw [merged_univ hv, band_opened hn hl]
  · rfl

/-- The relation after Low. -/
theorem SimRel.after_low (R : SimRel L y m x o) (hs : L.settled a = some (msg, w)) (hc : c = (X.chal msg w).2)
    (al : L.Allowed (.low a g w c P)) (hl : lift (modq (L.openedV y a g c mm)) = L.openedV y a g c mm)
    (hv : ∀ k V, L.shown a k = some V → modq (L.openedV y a g c mm) k = V)
    (hw : ∀ V b, L.whole a = some (V, b) → simBand (openAt L y x a g w c mm) a g (L.doubtOf a w c V) = b)
    (h1 : o'.attempts.length = o.attempts.length) (h2 : o'.log = o.log)
    (h3 : ∀ a', L.Att a' → ∃ ct c' msg', o'.attempts[x.index a']? =
      some ⟨⟨y a', ct, c'⟩, (L.record (.low a g w c P) (L.lowAns y a g w c P mm)).stage a', msg'⟩ ∧
      ∀ msg'' w', L.settled a' = some (msg'', w') → msg' = msg'' ∧ ct = (X.chal msg'' w').1 ∧ c' = (X.chal msg'' w').2) :
    SimRel (L.record (.low a g w c P) (L.lowAns y a g w c P mm)) y (update m a (some mm)) (openAt L y x a g w c mm) o' := by
  have le := al.le (L.lowAns y a g w c P mm)
  refine ⟨R.next.trans h1.symm, R.inj, h3, R.owner, R.z, R.named, R.top, R.shifted, R.marked, R.marks, ?_, ?_, ?_, ?_,
    R.response, h2 ▸ covers_le le R.log⟩
  · intro a' h
    replace h : update L.low a (some g) a' = none := h
    have q : a' ≠ a := fun e => by rw [e, update_self] at h; cases h
    rw [update_of_ne q] at h
    exact ⟨(update_of_ne q ..).trans (R.shut a' h).1, (update_of_ne q ..).trans (R.shut a' h).2⟩
  · intro a' g' msg' w' h h'
    replace h : update L.low a (some g) a' = some g' := h
    replace h' : L.settled a' = some (msg', w') := h'
    by_cases q : a' = a
    · subst q
      rw [update_self] at h
      rw [hs] at h'
      obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      rw [← hc]
      exact ⟨mm, update_self .., update_self ..⟩
    · rw [update_of_ne q] at h
      obtain ⟨m', q1, q2⟩ := R.opened a' g' msg' w' h h'
      exact ⟨m', (update_of_ne q ..).trans q1, (update_of_ne q ..).trans q2⟩
  · intro a' k V h
    replace h : update L.shown a (L.merge a P (newPlaces L y a g c P mm)) a' k = some V := h
    by_cases q : a' = a
    · subst q
      rw [update_self] at h
      exact ⟨_, update_self .., merge_opened hv h⟩
    · rw [update_of_ne q] at h
      obtain ⟨p, q1, q2⟩ := R.shown a' k V h
      exact ⟨p, (update_of_ne q ..).trans q1, q2⟩
  · intro a' g' msg' w' V b h h' h''
    replace h : update L.low a (some g) a' = some g' := h
    replace h' : L.settled a' = some (msg', w') := h'
    replace h'' : update L.whole a ((L.whole a).or (if P = univ then
      some (L.merged a P (newPlaces L y a g c P mm), (L.lowAns y a g w c P mm).2) else none)) a' = some (V, b) := h''
    show simBand _ a' g' (L.doubtOf a' w' (X.chal msg' w').2 V) = b
    by_cases q : a' = a
    · subst q
      rw [update_self] at h h''
      rw [hs] at h'
      obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      rw [← hc]
      rcases e : L.whole a' with _ | ⟨V', b'⟩
      · rw [e, Option.none_or, lowAns_eq (x := x) (R.named _) hl hv] at h''
        split_ifs at h'' with p p'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h'')
          rfl
        · exact absurd ⟨p, e⟩ p'
      · rw [e, Option.some_or] at h''
        exact hw V b (e.trans h'')
    · rw [update_of_ne q] at h h''
      rw [← R.whole a' g' msg' w' V b h h' h'']
      funext k
      simp only [simBand, update_of_ne q]

theorem simStep_low (ok : X.Ok) (e : Rho → Mat) (a g : Name) (w : Tops) (c : Chal) (P : Finset Place) :
    SimStep X e (.low a g w c P) := by
  rintro L ⟨y, m⟩ ⟨x, o⟩ wf al R
  replace R : SimRel L y m x o := R
  obtain ⟨⟨msg, hs, hc⟩, c0, mt, hg, -, same, -⟩ := id al
  have hl (mm : Gate) : lift (modq (L.openedV y a g c mm)) = L.openedV y a g c mm := hc ▸ R.lift_opened ok wf hs c0 hg mm
  have ne (ans) (a') (q : a' ≠ a) : (L.record (.low a g w c P) ans).stage a' = L.stage a' :=
    stage_congr rfl rfl rfl (update_of_ne q ..) rfl rfl rfl
  have self (ans) : (L.record (.low a g w c P) ans).low a = some g := update_self ..
  rcases lo : L.low a with _ | g'
  · have sn : L.settled a ≠ none := by simp [hs]
    have ha := (wf.settled a sn).1
    have ho : L.Owns a := wf.owns_of_shift (wf.mark_shift mt)
    have wn : L.whole a = none := not_not.1 fun n => wf.whole_low n lo
    have rn : L.response a = none := not_not.1 fun n => (wf.response a n).2 wn
    have hv (mm : Gate) (k V) (h : L.shown a k = some V) : modq (L.openedV y a g c mm) k = V :=
      absurd lo (wf.shown a k (by simp [h]))
    obtain ⟨ct, c', msg', q, hq⟩ := R.entry a ha
    obtain ⟨rfl, hct, hc'⟩ := hq msg w hs
    obtain rfl : c = c' := hc.trans hc'.symm
    have st : L.stage a = .nonce true (decide (L.Clean a true)) := by
      simp [Ledger.stage, (wf.settled_live sn).1, ho, rn, lo, mt, c0]
    rw [st] at q
    have tw : w = tops (X.w (y a)) := (R.top a _ w hs).2
    have win : X.online (.inr (.window (x.index a) (x.named g))) o = (unif Gate).map fun mm => (some (L.window y a g w c mm),
        o.put (x.index a) ⟨⟨y a, ct, c⟩, .opened (decide (L.Clean a true)), msg'⟩) := by
      rw [R.named, online_window q (wf.named_range hg)]
      dsimp only
      rw [← tw]
      simp only [decide_eq_true_eq]
      rfl
    have e1 : eager X (.low a g w c P) L (y, m) = (unif Gate).map fun mm =>
        (L.lowAns y a g w c P mm, y, update m a (some mm)) := by
      simp only [eager, (R.shut a lo).2, Option.elim]
    have e2 : opOf (X.sim e) X.online (.low a g w c P) L (x, o) = (unif Gate).map fun mm =>
        (L.lowAns y a g w c P mm, openAt L y x a g w c mm,
          o.put (x.index a) ⟨⟨y a, ct, c⟩, .opened (decide (L.Clean a true)), msg'⟩) := by
      simp only [opOf, rawOp, simValues, (R.shut a lo).1, lawWith_map]
      rw [lawWith_ask_map e win]
      simp only [lawWith_pure, PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun mm => ?_)
      dsimp only [comp_def]
      rw [lowAns_eq (x := x) (R.named g) (hl mm) (hv mm)]
      rfl
    rw [e1, e2]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro mm _ rfl
    refine ⟨rfl, R.after_low hs hc al (hl mm) (hv mm) (fun V b h => by simp [wn] at h) (put_length ..) rfl ?_⟩
    refine R.entry_put (L' := L.record (.low a g w c P) (L.lowAns y a g w c P mm)) ha rfl (fun a' q => ⟨ne _ a' q, rfl⟩) ?_
      (fun msg'' w' h => hq msg'' w' h) _
    have ho' : (L.record (.low a g w c P) (L.lowAns y a g w c P mm)).Owns a := ho
    simp only [Ledger.stage, self, ho']
    simp [Ledger.record, (wf.settled_live sn).1, rn]
    rfl
  · obtain rfl := same g' lo
    obtain ⟨mm, q1, q2⟩ := R.opened a g' msg w lo hs
    rw [← hc] at q2
    have xe : openAt L y x a g' w c mm = x := by simp only [openAt, ← q2, update_eq_self]
    have hv (k V) (h : L.shown a k = some V) : modq (L.openedV y a g' c mm) k = V := by
      obtain ⟨p, p1, p2⟩ := R.shown a k V h
      rw [← p2, ← Option.some.inj (q2.symm.trans p1)]
      rfl
    have e1 : eager X (.low a g' w c P) L (y, m) = .pure (L.lowAns y a g' w c P mm, y, update m a (some mm)) := by
      simp only [eager, q1, Option.elim]
      exact PMF.pure_map _ _
    have e2 : opOf (X.sim e) X.online (.low a g' w c P) L (x, o) =
        .pure (L.lowAns y a g' w c P mm, openAt L y x a g' w c mm, o) := by
      simp only [opOf, rawOp, simValues, q2, lawWith_map, lawWith_pure, PMF.pure_map]
      rw [lowAns_eq (x := x) (R.named g') (hl mm) hv, xe]
      unfold simBand
      rw [q2]
      rfl
    rw [e1, e2]
    refine Coupled.pure ⟨rfl, R.after_low hs hc al (hl mm) hv (fun V b h => ?_) rfl rfl fun a' h => ?_⟩
    · rw [xe, hc]; exact R.whole a g' msg w V b lo hs h
    · rw [stage_congr (L := L) (L' := L.record (.low a g' w c P) _) (a := a') rfl rfl rfl ?_ rfl rfl rfl]
      · exact R.entry a' h
      · show update L.low a (some g') a' = L.low a'
        rw [← lo, update_eq_self]
end ExactSeeds.Proof.Reduce
