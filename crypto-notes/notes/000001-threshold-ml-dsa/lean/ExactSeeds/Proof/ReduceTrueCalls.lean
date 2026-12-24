import ExactSeeds.Proof.ReduceTrueFacts
/-! # The calls after a batch has gone on, on the true wires and on the table -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx} {L : Ledger X} {h : Held X.ρ} {y : Nonces} {T : Tab (Cell.V (X := X))} {a : Name}

/-- Both sides give one answer and keep their states. -/
theorem true_still {x : VCall X} (g : x.isGo = false) (s : Stored L h y T) (v : x.Ans) (e1 : rawOp X.truth x L h = pure (v, h))
    (e2 : Gives Cell.law T (ahead x L y) (v, y)) (e : Echoes (L.record x v) h) :
    Coupled (fun r r' => r.1 = r'.1 ∧ TrueRel (L.record x r.1) r.2 r'.2) 1 0 (opOf X.truth noHost x L (h, ()))
      (taped Cell.law ahead x L (y, T)) := by
  rw [opOf, taped, e1, e2]
  exact Coupled.map (Coupled.pure ⟨rfl, s.record g v, e⟩)
variable (w : L.Wf) (s : Stored L h y T) (e : Echoes L h)
include w s e

theorem true_spoil {b r} (al : L.Allowed (.spoil b r)) :
    Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record (.spoil b r) q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost (.spoil b r) L (h, ())) (taped Cell.law ahead (.spoil b r) L (y, T)) := by
  obtain ⟨z, n, q⟩ := Ledger.req_eq_some.1 al.1
  obtain ⟨made, ζ, ω, l⟩ := s.laid b r z n q
  refine true_still rfl s (some (made, ζ, ω)) (by rw [← l.spoils]; rfl) ?_ ?_
  · simp only [ahead, lazily, q, Option.elim]
    exact (s.made q l).bind ((Gives.call l.coins).bind (l.masked.gives.bind (Gives.pure _ _)))
  · exact e.grow w (al.le _) (fun _ _ _ => .inl) (fun _ _ _ _ _ => .inl) (fun _ _ _ _ _ _ => .inl) (fun _ _ _ => .inl)
      (fun _ _ _ => .inl) fun _ _ => .inl
theorem true_settle {m} (al : L.Allowed (.settle a m)) :
    Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record (.settle a m) q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost (.settle a m) L (h, ())) (taped Cell.law ahead (.settle a m) L (y, T)) := by
  refine true_still rfl s (tops (X.w (h.nonce a))) rfl (by rw [← s.nonce a al.1]; exact Gives.pure _ _) ?_
  refine e.grow w (al.le _) (fun a' m' v q => ?_) (fun _ _ _ _ _ => .inl) (fun _ _ _ _ _ _ => .inl) (fun _ _ _ => .inl)
    (fun _ _ _ => .inl) fun _ _ => .inl
  by_cases c : a' = a
  · subst c
    cases (update_self a' _ L.settled).symm.trans q
    exact .inr rfl
  · exact .inl ((update_of_ne c ..).symm.trans q)
theorem true_shift {side c δ} (al : L.Allowed (.shift a side c δ)) :
    Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record (.shift a side c δ) q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost (.shift a side c δ) L (h, ())) (taped Cell.law ahead (.shift a side c δ) L (y, T)) := by
  obtain ⟨ζ, p, n, q, gp, g1, g2, g3⟩ := s.slots w (w.settled a al.1).1
  refine true_still rfl s (shiftOf h a side c δ) rfl ?_ ?_
  · obtain ⟨ζ', g', o⟩ : ∃ ζ', Gives Cell.law T (sideT L a side) ζ' ∧ ∀ P, OnSide side P → ζ' P = ζ P := by
      cases side
      · exact ⟨_, g1.map _, fun P o => by cases P <;> simp_all [OnSide]⟩
      · exact ⟨_, g2.bind (g3.bind (Gives.pure _ _)), fun P o => by cases P <;> simp_all [OnSide]⟩
    have : shiftOf h a side c δ = onSlots X.Γ.σ side fun P j => ζ' P j + X.offsets (y a) c δ p P j := by
      funext P j
      simp only [shiftOf, onSlots, q, slotForm_shift]
      split_ifs with k
      · rw [o P k.1]
      · rfl
    rw [this]
    exact gp.bind (g'.bind (Gives.pure _ _))
  · refine e.grow w (al.le _) (fun _ _ _ => .inl) (fun a' s' c' δ' v q => ?_) (fun _ _ _ _ _ _ => .inl) (fun _ _ _ => .inl)
      (fun _ _ _ => .inl) fun _ _ => .inl
    have q := (update₂_apply ..).symm.trans q
    split_ifs at q with k
    · obtain ⟨rfl, rfl⟩ := k
      cases q; exact .inr rfl
    · exact .inl q
theorem true_mark {side v c u} (al : L.Allowed (.mark a side v c u)) :
    Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record (.mark a side v c u) q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost (.mark a side v c u) L (h, ())) (taped Cell.law ahead (.mark a side v c u) L (y, T)) := by
  obtain ⟨δ, v₀, k⟩ := al.2.2.1
  obtain ⟨ζ, p, n, q, -⟩ := s.slots w (w.owns_att al.2.1)
  refine true_still rfl s (markAt h a side u) rfl ?_ ?_
  · have : markAt h a side u = L.markAns y a side c u := by
      rw [Ledger.markAns, k, Option.elim, ← e.shift a side c δ v₀ k, shiftOf, markAt, q]
      exact slotForm_mark ..
    rw [this]; exact Gives.pure _ _
  · refine e.grow w (al.le _) (fun _ _ _ => .inl) (fun _ _ _ _ _ => .inl) (fun a' s' v' c' u' φ q => ?_) (fun _ _ _ => .inl)
      (fun _ _ _ => .inl) fun _ _ => .inl
    have q := (update₂_apply ..).symm.trans q
    split_ifs at q with k
    · obtain ⟨rfl, rfl⟩ := k
      cases q; exact .inr rfl
    · exact .inl q
theorem true_release {c} (al : L.Allowed (.release a c)) :
    Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record (.release a c) q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost (.release a c) L (h, ())) (taped Cell.law ahead (.release a c) L (y, T)) := by
  obtain ⟨-, -, -, m, v, V, mm, k, rfl, -⟩ := id al
  refine true_still rfl s (X.z (h.nonce a) (X.chal m v).2) rfl
    (by rw [← s.nonce a (w.settled a (by simp [k])).1]; exact Gives.pure _ _) ?_
  refine e.grow w (al.le _) (fun _ _ _ => .inl) (fun _ _ _ _ _ => .inl) (fun _ _ _ _ _ _ => .inl) (fun _ _ _ => .inl)
    (fun _ _ _ => .inl) fun a' z q => ?_
  by_cases c : a' = a
  · subst c
    refine .inr fun m' v' k' => ?_
    cases k.symm.trans k'
    exact Option.some.inj ((update_self a' _ L.response).symm.trans q)
  · exact .inl ((update_of_ne c ..).symm.trans q)
end ExactSeeds.Proof.Reduce
