import Refine.Graupel.Proof.GameRel
/-! # The model's signing steps in outline -/
noncomputable section
namespace Refine.Graupel.GameStepWModel
open Classical Common Function _root_.Graupel Refine.Graupel

variable {E : Evaluator} (O : Table') (F : Primitives E) (K : Party → Key) (seed : Seed)

theorem support_map {n : ℕ} {β γ : Type} (L : Fin n → Option β) (f : Fin n → β → γ) :
    support (fun k => (L k).map (f k)) = support L := by
  ext k; simp [support]

/-- W2 ends in a refusal, a dropped batch, or the shares of v for the live attempts. -/
theorem step_openers (s : State E) (r : ℕ) (t : Task) (rid view : Digest) (μ : Bytes) (x : Bodies)
    (kept : ByAttempt (Kept E)) (o : Attempt → ByParty Opener) (hs : s.run r = .opened t rid view μ x kept)
    (ha : s.Alive rid) :
    let y := value (answers O F K) seed (step s r (.openers o))
    y = (.dropped, (s.put r .idle).store rid .dropped) ∨ (∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a)) ∧
      ∃ view' live ys, y = (.valueShares ys, s.put r (.told t rid view' live)) ∧ support ys = support live := by
  dsimp only
  simp only [step, hs, ha, not_true, if_false]
  split_ifs with h1 <;> (try simp only [value_bind]) <;> (try split_ifs)
  all_goals first
    | exact .inl rfl
    | (simp only [value_bind, value_map, value_hash, value_forEach]
       exact .inr ⟨fun a => (h1 a).1, _, _, _, rfl, support_map _ _⟩)

/-- W3 ends in a dropped batch, or the responses, with the run idle. -/
theorem step_values (s : State E) (r : ℕ) (t : Task) (rid view : Digest) (live : ByAttempt (Kept E × Pick))
    (v : ByAttempt (Fin P4)) (hs : s.run r = .told t rid view live) (ha : s.Alive rid) :
    let y := value (answers O F K) seed (step s r (.values v))
    y = (.dropped, (s.put r .idle).store rid .dropped) ∨
      On (fun a => (live a).isSome) v ∧ ∃ ys, y = (.responseShares ys, s.put r .idle) := by
  dsimp only
  simp only [step, hs, ha, not_true, if_false]
  split_ifs with h1 <;> (try simp only [value_bind, value_map, value_hash])
  all_goals first | exact .inl rfl | exact .inr ⟨h1, _, rfl⟩

/-- W1 ends in a refusal, or takes the attempts out of the batch. -/
theorem step_sign (s : State E) (r : ℕ) (t : Task) (rid view : Digest) (x : Bodies) (kept : ByAttempt (Kept E))
    (S : Finset Party) (I : Finset Attempt) (msg : Bytes) (hs : s.run r = .idle)
    (hb : s.batch rid = some (.ready t view x kept)) :
    let y := value (answers O F K) seed (step s r (.sign S rid I msg))
    y = (.refused, s) ∨ (∀ a ∈ I, (kept a).isSome) ∧ ∃ view' μ masked gates, y = (.openers view' masked gates,
      (s.put r (.opened t rid view' μ x fun a => if a ∈ I then kept a else none)).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a)) := by
  dsimp only
  simp only [step, hs, hb]
  split_ifs with h1 <;> (try simp only [value_bind])
  all_goals first | exact .inl rfl | exact .inr ⟨h1.2.2, _, _, _, _, rfl⟩

attribute [local irreducible] each pickChallenge commitW gated shareValue shareResponse pad openAll forEach digest in
theorem noDraw_step (s : State E) (r : ℕ) (x : Input) (hx : ∀ t, x ≠ .start t) : NoDraw (step s r x) := by
  unfold _root_.Graupel.step
  split
  · exact absurd rfl (hx _)
  all_goals (repeat' (first | exact noDraw_pure _ | exact noDraw_call _ | exact noDraw_hash _ | exact noDraw_oracle _ | exact noDraw_coins _ _ _ _ | exact noDraw_pad _ _ _ _ | exact noDraw_gated _ _ _ _ | exact noDraw_digest _ _ | exact noDraw_pickChallenge _ _ _ | exact noDraw_commitW _ _ _ _ _ _ | exact noDraw_shareValue _ _ _ _ _ | exact noDraw_shareResponse _ _ _ _ _ _ | exact trivial | intro _ | (apply noDraw_forEach) | (apply noDraw_openAll) | (apply noDraw_each) | (apply noDraw_mapM) | (apply noDraw_ite) | (apply noDraw_map) | (apply noDraw_bind) | split))

/-- A step on an input other than a start draws nothing, so the seed does not matter. -/
theorem value_step_seed (s : State E) (r : ℕ) (x : Input) (hx : ∀ t, x ≠ .start t) :
    value (answers O F K) seed (step s r x) = value (answers O F K) 0 (step s r x) :=
  value_noDraw _ (noDraw_step s r x hx) _ _
end Refine.Graupel.GameStepWModel
