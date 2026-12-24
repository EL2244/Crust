import ExactSeeds.SlotRuns.Proof.HonestDefs
/-! The outcomes over the ideal engine, in terms of the values that the batches draw. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Completes (Outcome Session Fits)
open LowerBounds.Exact (law)
open ExactSeeds.Proof.Runs ExactSeeds.Proof.Loop
variable {E : Scene} {α β : Type} {st : E.St} {q : BatchReq E.Γ.N} {z : E.ρ.Z} {named : ℕ → Vec 6 ℤ} {x : Session E.Γ E.ρ} {k g : ℕ}

/-- The outcome in which the message alone is signed and the output is the one pair given. -/
def signedOnly (msg : Bytes) (o : Option Sig) : Outcome := (o, {y | ∃ σ ∈ o, y = (msg, σ)}, {msg})
variable (E x k g) in
/-- The values after the first batch. -/
abbrev firstLaw : PMF (Held E.ρ) := law (E.vals.go 0 (x.first k g) x.z x.named (Held.empty E.ρ))
variable (E x) in
/-- The values after the second batch. -/
abbrev secondLaw (h : Held E.ρ) : PMF (Held E.ρ) := law (E.vals.go 1 (second x) x.z 0 h)
variable (E x k g) in
/-- The state after the first batch. -/
abbrev opened (h : Held E.ρ) (p : Bool) : E.St := batched (approvedBy x.S x.msg (Protocol.State.start (Held.empty E.ρ))) (x.first k g) h p

theorem mem_go {b h y} (hy : y ∈ (law (E.vals.go b q z named h)).support) : ∃ k f g ω ζ, y = laid E q b named h k f g ω ζ := by
  simp only [go_eq, law_bind, law_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
  obtain ⟨k, -, f, -, g, -, ω, -, ζ, -, e⟩ := hy
  exact ⟨k, f, g, ω, ζ, e⟩
theorem law_after_batch (h : MayBatch st q named) (K : Completes.Driver E.Γ E.ρ α) (F : α × E.St → β) (ν : Held E.ρ → PMF β)
    (hν : ∀ y p, law (F <$> K.serve E.host (batched st q y p)) = ν y) :
    law (F <$> (Completes.batch E.Γ E.ρ E.C st.batches.length q z named >>= fun _ => K).serve E.host st) =
      (law (E.vals.go st.batches.length q z named st.values)).bind ν := by
  obtain ⟨p, e⟩ := serve_batch (z := z) h
  rw [serve_seq, e]
  simp only [bind_assoc, pure_bind, map_bind, law_bind, hν]
theorem law_after_first (F : Fits E.C E.s x) (hc : k ≤ E.cap) (K : Completes.Driver E.Γ E.ρ α) (G : α × E.St → β)
    (ν : Held E.ρ → PMF β) (hν : ∀ y p, law (G <$> K.serve E.host (opened E x k g y p)) = ν y) :
    law (G <$> (Completes.toAll E.Γ E.ρ E.C x.S (.approve · x.msg) >>= fun _ =>
      Completes.batch E.Γ E.ρ E.C 0 (x.first k g) x.z x.named >>= fun _ => K).serve E.host (Protocol.State.start (Held.empty E.ρ))) =
      (firstLaw E x k g).bind ν := by
  obtain ⟨_, _, e, rfl⟩ := ends_approve (E := E) x.S x.msg (Protocol.State.start (Held.empty E.ρ))
  rw [serve_seq, e, pure_bind]
  exact law_after_batch (z := x.z) (mayBatch_first (Blank.start.approve _ _) F.sets.1 ⟨F.sets.2.1, F.sets.2.2.1⟩ F.named hc) K G ν hν
/-- What the first run leaves. -/
theorem ran_first {h p o s} (hk : 0 < k) (R : Ran (x.request k g) 0 (opened E x k g h p) o s) :
    (∀ y, y ∈ s.given ↔ ∃ σ ∈ o.1, y = (x.msg, σ)) ∧ (∀ m ∈ s.signed, m = x.msg) ∧ x.msg ∈ s.signed :=
  ⟨fun y => (R.given y).trans (or_iff_right List.not_mem_nil), fun m hm => (R.settles.only m hm).resolve_left List.not_mem_nil,
    R.settles.new (0, 0) rfl (R.settled _ (List.mem_map.2 ⟨0, List.mem_range.2 hk, rfl⟩))⟩
theorem output_none {r : RunReq E.Γ.N} {h : Held E.ρ} (c : unmarked r [E.φ0 r h] = []) : output r h = none := by
  have c' : unmarked r [E.φ0 r h, E.φ1 r h] = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha =>
    List.eq_nil_iff_forall_not_mem.1 c a (mem_unmarked.2 ⟨(mem_unmarked.1 ha).1, by simpa using (mem_unmarked.1 ha).2 _ (by simp)⟩)
  rw [output, c']; rfl

theorem ideal_sign (F : Fits E.C E.s x) (hk : 0 < k) (hg : 0 < g) (hc : k ≤ E.cap) :
    Completes.outcome E.H E.C E.cap E.a E.s (Completes.sign E.H E.C · x k g) =
      (firstLaw E x k g).bind fun h => .pure (signedOnly x.msg (output (x.request k g) h)) := by
  have := law_after_first (g := g) F hc (Prod.fst <$> Completes.run E.H E.Γ E.ρ E.C E.pk (x.request k g) 0)
    (fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome))
    (fun h => .pure (signedOnly x.msg (output (x.request k g) h))) fun h p => by
      obtain ⟨o, s, e, R⟩ := ends_run (ready_request F hk hg h p)
      obtain ⟨r1, r2, r3⟩ := ran_first hk R
      rw [serve_map, e, map_pure, map_pure, law_pure, outcome_eq r1 r2 r3, R.out]; rfl
  unfold Completes.outcome Completes.sign Completes.opening
  simp only [map_bind] at this ⊢
  exact this
variable (E x) in
/-- The outcome after the first batch of a session that may carry the kept part. -/
def carriedLaw (h : Held E.ρ) : PMF Outcome :=
  if unmarked (x.request 1 1) [E.φ0 (x.request 1 1) h] = [] then
    (secondLaw E x h).bind fun h' => .pure (signedOnly x.msg (output (again x) h'))
  else .pure (signedOnly x.msg (output (x.request 1 1) h))
theorem ideal_carried (F : Fits E.C E.s x) (carry : E.Γ.carry = true) (hc : 2 ≤ E.cap) :
    Completes.outcome E.H E.C E.cap E.a E.s (Completes.signCarried E.H E.C · x) = (firstLaw E x 1 1).bind (carriedLaw E x) := by
  have := law_after_first (k := 1) (g := 1) F (Nat.le_of_succ_le hc) (afterFirst x)
    (fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome)) (carriedLaw E x) fun h p => by
      obtain ⟨⟨o, v⟩, s, e, R⟩ := ends_run (ready_request F one_pos one_pos h p)
      obtain ⟨r1, r2, r3⟩ := ran_first one_pos R
      have three : v.length = 3 ↔ unmarked (x.request 1 1) [E.φ0 (x.request 1 1) h] = [] := R.three
      rw [afterFirst, serve_seq, e, pure_bind, carriedLaw]
      by_cases c : v.length = 3
      swap
      · rw [if_neg (mt three.2 c)]
        simp only [if_neg c]
        rw [serve_pure, map_pure, law_pure, outcome_eq r1 r2 r3]
        exact congrArg (fun o => PMF.pure (signedOnly x.msg o)) R.out
      obtain rfl : o = none := R.out.trans (output_none (R.three.1 c))
      obtain ⟨_, s', e', free, ev, eg, es⟩ := ends_close F.sets.2.1 carry R c
      obtain ⟨p', eb⟩ := free.batches
      rw [if_pos (three.1 c)]
      simp only [if_pos c]
      rw [serve_seq, e', pure_bind]
      have e1 : s'.batches.length = 1 := by rw [eb]; rfl
      have := law_after_batch (z := x.z) (free.mayBatch F hc) (Prod.fst <$> Completes.run E.H E.Γ E.ρ E.C E.pk (again x) 1)
        (fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome))
        (fun h' => .pure (signedOnly x.msg (output (again x) h'))) fun h' p => by
          obtain ⟨⟨o, v'⟩, s'', e'', R'⟩ := ends_run (free.ready F h' p)
          rw [serve_map, e'', map_pure, map_pure, law_pure, outcome_eq (msg := x.msg)
            (fun y => (R'.given y).trans (or_iff_right fun d => by simpa using (r1 y).1 (eg ▸ d)))
            (fun m hm => (R'.settles.only m hm).elim (fun d => r2 m (es ▸ d)) id) (R'.settles.more (es ▸ r3))]
          exact congrArg (fun o => PMF.pure (signedOnly x.msg o)) R'.out
      rw [e1, ev] at this
      exact this
  unfold Completes.outcome Completes.signCarried Completes.opening
  simp only [bind_assoc]
  exact this
end ExactSeeds.SlotRuns.Proof
