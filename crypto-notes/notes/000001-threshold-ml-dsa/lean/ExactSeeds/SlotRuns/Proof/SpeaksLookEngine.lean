import ExactSeeds.SlotRuns.Proof.SpeaksDefs
/-! The answers of the ideal engine to Top and to looks. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}
open ExactSeeds.Proof (MayLook ShiftAt MarkAt Next challenges_eq)

/-- The program gives the value `r` and moves the ideal engine from `s` to `s'`, with no draw. -/
def Gives (μ : X.G.Streams) {α : Type} (q : Prog X.Right (Right.Ans X) α) (s : X.St) (r : α) (s' : X.St) : Prop :=
  ∀ (W : VaultLog X.G) (T : X.Tb), lawWith (beside (X.inner (vaultReal μ)) (ro X.G.uniform)) q ((s, W), T) = .pure (r, (s', W), T)
theorem gives_pure {α : Type} (r : α) (s : X.St) : Gives μ (pure r) s r s := fun _ _ => lawWith_pure _ _ _
theorem gives_ask {z r} {s s' : X.St} (h : X.engine z s = .pure (r, s')) : Gives μ (X.asks z) s r s' := fun W T => by
  rw [asks, lawWith_call]
  simp only [beside, inner, h, PMF.pure_map]
theorem gives_each {α : Type} {l : ℕ} (f : Fin l → Prog X.Right (Right.Ans X) α) (r : Fin l → α) (I : ℕ → X.St → Prop)
    (h : ∀ (b : Fin l) s, I b s → ∃ s', Gives μ (f b) s (r b) s' ∧ I (b + 1) s') {s : X.St} (h₀ : I 0 s) :
    ∃ s', Gives μ (each l f) s r s' ∧ I l s' := by
  induction l generalizing I s with
  | zero => exact ⟨s, by rw [Subsingleton.elim r Fin.elim0]; exact gives_pure _ _, h₀⟩
  | succ l ih =>
    obtain ⟨s₁, g₁, i₁⟩ := h 0 s h₀
    obtain ⟨s₂, g₂, i₂⟩ := ih (fun b => f b.succ) (fun b => r b.succ) (fun b => I (b + 1)) (fun b s => h b.succ s) i₁
    refine ⟨s₂, fun W T => ?_, i₂⟩
    rw [each_succ, lawWith_seq, g₁, PMF.pure_bind, lawWith_seq, g₂, PMF.pure_bind]
    exact (lawWith_pure _ _ _).trans (congrArg (fun z => PMF.pure (z, (s₂, W), T)) (Fin.cons_self_tail r))

theorem law_pure {α : Type} (r : α) : LowerBounds.Exact.law (pure r) = .pure r := Env.law_pure _ _
theorem engine_top (z : Name) (s : X.St) :
    X.engine (.top z) s = .pure (if s.settled z ≠ none then .tops (X.topOf z s.values) else .refused, s) := by
  simp only [engine, Protocol.host]
  split_ifs <;> exact law_pure _
/-- The state after Shift has shown `y` with the errors `δ`. -/
def afterShift (s : X.St) (r : RunReq X.Γ.N) (w : List Reply) (b : ℕ) (side : Bool) (δ : PerSlot (ℕ → Fp)) (y : PerSlot Fp) : X.St :=
  { s with
    seen := (r, w, b, .shifts y) :: s.seen
    errors := update s.errors (r.attempts.getD b default) (update (s.errors (r.attempts.getD b default)) side (some δ)) }
theorem engine_shift {s : X.St} {r w b side} (δ : PerSlot (ℕ → Fp)) (m : MayLook X.Γ X.C s r w b) (h : ShiftAt X.Γ s r w b side)
    (e : s.errors (r.attempts.getD b default) side = none) :
    let y := onSlots X.Γ.σ side fun P l => (s.values.slots (r.attempts.getD b default) P l).shift P
      (shiftsOf X.s (chalOf X.Γ X.H X.pk r w.head? b).2 P) (δ P l)
    X.engine (.look r w b δ) s = .pure (.value (.shifts y), afterShift s r w b side δ y) := by
  intro y
  simp only [engine, Protocol.host]
  unfold MayLook at m
  rw [if_pos m, challenges_eq X.Γ X.pk (fun _ => rfl), pure_bind]
  cases side
  · obtain ⟨w, rfl⟩ := h
    simp only [e, Option.getD_none]
    exact law_pure _
  · obtain ⟨w, z, φ, rfl, k, k'⟩ := h
    simp only [e, Option.getD_none]
    rw [if_pos ⟨k, k'⟩]
    exact law_pure _
theorem Reach.afterShift {s : X.St} {r w b side} (h : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf s) (δ : PerSlot (ℕ → Fp)) (y)
    (m : MayLook X.Γ X.C s r w b) (k : ShiftAt X.Γ s r w b side) (e : s.errors (r.attempts.getD b default) side = none) :
    Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf (afterShift s r w b side δ y) := by
  have n := Next.shift (cap := X.cap) (E := hintOf X.Γ X.H X.pk) (T := X.topOf) r w b side δ y s.values m k
  rw [e] at n
  exact .step h n fun _ _ => rfl
theorem engine_mark {s : X.St} {r w b} {side : Bool} {z : ℕ → PerSlot Fp} (δ : PerSlot (ℕ → Fp)) (m : MayLook X.Γ X.C s r w b)
    (h : MarkAt w b side) (e : s.errors (r.attempts.getD b default) side ≠ none) (q : w[if side then 3 else 1]? = some (.shifts z)) :
    let y := onSlots X.Γ.σ side fun P l => (s.values.slots (r.attempts.getD b default) P l).mark (z b P l)
    X.engine (.look r w b δ) s = .pure (.value (.marks y), { s with seen := (r, w, b, .marks y) :: s.seen }) := by
  intro y
  simp only [engine, Protocol.host]
  unfold MayLook at m
  rw [if_pos m, challenges_eq X.Γ X.pk (fun _ => rfl), pure_bind]
  cases side
  · obtain ⟨w, z', rfl⟩ := h
    obtain rfl : z' = z := by simpa using q
    simp only
    rw [if_pos e]
    exact law_pure _
  · obtain ⟨w, z₀, φ, z', rfl, k⟩ := h
    obtain rfl : z' = z := by simpa using q
    simp only
    rw [if_pos k, if_pos e]
    exact law_pure _
theorem Reach.afterMark {s : X.St} {r w b side} (h : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf s) (y)
    (m : MayLook X.Γ X.C s r w b) (k : MarkAt w b side) (e : s.errors (r.attempts.getD b default) side ≠ none) :
    Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf { s with seen := (r, w, b, .marks y) :: s.seen } :=
  .step h (.mark r w b side y s.values m k e) fun _ _ => rfl
end ExactSeeds.SlotRuns.Proof.Setup
