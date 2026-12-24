import ExactSeeds.Robust.Proof.SpeaksDefs
/-! The answers of the ideal engine to Top and to looks. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}
open SlotRuns.Proof (beside)

/-- The program gives the value `b` and moves the ideal engine from `s` to `s'`, with no draw. -/
def Gives (μ : X.G.Streams) {α : Type} (q : Prog X.Right (Right.Ans X) α) (s : X.St) (b : α) (s' : X.St) : Prop :=
  ∀ (W : VaultLog X.G) (T : X.Tb), lawWith (X.rightHost μ) q ((s, W), T) = .pure (b, (s', W), T)
theorem gives_pure {α : Type} (b : α) (s : X.St) : Gives μ (pure b) s b s := fun _ _ => lawWith_pure _ _ _
theorem gives_ask {z b} {s s' : X.St} (h : X.engine z s = .pure (b, s')) : Gives μ (X.asks z) s b s' := fun W T => by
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

theorem act_law_pure {α : Type} (b : α) : LowerBounds.Exact.law (pure b) = .pure b := Env.law_pure _ _
theorem act_look_top (z : Name) (s : X.St) :
    X.engine (.top z) s = .pure (if s.settled z ≠ none then .tops (X.topOf z s.values) else .refused, s) := by
  simp only [engine, host]
  split_ifs <;> exact act_law_pure _
/-- The state after Shift has shown `y` with the errors `δ`. -/
def afterShift (s : X.St) (r : Request X.Γ) (w : List Reply) (b : ℕ) (side : Bool) (δ : PerSlot (ℕ → Fp)) (y : PerSlot Fp) : X.St :=
  { s with seen := (r, w, b, .shifts y) :: s.seen, errors := update s.errors (r.name b) (update (s.errors (r.name b)) side (some δ)) }
theorem act_look_shift {s : X.St} {w b side} (δ : PerSlot (ℕ → Fp)) (m : MayLook X.C s r w b) (h : ShiftAt s r w b side)
    (e : s.errors (r.name b) side = none) :
    let y := onSlots X.Γ.σ side fun P l => (s.values.slots (r.name b) P l).shift P
      (shiftsOf X.s (chalOf X.H X.pk r w.head? b).2 P) (δ P l)
    X.engine (.look r w b δ) s = .pure (.value (.shifts y), afterShift s r w b side δ y) := by
  intro y
  simp only [engine, host]
  unfold MayLook at m
  rw [if_pos m, challenges_eq X.pk (fun _ => rfl), pure_bind]
  cases side
  · obtain ⟨w, rfl⟩ := h
    simp only [e, Option.getD_none]
    exact act_law_pure _
  · obtain ⟨w, z, φ, rfl, k, k'⟩ := h
    simp only [e, Option.getD_none]
    rw [if_pos ⟨k, k'⟩]
    exact act_law_pure _
theorem reach_shift {s : X.St} {w b side} (h : Reach X.C X.cap (hintOf X.H X.pk) X.topOf s) (δ : PerSlot (ℕ → Fp)) (y)
    (m : MayLook X.C s r w b) (k : ShiftAt s r w b side) (e : s.errors (r.name b) side = none) :
    Reach X.C X.cap (hintOf X.H X.pk) X.topOf (afterShift s r w b side δ y) := by
  have n := Next.shift (cap := X.cap) (E := hintOf X.H X.pk) (T := X.topOf) r w b side δ y s.values m k
  rw [e] at n
  exact .step h n fun _ _ => rfl
theorem act_look_mark {s : X.St} {w b} {side : Bool} {z : ℕ → PerSlot Fp} (δ : PerSlot (ℕ → Fp)) (m : MayLook X.C s r w b)
    (h : MarkAt w b side) (e : s.errors (r.name b) side ≠ none) (q : w[if side then 3 else 1]? = some (.shifts z)) :
    let y := onSlots X.Γ.σ side fun P l => (s.values.slots (r.name b) P l).mark (z b P l)
    X.engine (.look r w b δ) s = .pure (.value (.marks y), { s with seen := (r, w, b, .marks y) :: s.seen }) := by
  intro y
  simp only [engine, host]
  unfold MayLook at m
  rw [if_pos m, challenges_eq X.pk (fun _ => rfl), pure_bind]
  cases side
  · obtain ⟨w, z', rfl⟩ := h
    obtain rfl : z' = z := by simpa using q
    simp only
    rw [if_pos e]
    exact act_law_pure _
  · obtain ⟨w, z₀, φ, z', rfl, k⟩ := h
    obtain rfl : z' = z := by simpa using q
    simp only
    rw [if_pos k, if_pos e]
    exact act_law_pure _
theorem reach_mark {s : X.St} {w b side} (h : Reach X.C X.cap (hintOf X.H X.pk) X.topOf s) (y)
    (m : MayLook X.C s r w b) (k : MarkAt w b side) (e : s.errors (r.name b) side ≠ none) :
    Reach X.C X.cap (hintOf X.H X.pk) X.topOf { s with seen := (r, w, b, .marks y) :: s.seen } :=
  .step h (.mark r w b side y s.values m k e) fun _ _ => rfl
end ExactSeeds.Robust.Proof.Setup
