import Stateless.Steps.Proof.Realizes.Lock.Rules
/-! # Two runs in step: parts that run again, tests, and lists of parts -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Stateless.Sessions (Book)

variable {P : Setup} {X : Fix P} {α β : Type} {a : St P} {b : St P × Book} {κ : Option Key} {N : Set (Mac P)}
/-- Two programs that run again are in step. -/
theorem Sync.again {p : Code P Unit α} {p' : Code P Shown β} {Q : α → β → St P → St P → Prop} {v : α} {v' : β}
    (t : X.Twins a b.1) (h : X.Rep X.realHost a p v) (h' : X.Rep X.simHost b.1 p' v') (q : Q v v' a b.1) :
    X.Sync (Moves κ N) a b p p' Q := Both.again t h h' ⟨.rfl t, h, h', q⟩
/-- An operation of the second kind with one answer, which keeps the state of its host. -/
theorem Rep.ext {Memo τ : Type} {e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)} {σ : St P} {x : Ext P Memo}
    {v : Ext.Reply P x} (h : ∀ t, e x t = .pure (v, t)) : X.Rep e σ (Ops.ext x) v := fun σ' _ _ t => by
  rw [Ops.ext, lawWith_call]
  show (e x t).map _ = _
  rw [h, PMF.pure_map]

section Test
variable {p : Code P Unit Prop} {p' : Code P Shown Prop} {Q : Unit → Unit → St P → St P → Prop}
/-- A test with one outcome in both games. -/
theorem SyncO.test (h : X.Sync Calm a b p p' fun v v' a' b' => (v ↔ v') ∧ (v → Q () () a' b')) :
    X.SyncO Calm a b (do Steps.need (← OptionT.lift p)) (do Steps.need (← OptionT.lift p')) Q :=
  (SyncO.lift h).bind fun _ _ _ _ w q => (SyncO.need w.twins q.1).imp fun _ _ _ _ _ ⟨c, _, e, e'⟩ => e ▸ e' ▸ q.2 c
/-- A test that fails in both games. -/
theorem SyncO.refuse {M : St P → St P → Prop} (h : X.Both a b p p' fun v v' a' b' => ¬ v ∧ ¬ v' ∧ X.Went Calm a b a' b') :
    X.SyncO M a b (do Steps.need (← OptionT.lift p)) (do Steps.need (← OptionT.lift p')) Q := by
  have l : X.Both a b (OptionT.lift p).run (OptionT.lift p').run fun o o' a' b' =>
      ∃ v v', o = some v ∧ o' = some v' ∧ ¬ v ∧ ¬ v' ∧ X.Went Calm a b a' b' :=
    Both.bind h fun v v' _ _ k => .pure ⟨v, v', rfl, rfl, k⟩
  refine Both.obind l fun _ _ _ _ ⟨v, v', e, e', n, n', w⟩ => .inr ⟨v, v', e, e', ?_⟩
  rw [Steps.need, Steps.need, if_neg n, if_neg n']
  exact .pure (.inl ⟨rfl, rfl, w⟩)
end Test

/-- A list of parts. Part `i` needs `Pre i`, which the other parts keep. It gives `Q i`, which later states keep, and new MACs in
`New i`. -/
theorem Sync.each {n : ℕ} {f : Fin n → Code P Unit α} {f' : Fin n → Code P Shown β} {Pre : Fin n → St P → St P → Prop}
    {Q : Fin n → α → β → St P → St P → Prop} {New : Fin n → α → Set (Mac P)}
    (step : ∀ i a b, X.Twins a b.1 → Pre i a b.1 → X.Sync (Moves κ N) a b (f i) (f' i) fun v v' a' b' =>
      Q i v v' a' b' ∧ a'.log.issued ⊆ a.log.issued ∪ New i v ∧ ∀ j ≠ i, Pre j a b.1 → Pre j a' b')
    (keep : ∀ i v v' a b a' b', Later a a' → Later b b' → Q i v v' a b → Q i v v' a' b')
    (t : X.Twins a b.1) (pre : ∀ i, Pre i a b.1) :
    X.Sync (Moves κ N) a b (Common.each n f) (Common.each n f') fun w w' a' b' =>
      (∀ i, Q i (w i) (w' i) a' b') ∧ ∀ x ∈ a'.log.issued, x ∈ a.log.issued ∨ ∃ i, x ∈ New i (w i) := by
  induction n generalizing a b with
  | zero => exact .pure t ⟨fun i => i.elim0, fun _ h => .inl h⟩
  | succ n ih =>
    refine (step 0 a b t (pre 0)).bind fun v v' a₁ b₁ w₁ ⟨q, s, k⟩ => ?_
    refine Sync.bind (Q := fun w w' a' b' => Later a₁ a' ∧ Later b₁.1 b' ∧ (∀ i : Fin n, Q i.succ (w i) (w' i) a' b') ∧
      ∀ x ∈ a'.log.issued, x ∈ a₁.log.issued ∨ ∃ i : Fin n, x ∈ New i.succ (w i)) ?_ fun u u' a₂ b₂ w₂ ⟨l, l', q', s'⟩ => ?_
    · refine (ih (Pre := fun i => Pre i.succ) (Q := fun i => Q i.succ) (New := fun i => New i.succ) (fun i a b t p => ?_)
        (fun i => keep i.succ) w₁.twins fun i => k _ i.succ_ne_zero (pre _)).imp fun _ _ _ _ w r => ⟨w.one.later, w.two.later, r⟩
      exact (step i.succ a b t p).imp fun _ _ _ _ _ r => ⟨r.1, r.2.1, fun j h => r.2.2 _ fun e => h (Fin.succ_injective _ e)⟩
    · refine .pure w₂.twins ⟨fun i => Fin.cases (keep _ _ _ _ _ _ _ l l' q) q' i, fun x h => ?_⟩
      rcases s' x h with h | ⟨i, h⟩
      · exact (s h).imp_right fun h => ⟨0, h⟩
      · exact .inr ⟨i.succ, h⟩
/-- A list of parts that need nothing of each other. -/
theorem Sync.each' {n : ℕ} {f : Fin n → Code P Unit α} {f' : Fin n → Code P Shown β} {Q : Fin n → α → β → Prop}
    (step : ∀ i a b, X.Twins a b.1 → X.Sync (Moves κ N) a b (f i) (f' i) fun v v' _ _ => Q i v v') (t : X.Twins a b.1) :
    X.Sync (Moves κ N) a b (Common.each n f) (Common.each n f') fun w w' _ _ => ∀ i, Q i (w i) (w' i) :=
  (Sync.each (Pre := fun _ _ _ => True) (Q := fun i v v' _ _ => Q i v v') (New := fun _ _ => Set.univ)
    (fun i a b t _ => (step i a b t).imp fun _ _ _ _ _ q => ⟨q, by simp, fun _ _ _ => trivial⟩) (fun _ _ _ _ _ _ _ _ _ q => q) t
    fun _ => trivial).imp fun _ _ _ _ _ q => q.1
/-- A list of calm parts that may refuse. Part `i` needs `Pre`, which calm parts keep, and gives `Q i`, which they keep too. -/
theorem SyncO.each {n : ℕ} {f : Fin n → OptionT (Code P Unit) α} {f' : Fin n → OptionT (Code P Shown) β}
    {Pre : St P → St P × Book → Prop} {Q : Fin n → α → β → St P → St P → Prop}
    (step : ∀ i a b, X.Twins a b.1 → Pre a b → X.SyncO Calm a b (f i) (f' i) (Q i))
    (pres : ∀ a b a' b', X.Went Calm a b a' b' → Pre a b → Pre a' b')
    (keep : ∀ i v v' a b a' b', Calm a a' → Calm b b' → Q i v v' a b → Q i v v' a' b')
    (t : X.Twins a b.1) (pre : Pre a b) :
    X.SyncO Calm a b (Common.each n f) (Common.each n f') fun w w' a' b' => ∀ i, Q i (w i) (w' i) a' b' := by
  induction n generalizing a b with
  | zero => exact .pure t fun i => i.elim0
  | succ n ih =>
    refine (step 0 a b t pre).bind fun v v' a₁ b₁ w₁ q => ?_
    refine SyncO.bind (Q := fun w w' a' b' => Calm a₁ a' ∧ Calm b₁.1 b' ∧ ∀ i : Fin n, Q i.succ (w i) (w' i) a' b') ?_
      fun u u' a₂ b₂ w₂ ⟨l, l', q'⟩ => .pure w₂.twins fun i => Fin.cases (keep _ _ _ _ _ _ _ l l' q) q' i
    exact (ih (Q := fun i => Q i.succ) (fun i => step i.succ) (fun i => keep i.succ) w₁.twins (pres _ _ _ _ w₁ pre)).imp
      fun _ _ _ _ w r => ⟨w.one, w.two, r⟩
end Stateless.Steps.Ops.Fix
