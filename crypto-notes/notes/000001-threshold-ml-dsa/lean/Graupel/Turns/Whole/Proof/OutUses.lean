import Graupel.Proof.Top.OutOwes
import Graupel.Turns.Whole.Proof.Hosting
/-! # Graupel with tokens: each use of coins and each token is read once for each string and attempt -/
noncomputable section
namespace Graupel.Turns.Whole.Coins
open Classical Function Common
open Graupel.Out (Slot slot)
variable {E : Evaluator} {α β γ : Type} {n : ℕ}

/-- The slot of an input of the PRF. No party of this scheme draws an unlock string, so a token takes that slot. -/
def keySlot : PrfInput ⊕ Keyed → Option Slot
  | .inl x => slot x | .inr (.token _ s _ x) => some (s, .unlock, x.attempt) | _ => none
def callSlot : Call E ⊕ Extra → Option Slot | .inl x => Out.callSlot x | .inr (.prf _ x) => keySlot (.inr x) | _ => none
/-- On each path the code reads slots of S alone, each at most once, and its result meets P. -/
def Uses : Code E α → Set Slot → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw _ k, S, P => ∀ b, Uses (k b) S P
  | .ask x k, S, P => (∀ t ∈ callSlot x, t ∈ S) ∧ ∀ r, Uses (k r) (S \ {t | t ∈ callSlot x}) P
variable {p : Code E α} {f : α → Code E β} {S S' : Set Slot} {P P' : α → Prop} {Q : β → Prop}
theorem Uses.mono (h : Uses p S P) (l : S ⊆ S') (i : ∀ a, P a → P' a) : Uses p S' P' := by
  induction p generalizing S S' with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b) l
  | ask x k ih => exact ⟨fun t m => l (h.1 t m), fun r => ih r (h.2 r) (Set.sdiff_subset_sdiff_left l)⟩
theorem Uses.bind (h : Uses p S P) (h' : ∀ a, P a → Uses (f a) S' Q) (d : Disjoint S S') : Uses (p >>= f) (S ∪ S') Q := by
  induction p generalizing S with
  | ret a => exact (h' a h).mono Set.subset_union_right fun _ => id
  | draw q k ih => exact fun b => ih b (h b) d
  | ask x k ih =>
    refine ⟨fun t m => .inl (h.1 t m), fun r => (ih r (h.2 r) (d.mono_left Set.sdiff_subset)).mono ?_ fun _ => id⟩
    rintro t (m | m); exacts [⟨.inl m.1, m.2⟩, ⟨.inr m, fun e => Set.disjoint_left.1 d (h.1 t e) m⟩]
theorem Uses.then (h : Uses p S P) (h' : ∀ a, P a → Uses (f a) ∅ Q) : Uses (p >>= f) S Q :=
  (h.bind h' (Set.disjoint_empty S)).mono (by simp) fun _ => id
theorem Uses.map {g : α → β} (h : Uses p S P) (h' : ∀ a, P a → Q (g a)) : Uses (g <$> p) S Q := h.then h'
theorem uses_each {f : Fin n → Code E α} {S : Fin n → Set Slot} {P : Fin n → α → Prop} (h : ∀ i, Uses (f i) (S i) (P i))
    (d : Pairwise (Disjoint on S)) : Uses (each n f) (⋃ i, S i) fun v => ∀ i, P i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    refine ((h 0).bind (fun a ha => (ih (fun i => h i.succ) fun i j e => d ((Fin.succ_injective n).ne e)).then
      fun v hv => by intro i; refine Fin.cases ?_ (fun j => ?_) i; exacts [ha, hv j]) ?_).mono ?_ fun _ => id
    · exact Set.disjoint_iUnion_right.2 fun i => d (Fin.succ_ne_zero i).symm
    · exact Set.union_subset (Set.subset_iUnion S 0) (Set.iUnion_subset fun i => Set.subset_iUnion S i.succ)
theorem uses_old {p : Graupel.Code E α} (h : Out.Uses p S P) : Uses (old p) S P := by
  induction p generalizing S with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem uses_along {L : ByAttempt β} {f : Attempt → β → Code E γ} (h : ∀ a, ∀ v ∈ L a, Uses (f a v) {t ∈ S | t.2.2 = a} fun _ => True) :
    Uses (each 56 fun a => (L a).elim (pure none) fun v => some <$> f a v) S fun _ => True := by
  refine (uses_each (S := fun a => {t ∈ S | t.2.2 = a}) (P := fun _ _ => True)
    (fun a => ?_) fun a b e => Set.disjoint_left.2 fun t m m' => e (m.2.symm.trans m'.2)).mono
      (Set.iUnion_subset fun _ _ m => m.1) fun _ _ => trivial
  cases e : L a with
  | none => trivial
  | some v => exact (h a v e).map fun _ _ => trivial
theorem uses_coins {q : Secrets} {σ u x} {f : Use.Coins u → Code E β} (m : (σ, u, x.attempt) ∈ S)
    (h : ∀ v, Uses (f v) {t ∈ S | t.2.1 ≠ u} Q) : Uses (old (coins q σ u x) >>= f) S Q :=
  ⟨fun _ e => Option.some.inj e ▸ m, fun v => (h v).mono
    (fun _ h => ⟨h.1, fun e => h.2 (congrArg (·.2.1) (Option.some.inj e)).symm⟩) fun _ => id⟩
theorem uses_token {i j : Party} {σ T x} {f : Token T → Code E β} (m : (σ, .unlock, x.attempt) ∈ S)
    (h : ∀ v, Uses (f v) {t ∈ S | t.2.1 ≠ .unlock} Q) : Uses (new (.prf j (.token i σ T x)) >>= f) S Q :=
  ⟨fun _ e => Option.some.inj e ▸ m, fun v => (h v).mono
    (fun _ h => ⟨h.1, fun e => h.2 (congrArg (·.2.1) (Option.some.inj e)).symm⟩) fun _ => id⟩

/-! ## Code that reads no coins -/
def Quiet (p : Code E α) : Prop := Uses p ∅ fun _ => True
theorem Quiet.bind (h : Quiet p) (h' : ∀ a, Uses (f a) S Q) : Uses (p >>= f) S Q :=
  (Uses.bind h (fun a _ => h' a) (Set.empty_disjoint S)).mono (by simp) fun _ => id
theorem Quiet.map {g : α → β} (h : Quiet p) (h' : ∀ a, Q (g a)) : Uses (g <$> p) S Q := h.bind h'
theorem quiet_old {p : Graupel.Code E α} (h : Out.Quiet p) : Quiet (old p) := uses_old h
theorem quiet_call {x : Call E ⊕ Extra} (h : callSlot x = none) : Quiet (call x : Code E _) := ⟨by simp [h], fun _ => trivial⟩
theorem quiet_new {x : Extra} (h : callSlot (E := E) (.inr x) = none) : Quiet (new (E := E) x) := quiet_call h
theorem quiet_oracle (z) : Quiet (old (oracle (E := E) z)) := quiet_old (Out.quiet_oracle z)
theorem quiet_hash (x) : Quiet (old (hash (E := E) x)) := quiet_old (Out.quiet_hash x)
theorem quiet_each {f : Fin n → Code E α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) :=
  (uses_each h fun _ _ _ => Set.empty_disjoint _).mono (by simp) fun _ _ => trivial
theorem quiet_among {D} {f : Party → Code E Key} (h : ∀ j, Quiet (f j)) : Quiet (among D f) :=
  quiet_each fun _ => by split_ifs; exacts [(h _).map fun _ => trivial, trivial]
variable (Z : Sizes) (q : Secrets) (D : Finset Party)
theorem quiet_padResponse (g x) : Quiet (padResponse (E := E) q D g x) :=
  (quiet_each fun _ => by split_ifs; exacts [quiet_new rfl, trivial]).map fun _ => trivial
theorem quiet_maskKeys (x) : Quiet (maskKeys (E := E) q x) :=
  (quiet_among fun _ => quiet_call rfl).bind fun _ => (quiet_among fun _ => quiet_new rfl).map fun _ => trivial

/-! ## The four routines that read coins for an attempt -/
/-- The step that reads a use: P1, P3, R2, R3 or R4. -/
def stageOf : Use → ℕ
  | .coinOpener => 0 | .wideNoise | .narrowNoise | .wOpener => 1 | .valueNoise => 2 | .unlock | .lockNoise => 3
  | .responseNoise => 4
theorem uses_commitW (σ rid a b) (h : ∀ u, stageOf u = 1 → (σ, u, a) ∈ S) :
    Out.Uses (commitW (E := E) q D σ rid a b) S (·.1.string = σ) :=
  Out.uses_coins (h _ rfl) fun _ => Out.uses_coins (by simpa using h _ rfl) fun _ => (Out.quiet_pad ..).bind fun _ =>
    Out.uses_coins (by simpa using h _ rfl) fun _ => (Out.quiet_oracle _).bind fun _ => rfl
theorem uses_shareValue (view a k) (h : ∀ u, stageOf u = 2 → (k.1.string, u, a) ∈ S) :
    Out.Uses (shareValue (E := E) q D view a k) S fun _ => True :=
  (Out.quiet_hash _).bind fun _ => Out.uses_coins (h _ rfl) fun _ => (Out.quiet_pad ..).map fun _ => trivial
theorem uses_shareLock (rid view a k) (h : ∀ u, stageOf u = 3 → (k.1.1.string, u, a) ∈ S) :
    Uses (shareLock (E := E) q D rid view a k) S fun _ => True := by
  unfold shareLock
  repeat first
    | exact trivial
    | refine Quiet.bind (by first
        | exact quiet_hash _ | exact quiet_old (Out.quiet_pad ..) | exact quiet_old (Out.quiet_each fun _ => Out.quiet_oracle _)
        | exact quiet_old (Out.quiet_each fun _ => Out.quiet_hash _)) fun _ => ?_
    | refine uses_token (by simpa using h _ rfl) fun _ => ?_
    | refine uses_coins (by simpa using h _ rfl) fun _ => ?_
theorem uses_shareResponse (s1 view a k) (h : ∀ u, stageOf u = 4 → (k.1.string, u, a) ∈ S) :
    Uses (shareResponse (E := E) Z q D s1 view a k) S fun _ => True := by
  unfold shareResponse
  dsimp only
  split_ifs
  · exact (quiet_new rfl).bind fun _ => (quiet_padResponse ..).map fun _ => trivial
  · exact (quiet_hash _).bind fun _ => uses_coins (h _ rfl) fun _ => (quiet_padResponse ..).map fun _ => trivial
end Graupel.Turns.Whole.Coins
