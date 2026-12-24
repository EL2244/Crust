import Graupel.Proof.Games.Base.Mean
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Protocol
import Shared.Circuit.Base1Graupel
/-! # Graupel: each use of coins is read once for each string and attempt -/
noncomputable section
namespace Graupel.Out
open Classical Function Common
variable {E : Evaluator} {α β γ : Type} {n : ℕ}

/-- A string, a use and an attempt. -/
abbrev Slot := Seed × Use × Attempt
def slot : PrfInput → Option Slot | .coins _ s u x => some (s, u, x.attempt) | _ => none
def callSlot : Call E → Option Slot | .prf _ x => slot x | _ => none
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
theorem uses_forEach {L : ByAttempt β} {f : Attempt → β → Code E γ} {P : β → γ → Prop}
    (h : ∀ a, ∀ v ∈ L a, Uses (f a v) {t ∈ S | t.2.2 = a} (P v)) :
    Uses (forEach L f) S fun y => ∀ a, ∀ w ∈ y a, ∃ v ∈ L a, P v w := by
  refine (uses_each (S := fun a => {t ∈ S | t.2.2 = a}) (P := fun a (y : Option γ) => ∀ w ∈ y, ∃ v ∈ L a, P v w)
    (fun a => ?_) fun a b e => Set.disjoint_left.2 fun t m m' => e (m.2.symm.trans m'.2)).mono
      (Set.iUnion_subset fun _ _ m => m.1) fun _ h => h
  cases e : L a with
  | none => exact nofun
  | some v => exact (h a v e).map fun w hw w' m => ⟨v, rfl, Option.some.inj m ▸ hw⟩
theorem uses_coins {q : Secrets} {σ u x} {f : Use.Coins u → Code E β} (m : (σ, u, x.attempt) ∈ S)
    (h : ∀ v, Uses (f v) {t ∈ S | t.2.1 ≠ u} Q) : Uses (coins q σ u x >>= f) S Q :=
  ⟨fun _ e => Option.some.inj e ▸ m, fun v => (h v).mono
    (fun _ h => ⟨h.1, fun e => h.2 (congrArg (·.2.1) (Option.some.inj e)).symm⟩) fun _ => id⟩

/-! ## Code that reads no coins -/
def Quiet (p : Code E α) : Prop := Uses p ∅ fun _ => True
theorem Quiet.bind (h : Quiet p) (h' : ∀ a, Uses (f a) S Q) : Uses (p >>= f) S Q :=
  (Uses.bind h (fun a _ => h' a) (Set.empty_disjoint S)).mono (by simp) fun _ => id
theorem Quiet.map {g : α → β} (h : Quiet p) (h' : ∀ a, Q (g a)) : Uses (g <$> p) S Q := h.bind h'
theorem quiet_call {x : Call E} (h : callSlot x = none) : Quiet (call x : Code E _) := ⟨by simp [h], fun _ => trivial⟩
theorem quiet_oracle (z) : Quiet (oracle (E := E) z) := quiet_call rfl
theorem quiet_hash (x) : Quiet (hash (E := E) x) := quiet_call rfl
theorem quiet_each {f : Fin n → Code E α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) :=
  (uses_each h fun _ _ _ => Set.empty_disjoint _).mono (by simp) fun _ _ => trivial
theorem quiet_forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} (h : ∀ a v, Quiet (f a v)) : Quiet (forEach L f) :=
  quiet_each fun a => by cases L a; exacts [trivial, (h a _).map fun _ => trivial]
theorem quiet_mapM {f : β → Code E γ} (h : ∀ b, Quiet (f b)) (l : List β) : Quiet (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => trivial
variable (q : Secrets) (D : Finset Party)
theorem quiet_pad (m x) : Quiet (pad (E := E) q D m x) :=
  (quiet_each fun _ => by split_ifs; exacts [quiet_call rfl, trivial]).map fun _ => trivial
theorem quiet_openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Quiet (commit j o)) (L o) :
    Quiet (openAll D commit L o) :=
  (quiet_each fun _ => by split_ifs; exacts [(h _ _).map fun _ => trivial, trivial]).map fun _ => trivial
theorem quiet_gated (view o) : Quiet (gated (E := E) q D view o) := by
  unfold gated; dsimp only
  refine Quiet.bind (quiet_forEach fun _ _ => quiet_call ?_) fun _ => ?_
  · rfl
  refine Quiet.bind (quiet_forEach fun _ _ => quiet_call ?_) fun _ => ?_
  · rfl
  exact Quiet.map (quiet_forEach fun _ _ => Quiet.map (quiet_oracle _) fun _ => trivial) fun _ => trivial
theorem quiet_pick (A μ w) : Quiet (pickChallenge (E := E) A μ w) := by
  unfold pickChallenge
  refine Quiet.bind (quiet_each fun _ => quiet_oracle _) fun _ => ?_
  exact Quiet.bind (quiet_each fun _ => Quiet.map (quiet_oracle _) fun _ => trivial) fun _ => trivial
theorem quiet_digest (k m) : Quiet (digest (shake (E := E)) k m) :=
  (quiet_oracle _).bind fun _ => (quiet_oracle _).bind fun _ => trivial

/-! ## The three routines that read coins for an attempt -/
/-- The step that reads a use: B1, B4, W2 or W3. -/
def stageOf : Use → ℕ
  | .coinOpener => 0 | .wideNoise | .narrowNoise | .wOpener => 1 | .valueNoise => 2 | .unlock | .lockNoise | .responseNoise => 3
theorem uses_commitW (σ rid a b) (h : ∀ u, stageOf u = 1 → (σ, u, a) ∈ S) :
    Uses (commitW (E := E) q D σ rid a b) S (·.1.string = σ) :=
  uses_coins (h _ rfl) fun _ => uses_coins (by simpa using h _ rfl) fun _ => (quiet_pad ..).bind fun _ =>
    uses_coins (by simpa using h _ rfl) fun _ => (quiet_oracle _).bind fun _ => rfl
theorem uses_shareValue (view a k) (h : ∀ u, stageOf u = 2 → (k.1.string, u, a) ∈ S) :
    Uses (shareValue (E := E) q D view a k) S fun _ => True :=
  (quiet_hash _).bind fun _ => uses_coins (h _ rfl) fun _ => (quiet_pad ..).map fun _ => trivial
theorem uses_shareResponse (rid view a k) (h : ∀ u, stageOf u = 3 → (k.1.1.string, u, a) ∈ S) :
    Uses (shareResponse (E := E) q D rid view a k) S fun _ => True := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine Quiet.bind (by first | exact quiet_hash _ | exact quiet_oracle _ | exact quiet_pad .. | exact quiet_each fun _ => quiet_oracle _ | exact quiet_each fun _ => quiet_hash _) fun _ => ?_
    | refine uses_coins (by simpa using h _ rfl) fun _ => ?_
end Graupel.Out
