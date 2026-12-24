import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Top.OutKeys
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Statement.Liveness
open Graupel.Out
/-! # Graupel: each call of the PRF names its pair of parties, and some table does as well as random functions -/
noncomputable section
namespace Graupel.Luck.Some
open Classical Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Out Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (lazy_of_fixed fixed_sample)
variable {E : Evaluator} {α β γ Z : Type} {V : Z → Type} {n : ℕ} {P : Call E → Prop}

/-! ## Code whose calls meet a condition -/
/-- On each path, each call meets P. -/
def Only (P : Call E → Prop) : Code E α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem Only.via_eq {p : Code E α} (h : Only P p) {f f' : (x : Call E) → Prog Z V x.Ans} (e : ∀ x, P x → f x = f' x) :
    p.via f = p.via f' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih =>
    show (f x >>= fun r => (k r).via f) = f' x >>= fun r => (k r).via f'
    rw [e x h.1]; exact congrArg _ (funext fun r => ih r (h.2 r))
theorem Only.bind {p : Code E α} {f : α → Code E β} (h : Only P p) (h' : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {p : Code E α} {g : α → β} (h : Only P p) : Only P (g <$> p) := h.bind fun _ => trivial
theorem only_call {x : Call E} (h : P x) : Only P (call x : Code E _) := ⟨h, fun _ => trivial⟩
theorem only_each {f : Fin n → Code E α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} (h : ∀ a v, Only P (f a v)) : Only P (forEach L f) :=
  only_each fun a => by cases L a; exacts [trivial, (h a _).map]
theorem only_mapM {f : β → Code E γ} (h : ∀ b, Only P (f b)) (l : List β) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => trivial
theorem only_openAll {D : Finset Party} {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Only P (commit j o)) (L o) :
    Only P (openAll D commit L o) := (only_each fun _ => by split_ifs; exacts [(h _ _).map, trivial]).map
section
variable (ora : ∀ z, P (.oracle z))
include ora
theorem only_oracle (z) : Only P (oracle (E := E) z) := only_call (ora z)
theorem only_pick (A μ w) : Only P (pickChallenge (E := E) A μ w) := by
  unfold pickChallenge
  refine Only.bind (only_each fun _ => only_oracle ora _) fun _ => ?_
  exact Only.bind (only_each fun _ => Only.map (only_oracle ora _)) fun _ => trivial
theorem only_offset (A μ w) : Only P (pickOffset (E := E) A μ w) := by
  unfold pickOffset
  refine Only.bind (only_each fun _ => only_oracle ora _) fun _ => ?_
  exact Only.bind (only_each fun _ => Only.map (only_oracle ora _)) fun _ => trivial
theorem only_digest (k m) : Only P (digest (shake (E := E)) k m) :=
  (only_oracle ora _).bind fun _ => (only_oracle ora _).bind fun _ => trivial
theorem only_unmask (r j a) : Only P (unmask (E := E) r j a) := by
  unfold unmask; dsimp only
  cases (openersIn (r j)).2.1 a; exacts [trivial, (only_oracle ora _).map]
end

/-! ## A party's calls -/
/-- The pair of parties that an input of the PRF names. -/
def pairOf : PrfInput → Party × Party | .pad i j .. => (i, j) | .gate i j .. => (i, j) | .coins i .. => (i, i)
/-- A call of party i under its key with j names the pair. -/
def Named (i : Party) : Call E → Prop | .prf j x => pairOf x = (min i j, max i j) | _ => True
variable (q : Secrets) (D : Finset Party)
theorem named_hash (i x) : Only (Named i) (hash (E := E) x) := only_call trivial
theorem named_oracle (i z) : Only (Named i) (oracle (E := E) z) := only_call trivial
theorem named_pad (m x) : Only (Named q.id) (pad (E := E) q D m x) :=
  (only_each fun _ => by split_ifs; exacts [only_call rfl, trivial]).map
theorem named_coins (σ u x) : Only (Named q.id) (coins (E := E) q σ u x) :=
  only_call (show (q.id, q.id) = _ by rw [min_self, max_self])
theorem named_gated (view o) : Only (Named q.id) (gated (E := E) q D view o) := by
  unfold gated; dsimp only
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · rfl
  refine Only.bind (only_forEach fun _ _ => only_call ?_) fun _ => ?_
  · rfl
  exact Only.map (only_forEach fun _ _ => Only.map (named_oracle _ _))
theorem named_commitW (σ rid a b) : Only (Named q.id) (commitW (E := E) q D σ rid a b) :=
  (named_coins ..).bind fun _ => (named_coins ..).bind fun _ => (named_pad ..).bind fun _ => (named_coins ..).bind fun _ =>
    (named_oracle ..).bind fun _ => trivial
theorem named_shareValue (view a k) : Only (Named q.id) (shareValue (E := E) q D view a k) :=
  (named_hash ..).bind fun _ => (named_coins ..).bind fun _ => (named_pad ..).map
theorem named_shareResponse (rid view a k) : Only (Named q.id) (shareResponse (E := E) q D rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine Only.bind (by first | exact named_hash .. | exact named_oracle .. | exact named_pad .. | exact named_coins .. | exact only_each fun _ => named_oracle .. | exact only_each fun _ => named_hash ..) fun _ => ?_
theorem named_step (s : State E) (r x) : Only (Named s.secrets.id) (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (h : Only (Named s.secrets.id) a)
      (h' : Only (Named s.secrets.id) b) : Only (Named s.secrets.id) (ite c a b) := by split_ifs <;> assumption
  unfold step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible exact named_hash ..
    | with_reducible exact named_oracle ..
    | with_reducible exact named_coins ..
    | with_reducible exact named_gated ..
    | with_reducible exact named_commitW ..
    | with_reducible exact named_shareValue ..
    | with_reducible exact named_shareResponse ..
    | with_reducible exact only_digest (fun _ => trivial) ..
    | with_reducible exact only_pick (fun _ => trivial) ..
    | split
    | exact trivial
    | exact fun _ => trivial
theorem named_moved (s : State E) (r x) : Only (Named s.secrets.id) (Out.moved s r x) := by
  unfold Out.moved
  cases input s.secrets x; exacts [trivial, named_step ..]

/-! ## The best table -/
instance : Finite Masked := Finite.of_surjective (![.w, .value, .lock, .response] : Fin 4 → Masked) fun x => by
  cases x; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
instance : Finite Use := Finite.of_surjective
  (![.coinOpener, .wideNoise, .narrowNoise, .wOpener, .valueNoise, .unlock, .lockNoise, .responseNoise] : Fin 8 → Use) fun x => by
  cases x; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
instance : Finite Context := Finite.of_surjective (fun x : Digest × Attempt × Digest => (⟨x.1, x.2.1, x.2.2⟩ : Context))
  fun x => ⟨(x.1, x.2, x.3), rfl⟩
instance : Finite PrfInput := Finite.of_surjective
  (fun x : (Party × Party × Masked × Context) ⊕ (Party × Party × Digest × Party) ⊕ Party × Seed × Use × Context => match x with
    | .inl (i, j, m, y) => PrfInput.pad i j m y
    | .inr (.inl (i, j, v, k)) => .gate i j v k
    | .inr (.inr (i, s, u, y)) => .coins i s u y) fun x => by
  rcases x with ⟨i, j, m, y⟩ | ⟨i, j, v, k⟩ | ⟨i, s, u, y⟩
  exacts [⟨.inl (i, j, m, y), rfl⟩, ⟨.inr (.inl (i, j, v, k)), rfl⟩, ⟨.inr (.inr (i, s, u, y)), rfl⟩]
instance : ∀ x : PrfInput, Finite x.Ans := by
  rintro (⟨_, _, _ | _, _⟩ | _ | ⟨_, _, _ | _, _⟩) <;> infer_instance
/-- A program does as well at some fixed table as against random functions. -/
theorem best_table (D : Prog PrfCall PrfCall.Ans Bool) :
    ∃ G, lazy (fun c : PrfCall => c.2.dist) D (fun _ => none) true ≤ fixed G D true := by
  haveI : Nonempty ((c : PrfCall) → c.Ans) := ⟨fun c => c.2.dist.support_nonempty.some⟩
  obtain ⟨G, best⟩ := Finite.exists_max fun G : (c : PrfCall) → c.Ans => fixed G D true
  refine ⟨G, (lazy_of_fixed (p' := sample (fixed G D)) _ fun g => (best g).trans_eq (by rw [fixed_sample])).trans_eq ?_⟩
  exact congrArg (· true) (PMF.bind_pure _)
end Graupel.Luck.Some
