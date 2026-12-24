import GyreHelped.Engine.Proof.Lazy.Tools
import GyreHelped.Links.Proof.Opens
import GyreHelped.Links.Statement.Lazy
/-! # A party's private seeds, drawn when first read -/
noncomputable section
namespace GyreHelped.Links.Lazy
open Classical Finset Function Common Common.Channels
open GyreHelped.Engine.Lazy (fix_bind fix_map fix_via via_reads fix_serve same_cells same_aside)
open Quantum (fixSide)
variable {N : Net} {κ : Capsule Key} {S : ℕ}

/-- On fixed seeds, the answer is that of the real service. -/
theorem fix_real (g : N.R × N.P → Key × Key) (pub : N.Pair S → κ.EK) (x : N.Ask κ) (u) :
    fixSide (V := fun _ => Key × Key) g (real pub x u) = Net.real pub (fun r a => g (r, a)) x u := by
  obtain ⟨b, l⟩ := u
  unfold real
  rw [fix_bind]
  cases x <;> exact (fix_via (V := fun _ => Key × Key) g _).trans (by simp only [Net.real])
theorem leaves_true {Q α : Type} {R : Q → Type} (c : Prog Q R α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw d f ih => exact ih
  | ask x f ih => exact ih
theorem sameSeeds : SameSeeds := fun N κ B S pub => by
  let e : (N.R × N.P → Key × Key) × Unit ≃ (N.R → N.P → Key × Key) := (Equiv.prodPUnit _).trans (Equiv.curry _ _ _)
  let P (own : N.R → N.P → Key × Key) : Net.Code N κ S Prop :=
    Prod.fst <$> (B fun a => pub (none, a)).serve (Net.real pub own) (fun _ _ => .idle, [])
  have h := same_cells (V := fun _ : N.R × N.P => Key × Key) e P (seeded S B pub) fun g f => by
    unfold seeded
    rw [fix_map, fix_serve (V := fun _ => Key × Key) g (I := fun _ => True) (fun x s _ => fix_real g pub x s)
      (fun x s _ => leaves_true _) _ trivial]
    rfl
  refine (same_aside Net.Raw.law h).trans (.of_eq ?_)
  rfl
theorem real_reads (pub : N.Pair S → κ.EK) (x : N.Ask κ) (u) : (real pub x u).Calls Sum.isRight (1 * x.opens.toNat) := by
  unfold real
  refine calls_after ?_ fun _ => via_reads _
  cases x <;> first | exact Prog.Calls.call_one _ | trivial
theorem seeds : Seeds := fun N κ B S a hB pub => by
  simpa [seeded] using (Prog.Calls.serve (real_reads pub) (hB _) _).map (f := Prod.fst)

/-- Each distinguisher of the KEM keeps its advantage. -/
theorem cca_eq {K X : Type} [Fintype K] [Fintype X] (host : X → K) {B B' : Kem.Client κ K X} (h : ∀ pub, (B pub).Same (B' pub))
    (m : X) : κ.kem.cca Env.closed (Kem.opener host B m) = κ.kem.cca Env.closed (Kem.opener host B' m) := by
  have o (w) : (Kem.opener host B m w).Same (Kem.opener host B' m w) :=
    .right _ fun _ => .right _ fun _ => .right _ fun _ => (h _).via _
  generalize Kem.opener host B m = D, Kem.opener host B' m = D' at o
  exact congrArg₂ (· - ·) (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ => (o _).via _) _)
    (Prog.Same.pr (.right _ fun _ => .right _ fun _ => .right _ fun _ => (o _).via _) _)

/-- The client on demand makes the calls of the KEM service that the real service makes. -/
theorem real_calls {o : Kem.Ask κ (N.Pair S) (N.Link S) → Bool} {k : ℕ} (pub : N.Pair S → κ.EK) (x : N.Ask κ) (u)
    (h : ∀ own, (Net.real pub own x u).Calls (Sum.elim o fun _ => false) k) :
    (real pub x u).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) k := by
  unfold real
  refine calls_before ?_ fun own => ?_
  · cases seedsOf x
    · trivial
    · exact .call_zero rfl _
  · simpa using Prog.Calls.via (k := 1) (o' := Sum.elim (Sum.elim o fun _ => false) fun _ => false)
      (g := fun y => call (R := Two (Two Kem.Ask.Reply Net.Raw.Out) fun _ => Key × Key) (.inl y))
      (fun y => by rw [one_mul]; exact Prog.Calls.call _) (h _)
theorem decaps (B : N.Client κ) (S a : ℕ) (hB : ∀ e, (B e).Calls Net.Ask.opens a) (m w) :
    (Kem.opener N.host (onKem S B) m w).Calls Sum.isRight (Fintype.card N.P * a) := by
  refine .sample_bind fun keys => .sample_bind fun links => .sample_bind fun u => ?_
  have := Prog.Calls.via (o := isOpen) (o' := Sum.isRight) (k := 1) (g := Kem.spared N.host (update (fun x => (links x).1) m w.2.1)
    (fun x => if Fintype.equivFin (N.Link S) x < Fintype.equivFin (N.Link S) m then u x else if x = m then w.2.2 else (links x).2)
    fun k c => if k = N.host m then (·.getD 0) <$> call (R := Two Nil fun _ => Option Key) (.inr c)
      else pure (κ.decaps (keys k).2 c)) (fun x => ?_) (p := onKem S B (update (fun k => (keys k).1) (N.host m) w.1))
    (calls_aside _ (calls_aside _ (Prog.Calls.serve (fun x s => real_calls _ x s fun own => real_opens _ own x s) (hB _) _).map))
  · rw [one_mul] at this; convert this
  · cases x with
    | link => trivial
    | «open» k c =>
      simp only [Kem.spared]
      cases Kem.owner N.host _ k c with
      | none => exact .ite (Prog.Calls.call_one _).map trivial
      | some => trivial
end GyreHelped.Links.Lazy
