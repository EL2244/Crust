import Ml87.Nilas.Proof.Calls
import Ml87.Common.Hops.Main
-- A copy of `Nilas.Proof.LowCalls` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Marks and counts for the calls that `toCore` makes -/
noncomputable section
namespace Nilas.Plan
open Common ShortLived Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

section General
variable {Q Q' Z α σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem calls_aside (ν : (z : Z) → PMF (V z)) {o : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) α} {k : ℕ}
    (h : p.Calls (onBelow o) k) : (aside ν p).Calls o k := by
  have := Prog.Calls.serve (o' := o) (h := keeps ν) (k := 1) (fun c T => ?_) h fun _ => none
  · rw [one_mul] at this; exact this.map
  · rcases c with x | z
    · exact ((Prog.Calls.call x).mono (by simp)).map
    · rw [keeps]; split
      · trivial
      · exact (Prog.Calls.sample _ _).map
theorem leaves_out {p : Prog Q R α} {E : α → Prop} (l : Leaves E p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => E r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun x => ih x (l x) s
  | ask x k ih => exact Hop.leaves_bind (p := h x s) (Hop.leaves_true _) fun r _ => ih r.1 (l r.1) r.2
theorem leaves_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {E : α → Prop} (l : Leaves E p) :
    Leaves E (aside ν p) := Hop.leaves_bind (leaves_out l _ _) fun _ h => h
end General

/-- The points of `H`. -/
def ofH {IK : Type} {b : ℕ} : Point IK b → Bool | .h _ => true | _ => false
theorem marks_ofH {IK : Type} {b : ℕ} : Marks (ofH (IK := IK) (b := b)) 1 0 0 := by constructor <;> intros <;> rfl
theorem marks_notH {IK : Type} {b : ℕ} : Marks (fun x : Point IK b => !ofH x) 0 1 1 := by constructor <;> intros <;> rfl
/-- The mark `c` on the calls of `toCore`'s code weighs a call of `H` at most `kH`, a private call at most `kP` and a message
to the one-signer game at most `kM`. -/
structure LowMarks (c : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b → Bool) (kH kP kM : ℕ) : Prop where
  hash : ∀ y, (c (.inl (.hash y))).toNat ≤ kH
  priv : ∀ z, (c (.inr z)).toNat ≤ kP
  msg : ∀ y, y.isHash = false → (c (.inl y)).toNat ≤ kM
/-- The calls of `H` among those of `toCore`'s code. -/
abbrev lowH : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b → Bool := onBelow ShortLived.Move.isHash
theorem lowMarks_H : LowMarks (P := P) (I := I) lowH 1 0 0 := ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ h => by simp [h]⟩
theorem LowMarks.all (c : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b → Bool) : LowMarks c 1 1 1 := by
  constructor <;> intros <;> exact Bool.toNat_le _
/-- The messages to the one-signer game. -/
theorem lowMarks_msg : LowMarks (P := P) (I := I) (onBelow (!ShortLived.Move.isHash ·)) 0 0 1 :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => Bool.toNat_le _⟩
variable {c : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b → Bool} {kH kP kM : ℕ}
theorem calls_priv (m : LowMarks c kH kP kM) (x : Priv I.PK P.b) : (priv P I x).Calls c kP :=
  (Prog.Calls.call (o := c) (.inr x)).mono (m.priv x)
theorem ok_open (S ds salt sum τ) (r : Run I.PK P.b) :
    Leaves (fun y => ∀ s, y.1 = .ok s → ds.length = P.T) («open» P S ds salt sum τ r) := by
  unfold «open»
  by_cases h : ds.length = P.T
  · exact leaves_imp (Hop.leaves_true _) fun _ _ _ _ => h
  · split_ifs with _ h'
    · intro _ e; cases e
    all_goals first | exact (h h'.2).elim | (intro _ e; cases e)
theorem ok_reveal (a n salt ds sum ctx M) (r : Run I.PK P.b) :
    Leaves (fun y => ∀ s, y.1 = .ok s → ds.length = P.T) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  by_cases h : ds.length = P.T
  · exact leaves_imp (Hop.leaves_true _) fun _ _ _ _ => h
  · split
    · rw [if_pos h]; intro _ e; cases e
    · intro _ e; cases e
variable {qI : ℕ} (m : LowMarks c kH kP kM) (hI : Bounded I qI)
include m hI
omit m hI
end Nilas.Plan
