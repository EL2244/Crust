import Wrapped.Statement
import Common.Tools.Calls
import Gyre.Online.Proof.RateAsk
/-! # The reduction asks for at most one signature for each attempt

The forger of the stock signer answers every attempt by a simulated one, which asks the signing oracle at most once, and
answers nonces, openings, oracle calls and hash calls with no request for a signature. So a forger that starts at most `N`
attempts makes the reduction ask at most `N` times. -/
noncomputable section
namespace Wrapped.Prep
open Classical Function Common

variable (P : Prep)

section Calls
variable {Q : Type} {R : Q → Type} {o : Q → Bool}

theorem calls_failing (H : Bytes → Out) (k : P.Kn) (g : P.Pub) (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    (P.failing (Q := Q) (R := R) H k g t mu n).Calls o 0 := by
  refine Prog.Calls.map ?_
  have := Prog.Calls.firstSome (o := o) (a := 0) (p := (do
    let v ← sample (unif P.View)
    pure (if P.Passes k g t (chal H mu (P.high v)) v then none else some v) : Prog Q R (Option P.View)))
    (Prog.Calls.sample_bind fun _ => trivial) n
  simpa using this

/-- A simulated attempt asks its signer at most once. -/
theorem calls_simulated (H : Bytes → Out) (L : ℕ) (A : Mat) (t : Vec 6 Fq) (k : P.Kn) (g : P.Pub) (a : P.Arg)
    {signer : Prog Q R (Option Sig)} (hs : signer.Calls o 1) (mu : Bytes) :
    (P.simulated H L A t k g a signer mu).Calls o 1 := by
  refine Prog.Calls.bind (a := 0) (b := 1)
    (Gyre.Online.calls_asks (hash := fun x => (pure (H x) : Prog Q R Out)) (fun _ => trivial) L t mu) fun b => ?_
  have rest (σ : Option Sig) : Prog.Calls o (do
      let shown ← σ.elim (pure none) fun σ => sample (P.fit H A t k g a σ)
      pure (← shown.elim ((·, none) <$> P.failing H k g t mu 128) pure, σ) :
        Prog Q R ((P.View × Option P.Rel) × Option Sig)) 0 := by
    refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun shown => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
    · cases σ with
      | none => trivial
      | some σ => exact Prog.Calls.sample _ 0
    · cases shown with
      | none => exact Prog.Calls.map (P.calls_failing H k g t mu 128)
      | some x => trivial
  split_ifs
  · exact Prog.Calls.bind (a := 1) (b := 0) hs rest
  · exact (rest none).mono (Nat.zero_le 1)
end Calls

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {up : (y : Q₀) → Prog Q R (R₀ y)}
  {hash : Bytes → Prog Q R Out} {answer : P.Answer Q R}

/-- The parties make at most `k` marked calls for an attempt, if its answer does, and none for anything else, if the
oracle calls and the hash make none. -/
theorem calls_parties (k : ℕ) (hup : ∀ y, (up y).Calls o 0) (hh : ∀ x, (hash x).Calls o 0)
    (ha : ∀ j kn g a msg mu, (answer j kn g a msg mu).Calls o k) (pk : PK) (x : Q₀ ⊕ P.Ask) (st : P.State) :
    (P.parties up hash pk answer x st).Calls o (k * (Sum.elim (fun _ => false) Ask.isAttempt x).toNat) := by
  rcases x with y | (kn | ⟨n, a, msg⟩ | i)
  · exact Prog.Calls.map ((hup y).mono (Nat.zero_le _))
  · exact Prog.Calls.sample_bind fun _ => trivial
  · simp only [parties, Sum.elim_inr, Ask.isAttempt, Bool.toNat_true, mul_one]
    split
    · split
      · trivial
      · exact Prog.Calls.bind_le (a := 2 * 0) (b := k) (Prog.Calls.digest (k := 0) hh pk msg)
          (fun mu => Prog.Calls.bind_le (a := k) (b := 0) (ha _ _ _ _ _ mu) (fun _ => trivial) (by omega)) (by omega)
    · trivial
  · simp only [parties]
    split
    · split
      · split <;> trivial
      · trivial
    · trivial
end Host

/-- **The reduction asks once for each attempt**, for any wrapped preprocessing. -/
theorem asks (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : P.Forger H expandA) (hB : P.Starts H expandA B N)
    (pk) : (P.toStock H expandA L B pk).Calls Sum.isRight N := by
  have hh (x : Bytes) : (LowerBounds.Exact.up (W H expandA) ((W H expandA).hash x)).Calls Sum.isRight 0 := by
    exact Prog.Calls.via (Q' := (W H expandA).Q ⊕ Bytes) (o := fun _ => false) (k := 0) (m := 0)
      (fun y => Prog.Calls.call_zero rfl _) (Prog.Calls.none ((W H expandA).hash x) 0)
  let answer : P.Answer ((W H expandA).Q ⊕ Bytes) (Two (W H expandA).R fun _ => Option Sig) := fun _ k g a msg mu => do
    let r ← P.simulated H L pk.1.2 pk.2 k g a (call (R := Two (W H expandA).R fun _ => Option Sig) (Sum.inr msg)) mu
    pure (r.1, r.2, false)
  have ha : ∀ j k g a msg mu, (answer j k g a msg mu).Calls Sum.isRight 1 := fun _ k g a msg mu =>
    Prog.Calls.bind_le (a := 1) (b := 0) (P.calls_simulated H L pk.1.2 pk.2 k g a (Prog.Calls.call_one _) mu)
      (fun _ => trivial) (le_refl _)
  have := Prog.Calls.serve (k := 1) (m := N)
    (P.calls_parties (Q₀ := (W H expandA).Q) (o := Sum.isRight)
      (up := fun y => call (R := Two (W H expandA).R fun _ => Option Sig) (Sum.inl y)) 1
      (fun y => Prog.Calls.call_zero rfl _) hh ha (.of pk.1 pk.2)) (hB pk) State.empty
  rw [one_mul] at this
  exact Prog.Calls.map this
end Wrapped.Prep
