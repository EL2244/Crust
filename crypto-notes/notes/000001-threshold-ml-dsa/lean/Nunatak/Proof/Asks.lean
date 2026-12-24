import Nunatak.Statement.Strong
import Common.Tools.Calls
import Gyre.Online.Proof.RateAsk
/-! # The reduction asks for at most one signature for each attempt

The forger of the stock signer answers every attempt by a simulated one, which asks the signing oracle at most once, and
answers nonces, openings, oracle calls and hash calls with no request for a signature. So a forger that starts at most
`N` attempts makes the reduction ask at most `N` times. -/
noncomputable section
namespace Nunatak
open Classical Function Common

section Calls
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {hash : Bytes → Prog Q R Out}

theorem calls_failing (hh : ∀ x, (hash x).Calls o 0) (t mu n) : (failing hash t mu n).Calls o 0 := by
  refine Prog.Calls.map ?_
  have := Prog.Calls.firstSome (o := o) (a := 0) (p := do
    let v ← sample (unif View)
    let (_, c) ← challengeOf hash mu v.1
    pure (if Passes t c v then none else some v))
    (Prog.Calls.sample_bind fun v => Prog.Calls.bind (b := 0) (Prog.Calls.challengeOf (k := 0) hh mu v.1)
      fun _ => trivial) n
  simpa using this

theorem calls_fit (hh : ∀ x, (hash x).Calls o 0) (A t J X g P σ) : (fit hash A t J X g P σ).Calls o 0 :=
  Prog.Calls.bind (b := 0) (hh _) fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => trivial

/-- A simulated attempt asks its signer at most once. -/
theorem calls_simulated (hh : ∀ x, (hash x).Calls o 0) (L A t J X P) {signer : Prog Q R (Option Sig)}
    (hs : signer.Calls o 1) (mu) : (simulated hash L A t J X P signer mu).Calls o 1 := by
  refine Prog.Calls.bind (a := 0) (b := 1) (Gyre.Online.calls_asks hh L t mu) fun b => ?_
  have rest (σ : Option Sig) : Prog.Calls o (do
      let shown ← σ.elim (pure none) (fit hash A t J X (gOf X) P)
      pure (← shown.elim ((·, none) <$> failing hash t mu 128) pure, σ) : Prog Q R (Shown × Option Sig)) 0 := by
    refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun shown => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
    · cases σ with
      | none => trivial
      | some σ => exact calls_fit hh A t J X (gOf X) P σ
    · cases shown with
      | none => exact Prog.Calls.map (calls_failing hh t mu 128)
      | some x => trivial
  split_ifs
  · exact Prog.Calls.bind (a := 1) (b := 0) hs rest
  · exact (rest none).mono (Nat.zero_le 1)
end Calls

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool} {up : (y : Q₀) → Prog Q R (R₀ y)}
  {hash : Bytes → Prog Q R Out} {answer : Answer Q R}

/-- The parties make at most `k` marked calls for an attempt, if its answer does, and none for anything else, if the
oracle calls and the hash make none. -/
theorem calls_parties (k : ℕ) (hup : ∀ y, (up y).Calls o 0) (hh : ∀ x, (hash x).Calls o 0)
    (ha : ∀ j J X prev P msg mu, (answer j J X prev P msg mu).Calls o k) (pk : PK) (x : Q₀ ⊕ Ask) (st : State) :
    (parties up hash pk answer x st).Calls o (k * (Sum.elim (fun _ => false) Ask.isAttempt x).toNat) := by
  rcases x with y | (⟨J, X⟩ | ⟨n, P, msg⟩ | a)
  · exact Prog.Calls.map ((hup y).mono (Nat.zero_le _))
  · exact Prog.Calls.sample_bind fun _ => trivial
  · simp only [parties, Sum.elim_inr, Ask.isAttempt, Bool.toNat_true, mul_one]
    split
    · split
      · trivial
      · exact Prog.Calls.bind_le (a := 2 * 0) (b := k) (Prog.Calls.digest (k := 0) hh pk msg)
          (fun mu => Prog.Calls.bind_le (a := k) (b := 0) (ha _ _ _ _ _ _ mu) (fun _ => trivial) (by omega)) (by omega)
    · trivial
  · simp only [parties]
    split
    · split
      · split <;> trivial
      · trivial
    · trivial
end Host

/-- **The reduction asks once for each attempt.** -/
theorem asks : Asks := by
  intro W L N B hB pk
  have hh (x : Bytes) : (LowerBounds.Exact.up W (W.hash x)).Calls Sum.isRight 0 := by
    exact Prog.Calls.via (Q' := W.Q ⊕ Bytes) (o := fun _ => false) (k := 0) (m := 0)
      (fun y => Prog.Calls.call_zero rfl _) (Prog.Calls.none (W.hash x) 0)
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  let answer : Answer (W.Q ⊕ Bytes) (Two W.R fun _ => Option Sig) := fun _ J X _ P msg mu => do
    pure (X, P, ← simulated hash L pk.1.2 pk.2 J X P (call (R := Two W.R fun _ => Option Sig) (Sum.inr msg)) mu, false)
  have ha : ∀ j J X prev P msg mu, (answer j J X prev P msg mu).Calls Sum.isRight 1 := fun _ J X _ P msg mu =>
    Prog.Calls.bind_le (a := 1) (b := 0) (calls_simulated hh L pk.1.2 pk.2 J X P (Prog.Calls.call_one _) mu)
      (fun _ => trivial) (le_refl _)
  have := Prog.Calls.serve (k := 1) (m := N)
    (calls_parties (Q₀ := W.Q) (o := Sum.isRight) (up := fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)) 1
      (fun y => Prog.Calls.call_zero rfl _) hh ha (.of pk.1 pk.2)) (hB pk) State.empty
  rw [one_mul] at this
  exact Prog.Calls.map this
end Nunatak
