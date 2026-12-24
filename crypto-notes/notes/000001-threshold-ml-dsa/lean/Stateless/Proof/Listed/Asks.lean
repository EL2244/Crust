import Stateless.Statement.Listed
import Common.Tools.Calls
import Gyre.Online.Proof.RateAsk
/-! # The reduction asks for at most `N` signatures

The forger of the stock signer serves the listed game's forger with the game's host. The host answers an attempt only
while fewer than `N` attempts are settled, and each answer settles one more. A late attempt is answered with no call, and
any other by a simulated attempt, which asks the signing oracle at most once. Nonces and refused attempts make no call,
and the forger asks nothing but the host. So the count of settled attempts bounds the requests, whatever the forger
does. -/
noncomputable section
namespace Stateless
open Classical Function Common

namespace Listed

/-- A host whose answer, followed by any program that keeps within the budget of the new state, keeps within the budget
of the old one. Then a whole run keeps within the budget of the state it starts from. -/
theorem calls_serve_budget {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (b : σ → ℕ)
    (hh : ∀ {β : Type} (x : Q) (s : σ) (f : R x × σ → Prog Q' R' β), (∀ r, (f r).Calls o (b r.2)) →
      (h x s >>= f).Calls o (b s))
    (p : Prog Q R α) (s : σ) : (p.serve h s).Calls o (b s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun y => ih y s
  | ask x k ih => exact hh x s _ fun r => ih r.1 r.2

section Calls
variable {Q : Type} {R : Q → Type} {o : Q → Bool}

/-- The search for a failing view makes no call. -/
theorem calls_failing (P : Wrapped.Prep) (H : Bytes → Out) (k : P.Kn) (g : P.Pub) (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    (P.failing (Q := Q) (R := R) H k g t mu n).Calls o 0 :=
  Prog.Calls.map ((Prog.Calls.firstSome (Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ 0) n).mono (by simp))

/-- A simulated attempt asks its signer at most once. -/
theorem calls_simulated (P : Wrapped.Prep) (H : Bytes → Out) (L : ℕ) (A : Mat) (t : Vec 6 Fq) (k : P.Kn) (g : P.Pub)
    (a : P.Arg) {signer : Prog Q R (Option Sig)} (hs : signer.Calls o 1) (mu : Bytes) :
    (P.simulated H L A t k g a signer mu).Calls o 1 := by
  unfold Wrapped.Prep.simulated
  refine Prog.Calls.bind (a := 0) (b := 1)
    (Gyre.Online.calls_asks (hash := fun x => (pure (H x) : Prog Q R Out)) (fun _ => trivial) L t mu) fun c => ?_
  dsimp only
  split
  on_goal 1 => refine Prog.Calls.bind_le (a := 1) (b := 0) hs (fun σ => ?_) le_rfl
  on_goal 2 => refine Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.pure _ 0) (fun σ => ?_) (Nat.zero_le 1)
  all_goals
    refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun shown => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
    · cases σ with
      | none => trivial
      | some σ => exact Prog.Calls.sample _ 0
    · cases shown with
      | none => exact Prog.Calls.map (calls_failing P H k g t mu 128)
      | some x => trivial
end Calls

section Host
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {H : Bytes → Out} {J : Party} {N : ℕ} {pk : PK} {t : Vec 6 Fq}
  {answer : Answer Q R}

/-- The host fits the budget `N - settled`: a nonce or a refused attempt makes no call and settles nothing, and an
answered attempt makes at most one call and settles one more. -/
theorem calls_host (ha : ∀ j late X prev P msg mu, (answer j late X prev P msg mu).Calls o 1) {β : Type} (x : Ask)
    (s : State) (f : x.Reply × State → Prog Q R β) (hf : ∀ r, (f r).Calls o (N - r.2.settled)) :
    (host H J N pk t answer x s >>= f).Calls o (N - s.settled) := by
  rcases x with ⟨msg, ν, X⟩ | ⟨msg, ν, P⟩
  · dsimp only [host]
    split
    · exact fun _ => hf _
    · exact hf _
  · dsimp only [host]
    split
    · split
      · rename_i h
        have hN : s.settled < N := h.1
        rw [bind_assoc]
        refine Prog.Calls.bind_le (a := 1) (b := N - (s.settled + 1)) (ha _ _ _ _ _ _ _) (fun y => ?_) (by omega)
        obtain ⟨X, ⟨⟨v, rel⟩, σ⟩, stops⟩ := y
        exact hf _
      · exact hf _
    · exact hf _
end Host

/-- **The reduction asks for at most `N` signatures.** -/
theorem asks : Asks := by
  intro H expandA J N L B pk
  dsimp only [toStock]
  refine Prog.Calls.map ((calls_serve_budget (fun st : State => N - st.settled) (calls_host ?_) (B pk) State.empty).mono
    (Nat.sub_le _ _))
  intro j late X prev P msg mu
  refine Prog.Calls.ite (Prog.Calls.sample_bind fun _ => trivial) ?_
  exact Prog.Calls.bind_le (a := 1) (b := 0)
    (calls_simulated prep H L _ _ _ _ _ (Prog.Calls.call_one _) mu) (fun _ => trivial) le_rfl
end Listed
end Stateless
