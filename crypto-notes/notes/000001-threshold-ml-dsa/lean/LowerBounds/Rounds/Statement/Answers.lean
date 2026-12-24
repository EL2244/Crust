import LowerBounds.Rounds.Statement.Network
/-! # Answers in place of queries

An honest host may query a point and make no use of the value. It *answers* the point if what it sends on a link depends on
the value there, with its first state and its arrivals held fixed. The omitted query holds with answers in place of queries:
a session that signs at a point which no honest host answers gives a forgery on a second message. Since a host that
answers a point queries it, this is the stronger form. The claims are in the row model, and the host that outputs the
signature is corrupt. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z) (μ : M)
  (acts : ℕ → Fin n → Prop) (st : Fin n → St)

/-- The state of host `h` before tick `r` when it reads the row `R₁`, while it wakes and receives as in the run on `R`. -/
def alone (R R₁ : W → Y) (h : Fin n) : ℕ → St
  | 0 => st h
  | r + 1 =>
    let x := (N.upTo μ acts st r).run R
    if acts r h ∧ N.wakes x h then ((N.step μ h (alone R R₁ h r) (N.inbox x h)).run R₁).1 else alone R R₁ h r

/-- Host `h` *answers* the point `w` before tick `T` in the run on `R`: for some other value at `w`, and the same arrivals,
it sends something else to a neighbour at one of its steps. -/
def Answers (T : ℕ) (R : W → Y) (h : Fin n) (w : W) : Prop :=
  ∃ y, ∃ r < T, let x := (N.upTo μ acts st r).run R
    (acts r h ∧ N.wakes x h) ∧ ∃ b, N.G.Adj h b ∧
    ((N.step μ h (N.alone μ acts st R (update R w y) h r) (N.inbox x h)).run (update R w y)).2 b ≠
      ((N.upTo μ acts st (r + 1)).run R).sent h b
end Network

/-- **Omitted answer.** Take any run of `T` ticks, whose output is that of a host `a` outside the honest hosts `F`, and let
the hosts outside `F` make at most `q` queries. The chance that it signs at a point which no host of `F` answers is at
most the summed chance of the `q + 1` forgers with a guess. -/
def OmittedAnswer : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (Fm : Format W Y C Z) (μ : M) (acts : ℕ → Fin n → Prop) (st : Fin n → St)
    (T q : ℕ) (F : Fin n → Prop) (a : Fin n),
    let P := (N.upTo μ acts st T).map fun x => N.out (x.st a)
    ¬F a → (∀ R, (P.tr R).countP (fun e => ¬F e.2) ≤ q) →
    pr (fun R : W → Y => ∃ w, Fm.Lands R (P.run R) w ∧ ∀ h, F h → ¬N.Answers μ acts st T R h w) ≤
      ∑ t ∈ range (q + 1), pr fun x : (W → Y) × (W → Y) => Fm.Valid x.2 (redirect F x.1 x.2 t P)

/-- **An answer needs a query.** A host that answers a point queries it. -/
def AnswerQueries : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) (N : Network n Ω Key St Msg M W Y C Z) (μ : M)
    (acts : ℕ → Fin n → Prop) (st : Fin n → St) (T : ℕ) (R : W → Y) (h : Fin n) (w : W),
    N.Answers μ acts st T R h w → (w, h) ∈ (N.upTo μ acts st T).tr R

/-- **Someone answers.** For any set `F` of hosts other than the coordinator's, a session that signs does so at a point
that a host of `F` answers in useful steps, but for the chances of the omitted-query forgers against `F`. -/
def SomeoneAnswers : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (D q : ℕ) (F : Fin n → Prop) (E : Ω → (W → Y) → W → Prop) (μ : M),
    ¬F N.coord → (∀ ω R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q) →
    N.signs D E μ - N.omitted D F q μ ≤
      N.signs D (fun ω R w => E ω R w ∧ ∃ g, F g ∧ N.Answers μ (N.Useful D) (N.init ω) (D + 1) R g w) μ

end LowerBounds.Rounds
