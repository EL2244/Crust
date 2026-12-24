import LowerBounds.Reject.Talk.Calls.Held.Proof.Fit
import LowerBounds.Reject.Talk.Calls.Held.Proof.Regroup
import LowerBounds.Reject.Talk.Calls.Proof.Bound
/-! # From calls that hold terms to calls that only help -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype C]
  {P : Held T R n J D Ω Msg C Γ}

open Classical in
/-- The member of `I` among the parties of call `c`, if there is one. -/
def owner (P : Held T R n J D Ω Msg C Γ) (I : Finset (Fin T)) (c : C) : Option (Fin T) :=
  if h : ∃ j ∈ I, j ∈ P.parties c then some h.choose else none

/-- The terms that a party draws: fitted to its sums for a member of `I`, and fresh for the others. -/
def drawn (P : Held T R n J D Ω Msg C Γ) (I : Finset (Fin T)) (i : Fin T)
    (h : Hold R n ((Option C → State R n) × Ω)) : (Option C → State R n) × Ω :=
  (if i ∈ I then P.fit i h.1 h.2.1 else h.2.1, h.2.2)

/-- What party `i` holds in the protocol with terms. -/
def held (P : Held T R n J D Ω Msg C Γ) (I : Finset (Fin T)) (i : Fin T)
    (h : Hold R n ((Option C → State R n) × Ω)) : Hold R n Ω := ((P.drawn I i h).1 none, h.2.2)

/-- The term of call `c`, read from its owner if the owner is in `S`, and else from `t`. -/
def term (P : Held T R n J D Ω Msg C Γ) (I S : Finset (Fin T)) (t : C → State R n)
    (x : S → Hold R n ((Option C → State R n) × Ω)) (c : C) : State R n :=
  (P.owner I c).elim (t c) fun j => if h : j ∈ S then (P.drawn I j (x ⟨j, h⟩)).1 (some c) else t c

/-- A turn of a call also reads the call's owner. -/
def widen (P : Held T R n J D Ω Msg C Γ) (I : Finset (Fin T)) : Turn T C → Turn T C
  | .say j => .say j
  | .out c S o => .out c (S ∪ (P.owner I c).toFinset) o

/-- The output of call `c`, when the turn `a` of the protocol with terms names the parties that it reads. -/
def reply (P : Held T R n J D Ω Msg C Γ) (I : Finset (Fin T)) (c : C) (S' : Finset (Fin T)) (d : D × (C → State R n))
    (l : Log T Msg) (x : S' → Hold R n ((Option C → State R n) × Ω)) (γ : State R n × Γ) : Option (Turn T C) → Msg
  | some (.out _ S _) =>
    if h : S ⊆ S' then P.answer c S d.1 (see S l) (fun i => P.held I i (x ⟨i, h i.2⟩)) (P.term I S' d.2 x c, γ.2)
    else P.answer c S' d.1 l (fun i => P.held I i (x i)) γ
  | _ => P.answer c S' d.1 l (fun i => P.held I i (x i)) γ

/-- The protocol in which each party holds its sums as its state and fresh terms as coins, and the terms of the calls
with no party in `I` lie in the data. The widths are scaled so that the shares of all sums add up to at most 1. -/
def reduce (P : Held T R n J D Ω Msg C Γ) (I : Finset (Fin T)) :
    Calls T R n J (D × (C → State R n)) ((Option C → State R n) × Ω) Msg C (State R n × Γ) where
  data := P.data.prod P.terms
  chal d := P.chal d.1
  width r := √(T + 1) * P.width r
  share j r := P.sums.share j r / (T + 1)
  spread := P.sums.spread
  coins j := (P.fresh j).prod (P.coins j)
  tape := P.tape
  next d l := (P.next d.1 l).map (P.widen I)
  send j d l h := P.send j d.1 l (P.held I j h)
  answer c S d l x γ := P.reply I c S d l x γ (P.next d.1 (see ∅ l))
  verdict d := P.verdict d.1

variable {I : Finset (Fin T)}

theorem reduce_pieceVar (j : Fin T) : (P.reduce I).gauss.pieceVar j = P.sums.gauss.pieceVar j := by
  funext r
  change (P.sums.share j r / (T + 1) * (√(T + 1) * P.width r) ^ 2).toNNReal = (P.sums.share j r * P.width r ^ 2).toNNReal
  rw [mul_pow, sq_sqrt (by positivity)]
  congr 1; field_simp

end LowerBounds.Reject.Talk.Held
