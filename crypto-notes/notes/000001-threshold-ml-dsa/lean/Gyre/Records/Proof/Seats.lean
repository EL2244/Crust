import Gyre.Records.Statement.Real
/-! # Seats, and the three forms of an encapsulation to a listed key -/
noncomputable section
namespace Gyre.Records
open Common Classical Finset
open Gyre.Engine (Setup Party)
open Gyre.Reshare (Committee)
open Gyre.Keyed (Key)
variable {p : Setup} {π : Primitives} {c : Committee p} {i j : Party p}

/-- Each member has a seat if the committee is not larger than the number of seats. -/
theorem seatOf_isSome (hi : i ∈ c.members) (h : #c.members ≤ π.seats) : (seatOf π c i).isSome := by
  have : #{j ∈ c.members | j < i} < π.seats :=
    (card_lt_card ((filter_ssubset (p := (· < i))).2 ⟨i, hi, lt_irrefl i⟩)).trans_le h
  rw [seatOf, dif_pos ⟨hi, this⟩]; rfl
/-- A seat stands for one member. -/
theorem seatOf_inj {k} (hi : seatOf π c i = some k) (hj : seatOf π c j = some k) : i = j := by
  have lt {i j : Party p} (hi : i ∈ c.members) (h : i < j) : #{l ∈ c.members | l < i} < #{l ∈ c.members | l < j} :=
    card_lt_card ⟨fun l hl => mem_filter.2 ⟨(mem_filter.1 hl).1, (mem_filter.1 hl).2.trans h⟩,
      fun s => lt_irrefl i (mem_filter.1 (s (mem_filter.2 ⟨hi, h⟩))).2⟩
  unfold seatOf at hi hj
  split at hi <;> [skip; cases hi]
  split at hj <;> [skip; cases hj]
  rename_i a b
  have e := congrArg Fin.val (Option.some.inj (hi.trans hj.symm))
  rcases lt_trichotomy i j with h | h | h
  exacts [((lt a.1 h).ne e).elim, h, ((lt b.1 h).ne e.symm).elim]
theorem Job.purpose_com (x : Job p π) : x.purpose.2.2 = x.com := by rcases x with _ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> rfl
theorem linkAt_cases (c : Committee p) (i g) (b : Slot π) :
    linkAt c i g b = pure none ∨ ∃ k, seatOf π c i = some k ∧ linkAt c i g b = use (.link (tag k g) b) := by
  unfold linkAt
  cases seatOf π c i
  exacts [.inl rfl, .inr ⟨_, rfl, rfl⟩]
theorem linkTo_ind {P : Code p π (Option (π.kem.CT × Key)) → Prop} (h₀ : P (pure none)) (h₁ : ∀ t b, P (use (.link t b)))
    (h₂ : ∀ a ek, P (use (.wrap a ek))) (σ : Drawn p π) (a i u ek) : P (linkTo σ a i u ek) := by
  have h (g b) : P (linkAt u.2.2 i g b) := by
    rcases linkAt_cases u.2.2 i g b with e | ⟨_, -, e⟩ <;> rw [e]
    exacts [h₀, h₁ ..]
  unfold linkTo; split
  exacts [h .., h .., h₂ ..]
end Gyre.Records
