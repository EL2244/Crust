import Gyre.Records.Statement.Typed
import Gyre.Records.Proof.Seats
/-! # The states in which the links of the parties with typed inputs can be read from one table -/
noncomputable section
namespace Gyre.Records.Typed.Linking
open Common Classical
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Key Digest)
variable {p : Setup} {π : Primitives} {D : Type}

/-- The keys to which a process may encapsulate from its slot. -/
def Names (x : Proc p π) (ek : π.kem.EK) : Prop := (∃ l ∈ x.duty.who.com.members, x.duty.who.keys l = ek) ∨
  (∃ a n, x.duty.job = .reshare a n) ∧ ∃ l ∈ x.duty.next.com.members, x.duty.next.keys l = ek
/-- Each process holds the slot of its party and purpose. The slots in use are shown, and belong to honest parties, one for each purpose. No process
names the key of a later slot, two keys that are named from one slot have two values of `dg`, and a purpose has one committee. -/
structure Good (kem : Slot π → π.kem.EK × π.kem.DK) (dg : π.kem.EK → D) (s : State p π) (b : Book p.N π) : Prop where
  slot : ∀ x ∈ s.procs, ∃ e ∈ s.seeds[x.slot.val]?, e.1 = x.party ∧ e.2.1 = x.duty.purpose
  seeds : ∀ a : Slot π, ∀ e ∈ s.seeds[a.val]?, e.1 ∉ p.C ∧ e.2.2.2 = (kem a).1 ∧ a ∈ b.shown
  once : ∀ a a' : Slot π, ∀ e ∈ s.seeds[a.val]?, ∀ e' ∈ s.seeds[a'.val]?, e.1 = e'.1 → e.2.1 = e'.2.1 → a = a'
  known : ∀ x ∈ s.procs, ∀ ek, Names x ek → ∀ a : Slot π, s.seeds.length ≤ a.val → (kem a).1 ≠ ek
  apart : ∀ x ∈ s.procs, ∀ y ∈ s.procs, x.slot = y.slot → ∀ ek ek', Names x ek → Names y ek' → dg ek = dg ek' → ek = ek'
  one : ∀ x ∈ s.procs, ∀ y ∈ s.procs, x.duty.purpose = y.duty.purpose → x.duty.who.com = y.duty.who.com
/-- The seats in the committee of the first process with the purpose `u`. -/
def seatsOf (L : List (Proc p π)) (u : Digest) (i : Party p) : Option (Fin π.seats) :=
  (L.find? (·.duty.purpose = u)).bind fun x => seatOf π x.duty.who.com i
theorem seatsOf_inj {L : List (Proc p π)} {u i j k} (hi : seatsOf L u i = some k) (hj : seatsOf L u j = some k) : i = j := by
  obtain ⟨x, hx, a⟩ := Option.bind_eq_some_iff.1 hi
  obtain ⟨y, hy, b⟩ := Option.bind_eq_some_iff.1 hj
  cases hx.symm.trans hy
  exact seatOf_inj a b
theorem seatsOf_own {L : List (Proc p π)} {x} (hx : x ∈ L) (one : ∀ y ∈ L, y.duty.purpose = x.duty.purpose → y.duty.who.com = x.duty.who.com) :
    seatsOf L x.duty.purpose = seatOf π x.duty.who.com := by
  funext i
  unfold seatsOf
  generalize e : List.find? _ L = o
  rcases o with _ | y
  · exact absurd (by simp) (List.find?_eq_none.1 e x hx)
  · rw [Option.bind_some, one y (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)]
end Gyre.Records.Typed.Linking
