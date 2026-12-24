import Rep3.Spec.KeccakCircuit
/-! The rounds and the traffic of the circuit for `H₅`. -/
namespace Faest.Rep3
namespace Keccak
variable {α β : Type} {P : Nat → Bool → Prop} {c d t t₀ n : Nat} {ands : List Nat}

/-- The products take `c` bits, and each satisfies `P round masked`. -/
inductive Costs (P : Nat → Bool → Prop) : Build α → Nat → Prop where
  | pure {a} : Costs P (.pure a) 0
  | gate {g : Gate} {k c} : P g.round g.masked → (∀ n, Costs P (k n) c) → Costs P (.gate g k) (g.bits + c)

namespace Costs
variable {b : Build α}

theorem cast (h : Costs P b c) (e : c = d) : Costs P b d := e ▸ h

theorem run (h : Costs P b c) (stage i) : (b.run stage i).2.bits = c ∧ ∀ g ∈ (b.run stage i).2, P g.2.round g.2.masked := by
  induction h generalizing i with
  | pure => exact ⟨rfl, nofun⟩
  | gate p _ ih => exact ⟨congrArg (_ + ·) (ih _ _).1, List.forall_mem_cons.2 ⟨p, (ih _ _).2⟩⟩

theorem bind {f : α → Build β} (h : Costs P b c) (k : ∀ a, Costs P (f a) d) : Costs P (b >>= f) (c + d) := by
  induction h with
  | pure => exact (k _).cast (by omega)
  | gate p _ ih => exact (gate p ih).cast (by omega)

theorem map {f : α → β} (h : Costs P b c) : Costs P (b >>= fun a => Pure.pure (f a)) c := h.bind (d := 0) fun _ => pure

theorem each {other} {f : Nat → Build α} (h : ∀ i, Costs P (f i) c) : ∀ l, Costs P (Build.each other f l) (c * l.length)
  | [] => pure
  | i :: l => ((h i).bind fun _ => (each h l).map).cast (by simp [Nat.mul_succ, Nat.add_comm])

theorem iterate {f : Nat → α → Build α} {a} : ∀ n, (∀ j a, j < n → Costs P (f j a) c) → Costs P (iterate f a n) (c * n)
  | 0, _ => pure
  | n + 1, h => (iterate n fun j a _ => h j a (by omega)).bind fun a => h n a (by omega)
end Costs

theorem length_everywhere : everywhere.length = 1600 := List.length_range
theorem length_firstAnds : firstAnds.length = 1059 := by decide +kernel
theorem length_lateAnds : lateAnds.length = 313 := by decide +kernel

attribute [local irreducible] everywhere firstAnds lateAnds K.bit iterate

theorem costs_mul {x y a} (p : P t false) : Costs P (mulBits t x y a) 1 := Costs.gate (g := ⟨t, .F2, _, _, _, false, 0⟩) p fun _ => .pure
theorem costs_masked {x y a} (p : P t true) : Costs P (maskedBits t x y a) 2 := Costs.gate (g := ⟨t, .F2, _, _, _, true, 0⟩) p fun _ => .pure

theorem costs_chi {x} (p : P t false) : Costs P (chiCircuit t ands x) ands.length :=
  ((Costs.each (fun _ => costs_mul p) ands).cast (Nat.one_mul _)).map
theorem costs_maskedChi {x} (p : P t true) : Costs P (maskedChi t x) (2 * everywhere.length) := (Costs.each (fun _ => costs_masked p) _).map
theorem costs_plain {A} (p : P t false) : Costs P (plainRound t ands n A) ands.length := (costs_chi p).map
theorem costs_held {h} (p : P t false) : Costs P (heldRound t ands n h) ands.length := (costs_chi p).map
theorem costs_two {h} (p : P t₀ false) (q : P t true) : Costs P (twoRounds t₀ t n h) (3 * 1600) :=
  ((costs_held p).bind fun _ => (costs_maskedChi q).map).cast (by rw [length_everywhere])

end Keccak
open Keccak

attribute [local irreducible] everywhere firstAnds lateAnds iterate plainRound heldRound twoRounds in
theorem keccakCosts : KeccakCosts := by
  refine ⟨fun t₀ t n h => (costs_two (P := fun r m => r = if m then t else t₀) rfl rfl).run, fun C masked t iv e lab =>
    Costs.run (P := fun r _ => t ≤ r ∧ r < t + h5Rounds masked) ?_⟩
  cases masked <;> simp only [h5Circuit, h5Rounds, Bool.false_eq_true, ite_false, ite_true, directRounds, maskedRounds]
  · refine (((costs_held ?_).bind fun _ => (Costs.iterate 21 fun j _ hj => costs_plain ?_).bind fun _ => costs_plain ?_).bind
      fun _ => (costs_plain ?_).map).cast ?_
    iterate 4 omega
    rw [length_firstAnds, length_everywhere, length_lateAnds, List.length_range]
  · refine (((Costs.iterate 11 fun j _ hj => costs_two ?_ ?_).bind fun _ => costs_held ?_).bind fun _ => (costs_plain ?_).map).cast ?_
    iterate 4 omega
    rw [length_everywhere, List.length_range]

end Faest.Rep3
