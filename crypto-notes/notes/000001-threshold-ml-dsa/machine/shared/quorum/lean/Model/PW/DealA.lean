import Model.PW.Base
import Model.PF2.ChalIxA
/-! Shifts and mixes of product laws. -/
namespace E2E.PW.Dl
open Lean.Grind MM Fields Classical Skel Skel.Dist PF2 E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat

theorem prodF_move {J Ev : Type} [DecidableEq J] (k : J → Dist Ev) (e₀ : J → Ev) (u : List J) (f : J → Ev → Ev)
    (h : ∀ j ∈ u, Eqv (k j) ((k j).map (f j))) (h0 : ∀ j, j ∉ u → ∀ x, f j x = x) (G : (J → Ev) → Rat) :
    (prodF k e₀ u).E (fun e => G fun j => f j (e j)) = (prodF k e₀ u).E G := by
  rw [prodF_shift k e₀ u f h G, prodF_base k e₀ e₀ u fun e => G fun j => f j (e j)]
  refine E_congr _ fun e => congrArg G (funext fun j => ?_)
  by_cases c : j ∈ u
  · simp only [c, if_true]
  · simp only [c, if_false, h0 j c]
theorem eqv_id {α : Type} (d : Dist α) {f : α → α} (h : ∀ x, f x = x) : Eqv d (d.map f) := fun g => by
  rw [E_map]; exact E_congr _ fun x => by rw [h]
/-- A value that is read from x has the law of y if a move of x by y keeps the law of x, and the result then has the law of y. -/
theorem trick {X Y : Type} {DX : Dist X} {DY : Dist Y} (hm : DX.mass = 1) (F F' : X → Y → Rat) (c : Rat)
    (h1 : ∀ y, DX.E (fun x => F x y) = DX.E fun x => F' x y) (h2 : ∀ x, DY.E (F' x) = c) : DX.E (fun x => DY.E (F x)) = c := by
  rw [E_comm, E_congr _ h1, E_comm, E_congr _ h2, E_one hm]
theorem cell_shift (c : Tb) :
    Eqv cellLaw (cellLaw.map fun x => ⟨x.er, fun l k n => x.T l k n + if n < 60 then c l k n else 0⟩) := fun g => by
  rw [E_map, E_cell, E_cell]
  exact E_congr _ fun er => (tb_shift c fun T => g ⟨er, T⟩).symm
theorem cell_ext {a b : Cell} (h : a.er = b.er) (h' : ∀ l k n, a.T l k n = b.T l k n) : a = b := by
  obtain ⟨_, u⟩ := a; obtain ⟨_, v⟩ := b
  obtain rfl : u = v := funext fun l => funext fun k => funext (h' l k)
  cases h; rfl
noncomputable abbrev cells : Dist (Nat × Nat → Cell) := prodF (fun _ => cellLaw) (fun _ => cell0) cellIx

theorem res_prod {I K : Type} [DecidableEq I] {d : Dist K} (hd : d.mass = 1) (k0 : K) {u : List I} {i : I} (hi : i ∈ u) :
    Res (prodF (fun _ => d) (fun _ => k0) u) d i := by
  induction u with
  | nil => cases hi
  | cons j u ih =>
    intro G
    simp only [prodF, E_bind, E_map]
    by_cases e : j = i
    · subst e; simp only [setAt_setAt, E_one hd]
    · have hu : i ∈ u := (List.mem_cons.1 hi).resolve_left fun h => e h.symm
      rw [E_congr d fun x => ih hu fun κ => G (setAt κ j x), E_comm]
      exact E_congr _ fun y => E_congr _ fun x => E_congr _ fun κ => by rw [setAt_comm _ e]
/-- As mix, with reads and writes that fit on the support. -/
theorem mixS {J α γ Γ : Type} [DecidableEq J] {D : Dist (J → α)} {C : Dist Γ} {k : Dist α} {c : Dist γ} (hC : C.mass = 1)
    (m : α → γ → α) (hm : ∀ g, k.E (fun x => c.E fun y => g (m x y)) = k.E g) (rd : Γ → J → γ) (wr : Γ → J → γ → Γ) (L : List J)
    (hc : ∀ j ∈ L, ∀ F, C.E F = c.E fun z => C.E fun y => F (wr y j z))
    (hr : ∀ y, ∀ j ∈ L, ∀ z, c.Supp z → ∀ i ∈ L, rd (wr y j z) i = if i = j then z else rd y i)
    (hD : ∀ j ∈ L, Res D k j) (l : List J) (hl : ∀ j ∈ l, j ∈ L) (G : (J → α) → Rat) :
    D.E (fun e => C.E fun y => G fun j => if j ∈ l then m (e j) (rd y j) else e j) = D.E G := by
  induction l generalizing G with
  | nil => exact E_congr _ fun e => by simp only [List.not_mem_nil, if_false]; exact E_one hC _
  | cons j l ih =>
    have hj := hl j List.mem_cons_self
    have ih' := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rw [hD j hj, hD j hj G, ← hm fun x => D.E fun e => G (setAt e j x)]
    refine E_congr _ fun x => ?_
    rw [E_congr D fun e => hc j hj _, E_comm]
    refine E_congr_supp fun z hz => ?_
    rw [← ih' fun e => G (setAt e j (m x z))]
    refine E_congr _ fun e => E_congr _ fun y => congrArg G (funext fun i => ?_)
    by_cases a : i = j
    · subst a; simp only [List.mem_cons_self, if_true, setAt_self, hr y i hj z hz i hj]
    · simp only [List.mem_cons, a, false_or, setAt_ne _ _ a]
      split
      · next b => rw [hr y j hj z hz i (hl i (List.mem_cons_of_mem _ b)), if_neg a]
      · rfl

end E2E.PW.Dl
