import Chains.Model
import Indifferentiability.Witness
/-! Merkle–Damgård and the BLAKE2b chain as chains, and two distinguishers that win. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {M X R C : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {c : Chain M X C}
/-- Merkle–Damgård hashing on a finite prefix-free set P of padded messages, with start value 0. -/
def md [Inhabited M] (C : Type) [Zero C] (P : Finset (List M)) (free : ∀ p ∈ P, ∀ p' ∈ P, p <:+ p' → p = p') : Chain M (C × M) C where
  S := P.biUnion fun p => p.tails.toFinset.erase []
  ne := by simp
  closed m v h n := by
    simp only [mem_biUnion, mem_erase, List.mem_toFinset, List.mem_tails] at h ⊢
    exact h.imp fun p a => ⟨a.1, n, (List.suffix_cons m v).trans a.2.2⟩
  input w := w ∈ P
  last m v h n := by
    simp only [mem_biUnion, mem_erase, List.mem_toFinset, List.mem_tails] at h
    obtain ⟨p, a, -, b⟩ := h
    have := b.length_le
    rw [← free v n p a ((List.suffix_cons m v).trans b)] at this
    simp at this
  x w κ := (κ, w.headD default)
  one _ _ _ _ h := (Prod.mk.inj h).2
  other _ _ _ _ _ _ n _ h := n (Prod.mk.inj h).1
  slot _ _ _ _ _ _ _ _ _ _ _ _ h := (Prod.mk.inj h).1
  block _ _ _ _ _ _ _ _ h := (Prod.mk.inj h).2
theorem md_u [Inhabited M] {P : Finset (List M)} (free) (h : C × M → R × C) :
    ∀ w, (md C P free).u h w = w.reverse.foldl (fun s m => h (s.2, m)) 0
  | [] => rfl
  | m :: v => by rw [Chain.u, md_u free h v, List.reverse_cons, List.foldl_append]; rfl
theorem md_mem [Inhabited M] {P : Finset (List M)} (free) {p : List M} (a : p ∈ P) (n : p ≠ []) : p ∈ (md C P free).S :=
  mem_biUnion.2 ⟨p, a, mem_erase.2 ⟨n, by simp⟩⟩
def start : Regs Unit R C 1 → ℂ := dirac ((), 0, 0)
theorem start_unit : nm (start : Regs Unit R C 1 → ℂ) = 1 := by
  rw [← sq_eq_sq₀ (nm0 _) one_pos.le, nm_sq]; simp [start, dirac, apply_ite]
/-- The construction query on the input w. -/
def hashOf (w : c.Inp) : Query c Unit 1 := .cons w.1.1.length 0 (fun _ => true) (fun _ _ => w) (fun _ _ => le_rfl) fun _ _ => rfl
/-- Ask h at x, then the hash of w. -/
def compare (x : X) (w : c.Inp) : Dist c Unit R 1 := ⟨start, start_unit, [(.prim fun _ => some x, pm fun a => a), (hashOf w, pm fun a => a)],
  by simpa using QueryEngine.pm_uni fun _ _ h => h⟩
/-- Add the hashes of w and w'. -/
def twice (w w' : c.Inp) : Dist c Unit R 1 := ⟨start, start_unit, [(hashOf w, pm fun a => a), (hashOf w', pm fun a => a)],
  by simpa using QueryEngine.pm_uni fun _ _ h => h⟩
theorem hashOf_inj {N : Type} (f : c.Inp → R × C) (w : c.Inp) :
    Function.Injective fun x : Regs Unit R C 1 × N => (addF (j := 0) f (fun _ => true) (fun _ _ => w) x.1, x.2) := fun x y h => by
  simp only [addF, Prod.ext_iff (x := (_ : Unit × _)), Prod.ext_iff (x := (_ : (R × C) × _)), Prod.ext_iff (x := (_ : Regs Unit R C 1 × N)),
    funext_iff, add_left_inj] at h ⊢; exact h
theorem addF_zero (f : c.Inp → R × C) (w : c.Inp) (a : Regs Unit R C 1) :
    (addF (j := 0) f (fun _ => true) (fun _ _ => w) a).2.2 0 = a.2.2 0 + f w := by
  simp [addF]
theorem out_pt {N : Type} [Fintype N] {A : Dist c Unit R 1} (h : A.init = start) (f : c.Inp → R × C) P (m : N) :
    A.out f P m = run f P A.prog (dirac (((), 0, 0), m)) := by
  rw [Dist.out, h]; congr 1
  funext x; by_cases a : x.2 = m <;> simp [start, dirac, Prod.ext_iff (y := (_, m)), a]
/-- A simulator that never asks F is caught on an input of one block. -/
theorem blind_caught {N : Type} [Fintype N] (S : (Unit → Option X) → Matrix (Regs Unit R C 1 × N) (Regs Unit R C 1 × N) ℂ)
    (u : ∀ ad, UniM (S ad)) (n : N) {m : M} (w : c.Inp) (e : w.1.1 = [m]) : (compare (c.x [m] 0) w : Dist c Unit R 1).cost = 2 ∧
    pr (compare (c.x [m] 0) w : Dist c Unit R 1).real (fun a => a.2.1 = a.2.2 0) = 1 ∧
    pr ((compare (c.x [m] 0) w : Dist c Unit R 1).idealWith (fun _ => S) n) (fun a => a.2.1 = a.2.2 0) = 1 / Fintype.card (R × C) := by
  refine ⟨by simp [Dist.cost, compare, hashOf, Query.cost, e], ?_, ?_⟩
  · rw [Dist.real, pr_dens, div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← card_univ, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [out_pt rfl]
    simp only [compare, run, hashOf, Query.mat, lft_id, pm_pt]
    rw [sum_pt fun x : Regs Unit R C 1 × Unit => x.1.2.1 = x.1.2.2 0, if_pos]
    · simp
    · rw [addF_zero]; simp [addF, addZ, Chain.hash, e, Chain.u]
  · rw [Dist.idealWith, pr_dens]
    simp only [out_pt (A := compare _ w) rfl]
    simp only [compare, run, hashOf, Query.mat, lft_id, sum_pm (hashOf_inj _ _) fun x => x.1.2.1 = x.1.2.2 0, addF_zero]
    have k := (uni_gram (u fun _ => some (c.x [m] 0))).nm (v := dirac (((), 0, 0), n)) fun _ _ => trivial
    generalize S _ *ᵥ _ = ψ at k ⊢
    have n2 : ∑ x, ‖ψ x‖ ^ 2 = 1 := by rw [← nm_sq, k, nm_sq]; simp [dirac, apply_ite]
    rw [sum_comm, sum_congr rfl (g := fun x => Fintype.card (c.Inp → R × C) / Fintype.card (R × C) * ‖ψ x‖ ^ 2) fun x _ => by
      rw [← guess w (fun F => x.1.2.1 = x.1.2.2 0 + F w) (fun _ => x.1.2.1 - x.1.2.2 0)
        (fun F => by rw [eq_sub_iff_add_eq', eq_comm]) fun _ _ => rfl, sum_mul]
      exact sum_congr rfl fun F _ => by simp only [addF]; split_ifs <;> simp, ← mul_sum, n2, mul_one, div_right_comm,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
/-- Two messages of Merkle–Damgård with one last block collide when their first values have one inner part. -/
theorem twice_wins [Inhabited M] [Fintype M] [DecidableEq M] {P : Finset (List M)} (free) {w w' : (md C P free).Inp} {m a b : M} (ne : a ≠ b)
    (e : w.1.1 = [m, a]) (e' : w'.1.1 = [m, b]) {N : Type} [Fintype N] (S) (s : N) : (twice w w' : Dist _ Unit R 1).cost = 6 ∧
    1 / (Fintype.card C : ℝ) ≤ pr (twice w w' : Dist _ Unit R 1).real (fun a => a.2.2 0 = 0) ∧
    pr ((twice w w' : Dist _ Unit R 1).idealWith S s) (fun a => a.2.2 0 = 0) = 1 / Fintype.card (R × C) := by
  have n : w' ≠ w := fun h => ne (by rw [h, e] at e'; simpa using e')
  have k : ∀ {N : Type} [Fintype N] (f : _ → R × C) P (s : N), ∑ x, (if x.1.2.2 0 = 0 then ‖(twice w w' : Dist _ Unit R 1).out f P s x‖ ^ 2 else 0)
      = if f w + f w' = 0 then 1 else 0 := fun f P s => by
    rw [out_pt rfl]
    simp only [twice, run, hashOf, Query.mat, lft_id, pm_pt]
    rw [sum_pt fun x : Regs Unit R C 1 × _ => x.1.2.2 0 = 0, addF_zero, addF_zero]; simp
  refine ⟨by simp [Dist.cost, twice, hashOf, Query.cost, e, e'], ?_, ?_⟩
  · have n : (0 : ℝ) < Fintype.card (C × M → R × C) := Nat.cast_pos.2 Fintype.card_pos
    rw [Dist.real, pr_dens, sum_congr rfl fun h _ => k _ _ _, le_div_iff₀ n, one_div_mul_eq_div,
      ← shift_count (fun h : C × M → R × C => (h (0, a)).2 - (h (0, b)).2) (fun κ h => h + Pi.single (0, a) (0, κ)) (fun _ => add_left_injective _)
        (fun _ _ => by simp [ne.symm, add_sub_right_comm]) _ fun _ => Iff.rfl]
    refine sum_le_sum fun h _ => ?_
    by_cases c : (h (0, a)).2 - (h (0, b)).2 = 0
    · rw [if_pos c, if_pos]
      rw [Chain.hash, Chain.hash, e, e', md_u, md_u]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, Prod.snd_zero,
        sub_eq_zero.1 c]
      exact Prod.ext (ZModModule.add_self _) (ZModModule.add_self _)
    · rw [if_neg c]; positivity
  · rw [Dist.idealWith, pr_dens, sum_congr rfl fun F _ => k F _ _, guess w _ (fun F => -F w')
      (fun F => add_eq_zero_iff_eq_neg) fun F r => by simp [Pi.single_eq_of_ne n], div_right_comm,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

open QueryEngine.IdealPermModel (Bits)
/-- A call of the BLAKE2b chain: the header (oracle, flags, r, zero byte, number), the slot and the data. -/
abbrev Call2b := (Fin 256 × Fin 256 × Fin 256 × Fin 256 × Fin (2 ^ 32)) × Bits 320 × Bits 640
/-- Well-formed lists of calls, last call first.  Flags: 1 for first, 2 for last.  The slot of a later call is left at 0. -/
def Calls : List Call2b → Prop
  | [] => False
  | [((_, f, r, z, n), _, d)] => (f = 3 ∨ f = 1 ∧ n.1 = 0 ∧ r ≠ 0) ∧ r ≤ 80 ∧ z = 0 ∧ ∀ i : Fin 640, 8 * r.1 ≤ i → d i = 0
  | ((a, f, r, z, n), s, _) :: m :: v => (f = 2 ∨ f = 0 ∧ n.1 = v.length + 1) ∧ r = 0 ∧ z = 0 ∧ s = 0 ∧ a = m.1.1 ∧ m.1.2.1 < 2 ∧ Calls (m :: v)
theorem calls_fin : Set.Finite {w | Calls w ∧ w.length ≤ 2 ^ 32} := (List.finite_length_le Call2b (2 ^ 32)).subset fun _ h => h.2
theorem calls_of {w} (h : w ∈ calls_fin.toFinset) : Calls w := (calls_fin.mem_toFinset.1 h).1
/-- The BLAKE2b chain: the inputs end in a call flagged last, and a later call takes the chaining value in its slot. -/
def blake2b : Chain Call2b Call2b (Bits 320) where
  S := calls_fin.toFinset
  ne h := calls_of h
  closed
    | _, [], _, n => absurd rfl n
    | _, _ :: _, h, _ => calls_fin.mem_toFinset.2 ⟨(calls_of h).2.2.2.2.2.2, Nat.le_of_succ_le (calls_fin.mem_toFinset.1 h).2⟩
  input w := ∃ m v, w = m :: v ∧ 2 ≤ m.1.2.1
  last _ _ h := by rintro ⟨_, _, rfl, l⟩; exact absurd l (not_le.2 (calls_of h).2.2.2.2.2.1)
  x | [], _ => 0
    | [m], _ => m
    | m :: _ :: _, κ => (m.1, κ, m.2.2)
  one _ _ _ _ h := h
  other
    | _, [], _, _, _, n, _, _, _ => n rfl
    | m, _ :: _, _, m', h, _, _, h', e => by
      have a : m.1.2.1 = 2 ∨ m.1.2.1 = 0 := (calls_of h).1.imp_right (·.1)
      have b : m'.1.2.1 = 3 ∨ m'.1.2.1 = 1 := (calls_of h').1.imp_right (·.1)
      rw [← show m.1.2.1 = m'.1.2.1 from congrArg (·.1.2.1) e] at b
      rcases a with a | a <;> rw [a] at b <;> exact absurd b (by decide)
  slot
    | _, [], _, _, _, _, _, n, _, _, _, _, _ => absurd rfl n
    | _, _ :: _, _, _, [], _, _, _, _, _, n, _, _ => absurd rfl n
    | _, _ :: _, _, _, _ :: _, _, _, _, _, _, _, _, e => congrArg (·.2.1) e
  block
    | _, _, [], _, _, _, n, _, _ => absurd rfl n
    | _, _, _ :: _, _, h, h', _, _, e => Prod.ext (congrArg (·.1) e)
      (Prod.ext ((calls_of h).2.2.2.1.trans (calls_of h').2.2.2.1.symm) (congrArg (·.2.2) e))

end ChainIndiff
