import Frm.TestStd
import Frm.SumEx
import Frm.SumPrePlain
import Frm.SumSeed
import Frm.GatShamir
import Frm.GatVec
/-! Tests of the premises concerning masks, sets and extended outputs for sums, and of the program with a seed. -/
namespace Frm.Test.SumPremises
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Sum

def second (n : Nat) : Kind := if n = 2 then .sum else .gated
/-- Two steps, each of which opens record 0 if reads says so and false otherwise. -/
def bits (reads : Nat → Bool) : Prg Nat Unit Unit Unit Bool Bool Unit Unit :=
  ⟨true, fun _ => [0], fun _ _ => some [], fun _ _ _ vs => .ret (if vs.length < 2 then some fun v => reads vs.length && v 0 else none), false⟩
abbrev Hidden (reads : Nat → Bool) := Masked (bits reads) second (unif [false, true]) (fun u _ (_ : Unit) => u) false (unif [false, true])

/-- A second step that opens as a sum is masked if it reads the hidden bit and the first step does not. -/
theorem masked_sides : Nonempty (Hidden (· == 1)) ∧ ¬ Nonempty (Hidden fun _ => false) ∧ ¬ Nonempty (Hidden fun _ => true) := by
  have two (f : Bool → Rat) : (unif [false, true]).E f = (f false + f true) / 2 := by simp only [E, unif, List.map, Skel.lsum, List.length]; grind
  have no (r) (h : Hidden r) : ¬ ∀ δ, h.add false δ = false := fun e => by
    have := h.hide false ind; simp only [e] at this; exact absurd this (by decide +kernel)
  have own (r) (h : Hidden r) (δ) := h.own () [()] () [false] _ (by decide) rfl (.ret _) (fun _ => some ((), ())) false δ rfl rfl
  refine ⟨⟨⟨xor, fun _ n δ u => if n = 2 then xor u δ else u, by decide +kernel, fun y G => ?_, fun _ n δ G => ?_, ?_, ?_⟩⟩,
    fun ⟨h⟩ => no _ h fun δ => (own _ h δ).symm, fun ⟨h⟩ => no _ h fun δ => (own _ h δ).symm.trans ?_⟩
  · cases y <;> simp [two] <;> grind
  · by_cases e : n = 2 <;> cases δ <;> simp [two, e] <;> grind
  · intro a p m vs φ _ k y c u δ e _
    have l : vs.length = 1 := by simp [second] at k; omega
    simp only [bits, l] at y e ⊢; cases y
    cases w : c 0 <;> simp_all [pubs, lift, Cache.val]
  · intro a n δ a' p m vs φ k y c u
    by_cases e : n = 2
    · have l : vs.length = 0 := by simp at k; omega
      simp only [bits, l] at y; cases y; rfl
    · simp [e]
  · exact h.keep () 2 δ () [()] () [] _ (.inr (by decide)) (.ret _) (fun _ => some ((), ())) false

/-- Two steps on the records G. Step k opens the mask number r k of record 1. -/
def rows (G : List Nat) (r : Nat → Fin 3) : Prg Nat Unit Unit Unit (Unit × (Fin 3 → Nat)) Nat Unit Unit :=
  ⟨true, fun _ => G, fun _ _ => some [], fun _ _ _ vs => .ret (if vs.length < 2 then some fun v => (v 1).2 (r vs.length) else none), 0⟩
/-- A slot owns a record with masks that it reads, the second step adds mask 2, and the first step does not read it. -/
theorem own_sides :
    let O (G : List Nat) (a b : Fin 3) (N : Nat) := Own (rows G fun k => if k = 0 then a else b) second (· + ·) (· + ·) (fun _ => 1) N
    O [1] 0 2 2 ∧ ¬ O [1] 0 2 1 ∧ ¬ O [0] 0 2 2 ∧ ¬ O [1] 0 0 2 ∧ ¬ O [1] 2 2 2 := by
  refine ⟨⟨fun _ _ _ => by simp [rows], fun a p m vs φ _ k y v δ => ?_, fun a k a' p m vs φ h y v δ => ?_⟩, fun h => absurd (h.rng () [] rfl).1 (by decide),
    fun h => absurd (h.rng () [] rfl).2 (by decide), fun h => ?_, fun h => ?_⟩
  · have l : vs.length = 1 := by simp [second] at k; omega
    simp only [rows, l] at y ⊢; cases y; simp [shiftV, bumpAt]
  · have k' : vs.length + 1 < k := by simpa using h
    rcases vs with _ | ⟨_, _ | _⟩ <;> cases y <;> simp [shiftV, bumpAt] at k' ⊢ <;> omega
  · exact absurd (h.adds () [] () [0] _ (by decide) rfl (.ret _) (fun _ => ((), fun _ => 0)) 1) (by decide)
  · exact absurd (h.ign () 2 () [] () [] _ (.inr (by decide)) (.ret _) (fun _ => ((), fun _ => 0)) 1) (by decide)

/-- Records below N hold a row of masks, and the others the default value. -/
theorem masks_values (G : List Nat → Rat) : (masks (.pure 3) 0 1 2).E (fun u => G [u 0 0, u 0 1, u 1 0]) = G [3, 3, 0] := by
  simp [masks, row, each, prodF, setAt, List.range, List.range.loop]

/-- On keys and masks that occur, the sum of the two masks modulo 2 is a uniform bit, and not a constant. -/
theorem extends_sides :
    let fin (k : Nat × Nat) (_ : Nat) (x : Nat × Nat) (_ : Nat) : Prog Nat Nat Nat := .ret (if k.1 = 5 ∧ k.2 < 2 then (k.2 + x.2) % 2 else 7)
    Extends (bit' [0]) (unif [0, 1]) fin (fun _ _ _ _ => .coin (unif [0, 1]) .ret) [7] ∧
      ¬ Extends (bit' [0]) (unif [0, 1]) fin (fun _ _ _ _ => .ret 0) [7] := by
  have s : ∀ {α : Type} (x : α), (Dist.pure x).Supp x := fun x => ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
  have two (f : Nat → Rat) : (unif [0, 1]).E f = (f 0 + f 1) / 2 := by simp only [E, unif, List.map, Skel.lsum, List.length]; grind
  refine ⟨fun k w j z m τ hk ⟨_, hw, _⟩ _ g _ => ?_, fun h => ?_⟩
  · cases supp_pure hk
    have : w = 0 ∨ w = 1 := by simp [unif] at hw; omega
    rcases this with rfl | rfl <;> unfolds [bit', two, E_one] <;> grind
  · have := h 5 0 0 _ 0 [] (s _) ⟨1 / 2, by decide +kernel, by decide +kernel⟩ (s _) (fun r => ind (r.1 == 1)) fun r => ⟨ind_nonneg _, ind_le_one _⟩
    revert this; unfolds [bit', two, E_one]; decide +kernel

/-- Masks that fit only errors that are 0. -/
def bare : Cover Int Unit Unit (.pure ()) (.pure (0 : Int)) :=
  ⟨fun _ _ => (), fun _ _ => 0, (), fun _ _ _ => rfl, fun _ e => ∀ y ∈ e, y = 0, fun _ _ _ u => u, fun _ _ _ _ => rfl,
    fun _ _ _ _ f ⟨y, m, h⟩ => absurd (f y m) h, fun _ _ _ _ _ _ => rfl⟩
/-- Sets have 2 deg + 1 distinct members of one committee. A conditional request reads its mask and has the set that belongs to it, and its errors fit
for all values of the records. -/
theorem gateSets_sides :
    let S (W G : List Nat) (chk : List (Claim Int Int)) (gate : Bool := true) :=
      GateSets bare (fun _ => 1) (· / 10) (fun _ => 1) (fun _ => [1, 2, 3]) (⟨⟨(), W, G, (· 1)⟩, chk, gate⟩ : GReq Nat Unit Int Int)
    (S [1, 2, 3] [1] [] ∧ S [1, 2, 4] [] [((· 1), 0)] false ∧ ¬ S [1, 2, 4] [1] [] ∧ ¬ S [1, 2, 3] [2] [] ∧ ¬ S [1, 2, 13] [] [] false ∧ ¬ S [1, 2] [] [] false ∧
      ¬ S [1, 2, 2] [] [] false) ∧ ¬ S [1, 2, 3] [1] [((· 1), 0)] := by
  refine ⟨by simp [GateSets, bare, errs], fun h => absurd ((h.2.2 rfl).2.1 (fun _ => 1) _ (List.mem_singleton.2 rfl)) (by decide)⟩

/-- Sets have 2 f + 1 members. A conditional request reads its record of masks, one of N, has at most n claims and the set of this record. -/
theorem vecSets_sides :
    let S (W G : List Nat) (g c : Nat) (gate : Bool := true) := VecSets 1 2 4 (fun _ => g) (fun _ => [1, 2, 3])
      (⟨⟨(), W, G, fun _ _ => 0⟩, List.replicate c (fun _ _ => 0, fun _ => 0), gate⟩ : GReq Nat Unit Unit (Fin 1 → Zp 7))
    S [1, 2, 3] [1] 1 3 ∧ S [1, 2, 4] [] 2 5 false ∧ ¬ S [1, 2] [] 1 0 false ∧ ¬ S [1, 2, 3] [] 1 3 ∧ ¬ S [1, 2, 3] [2] 2 3 ∧ ¬ S [1, 2, 3] [1] 1 5 ∧
      ¬ S [1, 2, 4] [1] 1 3 := by
  simp [VecSets, Dl.Big]

/-- Slot 3 opens its seed, record 8, and then nonce plus seed plus c times the key, with c from R plus the image of the seed. -/
theorem seed_values :
    let S : Sig.Sigma Int Int Int Int Int Int :=
      ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [3], fun y R m => y + 10 * R + 1000 * m, id⟩
    let Γ := seedPrg (Pt := Nat) S
    Γ.once = true ∧ ((Std.trace Γ 3 [.key 2, .slot [] (some 100), .slot [] none] 4 (fun g => g * g + 1) 3 []).prog.out
      ⟨Unit, .pure (), fun _ x => .pure (x, ())⟩).atoms = [([65, 50 + 65 + 6302], 1)] ∧
    (seedBox (K := Zp 7) pol).x0 = 0 ∧ ¬ (seedBox (K := Zp 7) pol).Q [3, 4, 9] :=
  ⟨rfl, by decide +kernel, rfl, id⟩

/-- The costs count calls of H and activations of parties, and activations alone. -/
theorem seed_costs :
    let l : List (SH Nat Nat Nat ⊕ Unit ⊕ Unit ⊕ Nat) := [.inl (.hash 0), .inr (.inr (.inr 0)), .inr (.inl ()), .inl (.key 0), .inr (.inr (.inl ()))]
    l.map sH = [1, 1, 1, 0, 0] ∧ l.map sA = [0, 0, 1, 0, 0] := by
  decide

end Frm.Test.SumPremises
