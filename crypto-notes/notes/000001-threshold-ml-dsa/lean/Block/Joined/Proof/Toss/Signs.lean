import Common.Tools.Mean
import Block.Joined.Statement.Joined
import Moulin.Proof.Engine.CoinSpread
/-! # Uniform signs that are written into uniform streams leave them uniform -/
noncomputable section
namespace Block.Joined.Toss
open Common Classical
open scoped ENNReal
open MoulinBlock.Engine (Signs)
open Block.Joined.Layout (signAt signsOf lineAt overwrite)
open MoulinTracked.Lines (p18)

/-- A byte and its eight bits, each negated. -/
def byte : Fin 256 ≃ (Fin 8 → Bool) := .ofBijective (fun n i => !n.val.testBit i)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun n n' h => Fin.ext (Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 8
    · exact Bool.not_inj (congrFun h ⟨i, hi⟩)
    · have (m : Fin 256) : m.val.testBit i = false :=
        Nat.testBit_lt_two_pow (m.2.trans_le (Nat.pow_le_pow_right (n := 2) two_pos (not_lt.1 hi)))
      rw [this, this]), by simp⟩)
/-- The streams as one list of bits. -/
def bits : Signs ≃ (Fin 18 × Fin 468025 × Fin 8 → Bool) where
  toFun y x := byte (y x.1 x.2.1) x.2.2
  invFun b a n := byte.symm fun i => b (a, n, i)
  left_inv y := funext fun a => funext fun n => byte.symm_apply_apply (y a n)
  right_inv b := funext fun x => congrFun (byte.apply_symm_apply fun i => b (x.1, x.2.1, i)) x.2.2
theorem signsOf_eq (y : Signs) (l : p18.Line) (k : Fin 97) : signsOf y l k = bits y (signAt l k) := by
  unfold signsOf
  generalize signAt l k = x
  rfl
theorem lineAt_signAt (l : p18.Line) (k : Fin 97) : lineAt (signAt l k).1 (signAt l k).2.1 (signAt l k).2.2 = some (l, k) := by
  have hl : l.val < 670400 := l.2
  have hk := k.2
  obtain ⟨m, hm, e⟩ : ∃ m, (l.val < 446906 ∧ m = l.val ∨ 446906 ≤ l.val ∧ m = l.val + 82) ∧
      m = if l.val < 446906 then l.val else l.val + 82 := ⟨_, by split_ifs <;> omega, rfl⟩
  obtain ⟨a, b, c, ha, hb, hc, e0, e1, e2, e3⟩ : ∃ a b c, a < 18 ∧ b < 193 ∧ c < 193 ∧ m = 37249 * a + 193 * b + c ∧
    m / 37249 = a ∧ m % 37249 / 193 = b ∧ m % 37249 % 193 = c := ⟨m / 37249, m % 37249 / 193, m % 37249 % 193, by omega⟩
  have s : signAt l k = (⟨a, ha⟩, ⟨25 * (193 * k + b) + c / 8, by omega⟩, ⟨c % 8, by omega⟩) := by
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · show (if l.val < 446906 then l.val else l.val + 82) / 37249 % 18 = a
      rw [← e, e1]; omega
    · show (25 * (193 * k.val + (if l.val < 446906 then l.val else l.val + 82) % 37249 / 193) +
        (if l.val < 446906 then l.val else l.val + 82) % 37249 % 193 / 8) % 468025 = 25 * (193 * k + b) + c / 8
      rw [← e, e2, e3]; omega
    · show (if l.val < 446906 then l.val else l.val + 82) % 37249 % 193 % 8 = c % 8
      rw [← e, e3]
  have f1 : (25 * (193 * k.val + b) + c / 8) / 25 = 193 * k + b := by omega
  have f2 : 8 * ((25 * (193 * k.val + b) + c / 8) % 25) + c % 8 = c := by omega
  have f3 : (193 * k.val + b) % 193 = b ∧ (193 * k.val + b) / 193 = k := by omega
  rw [s]
  simp only [lineAt, f1, f2, f3.1, f3.2, show 193 ^ 2 * a + 193 * b + c = m by omega]
  rw [if_pos ⟨hc, by omega⟩]
  refine congrArg some (Prod.ext (Fin.ext ?_) (Fin.ext (Nat.mod_eq_of_lt hk)))
  show (if m < 446906 then m else m - 82) % 670400 = l.val
  split_ifs <;> omega
theorem signAt_lineAt {a i j x} (h : lineAt a i j = some x) : signAt x.1 x.2 = (a, i, j) := by
  have ha := a.2; have hi := i.2; have hj := j.2
  obtain ⟨b, c, k, hb, hk, e0, e1, e2, e3⟩ : ∃ b c k, b < 193 ∧ k < 97 ∧ (i.val = 25 * (193 * k + b) + c / 8 ∧ c % 8 = j) ∧
    i.val / 25 % 193 = b ∧ 8 * (i.val % 25) + j.val = c ∧ i.val / 25 / 193 = k :=
    ⟨i.val / 25 % 193, 8 * (i.val % 25) + j.val, i.val / 25 / 193, by omega⟩
  obtain ⟨m, e⟩ : ∃ m, 193 ^ 2 * a.val + 193 * b + c = m := ⟨_, rfl⟩
  simp only [lineAt, e1, e2, e3, e] at h
  obtain ⟨⟨hc, hm⟩, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl := Option.some.inj h
  have back : (if (if m < 446906 then m else m - 82) % 670400 < 446906 then (if m < 446906 then m else m - 82) % 670400
      else (if m < 446906 then m else m - 82) % 670400 + 82) = m := by split_ifs <;> omega
  have d : m / 37249 = a ∧ m % 37249 / 193 = b ∧ m % 37249 % 193 = c := by omega
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · refine (congrArg (· / 37249 % 18) back).trans ?_
    show m / 37249 % 18 = a.val
    omega
  · refine (congrArg (fun z => (25 * (193 * (k % 97) + z % 37249 / 193) + z % 37249 % 193 / 8) % 468025) back).trans ?_
    show (25 * (193 * (k % 97) + m % 37249 / 193) + m % 37249 % 193 / 8) % 468025 = i.val
    rw [d.2.1, d.2.2, Nat.mod_eq_of_lt hk, ← e0.1, Nat.mod_eq_of_lt hi]
  · refine (congrArg (· % 37249 % 193 % 8) back).trans ?_
    show m % 37249 % 193 % 8 = j.val
    rw [d.2.2, e0.2]
theorem bits_overwrite (k : p18.Public) (y : Signs) (x : Fin 18 × Fin 468025 × Fin 8) :
    bits (overwrite k y) x = (lineAt x.1 x.2.1 x.2.2).elim (bits y x) fun z => k z.1 z.2 := by
  show (!(Nat.ofBits _).testBit x.2.2) = _
  rw [Nat.testBit_ofBits_lt _ _ x.2.2.2]
  cases lineAt x.1 x.2.1 x.2.2
  exacts [rfl, Bool.not_not _]
attribute [local irreducible] bits overwrite lineAt signAt signsOf
theorem signsOf_overwrite (k : p18.Public) (y : Signs) : signsOf (overwrite k y) = k := funext fun l => funext fun j => by
  rw [signsOf_eq, bits_overwrite, lineAt_signAt]; rfl
theorem overwrite_back (k : p18.Public) (y : Signs) : overwrite (signsOf y) (overwrite k y) = y :=
  bits.injective (funext fun x => by
    rw [bits_overwrite, bits_overwrite]
    cases h : lineAt x.1 x.2.1 x.2.2 with
    | none => rfl
    | some z => exact (signsOf_eq y z.1 z.2).trans (congrArg (bits y) (signAt_lineAt h)))
theorem write_signs {_ : Fintype Signs} {_ : Fintype p18.Public} [Nonempty p18.Public] :
    ((unif Signs).bind fun y => (unif p18.Public).map (overwrite · y)) = unif Signs := Moulin.Base.ext_mean fun g => by
  let f (x : Signs × p18.Public) : Signs × p18.Public := (overwrite x.2 x.1, signsOf x.1)
  have hf : Function.Involutive f := fun x => Prod.ext (overwrite_back ..) (signsOf_overwrite ..)
  have h := Moulin.Base.mean_flat_equiv hf.toPerm fun x => g x.1
  simp only [Moulin.Base.mean_flat_prod, mean_const] at h
  rw [mean_bind]
  simp only [mean_map]
  exact h

variable [p : Params]
theorem write_coin : ((unif Signs).bind fun y => (unif kit.Pub).map (overwrite · y)) = unif Signs := write_signs
end Block.Joined.Toss
