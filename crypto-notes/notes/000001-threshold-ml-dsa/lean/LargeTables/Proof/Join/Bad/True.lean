import LargeTables.Proof.Join.Bad.TrueSlots
import LargeTables.Proof.Join.Values.Sketch
import MoulinTables.Proof.KeyValues

/-! # What true lists show -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
open MoulinTables (gram)
open MoulinCores (sideSquares)
open MoulinCores.Circuits (Bit number)

theorem out_int {H σ : Type} (k : Ring H σ) (y : k.P) (n : ℤ) (b) : k.out (y * n) b = n * k.out y b := by
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
theorem long_size (ok : F.Ok) : F.long.N = 2 ^ 64 := ok.messages.sizes.2
theorem val_add (ok : F.Ok) (a : ℕ) (b : F.long.A) : ((a : F.long.A) + b).val = (a + b.val) % 2 ^ 64 := by
  rw [← long_size ok, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
theorem coefficient_le (short : Short key) (e) : -4 ≤ coefficient key.2 e ∧ coefficient key.2 e ≤ 4 := by
  have l {n} {v : Fin n → ℤ} (h : size v ≤ 4) (i) : -4 ≤ v i ∧ v i ≤ 4 := by
    have := (Finset.le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans h; omega
  rcases e with i | i
  exacts [l short.1 i, l short.2 i]
theorem up_injective (F : Frame p) : Injective (up F) := by
  have : Nontrivial F.bits.A := by rw [Ring.A, two F]; infer_instance
  exact (up F).injective

variable {s : F.Home} {f : F.setting.Func} {T : Tb F} (ok : Setup F X C C') (h : Reach C C' X (star C' false key) (shownKey key) (s, f))
include ok h

theorem opened_eq {g} (first : Passed f .first g) : trueOpened f g = opened fun a => firstList (slotOuts f g a) :=
  let ⟨_, _, e⟩ := (first_facts ok h first).made; congrArg opened ((has_first ok e).slots ok.frame)
theorem has_true {k : ℕ} {g₁ g₂} (first : Passed f .first g₁) (second : k ≠ 1 → ∃ g o, g₂ = some g ∧ Passed f (.second g₁ o) g) :
    ∃ m, HasE univ (trueList key f T k g₁ g₂) m := by
  obtain ⟨w₁, y₁, e₁⟩ := (first_facts ok h first).made
  unfold trueList
  by_cases k₁ : k = 1
  · simp only [if_pos k₁]; exact ⟨_, has_first ok e₁⟩
  obtain ⟨g, o, rfl, b⟩ := second k₁
  obtain ⟨w₂, y₂, -, e₂, -⟩ := second_facts ok h first b
  simp only [if_neg k₁, Option.getD_some]
  split_ifs
  exacts [⟨_, has_second ok e₁ e₂ _⟩, ⟨_, has_third ok e₁⟩, ⟨_, has_fourth ok e₂ _⟩]

/-- Points that are true at all honest holders give the true slots. -/
theorem slots_true {k : ℕ} {g₁ g₂} {y : p.Party → F.Entries} (first : Passed f .first g₁) (second : k ≠ 1 → ∃ g o, g₂ = some g ∧ Passed f (.second g₁ o) g)
    (hy : ∀ i ∉ C, Entries.at y (.inl i) = trueList key f T k g₁ g₂ i) : (fun a => Entries.at y (.inr a)) = trueSlots key f T k g₁ g₂ := by
  obtain ⟨m, hm⟩ := has_true (T := T) ok h first second
  exact ((((at_has ok.frame y).subset (subset_univ Cᶜ)).congr fun i hi => hy i (mem_compl.1 hi)).unique (hm.subset (subset_univ _)) (honest_many ok)).trans
    (hm.slots ok.frame).symm
theorem copy_true {g₁ g₂} (first : Passed f .first g₁) (second : Passed f (.second g₁ (trueOpened f g₁)) g₂) (e : Entry) :
    F.toQ (slotsAt f g₂ .res (.copy e) F.base) = coefficient key.2 e + gapOf key f g₁ e := by
  obtain ⟨w, y, hw, c, hr, -⟩ := second_facts ok h first second
  rw [slotsAt_outs ok c (ρ := .res) (x := .copy e) ⟨_, rfl, rfl⟩ ((used_all ok.frame .res).2.ge (mem_univ _)), second_copy ok.frame hw, RingEquiv.apply_symm_apply,
    copyOf, hr, gapOf]
  ring
/-- The number D_i is R_i + Y_i. -/
theorem number_true {g} (first : Passed f .first g) {w : F.setting.Vals}
    (hw : ∀ i, F.long.out (slotsAt f g .long .masks F.base) (F.lane (F.maskLane i) .long) = (maskOf w (F.maskAt i) : ℕ)) (i : Bool) {Y : ℕ}
    (hY : (Y : ℤ) = if i then sideSquares (gram key.2) else gram key.2 0) : (trueOpened f g).number i = (maskOf w (F.maskAt i) + Y) % 2 ^ 64 := by
  have hg := (first_facts ok h first).gram; have hs := (first_facts ok h first).squares
  generalize sideSquares (gram key.2) = Y₁ at hs hY
  generalize gram key.2 0 = Y₀ at hg hY
  have apart {i j : Bool} (ne : i ≠ j) : F.lane (F.maskLane i) .long ≠ F.lane (F.maskLane j) .long := fun e => ne (F.maskLane.injective (F.downL.lane.symm.injective e))
  have : F.long.out (trueOpened f g).2 (F.lane (F.maskLane i) .long) = ((maskOf w (F.maskAt i) + Y : ℕ) : F.long.A) := by
    rw [opened_eq ok h first]
    simp only [opened, firstList, point_slot, hg, hs, map_add, Pi.add_apply, hw, out_int, Ring.out_inn]
    rw [Nat.cast_add, ← Int.cast_natCast (R := F.long.A) Y, hY]
    cases i
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne (apart Bool.false_ne_true), if_neg Bool.false_ne_true, mul_one, mul_zero, add_zero]
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne (apart Bool.false_ne_true.symm), if_pos rfl, mul_one, mul_zero, add_zero]
  rw [Opened.number, this, ZMod.val_natCast, long_size ok.frame]
/-- A pass of list 2 on true slots. -/
theorem passes_true (short : Short key) {g₁ g₂ c} (first : Passed f .first g₁) (second : Passed f (.second g₁ (trueOpened f g₁)) g₂)
    (top : ∀ i, (trueOpened f g₁).number i ≠ 2 ^ 64 - 1) (hc : weightsAt T g₂ = some c) (pass : Passes (trueSlots key f T 2 g₁ (some g₂)) (trueOpened f g₁)) :
    KeyTest key.2 ∧ (Lucky key f g₁ c ∨ gapOf key f g₁ = 0) := by
  have ff := first_facts ok h first
  obtain ⟨w₁, y₁, e₁⟩ := ff.made
  obtain ⟨w₀, hm, hb⟩ := ff.masks
  obtain ⟨w, y, hw, e₂, -, hx⟩ := second_facts ok h first second
  have sl : trueSlots key f T 2 g₁ (some g₂) = fun a => secondList (slotOuts f g₁ a) (slotOuts f g₂ a) c := by
    rw [← (has_second ok e₁ e₂ c).slots ok.frame]
    have : trueList key f T 2 g₁ (some g₂) = fun i => secondList (f.outs i g₁) (f.outs i g₂) c := funext fun i => by
      simp only [trueList, Option.getD_some, hc, if_true, show ¬ 2 = 1 by decide, if_false]
    funext a; rw [trueSlots, this]
  rw [sl] at pass
  constructor
  · have test (i : Bool) {Y : ℕ} (hY : (Y : ℤ) = if i then sideSquares (gram key.2) else gram key.2 0) (lt : Y < 2 ^ 63) : Y ≤ cap i := by
      have one := pass.1 i
      have less := second_less ok.frame hw (fun b a => ⟨_, by rw [hx, hb]⟩) (F.maskAt i).1
      have same : (secondList (slotOuts f g₁ (F.maskAt i).1) (slotOuts f g₂ (F.maskAt i).1) c).less = _ :=
        (Program.line_congr _ fun t ht => ?_).trans less
      · have bits : number (fun k => bitAt w (.maskBit k) (F.maskAt i)) = maskOf w₀ (F.maskAt i) := by
          simp only [maskOf, bitAt, liftAt, hx, hb, Ring.out_inn]
        rw [same, Ring.out_inn, sum_eq_single_of_mem i (by simp) (fun j hj ne => absurd (F.maskAt.injective (mem_filter.1 hj).2) ne), Prod.mk.eta, bits, up_val] at one
        have c₁ := compare_le (number_lt _) lt (y := cap i) (by cases i <;> norm_num [cap]) (by cases i <;> norm_num [cap]) (number_true ok h first hm i hY) (top i)
        have : compared (trueOpened f g₁) i (maskOf w₀ (F.maskAt i)) + (if (trueOpened f g₁).number i < cap i then 1 else 0) = 1 :=
          up_injective F (by rw [map_add, map_one, ← one]; split_ifs <;> simp)
        by_contra lt
        exact zero_ne_one ((if_neg lt ▸ c₁ :).symm.trans this)
      · obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 ht
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
        obtain rfl := List.mem_singleton.1 hz
        exact slotsAt_outs ok e₂ (ρ := .bit) (x := .compareGate u.1) ⟨_, rfl, rfl⟩ ((used_all ok.frame .bit).1.ge (mem_univ _))
    have g0 : 0 ≤ gram key.2 0 := add_nonneg (MoulinTables.KeyValues.cross_pos _) (mul_nonneg (by norm_num) (MoulinTables.KeyValues.cross_pos _))
    have g1 := (abs_le.1 (MoulinTables.KeyValues.gram_le short.1 short.2 0)).2
    have s0 : 0 ≤ sideSquares (gram key.2) := sum_nonneg fun _ _ => sq_nonneg _
    have s1 := MoulinTables.KeyValues.gram_sides short.1 short.2
    have a := test false (Y := (gram key.2 0).toNat) (by simp [g0]) (by omega)
    have b := test true (Y := (sideSquares (gram key.2)).toNat) (by simp [s0]) (by omega)
    simp only [cap] at a b
    exact ⟨by omega, by omega⟩
  · refine (Classical.em (gapOf key f g₁ = 0)).symm.imp (fun ne => ⟨ne, fun k => ?_⟩) id
    have tie := pass.2 k
    obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ∑ e, (c k e).val * (coefficient key.2 e + 4).toNat := ⟨_, rfl⟩
    have cast {R : Type} [CommRing R] : (B : R) = ∑ e, ((c k e).val : R) * ((coefficient key.2 e + 4 : ℤ) : R) := by
      rw [hB, Nat.cast_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [Nat.cast_mul, ← Int.cast_natCast (R := R) (Int.toNat _), Int.toNat_of_nonneg (by have := coefficient_le short e; omega)]
    have small : B ≤ 2816 * (Common.q * 8) := by
      rw [hB]
      refine (sum_le_card_nsmul _ _ (Common.q * 8) fun e _ => Nat.mul_le_mul (ZMod.val_lt _).le (by have := coefficient_le short e; omega)).trans (by simp)
    have left : F.long.out ((secondList (slotOuts f g₁ F.base) (slotOuts f g₂ F.base) c).v k) (F.lane F.first .long) =
        (B : F.long.A) + F.long.out (slotsAt f g₁ .long (.m k) F.base) (F.lane F.first .long) := by
      simp only [secondList, point_slot, ff.equal, map_add, Pi.add_apply]
      rw [← cast, ← map_natCast (algebraMap F.long.A F.long.P), Ring.out_algebraMap]
    have right : (secondList (slotOuts f g₁ F.base) (slotOuts f g₂ F.base) c).v' k = B + ∑ e, c k e * gapOf key f g₁ e + maskRes f g₁ k := by
      rw [cast, ← sum_add_distrib]
      refine congrArg₂ (· + ·) (sum_congr rfl fun e _ => ?_) rfl
      rw [point_slot, copy_true ok h first second, ZMod.natCast_zmod_val]; push_cast; ring
    rw [left, right, val_add ok.frame] at tie
    have lt : maskLong f g₁ k < 2 ^ 64 := by rw [← long_size ok.frame]; exact ZMod.val_lt _
    change (((B + maskLong f g₁ k) % 2 ^ 64 : ℕ) : Fq) = _ at tie
    have q : Common.q = 8380417 := rfl
    by_cases w : B + maskLong f g₁ k < 2 ^ 64
    · rw [Nat.mod_eq_of_lt w, Nat.cast_add] at tie; left; linear_combination -tie
    · rw [show (B + maskLong f g₁ k) % 2 ^ 64 = B + maskLong f g₁ k - 2 ^ 64 by omega, Nat.cast_sub (not_lt.1 w)] at tie
      push_cast at tie ⊢; right; linear_combination -tie
/-- Lists 3 and 4 show the public key. -/
theorem key_true {g₁ g₂ o} (first : Passed f .first g₁) (second : Passed f (.second g₁ o) g₂)
    (copy : ∀ e, F.toQ (slotsAt f g₂ .res (.copy e) F.base) = coefficient key.2 e) :
    ((seedOf (trueSlots key f T 3 g₁ (some g₂)), key.1.2), imageOf (trueSlots key f T 4 g₁ (some g₂))) = key.pub := by
  have ff := first_facts ok h first
  obtain ⟨w₁, y₁, e₁⟩ := ff.made
  obtain ⟨w, y, hw, e₂, -⟩ := second_facts ok h first second
  have s₃ : trueSlots key f T 3 g₁ (some g₂) = fun a => thirdList (slotOuts f g₁ a) := by
    rw [← (has_third ok e₁).slots ok.frame]; rfl
  have s₄ : trueSlots key f T 4 g₁ (some g₂) = fun a => fourthAt (slotOuts f g₂ a) key.1.2 (F.slotsQ.a a) := by
    rw [← (has_fourth ok e₂ key.1.2).slots ok.frame]; rfl
  have all (e a) : F.toQ (slotsAt f g₂ .res (.copy e) a) = coefficient key.2 e := by
    have u := (used_all ok.frame .res).2
    rw [← copy e, slotsAt_outs ok e₂ (ρ := .res) (x := .copy e) ⟨_, rfl, rfl⟩ (u.ge (mem_univ a)),
      slotsAt_outs ok e₂ (ρ := .res) (x := .copy e) ⟨_, rfl, rfl⟩ (u.ge (mem_univ F.base)), second_copy ok.frame hw]
  refine Prod.ext (Prod.ext ?_ rfl) (funext fun l => ?_)
  · simp only [s₃, seedOf, thirdList, point_slot, ff.seed, Kind.glue, Module.Basis.sum_repr, RingEquiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  · have pos : 0 < F.κz := Nat.pos_of_dvd_of_pos ok.frame.messages.bundles (by norm_num)
    have le := Nat.mod_le l.val F.κz
    show imageOf _ l = _
    rw [s₄, imageOf, sum_eq_single_of_mem (⟨l.val % F.κz, Nat.mod_lt _ pos⟩ : Fin F.κz) (by simp) (fun ς hς ne => absurd (Fin.ext (mem_filter.1 hς).2) ne),
      sum_eq_single_of_mem (⟨l.val - l.val % F.κz, by omega⟩ : Fin (6 * 256)) (by simp; omega)
        (fun i hi ne => absurd (Fin.ext (by have := (mem_filter.1 hi).2; simp only at this ⊢; omega)) ne)]
    simp only [fourthAt, if_pos (Nat.dvd_sub_mod l.val), point_slot, all]
    rw [sum_eq_single (⟨l.val % F.κz, Nat.mod_lt _ pos⟩ : Fin F.κz) (fun ς _ ne => sum_eq_zero fun _ _ => by
        rw [prod_eq_zero (mem_erase.2 ⟨fun e => ne (F.zslot.injective e).symm, mem_univ _⟩) (by rw [sub_self, zero_mul]), zero_mul]) (by simp),
      sum_eq_single_of_mem l (by simp; omega) (fun i hi ne => absurd (Fin.ext (by have := (mem_filter.1 hi).2; simp only at this ⊢; omega)) ne),
      prod_eq_one fun u hu => Ring.mul_inverse_cancel _ (F.slotsQ.apart _ _ (ne_of_mem_erase hu).symm), one_mul]
    rfl

end LargeTables.Run.Over.Bad
