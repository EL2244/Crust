import Rust.NunatakCores.Funs.Values
import Refine.SeedEngine.Proof.Wire
/-! # The transposition of two squares of 32 by 32 bits -/
noncomputable section
namespace Refine.NunatakCores.Proof.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores

/-- Bit j of word i. -/
def at' (x : Array U64 32#usize) (i j : ℕ) : Bool := (x.val[i]!).val.testBit j
/-- One stage swaps the bit of weight s in the number of the word with that in the number of the bit. -/
def swap (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 / s % 2 = p.2 / s % 2 then p else if p.1 / s % 2 = 0 then (p.1 + s, p.2 - s) else (p.1 - s, p.2 + s)
def Stage (s : ℕ) : Prop := s = 16 ∨ s = 8 ∨ s = 4 ∨ s = 2 ∨ s = 1
def Masks (s M : ℕ) : Prop := M < 2 ^ 64 ∧ ∀ j < 64, M.testBit j = decide (j / s % 2 = 0)

theorem t_bit {s M : ℕ} (hM : Masks s M) (u v j : ℕ) (hj : j < 64) :
    (((u >>> s) ^^^ v) &&& M).testBit j = (decide (j / s % 2 = 0) && (u.testBit (j + s) ^^ v.testBit j)) := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hM.2 j hj, Bool.and_comm, Nat.add_comm]
theorem low_bit {s M : ℕ} (hs : Stage s) (hM : Masks s M) (u v j : ℕ) (hj : j < 64) :
    (u ^^^ ((((u >>> s) ^^^ v) &&& M) <<< s % 2 ^ 64)).testBit j = if j / s % 2 = 0 then u.testBit j else v.testBit (j - s) := by
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, t_bit hM _ _ _ (by omega)]
  by_cases c : j / s % 2 = 0
  · have : ¬ (s ≤ j ∧ (j - s) / s % 2 = 0) := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_pos c]
    by_cases d : s ≤ j
    · have : ¬ (j - s) / s % 2 = 0 := fun h => this ⟨d, h⟩
      simp [this]
    · simp [d]
  · have : s ≤ j ∧ (j - s) / s % 2 = 0 := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_neg c, Nat.sub_add_cancel this.1]
    simp [this.1, this.2, hj]
theorem high_bit {s M : ℕ} (hM : Masks s M) (u v j : ℕ) (hj : j < 64) :
    (v ^^^ (((u >>> s) ^^^ v) &&& M)).testBit j = if j / s % 2 = 0 then u.testBit (j + s) else v.testBit j := by
  rw [Nat.testBit_xor, t_bit hM _ _ _ hj]
  by_cases c : j / s % 2 = 0
  · simp only [c, decide_true, Bool.true_and, if_true]
    cases u.testBit (j + s) <;> cases v.testBit j <;> rfl
  · simp [c]

/-- The words that D names have been through the stage, and the others are as in x. -/
def Partly (s : ℕ) (x : Array U64 32#usize) (D : ℕ → Prop) (y : Array U64 32#usize) : Prop :=
  ∀ i < 32, ∀ j < 64, (D i → at' y i j = at' x (swap s (i, j)).1 (swap s (i, j)).2) ∧ (¬ D i → at' y i j = at' x i j)

theorem at_set (x : Array U64 32#usize) (k : Usize) (v : U64) (hk : k.val < 32) (i j : ℕ) :
    at' (x.set k v) i j = if i = k.val then v.val.testBit j else at' x i j := by
  have hl : k.val < x.val.length := by simpa using hk
  unfold at'
  split
  · subst i; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem pairs_loop (x y : Array U64 32#usize) (s a e : Usize) (M : U64) (b : ℕ) (hs : Stage s.val) (hM : Masks s.val M.val)
    (ha : a.val = 2 * s.val * b) (he : e.val = a.val + s.val) (hb : a.val + 2 * s.val ≤ 32) (h : Partly s.val x (· < a.val) y) :
    values.turn_loop0_loop0_loop0 ⟨a, e⟩ y s M ⦃ r => Partly s.val x (· < a.val + 2 * s.val) r ⦄ := by
  have s64 : s.val < 64 := by rcases hs with h | h | h | h | h <;> omega
  unfold values.turn_loop0_loop0_loop0
  refine index_loop _ (fun k z => a.val ≤ k ∧ Partly s.val x (fun i => i < k ∨ (a.val + s.val ≤ i ∧ i < k + s.val)) z) _ _ _ _ (by omega)
    ⟨le_rfl, fun i hi j hj => ⟨fun d => (h i hi j hj).1 (by omega), fun d => (h i hi j hj).2 (by omega)⟩⟩ ?_ ?_
  · rintro k it it' z hk en ⟨h0, hz⟩
    simp only [values.turn_loop0_loop0_loop0.body, en, bind_tc_ok]
    have zl : z.val.length = 32 := by simp
    step as ⟨u, hu⟩
    step as ⟨u2, hu2⟩
    step as ⟨k2, hk2⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨t, ht⟩
    step as ⟨t2, ht2⟩
    step as ⟨u', hu'⟩
    step as ⟨n1, hn1⟩
    step as ⟨z1, hz1⟩
    step as ⟨k3, hk3⟩
    step as ⟨v', hv'⟩
    step as ⟨n2, hn2⟩
    step as ⟨z2, hz2⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have s0 : 0 < s.val := by rcases hs with h | h | h | h | h <;> omega
    have par : k.val / s.val % 2 = 0 ∧ (k.val + s.val) / s.val % 2 = 1 := by
      rcases hs with h | h | h | h | h <;> rw [h] at ha he hb ⊢ <;> omega
    have eu : ∀ j < 64, u.val.testBit j = at' x k.val j := fun j hj => by
      rw [← (hz k.val (by omega) j hj).2 (by omega), at', getElem!_pos z.val _ (by omega), hu]
    have ev : ∀ j < 64, v.val.testBit j = at' x (k.val + s.val) j := fun j hj => by
      rw [← (hz (k.val + s.val) (by omega) j hj).2 (by omega), at', ← hk2, getElem!_pos z.val _ (by omega), hv]
    have et : t.val = ((u.val >>> s.val) ^^^ v.val) &&& M.val := by rw [ht, UScalar.val_and, hw, UScalar.val_xor, hu2]
    have e1 : n1.val = u.val ^^^ (t.val <<< s.val % 2 ^ 64) := by
      rw [hn1, UScalar.val_xor, ht2, hu', ← hu, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
    have e2 : n2.val = v.val ^^^ t.val := by
      have : v' = v := by
        rw [hv', hv]
        simp only [hz1, Array.set_val_eq]
        rw [List.getElem_set_ne (by omega)]
        congr 1; omega
      rw [hn2, UScalar.val_xor, this]
    intro i hi j hj
    rw [hz2, at_set _ _ _ (by omega), hz1, at_set _ _ _ (by omega), hk3]
    by_cases c1 : i = k.val + s.val
    · subst c1
      refine ⟨fun _ => ?_, fun d => by omega⟩
      rw [if_pos rfl, e2, et, high_bit hM _ _ _ hj, swap]
      dsimp only
      by_cases c : j / s.val % 2 = 0
      · have : j + s.val < 64 := by rcases hs with h | h | h | h | h <;> rw [h] at c ⊢ <;> omega
        rw [if_pos c, if_neg (by omega), if_neg (by omega), eu _ this, Nat.add_sub_cancel]
      · rw [if_neg c, if_pos (by omega), ev _ hj]
    · rw [if_neg c1]
      by_cases c2 : i = k.val
      · subst c2
        refine ⟨fun _ => ?_, fun d => by omega⟩
        rw [if_pos rfl, e1, et, low_bit hs hM _ _ _ hj, swap]
        dsimp only
        by_cases c : j / s.val % 2 = 0
        · rw [if_pos c, if_pos (by omega), eu _ hj]
        · rw [if_neg c, if_neg (by omega), if_pos par.1, ev _ (by omega)]
      · rw [if_neg c2]
        exact ⟨fun d => (hz i hi j hj).1 (by omega), fun d => (hz i hi j hj).2 (by omega)⟩
  · rintro it it' z en ⟨-, hz⟩
    simp only [values.turn_loop0_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨_, rfl, fun i hi j hj => ⟨fun d => (hz i hi j hj).1 (by omega), fun d => (hz i hi j hj).2 (by omega)⟩⟩

theorem stage_loop (x : Array U64 32#usize) (s e : Usize) (M : U64) (hs : Stage s.val) (hM : Masks s.val M.val) (he : e.val = 16 / s.val) :
    values.turn_loop0_loop0 ⟨0#usize, e⟩ x s M ⦃ r => ∀ i < 32, ∀ j < 64, at' r i j = at' x (swap s.val (i, j)).1 (swap s.val (i, j)).2 ⦄ := by
  have all : 2 * s.val * e.val = 32 := by rcases hs with h | h | h | h | h <;> rw [h] at he ⊢ <;> omega
  unfold values.turn_loop0_loop0
  refine index_loop _ (fun b z => Partly s.val x (· < 2 * s.val * b) z) _ _ _ _ (by simp)
    (fun i hi j hj => ⟨fun d => by simp at d, fun _ => rfl⟩) ?_ ?_
  · rintro b it it' z hb en hz
    simp only [values.turn_loop0_loop0.body, en, bind_tc_ok]
    have small : 2 * s.val * b.val + 2 * s.val ≤ 32 := by rcases hs with h | h | h | h | h <;> rw [h] at all ⊢ <;> omega
    have := @usize_big
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    · rw [h1]; omega
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [h1] at h2; rw [h3] at h4
    step as ⟨i5, h5⟩
    refine spec_bind (pairs_loop x z s i2 i5 M b.val hs hM h2 (by omega) (by omega) (h2 ▸ hz)) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [mul_add, mul_one, ← h2]
  · rintro it it' z en hz
    simp only [values.turn_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨_, rfl, fun i hi j hj => (hz i hi j hj).1 (by omega)⟩

def maskOf : ℕ → ℕ
  | 0 => 0x0000ffff0000ffff | 1 => 0x00ff00ff00ff00ff | 2 => 0x0f0f0f0f0f0f0f0f | 3 => 0x3333333333333333 | 4 => 0x5555555555555555 | _ => 0
/-- Where a bit comes from after n stages. -/
def source : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n + 1, p => source n (swap (16 / 2 ^ n) p)
theorem stages : ∀ n < 5, Stage (16 / 2 ^ n) ∧ Masks (16 / 2 ^ n) (maskOf n) ∧ 16 / 2 ^ n / 2 = 16 / 2 ^ (n + 1) ∧
    maskOf n ^^^ (maskOf n <<< (16 / 2 ^ (n + 1)) % 2 ^ 64) = maskOf (n + 1) ∧
    ∀ i < 32, ∀ j < 64, (swap (16 / 2 ^ n) (i, j)).1 < 32 ∧ (swap (16 / 2 ^ n) (i, j)).2 < 64 := by
  unfold Stage Masks; decide +kernel
theorem source_five : ∀ i < 32, ∀ j < 64, source 5 (i, j) = (j % 32, i + 32 * (j / 32)) := by decide +kernel

/-- Bit j of each half of word i goes to bit i of the same half of word j. -/
theorem turn_spec (x : Array U64 32#usize) : values.turn x ⦃ r => ∀ i < 32, ∀ j < 64, at' r i j = at' x (j % 32) (i + 32 * (j / 32)) ⦄ := by
  unfold values.turn values.turn_loop0
  refine loop.spec_decr_nat (fun z : Array U64 32#usize × Usize × U64 => z.2.1.val)
    (fun z => ∃ n ≤ 5, z.2.1.val = 16 / 2 ^ n ∧ z.2.2.val = maskOf n ∧
      ∀ i < 32, ∀ j < 64, at' z.1 i j = at' x (source n (i, j)).1 (source n (i, j)).2) _ _ _ ?_ ⟨0, by omega, rfl, rfl, fun _ _ _ _ => rfl⟩
  rintro ⟨z, s, M⟩ ⟨n, hn, hs, hM, hz⟩
  dsimp only at hs hM hz
  simp only [values.turn_loop0.body]
  split
  · rename_i pos
    have n5 : n < 5 := by
      rcases Nat.lt_or_ge n 5 with h | h
      · exact h
      · obtain rfl : n = 5 := by omega
        scalar_tac
    obtain ⟨a1, a2, a3, a4, a5⟩ := stages n n5
    rw [← hs] at a1 a2 a3 a5
    have s16 : 0 < s.val ∧ s.val ≤ 16 := by rcases a1 with h | h | h | h | h <;> omega
    step as ⟨e, he⟩
    refine spec_bind (stage_loop z s e M a1 (hM ▸ a2) he) fun r hr => ?_
    step as ⟨s1, hs1⟩
    step as ⟨m1, hm1⟩
    step as ⟨M1, hM1⟩
    refine ⟨⟨n + 1, by omega, by rw [← a3, ← hs1], ?_, fun i hi j hj => ?_⟩, by omega⟩
    · rw [hM1, UScalar.val_xor, hm1, hM, ← a4, hs1, a3, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
    · rw [hr i hi j hj, hz _ (a5 i hi j hj).1 _ (a5 i hi j hj).2, source, ← hs]
  · rename_i zero
    have n5 : n = 5 := by
      rcases Nat.lt_or_ge n 5 with h | h
      · have := (stages n h).1
        rw [← hs] at this
        rcases this with h | h | h | h | h <;> scalar_tac
      · omega
    subst n5
    simp only [spec_ok]
    intro i hi j hj
    rw [hz i hi j hj, source_five i hi j hj]

end Refine.NunatakCores.Proof.Turn
