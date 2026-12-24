import Model.Sign.CircLess
set_option linter.unusedSectionVars false
namespace Sig.Circ
open Lean.Grind

def subsetsOf (A : Nat) : List Nat := (List.range 128).filter (fun X => X != 0 && X &&& A == X)

def joinPairs (A B : Nat) : List (Nat × Nat) :=
  (subsetsOf A).flatMap (fun X => (subsetsOf B).map (fun Y => (X, Y)))

def joinStep1 : List (Nat × Nat) := joinPairs 96 24 ++ joinPairs 6 1
def joinStep2 : List (Nat × Nat) := joinPairs 120 7

def popc (n B : Nat) : Nat := sumTo n (fun b => (B.testBit b).toNat)

section ring
variable {R : Type _} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def prodTo : Nat → (Nat → R) → R
  | 0, _ => 1
  | n + 1, f => prodTo n f * f n

theorem prodTo_succ (n : Nat) (f : Nat → R) : prodTo (n + 1) f = prodTo n f * f n := rfl

theorem prodTo_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    prodTo n f = prodTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodTo_succ, prodTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prodTo_mul (n : Nat) (f g : Nat → R) :
    prodTo n (fun i => f i * g i) = prodTo n f * prodTo n g := by
  induction n with
  | zero => simp only [prodTo]; grind
  | succ n ih => simp only [prodTo_succ, ih]; grind

def mono (β : Nat → R) (B : Nat) : R := prodTo 7 (fun b => if B.testBit b then β (37 + b) else 1)

theorem mono_or (β : Nat → R) {X Y : Nat} (h : X &&& Y = 0) :
    mono β (X ||| Y) = mono β X * mono β Y := by
  unfold mono
  rw [← prodTo_mul]
  refine prodTo_congr (fun b _ => ?_)
  have hb : (X.testBit b && Y.testBit b) = false := by rw [← Nat.testBit_and, h, Nat.zero_testBit]
  rw [Nat.testBit_or]
  revert hb
  cases X.testBit b <;> cases Y.testBit b <;> simp <;> grind

def table0 (β : Nat → R) (B : Nat) : Option R :=
  if B = 0 then some 1
  else if B = 1 then some (β 37) else if B = 2 then some (β 38) else if B = 4 then some (β 39)
  else if B = 8 then some (β 40) else if B = 16 then some (β 41) else if B = 32 then some (β 42)
  else if B = 64 then some (β 43)
  else if B = 6 then some (pairProd β 19) else if B = 24 then some (pairProd β 20)
  else if B = 96 then some (pairProd β 21) else none

def applyJoin (T : Nat → Option R) (ps : List (Nat × Nat)) (B : Nat) : Option R :=
  match ps.find? (fun p => p.1 ||| p.2 == B) with
  | some p => (T p.1).bind (fun x => (T p.2).map (fun y => x * y))
  | none => T B

def table1 (β : Nat → R) : Nat → Option R := applyJoin (table0 β) joinStep1
def table2 (β : Nat → R) : Nat → Option R := applyJoin (table1 β) joinStep2

def Sound (β : Nat → R) (T : Nat → Option R) : Prop := ∀ B v, T B = some v → v = mono β B

theorem mono_vals (β : Nat → R) :
    mono β 0 = 1 ∧ mono β 1 = β 37 ∧ mono β 2 = β 38 ∧ mono β 4 = β 39 ∧ mono β 8 = β 40 ∧
    mono β 16 = β 41 ∧ mono β 32 = β 42 ∧ mono β 64 = β 43 ∧ mono β 6 = pairProd β 19 ∧
    mono β 24 = pairProd β 20 ∧ mono β 96 = pairProd β 21 := by
  have h0 : mono β 0 = 1 * 1 * 1 * 1 * 1 * 1 * 1 * 1 := rfl
  have h1 : mono β 1 = 1 * β 37 * 1 * 1 * 1 * 1 * 1 * 1 := rfl
  have h2 : mono β 2 = 1 * 1 * β 38 * 1 * 1 * 1 * 1 * 1 := rfl
  have h4 : mono β 4 = 1 * 1 * 1 * β 39 * 1 * 1 * 1 * 1 := rfl
  have h8 : mono β 8 = 1 * 1 * 1 * 1 * β 40 * 1 * 1 * 1 := rfl
  have h16 : mono β 16 = 1 * 1 * 1 * 1 * 1 * β 41 * 1 * 1 := rfl
  have h32 : mono β 32 = 1 * 1 * 1 * 1 * 1 * 1 * β 42 * 1 := rfl
  have h64 : mono β 64 = 1 * 1 * 1 * 1 * 1 * 1 * 1 * β 43 := rfl
  have h6 : mono β 6 = 1 * 1 * β 38 * β 39 * 1 * 1 * 1 * 1 := rfl
  have h24 : mono β 24 = 1 * 1 * 1 * 1 * β 40 * β 41 * 1 * 1 := rfl
  have h96 : mono β 96 = 1 * 1 * 1 * 1 * 1 * 1 * β 42 * β 43 := rfl
  have p19 : pairProd β 19 = β 39 * β 38 := rfl
  have p20 : pairProd β 20 = β 41 * β 40 := rfl
  have p21 : pairProd β 21 = β 43 * β 42 := rfl
  rw [h0, h1, h2, h4, h8, h16, h32, h64, h6, h24, h96, p19, p20, p21]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem table0_cases (β : Nat → R) (B : Nat) :
    (B ∈ [0, 1, 2, 4, 8, 16, 32, 64, 6, 24, 96] ∧ table0 β B = some (mono β B)) ∨
    (B ∉ [0, 1, 2, 4, 8, 16, 32, 64, 6, 24, 96] ∧ table0 β B = none) := by
  by_cases h : B ∈ [0, 1, 2, 4, 8, 16, 32, 64, 6, 24, 96]
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨h0, h1, h2, h4, h8, h16, h32, h64, h6, h24, h96⟩ := mono_vals β
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rw [h4]; rfl
    · rw [h8]; rfl
    · rw [h16]; rfl
    · rw [h32]; rfl
    · rw [h64]; rfl
    · rw [h6]; rfl
    · rw [h24]; rfl
    · rw [h96]; rfl
  · refine Or.inr ⟨h, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at h
    simp only [table0, h, if_false]

theorem table0_sound (β : Nat → R) : Sound β (table0 β) := by
  intro B v h
  rcases table0_cases β B with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h <;> cases h
  rfl

theorem applyJoin_sound {β : Nat → R} {T : Nat → Option R} (hT : Sound β T) {ps : List (Nat × Nat)}
    (hp : ∀ p ∈ ps, p.1 &&& p.2 = 0) : Sound β (applyJoin T ps) := by
  intro B v h
  unfold applyJoin at h
  split at h
  · next p hf =>
    have hm := List.mem_of_find?_eq_some hf
    have hB : p.1 ||| p.2 = B := by simpa using List.find?_some hf
    cases h1 : T p.1 with
    | none => simp [h1] at h
    | some x =>
      cases h2 : T p.2 with
      | none => simp [h1, h2] at h
      | some y =>
        simp [h1, h2] at h
        rw [← h, ← hB, mono_or β (hp p hm), ← hT _ _ h1, ← hT _ _ h2]
  · exact hT B v h

end ring

def def0 (B : Nat) : Bool := [0, 1, 2, 4, 8, 16, 32, 64, 6, 24, 96].contains B
def defJoin (D : Nat → Bool) (ps : List (Nat × Nat)) (B : Nat) : Bool :=
  match ps.find? (fun p => p.1 ||| p.2 == B) with
  | some p => D p.1 && D p.2
  | none => D B
def def1 : Nat → Bool := defJoin def0 joinStep1
def def2 : Nat → Bool := defJoin def1 joinStep2

theorem joinStep1_eq : joinStep1 = [
    (32, 8), (32, 16), (32, 24), (64, 8), (64, 16), (64, 24), (96, 8), (96, 16), (96, 24), (2, 1),
    (4, 1), (6, 1)] := by decide +kernel

theorem joinStep2_eq : joinStep2 = [
    (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (16, 1), (16, 2), (16, 3), (16, 4),
    (16, 5), (16, 6), (16, 7), (24, 1), (24, 2), (24, 3), (24, 4), (24, 5), (24, 6), (24, 7),
    (32, 1), (32, 2), (32, 3), (32, 4), (32, 5), (32, 6), (32, 7), (40, 1), (40, 2), (40, 3),
    (40, 4), (40, 5), (40, 6), (40, 7), (48, 1), (48, 2), (48, 3), (48, 4), (48, 5), (48, 6),
    (48, 7), (56, 1), (56, 2), (56, 3), (56, 4), (56, 5), (56, 6), (56, 7), (64, 1), (64, 2),
    (64, 3), (64, 4), (64, 5), (64, 6), (64, 7), (72, 1), (72, 2), (72, 3), (72, 4), (72, 5),
    (72, 6), (72, 7), (80, 1), (80, 2), (80, 3), (80, 4), (80, 5), (80, 6), (80, 7), (88, 1),
    (88, 2), (88, 3), (88, 4), (88, 5), (88, 6), (88, 7), (96, 1), (96, 2), (96, 3), (96, 4),
    (96, 5), (96, 6), (96, 7), (104, 1), (104, 2), (104, 3), (104, 4), (104, 5), (104, 6), (104, 7),
    (112, 1), (112, 2), (112, 3), (112, 4), (112, 5), (112, 6), (112, 7), (120, 1), (120, 2),
    (120, 3), (120, 4), (120, 5), (120, 6), (120, 7)] := by decide +kernel

theorem schedule :
    joinStep1.length = 12 ∧ joinStep2.length = 105 ∧
    (∀ p ∈ joinStep1, p.1 &&& p.2 = 0 ∧ def0 p.1 = true ∧ def0 p.2 = true ∧ def0 (p.1 ||| p.2) = false) ∧
    (∀ p ∈ joinStep2, p.1 &&& p.2 = 0 ∧ def1 p.1 = true ∧ def1 p.2 = true ∧ def1 (p.1 ||| p.2) = false) ∧
    (joinStep1.map (fun p => p.1 ||| p.2)).Nodup ∧ (joinStep2.map (fun p => p.1 ||| p.2)).Nodup ∧
    (∀ B, B < 128 → def2 B = true) := by
  unfold def2 def1
  rw [joinStep1_eq, joinStep2_eq]
  decide +kernel

def subB (j B : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => subB j B n && (!j.testBit n || B.testBit n)

theorem subB_forall (j B n : Nat) :
    subB j B n = true ↔ ∀ b, b < n → j.testBit b = true → B.testBit b = true := by
  induction n with
  | zero => simp [subB]
  | succ n ih =>
    simp only [subB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ b hb hj
      by_cases e : b = n
      · subst e; simpa [hj] using h2
      · exact h1 b (by omega) hj
    · intro h
      refine ⟨fun b hb => h b (by omega), ?_⟩
      have := h n (by omega)
      revert this
      cases j.testBit n <;> simp

theorem subB_iff (j : Nat) (hj : j < 128) (B : Nat) : decide (j &&& B = j) = subB j B 7 := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, subB_forall]
  constructor
  · intro h b _ hb
    have : (j &&& B).testBit b = true := by rw [h]; exact hb
    rw [Nat.testBit_and, hb] at this
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and]
    cases hb : j.testBit b
    · rfl
    · have hlt : b < 7 := by
        apply Classical.byContradiction
        intro hn
        have h1 : 2 ^ 7 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega)] at hb
        cases hb
      simp [h b hlt hb]

theorem popc_le {j B n : Nat} (h : subB j B n = true) : popc n j ≤ popc n B := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [subB, Bool.and_eq_true] at h
    have := ih h.1
    have h2 := h.2
    show popc n j + (j.testBit n).toNat ≤ popc n B + (B.testBit n).toNat
    revert h2
    cases j.testBit n <;> cases B.testBit n <;> simp <;> omega

section ring
variable {R : Type _} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem table0_isSome (β : Nat → R) (B : Nat) : (table0 β B).isSome = def0 B := by
  unfold def0
  rcases table0_cases β B with ⟨m, e⟩ | ⟨m, e⟩
  · rw [e, List.contains_iff_mem.2 m]; rfl
  · rw [e]; exact (Bool.eq_false_iff.2 (fun h => m (List.contains_iff_mem.1 h))).symm

theorem applyJoin_isSome {T : Nat → Option R} {D : Nat → Bool} (h : ∀ B, (T B).isSome = D B)
    (ps : List (Nat × Nat)) (B : Nat) : (applyJoin T ps B).isSome = defJoin D ps B := by
  unfold applyJoin defJoin
  split
  · next p _ => rw [← h, ← h]; cases T p.1 <;> cases T p.2 <;> rfl
  · exact h B

theorem table2_eq (β : Nat → R) (B : Nat) (hB : B < 128) : table2 β B = some (mono β B) := by
  have s2 : Sound β (table2 β) :=
    applyJoin_sound (applyJoin_sound (table0_sound β) (fun p hp => (schedule.2.2.1 p hp).1))
      (fun p hp => (schedule.2.2.2.1 p hp).1)
  have d2 : (table2 β B).isSome = true :=
    (applyJoin_isSome (applyJoin_isSome (table0_isSome β) joinStep1) joinStep2 B).trans
      (schedule.2.2.2.2.2.2 B hB)
  cases h : table2 β B with
  | none => simp [h] at d2
  | some v => rw [s2 B v h]

def cellOf (m : Nat → R) (j : Nat) : R :=
  sumTo 128 (fun B => if j &&& B = j then (-1) ^ (popc 7 B - popc 7 j) * m B else 0)

def cell (β : Nat → R) (j : Nat) : R := cellOf (fun B => (table2 β B).getD 0) j

theorem term_prod (γ : Nat → R) (j B n : Nat) :
    (if subB j B n then (-1) ^ (popc n B - popc n j) * prodTo n (fun b => if B.testBit b then γ b else 1)
      else 0) =
    prodTo n (fun b => if B.testBit b then (if j.testBit b then γ b else - γ b)
      else (if j.testBit b then 0 else 1)) := by
  induction n with
  | zero => simp only [subB, popc, sumTo, prodTo, if_true]; grind
  | succ n ih =>
    rw [prodTo_succ, prodTo_succ, ← ih]
    have e1 : popc (n + 1) B = popc n B + (B.testBit n).toNat := rfl
    have e2 : popc (n + 1) j = popc n j + (j.testBit n).toNat := rfl
    rw [e1, e2, subB]
    cases hs : subB j B n
    · simp; grind
    · have := popc_le hs
      cases j.testBit n <;> cases B.testBit n <;> simp
      · grind
      · rw [show popc n B + 1 - popc n j = popc n B - popc n j + 1 by omega, Semiring.pow_succ]; grind
      · grind
      · grind

theorem sumBits_prod (τ : Nat → Bool → R) (n : Nat) :
    sumBits n (fun x => prodTo n (fun b => τ b (x b))) = prodTo n (fun b => τ b false + τ b true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux : ∀ v, sumBits n (fun x => prodTo (n + 1) (fun b => τ b (setBit x n v b))) =
        prodTo n (fun b => τ b false + τ b true) * τ n v := by
      intro v
      rw [← ih, sumBits_eq, sumBits_eq, ← sumTo_mul_right]
      refine sumTo_congr (fun x _ => ?_)
      rw [prodTo_succ]
      congr 1
      · exact prodTo_congr (fun b hb => by simp [setBit, Nat.ne_of_lt hb])
      · simp [setBit]
    show sumBits n _ + sumBits n _ = _
    rw [aux, aux, prodTo_succ]; grind

theorem cellOf_mono (β : Nat → R) (j : Nat) (hj : j < 128) :
    cellOf (mono β) j = prodTo 7 (fun b => if j.testBit b then β (37 + b) else 1 - β (37 + b)) := by
  have h := sumBits_prod (fun b v => if v then (if j.testBit b then β (37 + b) else - β (37 + b))
    else (if j.testBit b then 0 else 1)) 7
  rw [sumBits_eq] at h
  unfold cellOf
  refine Eq.trans (sumTo_congr (fun B hB => ?_)) (h.trans (prodTo_congr (fun b _ => ?_)))
  · rw [← term_prod (fun b => β (37 + b)) j B 7, ← subB_iff j hj B]
    simp only [decide_eq_true_eq]; rfl
  · cases j.testBit b <;> simp <;> grind

theorem prod_match (x : Nat → Bool) (j n : Nat) :
    prodTo n (fun b => if j.testBit b then (bit (x b) : R) else 1 - bit (x b)) =
      iv (numN x n = j % 2 ^ n) := by
  induction n with
  | zero => rw [iv_pos (by simp [numN_zero, Nat.mod_one])]; rfl
  | succ n ih =>
    have h1 := numN_lt x n
    have h2 : j % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    rw [prodTo_succ, ih, numN_succ, ← numN_testBit j (n + 1), numN_succ, numN_testBit]
    by_cases e : numN x n = j % 2 ^ n
    · rw [iv_pos e, e]
      cases j.testBit n <;> cases x n <;> simp [iv] <;> first | grind | (rw [if_neg (by omega)]; grind)
    · rw [iv_neg e, iv_neg (by cases j.testBit n <;> cases x n <;> simp <;> omega)]; grind

theorem cell_correct {β : Nat → R} {b : Nat → Bool} (h : ∀ j, j < 44 → β j = bit (b j))
    (j : Nat) (hj : j < 128) : cell β j = iv (numN b 44 / 2 ^ 37 = j) := by
  have e1 : cell β j = cellOf (mono β) j := by
    unfold cell cellOf
    exact sumTo_congr (fun B hB => by simp only [table2_eq β B hB, Option.getD_some])
  have e2 : numN b 44 / 2 ^ 37 = numN (drop 37 b) 7 := by
    rw [show 44 = 37 + 7 from rfl, numN_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 37),
      Nat.div_eq_of_lt (numN_lt b 37), Nat.zero_add]
  rw [e1, cellOf_mono β j hj, e2, ← Nat.mod_eq_of_lt (a := j) (b := 2 ^ 7) hj,
    ← prod_match (drop 37 b) j 7, Nat.mod_eq_of_lt (a := j) (b := 2 ^ 7) hj]
  exact prodTo_congr (fun i hi => by rw [h (37 + i) (by omega)]; rfl)

end ring

end Sig.Circ
