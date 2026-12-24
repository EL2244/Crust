import EscrowLeaves.BinomialTailList
import EscrowLeaves.NamedForkRerun
/-! Lemma 10(a), and Theorem E1 for mode 1 with K allowed preimages of the digest. -/
set_option linter.unusedVariables false
open Finset Classical ChallengeRewinding
noncomputable section
namespace Fork
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- n useful continuations of the fork s, with the main line ω, hold more than K distinct preimages -/
def solved {S α : Type*} (w : Ω → ℝ) (use : Ω → Option S) (pre : Ω → α) (K n : ℕ) (s : S) (ω : Ω) : ℝ :=
  Pr (iid (cond w fun x => use x = some s)) fun x : Fin n → Ω =>
    K < ({pre ω} ∪ univ.image fun i => pre (x i)).card

/-- success of the finder that runs the main line, then draws n useful continuations of the fork that it names -/
def advMany {S α : Type*} (w : Ω → ℝ) (use : Ω → Option S) (pre : Ω → α) (K n : ℕ) : ℝ :=
  ∑ ω, w ω * (use ω).elim 0 fun s => solved w use pre K n s ω

/-- The finder cannot win with fewer than K continuations, or against a prover with only K preimages. -/
theorem advMany_zero {S α : Type*} (use : Ω → Option S) (pre : Ω → α) (K n : ℕ)
    (h : n < K ∨ (univ.image pre).card ≤ K) : advMany w use pre K n = 0 := by
  have : ∀ s ω, solved w use pre K n s ω = 0 := fun s ω => Pr_false fun x c => by
    rcases h with h | h
    · have := (card_union_le {pre ω} _).trans (add_le_add le_rfl (card_image_le (s := univ) (f := fun i => pre (x i))))
      simp only [card_singleton, card_univ, Fintype.card_fin] at this
      omega
    · refine absurd (c.trans_le (card_le_card fun a ha => ?_)) (not_lt.2 h)
      simp only [mem_union, mem_singleton, mem_image, mem_univ, true_and] at ha ⊢
      rcases ha with rfl | ⟨i, rfl⟩
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  exact sum_eq_zero fun ω _ => by cases use ω <;> simp [this]

/-- Lemma 10(a), before the work factor is put in. -/
theorem digest_many {S α : Type*} [Fintype S] (hw : ∀ ω, 0 ≤ w ω) (use : Ω → Option S) (pre : Ω → α)
    (K n : ℕ) (dl : ℝ) (d0 : 0 < dl) (d1 : dl ≤ 1) (hK : 16 ≤ K) (hn : 3 * K ≤ 2 * n * dl) :
    ∃ Lst : S → Finset α, (∀ s, (Lst s).card ≤ K) ∧
      ∑ s, Pr w (fun ω => use ω = some s ∧ pre ω ∉ Lst s)
        ≤ dl * ∑ s, Pr w (fun ω => use ω = some s) + 20 / 17 * advMany w use pre K n := by
  choose Lst h1 h2 using fun s => heaviest (w := w) (fun ω => use ω = some s) pre K
  refine ⟨Lst, h1, ?_⟩
  have s0 : ∀ s ω, 0 ≤ solved w use pre K n s ω := fun s ω => Pr_nonneg (iid_nonneg (cond_nonneg hw _)) _
  have e : advMany w use pre K n =
      ∑ s, ∑ ω, if use ω = some s then w ω * solved w use pre K n s ω else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    cases use ω <;> simp
  rw [e, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have le := Pr_mono hw (A := fun ω => use ω = some s ∧ pre ω ∉ Lst s) (B := fun ω => use ω = some s)
    fun x a => a.1
  have n0 : 0 ≤ ∑ ω, if use ω = some s then w ω * solved w use pre K n s ω else 0 :=
    sum_nonneg fun ω _ => by split_ifs; exact mul_nonneg (hw ω) (s0 s ω); rfl
  by_cases wd : dl * Pr w (fun ω => use ω = some s) < Pr w (fun ω => use ω = some s ∧ pre ω ∉ Lst s)
  swap
  · linarith [not_lt.1 wd]
  have P0 : 0 < Pr w (fun ω => use ω = some s) := by
    rcases (Pr_nonneg hw fun ω => use ω = some s).eq_or_lt with h | h
    · rw [← h] at wd le; linarith
    · exact h
  have c1 := cond_sum _ P0.ne'
  have big : ∀ ω, 17 / 20 ≤ solved w use pre K n s ω := fun ω => by
    have := distinct_tail (cond_nonneg hw _) c1 pre K dl d0.le d1
      (fun B hB => by rw [Pr_cond, le_div_iff₀ P0]; have := h2 s B hB; linarith) n {pre ω} K
      (by simp [add_comm])
    have t := binTail_small dl d0.le d1 n K hK hn
    have c := Pr_compl (iid_sum (ι := Fin n) c1) fun x : Fin n → Ω =>
      K < ({pre ω} ∪ univ.image fun i => pre (x i)).card
    simp only [not_lt] at c
    unfold solved; linarith
  have : 17 / 20 * Pr w (fun ω => use ω = some s)
      ≤ ∑ ω, if use ω = some s then w ω * solved w use pre K n s ω else 0 := by
    rw [Pr, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    split_ifs
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (big ω) (hw ω)
    · simp
  nlinarith [mul_pos d0 P0]

/-- The hypotheses of Theorem E1 for mode 1, with K ≥ 16 allowed preimages and one rewind for the tree and for the key.
W is the work factor of K + 1 preimages: a finder of expected time T (1 + n Q) succeeds with probability at most
that time over W. aT and aK bound the two finders that rewind once. -/
structure Hyp {S α V A Dg C O : Type*} [Fintype S] (w : Ω → ℝ)
    (Sh : Shape V A Dg) (use : Ω → Option S) (vis : S → Ω → Prop) (pre : Ω → α) (root : α → Dg)
    (op : Ω → V → Option A) (Bad : S → (V → Option A) → Ω → Prop) (Cl : S → (V → Option A) → Finset C)
    (Mt : S → C → Ω → Prop) (orb : S → Ω → O) (K L : ℕ) (ε δ ζ Q T W aT aK : ℝ) : Prop where
  hw : ∀ ω, 0 ≤ w ω
  (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ) (ζ0 : 0 ≤ ζ)
  huv : ∀ s ω, use ω = some s → vis s ω
  hQ : ∑ s, Pr w (vis s) ≤ Q
  Q1 : 1 ≤ Q
  hval : ∀ s ω, use ω = some s → Sh.Valid (root (pre ω)) (op ω)
  hbad : ∀ s t, Pr w (fun ω => vis s ω ∧ Bad s t ω) ≤ ε * Pr w (vis s)
  hL : ∀ s t, (Cl s t).card ≤ L
  horb : ∀ s o, Pr w (fun x => vis s x ∧ orb s x = o) ≤ δ * Pr w (vis s)
  hZ : ∀ (Lst : S → Finset α) (π : S → Dg → V → Option A),
    ∃ Z : Ω → Prop, ∑ s, Pr w (fun ω => use ω = some s ∧ Z ω) ≤ ζ ∧ ∀ s ω, use ω = some s → pre ω ∈ Lst s →
      (¬ ∃ v, op ω v ≠ none ∧ op ω v ≠ π s (root (pre ω)) v) → ¬ Bad s (π s (root (pre ω))) ω → ¬ Z ω →
      ∃ t ∈ Cl s (π s (root (pre ω))), Mt s t ω
  hK : 16 ≤ K
  (T0 : 0 < T) (W0 : 0 < W)
  hW : ∀ n, advMany w use pre K n ≤ T * (1 + n * Q) / W
  hT : (adv1 w use vis fun _ ω x => Sh.Coll (op ω) (op x)) ≤ aT
  hKey : (adv1 w use vis fun s ω x => ∃ t, Mt s t ω ∧ Mt s t x ∧ orb s x ≠ orb s ω) ≤ aK

/-- B(p0), for a tree of N nodes -/
def bound (K L N : ℕ) (ε δ ζ Q T W aT aK p0 : ℝ) : ℝ :=
  K * (ε + L * δ) * Q + √(8 * p0 * K * Q * T / W) + √(Q * (K * N) * aT) + √(Q * (K * L : ℕ) * aK) + ζ

/-- Theorem E1 for mode 1. -/
theorem named_part {S α V A Dg C O : Type*} [Fintype S] [Fintype V] [Nonempty Ω]
    {Sh : Shape V A Dg} {use : Ω → Option S} {vis : S → Ω → Prop} {pre : Ω → α} {root : α → Dg}
    {op : Ω → V → Option A} {Bad : S → (V → Option A) → Ω → Prop} {Cl : S → (V → Option A) → Finset C}
    {Mt : S → C → Ω → Prop} {orb : S → Ω → O} {K L : ℕ} {ε δ ζ Q T W aT aK : ℝ}
    (H : Hyp w Sh use vis pre root op Bad Cl Mt orb K L ε δ ζ Q T W aT aK) (p0 : ℝ)
    (hlt : bound K L (Fintype.card V) ε δ ζ Q T W aT aK p0 < p0) :
    ∑ s, Pr w (fun ω => use ω = some s) ≤ bound K L (Fintype.card V) ε δ ζ Q T W aT aK p0 := by
  obtain ⟨hw, ε0, δ0, ζ0, huv, hQ, Q1, hval, hbad, hL, horb, hZ, hK, T0, W0, hW, hT, hKey⟩ := H
  generalize hB : bound K L (Fintype.card V) ε δ ζ Q T W aT aK p0 = B at hlt ⊢
  replace hB := hB.symm
  unfold bound at hB
  have K' : (16 : ℝ) ≤ K := by exact_mod_cast hK
  have r1 : 0 ≤ K * (ε + L * δ) * Q := by positivity
  have r2 := Real.sqrt_nonneg (Q * (K * Fintype.card V) * aT)
  have r3 := Real.sqrt_nonneg (Q * (K * L : ℕ) * aK)
  have r4 := Real.sqrt_nonneg (8 * p0 * K * Q * T / W)
  have p00 : 0 < p0 := by linarith
  set g := √(8 * p0 * K * Q * T / W) with hg
  have g0 : 0 < g := Real.sqrt_pos.2 (by positivity)
  have gsq : g ^ 2 = 8 * p0 * K * Q * T / W := Real.sq_sqrt (by positivity)
  set dl := g / (2 * p0) with hdl
  have d0 : 0 < dl := by positivity
  have dp : dl * p0 = g / 2 := by rw [hdl]; field_simp
  have d1 : dl < 1 / 2 := by rw [hdl, div_lt_iff₀ (by positivity)]; linarith
  set n := ⌈3 * K / (2 * dl)⌉₊
  have n1 : 3 * K / (2 * dl) ≤ n := Nat.le_ceil _
  have n2 : (n : ℝ) < 3 * K / (2 * dl) + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨Lst, hc, hd⟩ := digest_many hw use pre K n dl d0 (by linarith) hK (by
    rw [div_le_iff₀ (by positivity)] at n1; linarith)
  have main := forking_one_rerun hw Sh use vis pre root op Bad Cl Mt orb K L ε δ ζ Q ε0 δ0 huv hQ hval hbad hL horb
    Lst hc (hZ Lst)
  have t1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hT
    (show 0 ≤ Q * (K * Fintype.card V) by positivity))
  have t2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hKey (show 0 ≤ Q * (K * L : ℕ) by positivity))
  have t3 : 20 / 17 * advMany w use pre K n ≤ g / 2 := by
    have a1 : dl * (1 + n * Q) ≤ 17 / 10 * K * Q := by
      have : dl * n ≤ 3 * K / 2 + dl := by
        have := mul_le_mul_of_nonneg_left n2.le d0.le
        rwa [mul_add, mul_one, show dl * (3 * K / (2 * dl)) = 3 * K / 2 by field_simp] at this
      nlinarith
    have a2 : dl * (g / 2) = 2 * K * Q * T / W := by
      rw [hdl]; field_simp; field_simp at gsq; linarith
    have a3 : dl * (T * (1 + n * Q) / W) ≤ 17 / 20 * (2 * K * Q * T / W) := by
      have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ T / W by positivity)
      calc _ = T / W * (dl * (1 + n * Q)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have a4 := mul_le_mul_of_nonneg_left (hW n) d0.le
    refine le_of_mul_le_mul_left ?_ d0
    linarith
  set p := ∑ s, Pr w (fun ω => use ω = some s)
  have h1 : p ≤ dl * p + (B - g / 2) := by linarith
  have h2 : p < p0 := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  nlinarith

/-- The time of an attacker of time 2^100 with the reduction's work, and the terms ζ, aT and aK, for the first set of
Section I. -/
def firstT : ℝ := 2 ^ 100 + 2 ^ 93 + 2 ^ 83
def firstζ : ℝ := firstT / 2 ^ 15 * (22389 / 65520) ^ 56 + 1 / 2 ^ 256
def firstAT : ℝ := (2 * firstT) ^ 2 * (1 / 2 ^ 321 + 1 / 2 ^ 513)
def firstAK : ℝ := (2 * firstT) ^ 2 * (1 / 2 ^ 513 + 1 / 2 ^ 513)

/-- B(1) for the first set, for a tree of N nodes -/
def firstB (N : ℕ) : ℝ :=
  bound 128 487 N (1 / 2 ^ 108) (8 / 2 ^ 127) firstζ (firstT / 2 ^ 22) firstT (2 ^ 195) firstAT firstAK 1

set_option exponentiation.threshold 600 in
theorem firstB_lt (N : ℕ) (hN : N ≤ 2 * 65520) : firstB N < 2 / 5 := by
  have hN' : (N : ℝ) ≤ 2 * 65520 := by exact_mod_cast hN
  simp only [firstB, bound, firstζ, firstAT, firstAK, firstT]
  set T : ℝ := 2 ^ 100 + 2 ^ 93 + 2 ^ 83
  have h1 : √(8 * 1 * (128 : ℕ) * (T / 2 ^ 22) * T / 2 ^ 195) ≤ 9 / 100 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [T]⟩
  have h2 : √(T / 2 ^ 22 * ((128 : ℕ) * N) * ((2 * T) ^ 2 * (1 / 2 ^ 321 + 1 / 2 ^ 513))) ≤ 3 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, le_trans (b := T / 2 ^ 22 * ((128 : ℕ) * (2 * 65520)) *
      ((2 * T) ^ 2 * (1 / 2 ^ 321 + 1 / 2 ^ 513))) (by gcongr) (by norm_num [T])⟩
  have h3 : √(T / 2 ^ 22 * (128 * 487 : ℕ) * ((2 * T) ^ 2 * (1 / 2 ^ 513 + 1 / 2 ^ 513))) ≤ 1 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [T]⟩
  have h4 : (128 : ℕ) * (1 / 2 ^ 108 + (487 : ℕ) * (8 / 2 ^ 127)) * (T / 2 ^ 22) ≤ 1 / 1000 := by norm_num [T]
  have h5 : T / 2 ^ 15 * (22389 / 65520) ^ 56 + 1 / 2 ^ 256 ≤ 303 / 1000 := by norm_num [T]
  linarith

/-- The hypotheses of named_part hold together at these values, with a positive left side. The tree has one node. The
prover opens its digest to 128 roots, and wins on two of m + 2 challenges: one is a lucky challenge, and one has a
satisfying tuple. -/
theorem named_part_witness (m : ℕ) (hm : 2 ^ 124 ≤ m + 2) :
    let w := fun _ : Fin (m + 2) × Fin 128 => (1 / ((m + 2) * 128) : ℝ)
    let use := fun ω : Fin (m + 2) × Fin 128 => if ω.1 = 0 ∨ ω.1 = 1 then some () else none
    Hyp (V := Unit) w ⟨fun _ => none, fun _ => 0, by simp, fun _ a => a, fun _ a => a⟩ use (fun _ _ => True) (·.2) id
      (fun ω _ => some ω.2) (fun _ _ ω => ω.1 = 0) (fun _ _ => {()}) (fun _ _ ω => ω.1 = 1) (fun _ ω => ω.1) 128 487
      (1 / 2 ^ 108) (8 / 2 ^ 127) firstζ (firstT / 2 ^ 22) firstT (2 ^ 195) firstAT firstAK ∧
    firstB (Fintype.card Unit) < 1 ∧ ∑ ω, w ω = 1 ∧ (∀ a, 0 < Pr w fun ω => use ω = some () ∧ ω.2 = a) := by
  intro w use
  have m0 : (2 : ℝ) ^ 124 ≤ m + 2 := by exact_mod_cast hm
  have T0 : 0 < firstT := by unfold firstT; positivity
  have w0 : ∀ ω, 0 < w ω := fun _ => by simp only [w]; positivity
  have one : Pr w (fun _ => True) = 1 := by
    simp [Pr, w]; field_simp
  have pt : ∀ c, Pr w (fun ω => True ∧ ω.1 = c) ≤ 8 / 2 ^ 127 := fun c => by
    have : Pr w (fun ω => True ∧ ω.1 = c) = 1 / (m + 2) := by
      unfold Pr
      rw [Fintype.sum_prod_type, sum_eq_single c (fun b _ h => by simp [h]) (by simp)]
      simp [w]
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine ⟨⟨fun ω => (w0 ω).le, by positivity, by positivity, by unfold firstζ; positivity, by simp,
    by rw [sum_const, one]; norm_num [firstT], by norm_num [firstT], by simp [Shape.Valid],
    fun _ _ => by rw [one]; exact (pt 0).trans (by norm_num), by simp, fun _ o => by rw [one, mul_one]; exact pt o,
    fun _ _ => ⟨fun _ => False, by simp only [and_false, Pr, if_false, sum_const_zero]; unfold firstζ; positivity,
      fun _ ω h _ _ b _ => ⟨(), by simp, by simpa [use, b] using h⟩⟩,
    by norm_num, T0, by positivity, fun n => ?_, ?_, ?_⟩, (firstB_lt _ (by simp)).trans (by norm_num),
    by simpa [Pr] using one, fun a => ?_⟩
  · rw [advMany_zero _ _ _ _ (Or.inr ((card_le_univ _).trans (by simp)))]; positivity
  · unfold adv1 advB
    refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by unfold firstAT; positivity)
    by_cases h : ω.1 = 0 ∨ ω.1 = 1 <;> simp [use, h, Shape.Coll, Pr]
  · unfold adv1 advB
    refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by unfold firstAK; positivity)
    have : ∀ x : Fin (m + 2) × Fin 128, ¬ (ω.1 = 1 ∧ x.1 = 1 ∧ ¬ x.1 = ω.1) := fun x ⟨a, b, c⟩ => c (b.trans a.symm)
    by_cases h : ω.1 = 0 ∨ ω.1 = 1 <;> simp [use, h, Pr, this]
  · refine sum_pos' (fun ω _ => by split_ifs; exacts [(w0 ω).le, le_rfl]) ⟨(0, a), mem_univ _, ?_⟩
    rw [if_pos (by simp [use])]; exact w0 (0, a)

/-- Theorem E1 applied at these values with 2^124 + 2 challenges. The hypotheses hold for every ζ ≥ 0, so also with
no excused runs, and the left side is positive. -/
theorem named_part_closed : ∃ (m : ℕ) (w : Fin (m + 2) × Fin 128 → ℝ) (use : Fin (m + 2) × Fin 128 → Option Unit),
    (∀ ζ, 0 ≤ ζ → Hyp (V := Unit) w ⟨fun _ => none, fun _ => 0, by simp, fun _ a => a, fun _ a => a⟩ use
      (fun _ _ => True) (·.2) id (fun ω _ => some ω.2) (fun _ _ ω => ω.1 = 0) (fun _ _ => {()}) (fun _ _ ω => ω.1 = 1)
      (fun _ ω => ω.1) 128 487 (1 / 2 ^ 108) (8 / 2 ^ 127) ζ (firstT / 2 ^ 22) firstT (2 ^ 195) firstAT firstAK) ∧
    m = 2 ^ 124 ∧ firstB 1 < 1 ∧ ∑ ω, w ω = 1 ∧ 0 < Pr w (fun ω => use ω = some ()) ∧
    Pr w (fun ω => use ω = some ()) ≤ firstB 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ 124 := ⟨_, rfl⟩
  obtain ⟨H, hB, h1, h0⟩ := named_part_witness m (by omega)
  exact ⟨m, _, _, fun ζ h => { H with
      ζ0 := h
      hZ := fun _ _ => ⟨fun _ => False, by simpa [Pr] using h, fun _ ω u _ _ b _ => ⟨(), by simp, by simpa [b] using u⟩⟩ },
    hm, hB, h1, (h0 0).trans_le (Pr_mono H.hw fun _ h => h.1),
    by simpa [firstB] using named_part H 1 hB⟩

#print axioms named_part_witness
#print axioms named_part_closed
#print axioms digest_many
#print axioms named_part
end Fork
