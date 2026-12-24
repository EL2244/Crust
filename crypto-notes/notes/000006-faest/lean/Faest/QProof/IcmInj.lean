import Faest.QProof.IcmInjCount
import Faest.QProof.IcmO2H
/-! The theorem `QIdealInj`. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {κ m d b : Nat} {α : Type}

abbrev win (hb : b ≤ 4) (X : Block) : List Block := (counter b hb).win X

theorem gE_length (hb : b ≤ 4) (E : Cipher κ 128) (k X) : (gE hb E k X).length = b := by
  rw [gE, Inj.val, List.length_map, (counter b hb).len]; rfl

theorem gE_nodup (hb : b ≤ 4) {E : Cipher κ 128} (hE : Valid E) (k X) : (gE hb E k X).Nodup :=
  nodup_map_of_inj ((counter b hb).nodup X) fun _ _ e => hE.inj e

theorem split_val (y : List Block) (hy : y.length = b) (G : List Block → Rat) :
    G y = lsum (Enum.elems : List (Vector Block b)) fun v => ind (y = v.toList) * G v.toList := by
  let v0 : Vector Block b := ⟨y.toArray, by simpa using hy⟩
  have e (v : Vector Block b) : ind (y = v.toList) * G v.toList = ind (v = v0) * G y := by
    by_cases h : v = v0
    · subst h; rw [ind_true rfl, ind_true (by simp [v0])]; simp [v0]
    · rw [ind_false h, ind_false, Rat.zero_mul, Rat.zero_mul]
      rintro rfl; exact h (by simp [v0, ← Vector.toList_toArray])
  simp only [e]
  rw [lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]

theorem zip_iff {f : Block → Block} {xs ys : List Block} (h : xs.length = ys.length) :
    (∀ xy ∈ xs.zip ys, f xy.1 = xy.2) ↔ xs.map f = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => simp [← ih (by simpa using h)]

/-- `E[k', X → g_E(k, X)]`. -/
def copy (hb : b ≤ 4) (E : Cipher κ 128) (X : Block) (k k' : BitVec κ) : Cipher κ 128 :=
  program E k' ((win hb X).zip (gE hb E k X))

theorem icm_copy (hb : b ≤ 4) {k k' : BitVec κ} (hk : k ≠ k') (X) (F : List Block → Cipher κ 128 → Rat) :
    icm (fun E => ind (gE hb E k' X = gE hb E k X) * F (gE hb E k X) E) * ff (2 ^ 128) b =
      icm fun E => F (gE hb E k X) (copy hb E X k k') := by
  have l1 (E : Cipher κ 128) := split_val _ (gE_length hb E k X) fun y => ind (gE hb E k' X = y) * F y E
  have l2 (E : Cipher κ 128) := split_val _ (gE_length hb E k X) fun y => F y (program E k' ((win hb X).zip y))
  rw [funext l1, show (fun E => F (gE hb E k X) (copy hb E X k k')) = _ from funext l2, icm, icm, expect_lsum, expect_lsum,
    ← lsum_mul_right]
  refine lsum_congr fun v _ => ?_
  have hl : (win hb X).length = v.toList.length := by rw [(counter b hb).len]; simp [counter]
  by_cases hv : v.toList.Nodup
  · have := icm_program k' (l := (win hb X).zip v.toList)
      (by rw [List.map_fst_zip (Nat.le_of_eq hl)]; exact (counter b hb).nodup X)
      (by rw [List.map_snd_zip (Nat.le_of_eq hl.symm)]; exact hv) fun E => ind (gE hb E k X = v.toList) * F v.toList E
    rw [List.length_zip, hl, Nat.min_self, Vector.length_toList] at this
    simp only [zip_iff hl, gE, Inj.val, (program_other _ _ hk).1] at this ⊢
    refine Eq.trans ?_ this
    congr 2; funext E; grind
  · have z (G : Cipher κ 128 → Rat) : icm (fun E => ind (gE hb E k X = v.toList) * G E) = 0 := by
      rw [icm_congr (g := fun _ => 0) fun E hE => by
        rw [ind_false fun (e : gE hb E k X = v.toList) => hv (e ▸ gE_nodup hb hE k X), Rat.zero_mul], icm, expect_const]
    have z1 := z fun E => ind (gE hb E k' X = v.toList) * F v.toList E
    have z2 := z fun E => F v.toList (program E k' ((win hb X).zip v.toList))
    unfold icm at z1 z2
    rw [z1, z2, Rat.zero_mul]

def draw (κ : Nat) : Prog Sig.empty (Block × BitVec κ × BitVec κ) :=
  (bits 128).bind fun X => (bits κ).bind fun k => (bits κ).bind fun k' => .pure (X, k, k')

theorem expect_draw (f : Block × BitVec κ × BitVec κ → Rat) :
    (draw κ).expect f = avg fun X => avg fun k => avg fun k' => f (X, k, k') := by
  simp only [draw, expect_bind, expect_bits, expect_pure]

theorem win_le (hb : b ≤ 4) (z : Block) : avg (fun X => ind (z ∈ win hb X)) ≤ b / 2 ^ 128 := by
  have := avg_ind_le_length (p := fun X => z ∈ win hb X) _ fun X => (counter b hb).mem X z
  rwa [(counter b hb).blen, card_bitVec, Rat.natCast_pow] at this

theorem rare_copy (hb : b ≤ 4) {E : Cipher κ 128} (hE : Valid E) :
    Rare (σ := Unit) (draw κ) (fun ω => ans (copy hb E ω.1 ω.2.1 ω.2.2)) (ans E) (2 * b / (2 ^ 128 * 2 ^ κ)) := by
  intro _ c
  rw [expect_draw]
  refine Rat.le_trans (avg_mono fun X => avg_mono fun k => avg_mono
    (g := fun k' => (ind (pt E c ∈ win hb X) + ind (E.dec k (ct E c) ∈ win hb X)) * ind (k' = c.key)) fun k' => ?_) ?_
  · refine Rat.le_trans (ind_mono (q := (pt E c ∈ win hb X ∨ E.dec k (ct E c) ∈ win hb X) ∧ k' = c.key) fun h => ?_) ?_
    · refine Classical.byContradiction fun n => h (program_answer hE fun e xy hxy => ?_)
      have ⟨h1, h2⟩ := List.of_mem_zip hxy
      refine ⟨fun e1 => n ⟨.inl (e1 ▸ h1), e.symm⟩, fun e2 => n ⟨.inr ?_, e.symm⟩⟩
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 h2
      rw [e2, ← ex, (hE k x).1]; exact hx
    · rw [ind_and]; exact Rat.mul_le_mul_of_nonneg_right (ind_or_le _ _) (ind_nonneg _)
  · simp only [avg_mul_left, avg_ind_eq, card_bitVec]
    rw [avg_comm]
    refine avg_le fun k => ?_
    rw [avg_mul_right, avg_add]
    have a1 := win_le hb (pt E c)
    have a2 := win_le hb (E.dec k (ct E c))
    have Kp : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
    have N : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
    push_cast
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (b := b / 2 ^ 128 + b / 2 ^ 128) (by grind)
      (Rat.le_of_lt (one_div_pos Kp))) (Std.le_of_eq ?_)
    generalize (2 : Rat) ^ 128 = a at *; generalize (2 : Rat) ^ κ = c at *; grind

theorem avg_ge_two {β : Type} [Enum β] {f : β → Rat} (h0 : ∀ x, 0 ≤ f x) {x y : β} (h : x ≠ y) :
    (f x + f y) / card β ≤ avg f := by
  have := lsum_le_of_subset (l₁ := [x, y]) (l₂ := Enum.elems) (by simpa using h) (fun a _ => Enum.complete a) (f := f)
    fun a _ => h0 a
  exact div_le_div_right' Rat.natCast_nonneg (by simpa [lsum, Rat.add_zero] using this)

theorem avg_ge_one {β : Type} [Enum β] {f : β → Rat} (h0 : ∀ x, 0 ≤ f x) (x : β) : f x / card β ≤ avg f :=
  div_le_div_right' Rat.natCast_nonneg (le_lsum_of_mem (fun a _ => h0 a) (Enum.complete x))

/-- Two ordered pairs of keys witness a win. -/
theorem wins_le (hb : b ≤ 4) (L : Nat) (E : Cipher κ 128) (l : Pairs) :
    ind (Wins hb L E l) ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ / 2 * avg fun X : Block => avg fun k : BitVec κ => avg fun k' : BitVec κ =>
      ind (k ≠ k') * (ind (gE hb E k' X = gE hb E k X) * ind (l.length ≤ L ∧ (X, gE hb E k X) ∈ l)) := by
  have Kp : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have N : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
  have P : (0 : Rat) ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ / 2 := by
    have := Rat.mul_pos (Rat.mul_pos N Kp) Kp; grind
  let f (X : Block) (k k' : BitVec κ) : Rat :=
    ind (k ≠ k') * (ind (gE hb E k' X = gE hb E k X) * ind (l.length ≤ L ∧ (X, gE hb E k X) ∈ l))
  have f0 X k k' : 0 ≤ f X k k' := Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
  refine ind_le_of (Rat.mul_nonneg P (avg_nonneg fun X => avg_nonneg fun k => avg_nonneg (f0 X k))) ?_
  rintro ⟨hl, ⟨X, y⟩, hm, k, k', hk, e1, e2⟩
  dsimp only at e1 e2
  have v1 : f X k k' = 1 := by
    simp only [f]; rw [ind_true hk, ind_true (e2.trans e1.symm), ind_true ⟨hl, e1 ▸ hm⟩]; grind
  have v2 : f X k' k = 1 := by
    simp only [f]; rw [ind_true hk.symm, ind_true (e1.trans e2.symm), ind_true ⟨hl, e2 ▸ hm⟩]; grind
  have a1 := avg_ge_one (f0 X k) k'
  have a2 := avg_ge_one (f0 X k') k
  have a3 := avg_ge_two (f := fun k => avg (f X k)) (fun k => avg_nonneg (f0 X k)) hk
  have a4 := avg_ge_one (f := fun X => avg fun k => avg (f X k)) (fun X => avg_nonneg fun k => avg_nonneg (f0 X k)) X
  simp only [v1, v2, card_bitVec] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  have b3 := Rat.le_trans (div_le_div_right' (Rat.le_of_lt Kp) (show 1 / 2 ^ κ + 1 / 2 ^ κ ≤ _ by grind)) a3
  have b4 := Rat.le_trans (div_le_div_right' (Rat.le_of_lt N) b3) a4
  refine Rat.le_trans (Std.le_of_eq ?_) (Rat.mul_le_mul_of_nonneg_left b4 P)
  generalize (2 : Rat) ^ 128 = a at *; generalize (2 : Rat) ^ κ = c at *
  clear b4 b3 a1 a2 a3 a4 v1 v2 f0 P; grind

theorem ff_pos (hb : b ≤ 4) : 0 < ff (2 ^ 128) b := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The game, through one programmed key. -/
theorem injVal_copy (hb : b ≤ 4) (L : Nat) (H : Fn m) (B : CP (RO m) κ 128 m d α) (ls : α → Pairs) :
    injVal hb L H B ls ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ / 2 / ff (2 ^ 128) b * icm fun E => (draw κ).expect fun ω =>
      runC H (roH H) (ans (copy hb E ω.1 ω.2.1 ω.2.2)) (ans (copy hb E ω.1 ω.2.1 ω.2.2)) B () (qinit d) fun a _ χ =>
        ind ((ls a).length ≤ L ∧ (ω.1, gE hb E ω.2.1 ω.1) ∈ ls a) * qnorm χ := by
  have P : (0 : Rat) ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ / 2 := by
    have Kp : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
    have := Rat.mul_pos (Rat.mul_pos (Rat.pow_pos (a := 2) (n := 128) (by decide)) Kp) Kp; grind
  let F (X : Block) (y : List Block) (E : Cipher κ 128) : Rat :=
    runC H (roH H) (ans E) (ans E) B () (qinit d) fun a _ χ => ind ((ls a).length ≤ L ∧ (X, y) ∈ ls a) * qnorm χ
  have F0 X y E : 0 ≤ F X y E := runC_nonneg (fun _ _ χ => Rat.mul_nonneg (ind_nonneg _) (qnorm_nonneg χ)) ..
  have s1 : injVal hb L H B ls ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ / 2 * avg fun X => avg fun k => avg fun k' =>
      ind (k ≠ k') * icm fun E => ind (gE hb E k' X = gE hb E k X) * F X (gE hb E k X) E := by
    simp only [icm, ← expect_mul_left, ← expect_avg_comm]
    refine expect_mono _ fun E => ?_
    simp only [F, ← runC_mul_left, runC_avg (isUnif_bits _)]
    refine runC_mono (fun a _ χ => ?_) ..
    simp only [← Rat.mul_assoc _ _ (qnorm χ), avg_mul_right]
    exact Rat.mul_le_mul_of_nonneg_right (wins_le hb L E (ls a)) (qnorm_nonneg χ)
  refine Rat.le_trans s1 ?_
  have M := ff_pos hb
  rw [Rat.div_def _ (ff _ _), Rat.mul_assoc _ (ff _ _)⁻¹]
  refine Rat.mul_le_mul_of_nonneg_left ?_ P
  simp only [expect_draw, icm, expect_avg_comm, ← avg_mul_left]
  refine avg_mono fun X => avg_mono fun k => avg_mono fun k' => ?_
  by_cases hk : k = k'
  · rw [ind_false fun h => h hk, Rat.zero_mul]
    exact Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 M)) (expect_nonneg _ fun E => F0 ..)
  · have := icm_copy hb hk X (F X)
    unfold icm at this
    rw [ind_true hk, Rat.one_mul]
    refine Std.le_of_eq (Eq.trans ?_ (congrArg _ this))
    generalize ff _ b = u at *; grind

theorem injVal_le (hb : b ≤ 4) (h2 : 2 ≤ b) (hκ : 2 * κ = 128 * b) (L : Nat) (H : Fn m) {B : CP (RO m) κ 128 m d α}
    {p c : Nat} (hB : B.Calls p c) (ls : α → Pairs) {η : Rat} (hη : 0 < η) :
    injVal hb L H B ls ≤ 1.001 * ((1 + η) * (1.1 * L + b * c) + (1 + 1 / η) * (4 * p * p * b)) / 2 ^ κ := by
  have Kp : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have N : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
  have M := ff_pos hb
  have u0 : (0 : Rat) < 1 / (2 ^ 128 * 2 ^ κ) := one_div_pos (Rat.mul_pos N Kp)
  have num : 2 ^ 128 * 2 ^ κ * 2 ^ κ / 2 / ff (2 ^ 128) b * (1 / (2 ^ 128 * 2 ^ κ)) * 2 ≤ 1.001 / (2 : Rat) ^ κ ∧
      0 ≤ 2 ^ 128 * 2 ^ κ * 2 ^ κ / 2 / ff (2 ^ 128) b := by
    have : (b = 2 ∧ κ = 128) ∨ (b = 3 ∧ κ = 192) ∨ (b = 4 ∧ κ = 256) := by omega
    clear M Kp u0 hB
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  have q0 := qinj0 hb h2 hκ L H (roH H) (fun E => ans E) (fun E => ans E) B ls () (qinit d)
  have n0 := qnorm_nonneg (qinit d)
  have n1 := qnorm_init_le d
  have step := icm_mono fun E hE => mixed (H := H) (h := roH H) (rare_copy hb hE) (K := fun ω a _ χ =>
    ind ((ls a).length ≤ L ∧ (ω.1, gE hb E ω.2.1 ω.1) ∈ ls a) * qnorm χ)
    (fun _ _ _ => QF.mul (ind_nonneg _) (ind_le_one _)) hB () (qinit d) η hη
  refine Rat.le_trans (injVal_copy hb L H B ls) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left step num.2) ?_)
  simp only [expect_draw, avg_const]
  unfold icm at q0 ⊢
  rw [expect_add, expect_mul_left, expect_add, expect_const, expect_const]
  have η1 : 0 ≤ 1 + η := by grind
  have η2 : 0 ≤ 1 + 1 / η := by have := one_div_pos hη; grind
  have hL : (0 : Rat) ≤ L := Rat.natCast_nonneg
  have hc : (0 : Rat) ≤ b * c := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have hp : (0 : Rat) ≤ p * p * b := Rat.mul_nonneg (sq_pos _) Rat.natCast_nonneg
  simp only [Rat.div_def, Rat.one_mul] at *
  generalize Prog.expect _ _ = v at *
  generalize qnorm (qinit d) = n at *
  generalize ((2 : Rat) ^ 128 * 2 ^ κ)⁻¹ = u at *
  generalize (2 : Rat) ^ 128 * 2 ^ κ * 2 ^ κ * 2⁻¹ * _ = A at *
  generalize ((2 : Rat) ^ κ)⁻¹ = w at *
  generalize 1 + η⁻¹ = t at *
  generalize 1 + η = s at *
  have u1 := Rat.le_of_lt u0
  have t1 := Rat.mul_le_mul_of_nonneg_left n1 (Rat.mul_nonneg hL u1)
  have t2 := Rat.mul_le_mul_of_nonneg_left n1 (Rat.mul_nonneg hc u1)
  have t3 := Rat.mul_le_mul_of_nonneg_left n1 (Rat.mul_nonneg hp u1)
  have t0 := Rat.mul_nonneg hL u1
  have r1 : v + c * (2 * b * u) * n ≤ u * 2 * (1.1 * L + b * c) := by grind
  have r2 : 2 * p * (2 * p) * (2 * b * u * n) ≤ u * 2 * (4 * p * p * b) := by grind
  have r3 := Rat.mul_le_mul_of_nonneg_left r1 η1
  have r4 := Rat.mul_le_mul_of_nonneg_left r2 η2
  have r5 : s * (v + c * (2 * b * u) * n) + t * (2 * p * (2 * p) * (2 * b * u * n)) ≤
      u * 2 * (s * (1.1 * L + b * c) + t * (4 * p * p * b)) := by grind
  have z : 0 ≤ s * (1.1 * L + b * c) + t * (4 * p * p * b) :=
    Rat.add_nonneg (Rat.mul_nonneg η1 (by grind)) (Rat.mul_nonneg η2 (by grind))
  have r6 := Rat.mul_le_mul_of_nonneg_left r5 num.2
  have r7 := Rat.mul_le_mul_of_nonneg_right num.1 z
  generalize s * (1.1 * L + b * c) + t * (4 * p * p * b) = Z at *
  grind

end Faest.QI

namespace Faest
open QI

theorem qIdealInj : QIdealInj := by
  intro s T sk d p c η hη
  have hb : Ctx.nblk (2 * s.params.lam) ≤ 4 := by clear T; cases s <;> decide
  have h2 : 2 ≤ Ctx.nblk (2 * s.params.lam) := by clear hb T; cases s <;> decide
  have hm : 2 * s.params.lam = 128 * Ctx.nblk (2 * s.params.lam) := by clear hb h2 T; cases s <;> decide
  refine ⟨fun B hB => free_of_val hb hm B fun H ls => injVal_le hb h2 hm _ H hB ls hη, fun hem B hB =>
    a3_of_val hb ?_ B fun H ls => injVal_le hb h2 hm _ H hB ls hη⟩
  show s.params.ncom = _
  rw [Params.ncom, ite_eq_left (show s.params.em = true from hem)]
  exact hm

end Faest
