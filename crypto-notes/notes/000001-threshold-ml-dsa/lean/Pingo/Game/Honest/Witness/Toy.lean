import Pingo.Statement.Stock
import Pingo.Game.Honest.Format
import Pingo.Game.Honest.Witness.Ball
import Pingo.Relation.Main
import Pingo.Squares.Main

/-! # Pingo, an honest run: a toy family

The family lies on the first row and steers by the rules of the specification. Its key is zero, each share is one vector `v`, each
rotation is the identity, and the private draws are constants. This file also fixes tapes and fair bits under which no signer
has a reason to refuse. -/
noncomputable section
namespace Pingo.Honest.Toy
open Classical Finset Function Common
open Pingo.Coin (Row rows shown)
open Relation (Leaf Shared Fits masks)

abbrev row : Row :=
  ⟨.ramp, 5, 5, 2, 3, 115000, 20250, 658, 107, 12, 398162, 396, 2612, 5376, 7374370726287385786, 14323120023788740558, 50⟩
theorem row_mem : row ∈ rows := List.mem_cons_self ..
abbrev strings : Twists := ⟨Unit, fun _ => 0, fun _ => .refl _ _, fun _ i t => if i = t then 2 ^ 24 else 0, fun _ => False⟩
def leaf : Leaf → ℤ | .dir t => if t = 0 then 8192 else 0 | .u => 2 ^ 32 - 1
abbrev draws : Pingo.Draws Unit :=
  ⟨Unit, pure (leaf, ()), fun _ _ _ _ _ => pure (0, ()), fun _ _ _ => pure (0, ()), fun _ => pure (40000 * 2 ^ 100)⟩
def part (v : Vec 5 Fq) : Part := ⟨v, 0, 0⟩
abbrev toy (v : Vec 5 Fq) : Family :=
  ⟨row, counting 5 (by norm_num), strings, draws, Unit, pure (0, (), fun _ _ => part v), .spec 3 20250⟩
/-- One block of one attempt on the empty message, where Combine takes `o` as the public vector. -/
def job (v o : Vec 5 Fq) : Job (toy v) := ⟨⟨(OrderIso.refl _).toOrderEmbedding, 1, 1⟩, (0 : Fin 5), 0, ([], []), fun _ _ => o⟩
variable {v o : Vec 5 Fq}

theorem near : Relation.Near Squares.close (strings.matrix ()) (strings.turn ()) := fun x => by
  have : (WithLp.toLp 2 fun i => ∑ t, ((if i = t then 2 ^ 24 else 0 : ℤ) : ℝ) / 2 ^ 24 * x t) = x := by
    ext i; simp [ite_div, ite_mul]; norm_num
  rw [this]; simp only [LinearIsometryEquiv.coe_refl, id, sub_self, norm_zero, Squares.close]; positivity
theorem strings_fit : strings.Fit := fun _ => ⟨by norm_num, fun _ => near⟩
theorem job_fit {C : Finset (Party (toy v))} (h : #C < 5) : (job v o).Fit C :=
  ⟨⟨le_rfl, show 3 ≤ 5 by decide, (Relation.allTuned _ row_mem).deviation⟩, rfl, h, show 0 < 1 * 1 by decide,
    show 1 * 1 ≤ 2 ^ 16 by decide, show 0 < 256 by decide⟩

/-! ## The secrets -/
def base (sums : Fin 13 → ℤ) : Squares.Secrets := ⟨0, fun t => leaf (.dir t), leaf .u, 40000 * 2 ^ 100, 0, sums⟩
variable {sums : Fin 13 → ℤ} {c : Challenge} {s : Coin.Score}
theorem kc_zero (P : Relation.Public) : (base sums).kc P = 0 := funext fun k => by
  simp [Squares.Secrets.kc, base, Relation.spin, Relation.whole]
theorem base_honest : (base sums).Honest row (publicOf (Γ := toy v) c () (shown 0 (base sums).mask)) := by
  have e : (base sums).shell (publicOf (Γ := toy v) c () (shown 0 (base sums).mask)) = 0 :=
    show Scores.shell (Scores.rank (2 ^ 32 - 1) 0) = 0 by decide +kernel
  have r : (base sums).radius = 40000 := show ((40000 * 2 ^ 100 + 2 ^ 99) / 2 ^ 100 : ℤ) = 40000 by norm_num
  refine ⟨by simp [kc_zero], by simp [base, leaf], by simp [publicOf], ?_, rfl⟩
  rw [e, r]; decide
theorem base_passes : (base sums).Passes row (publicOf (Γ := toy v) c () s) := by
  have e : (base sums).slack = 131136 := by simp [Squares.Secrets.slack, base, leaf]
  have p : (base sums).product row (publicOf (Γ := toy v) c () s) = 0 := sum_eq_zero fun i _ => by
    by_cases h : i = 0
    · subst h
      rw [show (base sums).key row _ 0 = (base sums).kc _ 0 from Fin.snoc_castSucc (α := fun _ => ℤ) _ _ 0, kc_zero]; simp
    · simp [publicOf, base, leaf, h]
  refine ⟨by rw [e]; norm_num, by rw [e]; norm_num, ?_⟩
  rw [Squares.Secrets.gap, p]; simp [base]
theorem honest_draws (A : Mat) : Honest.Draws (Γ := toy v) A (part v) := by
  intro w c _ _ a ha y _ n hn ϱ hϱ sums
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hn
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hϱ
  exact base_honest
theorem job_deals : (job v (3 • v)).Deals := by
  intro d hd n
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hd
  refine ⟨?_, fun A j _ => honest_draws A⟩
  rw [sum_actives (Γ := toy v) (show 3 ≤ 5 by decide) (0 : Fin 5)]
  funext i; simp [part, job, modq]

/-! ## Tapes and fair bits -/
/-- Each piece of an integer mask is 1, and all other cells are zero. -/
def tapes {Γ : Family} : Tapes Γ := fun _ => fun
  | .piece _ => fun i => decide (i.val < 17) | .bit .. => false | .elem _ => 0 | .gate .. => 0 | .mask _ => 0
/-- The chain of each coin has two ones. -/
def fair : Fair (toy v) := fun _ _ _ => (default, fun i => decide (i.val < 2))
variable {L : Layout (toy v)} {j : Place (toy v)}
theorem piece_one {Γ : Family} {L : Layout Γ} (x : Masked Γ) : piecesAt tapes L x = fun _ => 1 := funext fun U => by
  have z (a k : ℕ) (h : 17 ≤ a) : Masks.number (Masks.fill fun i : Fin 256 => decide (i.val < 17)) a k = 0 :=
    sum_eq_zero fun i _ => by
      have : Masks.fill (fun i : Fin 256 => decide (i.val < 17)) (a + i) = false := by
        unfold Masks.fill; split_ifs
        · exact decide_eq_false (by simp; omega)
        · rfl
      simp [this]
  have n : Masks.ones (Masks.fill fun i : Fin 256 => decide (i.val < 17)) 0 32 = 17 := by decide +kernel
  show Masks.read _ (Masks.fill fun i : Fin 256 => decide (i.val < 17)) 0 = 1
  rw [Masks.read, n, z _ _ (by omega), z _ _ (by omega)]; simp
theorem mask_small {T f : ℕ} (h : T ≤ 17) (j : Fin T) : |value (without j fun _ : Sets T f => (1 : ℤ))| ≤ 2 ^ 17 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun U _ => ?_).trans ?_)
  · unfold without; split_ifs <;> simp
  · simp only [card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_one]
    exact_mod_cast (Nat.choose_le_two_pow T f).trans (Nat.pow_le_pow_right two_pos h)
theorem fits {m x : ℕ} {D r : ℤ} (hx : 44 ≤ x) (h : |D| ≤ 2 ^ (m + 4)) (h' : |r| ≤ 2 ^ 17) : Fits (m + x) (D + r) := by
  have e : (2 : ℤ) ^ (m + 4) * 2 ^ 39 ≤ 2 ^ (m + x - 1) := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  have p : (1 : ℤ) ≤ 2 ^ (m + 4) := one_le_pow₀ one_le_two
  rw [Fits]; rw [abs_le] at h h'; constructor <;> omega
theorem masks_at {Γ : Family} (T : Tapes Γ) (L : Layout Γ) (n : Name Γ) (j : Place Γ) : masks j (masksAt T L n j) =
    ⟨fun t => value (without j (piecesAt T L (.kappa n.pid (turnOf j n.b) n.i t))),
      fun e => value (without j (piecesAt T L (.leaf n.pid n.b n.i e))), fun e => value (without j (piecesAt T L (.later n.ct n.k n.i e))),
      fun l => value (without j fun U => ((bitsAt T L n.pid n.b n.k j l U).toNat : ℤ))⟩ := rfl
theorem masks_toy {Γ : Family} {L : Layout Γ} {j} (n : Name Γ) : masks j (masksAt tapes L n j) =
    let m := value (without j fun _ : Sets Γ.row.T Γ.row.f => (1 : ℤ)); ⟨fun _ => m, fun _ => m, fun _ => m, 0⟩ := by
  have z : (without j fun _ : Sets Γ.row.T Γ.row.f => (0 : ℤ)) = 0 := funext fun U => ite_self _
  have k (l) : (fun U => ((bitsAt tapes L n.pid n.b n.k j l U).toNat : ℤ)) = fun _ => 0 := rfl
  have s : value (0 : Sets Γ.row.T Γ.row.f → ℤ) = 0 := sum_const_zero
  simp only [masks_at, piece_one, k, z, s]; rfl
theorem lengths {ρ : Row} (hρ : 44 ≤ ρ.extra) {x : Shared ℤ} {m : ℤ} (h : ∀ e, |Squares.distance 0 x e| ≤ 2 ^ (e.size + 4))
    (k : ∀ t, |x.kappa t| ≤ 2 ^ 18) (hm : |m| ≤ 2 ^ 17) : (x.masked ⟨fun _ => m, fun _ => m, fun _ => m, 0⟩).Lengths ρ := by
  refine ⟨fun t => fits (m := 14) hρ (k t) hm, fun e => fits hρ (h (.inl e)) hm, fun e => fits hρ ?_ hm⟩
  have := h (.inr e)
  cases e <;> simpa [Squares.distance, Relation.Later.centre, Shared.entry, Relation.Entry.centre, Relation.Entry.size] using this
theorem base_lengths (n : Name (toy v)) : let P := publicOf (Γ := toy v) c () (shown 0 ((base 0).mask))
    (((base 0).filled row P).masked (masks j (masksAt tapes L n j))).Lengths row := by
  intro P
  rw [masks_toy]
  exact lengths (by decide) (Squares.sizes row P (base 0) _ 0 (Relation.allTuned _ row_mem) near base_honest
    (fun t => by simp only [base, leaf]; split_ifs <;> norm_num) (fun _ => .inl (rfl : (0 : ℤ) = 0)) base_passes).1.each (fun _ => show |(0 : ℤ)| ≤ _ by norm_num)
    (mask_small (show 5 ≤ 17 by decide) j)
theorem coin_window (pid : Dig) (b k : Serial) : row.InWindow ((row.coin (fair (v := v) pid b k) + 0 : ℤ) : Coin.Score) := by
  have n : Coin.ones (fun i : Fin 12 => decide (i.val < 2)) = 2 := by decide
  have d := (Coin.high.digit (default : Coin.DigitBits × Coin.DigitBits).2).2
  have d' := (Coin.low.digit (default : Coin.DigitBits × Coin.DigitBits).1).2
  have e : row.coin (fair (v := v) pid b k) = 512 + Coin.digits Coin.low Coin.high default := by
    simp only [Coin.Row.coin, Coin.coin, fair, n]; rfl
  rw [e, add_zero, Int.cast_natCast, Coin.Row.InWindow, ZMod.val_natCast, Coin.digits]
  dsimp only; omega
end Pingo.Honest.Toy
