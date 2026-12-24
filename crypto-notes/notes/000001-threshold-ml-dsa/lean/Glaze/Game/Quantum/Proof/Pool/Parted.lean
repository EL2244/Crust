import Glaze.Game.Quantum.Proof.Pool.PartedEarly
import Glaze.Game.Quantum.Proof.Pool.PartedLate
/-! # Points under a seed have cells of their own, and fresh values rarely clash -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Common.Hop (Keyed.Call Keyed.Cell Keyed.Call.Reply Keyed.Cell.Ans Keyed.Cell.law)
open Finset hiding image
open Hybrid (PadOp Rest)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr m : ℕ}

theorem card_key : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
/-- Two places of the table of keys hold one key with chance 2⁻²⁵⁶. -/
theorem equal_keys {x y : Party Γ.ρ × Party Γ.ρ} (ne : x ≠ y) :
    Common.mean (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) (fun K => ind (K x.1 x.2 = K y.1 y.2)) ≤ 1 / 2 ^ 256 := by
  let shift (a : B32) : Party Γ.ρ → Party Γ.ρ → B32 := fun i l => if (i, l) = x then a else 0
  have moved (a : B32) : Common.mean (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) (fun K => ind (K x.1 x.2 = K y.1 y.2)) =
      Common.mean (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) fun K => ind (a ∈ ({K y.1 y.2 - K x.1 x.2} : Set B32)) := by
    rw [← mean_unif_equiv (Equiv.addRight (shift a))]
    refine congrArg _ (funext fun K => ind_congr ?_)
    simp only [Equiv.coe_addRight, Pi.add_apply, shift, if_true, if_neg ne.symm, add_zero, Set.mem_singleton_iff]
    exact ⟨fun e => by rw [← e]; abel, fun e => by rw [e]; abel⟩
  rw [← Common.mean_const (Common.unif B32) (Common.mean _ _), funext moved, Common.mean_comm]
  refine Common.mean_le _ fun K _ => (mean_unif_set _ 1 (by simp)).trans_eq ?_
  rw [card_key, Nat.cast_one]
theorem pairs_le (N : ℕ) : 2 * #{x : Fin N × Fin N | x.1 < x.2} ≤ N ^ 2 := by
  have e : #{x : Fin N × Fin N | x.2 < x.1} = #{x : Fin N × Fin N | x.1 < x.2} :=
    card_bij (fun x _ => x.swap) (by simp) (fun _ _ _ _ h => Prod.swap_injective h) fun x hx => ⟨x.swap, by simpa using hx, rfl⟩
  have := card_le_univ (({x : Fin N × Fin N | x.1 < x.2} : Finset _) ∪ ({x : Fin N × Fin N | x.2 < x.1} : Finset _))
  rw [card_union_of_disjoint (disjoint_filter.2 fun _ _ h => h.not_gt), e] at this
  simpa [two_mul, sq] using this
theorem lone_rare : Common.mean (setup Γ) (fun u => ind (¬ Lone C u.2.2)) ≤ (Γ.ρ.N ^ 4 : ℕ) / 2 ^ 257 := by
  let A : Finset ((Party Γ.ρ × Party Γ.ρ) × Party Γ.ρ × Party Γ.ρ) := (({x | x.1 < x.2} : Finset _) ×ˢ univ).filter fun y => y.1 ≠ y.2
  have size : 2 * #A ≤ Γ.ρ.N ^ 4 := by
    have := (card_filter_le (({x : Party Γ.ρ × Party Γ.ρ | x.1 < x.2} : Finset _) ×ˢ (univ : Finset (Party Γ.ρ × Party Γ.ρ))) fun y => y.1 ≠ y.2)
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin] at this
    have := pairs_le Γ.ρ.N
    calc 2 * #A ≤ 2 * #{x : Fin Γ.ρ.N × Fin Γ.ρ.N | x.1 < x.2} * (Γ.ρ.N * Γ.ρ.N) := by rw [mul_assoc]; gcongr
      _ ≤ Γ.ρ.N ^ 2 * (Γ.ρ.N * Γ.ρ.N) := by gcongr
      _ = _ := by ring
  simp only [setup, Common.mean_bind', Common.mean_pure']
  refine Common.mean_le _ fun _ _ => Common.mean_le _ fun _ _ => ?_
  refine (mean_ind_mono _ (E' := fun K => ∃ y ∈ A, K y.1.1 y.1.2 = K y.2.1 y.2.2) fun K _ h => ?_).trans ((mean_ind_exists_le ..).trans
    ((sum_le_sum fun y hy => equal_keys (mem_filter.1 hy).2).trans ?_))
  · simp only [Lone, not_forall] at h
    obtain ⟨i, l, i', l', lt, -, -, -, e, ne⟩ := h
    exact ⟨((i, l), i', l'), mem_filter.2 ⟨by simpa using lt, fun c => ne (by cases c; exact ⟨rfl, rfl⟩)⟩, e⟩
  · rw [sum_const, nsmul_eq_mul, mul_one_div, ← ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top, ← pow_succ']
    exact ENNReal.div_le_div_right (by exact_mod_cast size) _
theorem odds_le {Q σ : Type} {R : Q → Type} (D : Desk Γ V R) (b fin u 𝒜) (host : (x : Q) → σ → PMF (R x × σ)) (t) :
    D.odds C Qa Qs Qr b fin u 𝒜 host t ≤ 1 := mean_ind_le_one ..
theorem real_div (a k : ℕ) : ((a : ℝ≥0∞) / 2 ^ k).toReal = a / 2 ^ k := by simp [ENNReal.toReal_div]
theorem div_ne (a k : ℕ) : (a : ℝ≥0∞) / 2 ^ k ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
end Glaze.Game.Quantum.Pool.Seeds.Apart

namespace Glaze.Game.Quantum.Pool
open Common Classical Seeds Seeds.Apart
open scoped ENNReal
set_option exponentiation.threshold 600 in
theorem parted : Parted := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row _ cnt
  have big : (2 : ℝ) ^ 25 * (M + 1) ≤ poolReads h M := by unfold poolReads; push_cast; linarith [Nat.cast_nonneg (α := ℝ) h]
  have p6 : 0 ≤ deeply C n.Qa n.Qs Qr 6 ν 𝒜 := Env.pr_nonneg ..
  generalize hc : (poolReads h M : ℝ) = c at big ⊢
  have c0 : 0 ≤ c := le_trans (by positivity) big
  by_cases small : 2 ^ 10 * M ≤ 2 ^ 264
  swap
  · have m : (2 : ℝ) ^ 264 ≤ 2 ^ 10 * M := by exact_mod_cast (not_le.1 small).le
    have one : 1 ≤ c / 2 ^ 256 := by rw [one_le_div (by positivity)]; nlinarith
    refine (Real.sqrt_le_one.2 (Env.pr_le_one ..)).trans (le_add_of_le_of_nonneg (Real.one_le_sqrt.2 ?_) (by positivity))
    have : 0 ≤ (c + 2 * Qr) * (2 * Qr) / 2 ^ 512 := by positivity
    have : 0 ≤ (Γ.ρ.N : ℝ) ^ 4 / 2 ^ 257 := by positivity
    linarith
  obtain ⟨B, v, gains, vals, chance⟩ := Sides.caller (setup Γ) (laws ν)
    ((named C (2 * Qr)).whole C n.Qa n.Qs Qr (fun u => (opens C 5 u, 0)) verdict 𝒜) (o := asks)
    (Desk.Priced.whole (priced (fun y => by cases y; exacts [le_rfl, le_rfl, Bool.toNat_le _]) fun _ => rfl) row cnt _ _)
  have K := Hop.keys Dig (Fin (2 * Qr)) (Leg Γ) Leg.Ans (any (2 * Qr)) Leg.law (2 * Qr) B v
    (fun _ => (Finset.card_le_univ _).trans (Fintype.card_fin _).le) (by convert gains using 2 with x; cases x <;> rfl)
  have dig : (Fintype.card Dig : ℝ) = 2 ^ 512 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  simp only [early_eq, late_eq, chance, (vals 0 _).1, (vals 0 _).2.1, dig, Fintype.card_fin, hc] at K
  replace K : Near (Common.mean (setup Γ) fun u => (named C (2 * Qr)).odds C n.Qa n.Qs Qr (opens C 5 u, 0) verdict u 𝒜
      (Sides.boxed (laws ν) (cells Γ (2 * Qr)) early) (fun _ => none, (), fun _ => none)).toReal
    (Common.mean (setup Γ) fun u => (named C (2 * Qr)).odds C n.Qa n.Qs Qr (opens C 5 u, 0) verdict u 𝒜
      (Sides.boxed (laws ν) (cells Γ (2 * Qr)) late) (fun _ => none, [], fun _ => none)).toReal _ _ := K
  have fin {Q σ : Type} {R : Q → Type} (D : Seeds.Desk Γ V R) (b : Setup Γ → D.β) (fin) (host : (x : Q) → σ → PMF (R x × σ)) (t) :
      Common.mean (setup Γ) (fun u => D.odds C n.Qa n.Qs Qr (b u) fin u 𝒜 host t) ≠ ⊤ := mean_ne_top _ fun _ => odds_le _ _ _ _ _ _ _
  have l := ENNReal.toReal_mono (fin (named C (2 * Qr)) (fun u => (opens C 5 u, 0)) _ _ _)
    (Common.mean_mono (setup Γ) fun u _ => early_le (ν := ν) (C := C) (Qa := n.Qa) (Qs := n.Qs) (Qr := Qr) (m := 2 * Qr) row cnt u)
  have r := Common.mean_le_add_bad (setup Γ) (B := fun u => ¬ Lone C u.2.2) (fun _ => odds_le _ _ _ _ _ _ _) fun u _ lone =>
    late_le (ν := ν) (Qa := n.Qa) (Qs := n.Qs) (Qr := Qr) row cnt small (not_not.1 lone)
  rw [mean_add_const, add_assoc] at r
  have r' := toReal_le_add (fin (desk C 6) _ _ _ _) (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨div_ne _ _, div_ne _ _⟩, div_ne _ _⟩)
    (r.trans (add_le_add le_rfl (add_le_add le_rfl lone_rare)))
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨div_ne _ _, div_ne _ _⟩) (div_ne _ _), ENNReal.toReal_add (div_ne _ _) (div_ne _ _), real_div, real_div, real_div,
    ← deeply_eq] at r'
  rw [← deeply_eq] at l
  refine (Real.sqrt_le_sqrt l).trans (K.trans (add_le_add (Real.sqrt_le_sqrt ?_) (le_of_eq ?_)))
  · have a : ((2 ^ 10 * M : ℕ) : ℝ) / 2 ^ 248 ≤ c / 2 ^ 256 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have b : c * (((2 * Qr : ℕ) : ℝ) / 2 ^ 512) + ((2 * Qr : ℕ) : ℝ) ^ 2 / (2 * 2 ^ 512) + ((2 * Qr ^ 2 : ℕ) : ℝ) / 2 ^ 512 =
        (c + 2 * Qr) * (2 * Qr) / 2 ^ 512 := by push_cast; ring
    push_cast at r' a b ⊢
    linarith
  · push_cast; simp only [mul_div_assoc]

end Glaze.Game.Quantum.Pool
