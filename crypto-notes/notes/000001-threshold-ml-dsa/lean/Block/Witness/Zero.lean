import Block.Proof.Core.AlgebraTry
import Block.Proof.Core.AlgebraKeying
import Block.Proof.Sharing
import Block.Statement.Scheme
import Block.Witness.Vanish
import Moulin.Witness.Test
import Common.Tools.GaussMass
/-! # The draws with all values 0 can occur -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Moulin MoulinUnaided Finset Classical
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

theorem mem_unif {α : Type} [Fintype α] [Nonempty α] (a : α) : a ∈ (unif α).support := PMF.mem_support_uniformOfFintype a
theorem mem_bind {α β : Type} {p : PMF α} {f : α → PMF β} {b : β} (a : α) (h : a ∈ p.support) (h' : b ∈ (f a).support) :
    b ∈ (p >>= f).support := (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_pure {α : Type} (a : α) : a ∈ (pure a : PMF α).support := (PMF.mem_support_pure_iff ..).2 rfl
theorem mem_map {α β : Type} {p : PMF α} {f : α → β} {b : β} (a : α) (h : a ∈ p.support) (e : f a = b) : b ∈ (f <$> p).support :=
  (PMF.mem_support_map_iff ..).2 ⟨a, h, e⟩
theorem mem_each {α : Type} {n : ℕ} {f : Fin n → PMF α} {v : Fin n → α} (h : ∀ i, v i ∈ (f i).support) : v ∈ (each n f).support := by
  induction n with
  | zero => exact Subsingleton.elim v Fin.elim0 ▸ mem_pure _
  | succ n ih => exact mem_bind _ (h 0) (mem_bind _ (ih fun i => h i.succ) (Fin.cons_self_tail v ▸ mem_pure _))
theorem zero_draw : (0 : ℤ) ∈ (Sampler.draw 13.2 155 16).support := by
  refine mem_map (fun _ => 255) (mem_unif _) ?_
  have x : ∑ i : Fin 16, ((255 : Fin 256) : ℕ) * 256 ^ i.val = 2 ^ 128 - 1 := by decide +kernel
  have c (k) (hk : k ∈ Icc 1 155) : ¬ (2 ^ 128 - 1) / 2 < Sampler.c 13.2 155 16 k := by
    have S : 0 ≤ ∑ j ∈ Icc 1 155, Sampler.r 13.2 j := sum_nonneg fun _ _ => (Real.exp_pos _).le
    have Z : 0 < Sampler.Z 13.2 155 := by unfold Sampler.Z; positivity
    have : (Sampler.c 13.2 155 16 k : ℝ) < 2 ^ 127 := by
      calc (Sampler.c 13.2 155 16 k : ℝ) ≤ ∑ j ∈ Icc 1 155, (Sampler.m 13.2 155 16 j : ℝ) := by
            rw [Sampler.c, Nat.cast_sum]
            exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (mem_Icc.1 hk).1) fun _ _ _ => Nat.cast_nonneg _
        _ ≤ ∑ j ∈ Icc 1 155, 256 ^ 16 * Sampler.r 13.2 j / Sampler.Z 13.2 155 := sum_le_sum fun j _ =>
            Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) Z.le)
        _ < 2 ^ 127 := by
            rw [← sum_div, ← mul_sum, div_lt_iff₀ Z, Sampler.Z]; nlinarith
    have : Sampler.c 13.2 155 16 k < 2 ^ 127 := by exact_mod_cast this
    omega
  simp only [x, filter_false_of_mem c, card_empty, Nat.cast_zero, neg_zero, ite_self]
theorem zero_wide (d : ℕ × ℕ) : (0 : ℤ) ∈ (Sampler.wide d).support := by
  have (ws : List ℕ) (acc : PMF ℤ) (h : 0 ∈ acc.support) : (0 : ℤ) ∈ (ws.foldl (fun acc (k : ℕ) => do
      let v ← acc; let x ← Sampler.draw 13.2 155 16; pure (v + k * x)) acc).support := by
    induction ws generalizing acc with
    | nil => exact h
    | cons k ws ih => exact ih _ (mem_bind 0 h (mem_bind 0 zero_draw ((PMF.mem_support_pure_iff ..).2 (by simp))))
  exact this _ _ (mem_pure 0)
theorem zero_dither (d₁ d₂) : (0 : Pair) ∈ (dither d₁ d₂).support :=
  mem_bind 0 (mem_each fun _ => zero_wide _) (mem_bind 0 (mem_each fun _ => zero_wide _) (mem_pure _))
theorem zero_key : (0 : Pair) ∈ Stock.key.support :=
  mem_bind 0 (mem_map (fun _ => 4) (mem_unif _) rfl) (mem_bind 0 (mem_map (fun _ => 4) (mem_unif _) rfl) (mem_pure _))
theorem zero_extra : (0 : Extra) ∈ Extra.law.support :=
  mem_bind 0 (mem_unif _) (mem_bind 0 (mem_each fun _ => mem_each fun _ => zero_dither _ _) (mem_pure _))
theorem keyVec_zero : keyVec 0 = 0 := funext fun g => by
  have : keyValues 0 = 0 := funext fun i => by
    simp [keyValues, gammaOf, paired, elt, Poly.mul]
  rw [keyVec, this, group_zero]; rfl
def keying0 : Keying := ⟨0, 0, 0, 0, 0, 0⟩
theorem zero_keying : keying0 ∈ (Keying.law (authOf 0 <$> unif F)).support := by
  have w : wideWidth ≠ 0 := by
    refine (mul_pos (by norm_num) (Real.sqrt_pos.2 ?_)).ne'
    simp [Sampler.weights, List.range', Sampler.w]; positivity
  refine mem_bind 0 (mem_unif _) (mem_bind 0 (mem_map 0 (mem_unif _) ?_) (mem_bind 0 (mem_each fun _ => Gauss.mem_support_gauss w _ _)
    (mem_bind 0 (mem_each fun _ => Gauss.mem_support_gauss w _ _) (mem_pure _))))
  simp [authOf, keyVec_zero]
def batch0 : Batch := ⟨0, 0, fun _ => ⟨0, noise default, 0, 0, 0, 0⟩⟩
theorem zero_batch {k : kit.Pub} (h : Vanishes k) : batch0 ∈ (Batch.law k).support := by
  obtain ⟨β, h⟩ := h
  refine mem_bind (β, fun _ => (default, 0)) (mem_unif _) (mem_bind 0 (mem_each fun _ => zero_dither _ _) (mem_bind 0 (mem_unif _) ?_))
  simp only [h]; exact mem_pure _

/-! ## Two parties, of which party 1 is corrupt, and what party 0 gets if all named values are 0 -/
def bad (i : ℕ) : Prop := i = 1
def com : Committee τ := ⟨2, {0, 1}, 0⟩
def named0 : Named := ⟨0, 0, 0, 0, 0, 0, 0⟩
def key0 : Key := keyOf 0 0
abbrev gen : Task := .keygen com
/-- The attempt and the coin of a path. -/
class Path where (a : Slot) (k : kit.Pub)
abbrev bat [Path] : Task := .batch 0 ⟨key0, com⟩ {0, 1} Path.k
theorem fit : Fit bad com := by
  refine ⟨le_rfl, show 2 ≤ #({0, 1} : Finset ℕ) by decide, show #({0, 1} : Finset ℕ) ≤ 128 by decide, ?_⟩
  rw [show com.parties.filter bad = {1} by ext; simp [com, bad]; omega]; exact Nat.one_lt_two
theorem honest_eq : Channels.honest bad {0, 1} = {0} := by
  unfold Channels.honest; ext x; rw [@mem_filter _ _ (_)]; simp [bad]; omega
theorem lead_eq {t : Task} (h : t.S = {0, 1}) : t.lead bad = 0 := Nat.sInf_eq_zero.2 (.inl (by simp [h, bad]))
def got0 : Fetched := ⟨keying0.total 0, 0, 0, 0, 0, 0, 0⟩
def got1 : Fetched := ⟨0, batch0.total row, 0, 0, 0, 0, 0⟩
theorem deliver0 : deliver bad gen named0 ⟨keying0.total 0, 0, keying0.wide, 0⟩ 0 0 = got0 := by
  have z : ((modq 0, fun _ => ((0 : ℤ) : Fq)) : Wide Fq) = 0 :=
    Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero)
  have m : (keying0.total 0).1 = 0 := rfl
  simp only [deliver, lead_eq (t := .keygen com) rfl, if_true, named0, got0, Pi.zero_apply, sum_const_zero, sub_zero, Prod.snd_zero,
    Prod.fst_zero, ite_self, gen, Task.receivers, Option.elim, m, show keying0.wide = 0 from rfl, z, sharing, smul_zero, add_zero, Prod.mk_zero_zero]
theorem deliver1 [Path] : deliver bad bat named0 ⟨0, batch0.total row, 0, fun a => (batch0.tries a).e⟩ 0 0 = got1 := by
  simp only [deliver, lead_eq (t := bat) rfl, if_true, named0, got1, Pi.zero_apply, sum_const_zero, sub_zero, Prod.snd_zero,
    Prod.fst_zero, ite_self]
  rfl
theorem lift_zero (Λ : ℕ) : lift Λ 0 0 = 0 := by
  rw [lift, mul_zero, ZMod.val_zero]; norm_num [roundDiv]
theorem phase_zero : phase 0 = 0 := funext fun _ => by simp [phase, q]
theorem lifted_zero (first a) : got1.lifted first a = 0 := by
  have : got1.nonce first a = 0 := by
    simp only [Fetched.nonce, got1, Pi.zero_apply, ite_self, sub_zero, Prod.fst_zero, add_zero]
    exact Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero)
  rw [Fetched.lifted, this]; exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
theorem pub_zero (A) : pubDigits A 0 = 0 := by
  have e {n} (Λ) : liftVec (n := n) Λ 0 0 = 0 := funext fun _ => lift_zero _
  simp only [pubDigits, Prod.fst_zero, Prod.snd_zero, e, app_zero, add_zero, phase_zero]
theorem packed_zero (A) : packed A 0 = 0 := by
  simp only [packed, Prod.fst_zero, Prod.snd_zero, app_zero, add_zero, phase_zero]; funext i; simp [pack]
theorem unpack_zero : unpack 0 = 0 := funext fun _ => by simp [unpack]
theorem bits_zero : testBits 0 = (true, true) := by simp [testBits, paired, elt, Poly.mul, sides]
theorem image_zero : maskedImage 0 0 0 = 0 := funext fun _ => by simp [maskedImage, ringMul]
end Block.Witness
