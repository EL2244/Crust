import Rime.Counted.Proof.Library.Programs.TopLend
import Rime.Counted.Proof.Library.Programs.TopStub
import Rime.Counted.Proof.Library.SoundTermAll
import Rime.Counted.Proof.Plan
import Rime.Counted.Witness.Proof.Code
open Cost Rime.Counted.Library.Lending Rime.Counted.Witness
noncomputable section
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Prog gauss sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Signs Output)
open Cost.Data (code)
open Rime.Counted.Witness (b_size)
variable {x : Caps} {D : Val → PMF ℤ}

instance : _root_.Cost.Inj (Keys x.ρ x.W) := ⟨(apart x).1.1⟩
instance : ∀ z, _root_.Cost.Inj (Shake.Replies x.ρ x.W Bytes x.L z) := fun z => ⟨(apart x).1.2.2.1 z⟩
instance : _root_.Cost.Inj (Hash ⊕ Signed × Key) := inferInstance
instance : _root_.Cost.Inj (Option (Signed × Bytes)) := inferInstance
instance : _root_.Cost.Inj Use := inferInstance
instance : _root_.Cost.Inj Solution := inferInstance

theorem Hyps.met (h : Hyps x D) : Witness.Hyps x D := ⟨h.row, h.ok, h.short, h.fit, h.floor, h.samples, h.caps⟩
structure Afford (y : Prices) (φ : Fees) : Prop where
  (ψ : y.ψ + 814 ≤ φ.ψ) (μ : y.μ + 37894 ≤ φ.μ) (γ : y.γ + 2 ≤ φ.γ) (long : φ.β * φ.bit ≤ φ.long) (β : φ.β < 2 ^ 257)
def afford (y : Prices) (β call big cell bit op req : ℕ) : Fees :=
  ⟨β, y.ψ + 814, y.μ + 37894, y.γ + 2, call, big, cell, bit, β * bit, op, req⟩
theorem afford_ok (y : Prices) {β : ℕ} (h : β < 2 ^ 257) (call big cell bit op req : ℕ) :
    Afford y (afford y β call big cell bit op req) := ⟨le_rfl, le_rfl, le_rfl, le_rfl, h⟩
def dues (y : Prices) : Dues := ⟨y.κ₀, y.κ₁, y.κ₂⟩
variable {y : Prices} {φ : Fees}
theorem lends_of (h : Hyps x D) (a : Afford y φ) (i : ℕ) : Lends (library x D y i) x φ where
  below _ := ⟨rfl, rfl⟩
  bits _ := ⟨rfl, rfl⟩
  row := h.row
  fit := h.fit
  caps := h.caps
  long := ⟨a.long, a.β⟩
  xof _ := ⟨rfl, le_rfl⟩
  str _ := ⟨rfl, le_rfl⟩
  prf K p c l hp hc := by
    refine ev_lent (f := fun z : Key × ℕ × ℕ × Dig => x.W₀.prf z.1 z.2.1 z.2.2.1 z.2.2.2) (a := (K, p, c, l)) rfl ?_ ⟨rfl, (b_size _).le⟩
    have := size_num (b := 4) hp; have := size_num hc; have := b_size K; have := b_size l; have := a.ψ
    change (code (K, p, c, l)).size + y.ψ + 1 ≤ _
    simp only [size_two]; omega
  gen d := by
    refine ev_lent (f := x.k.gen) rfl ?_ ⟨rfl, ?_⟩
    · have := b_size d; have := a.μ
      change (code d).size + y.μ + 1 ≤ _; omega
    · rw [size_both, b_size, b_size]; norm_num
  valid e := by
    refine ev_lent (f := x.k.valid) rfl ?_ ⟨rfl, Small.out _⟩
    have := b_size e; have := a.μ
    change (code e).size + y.μ + 1 ≤ _; omega
  enc e m := by
    refine ev_lent (f := fun z : _ × _ => x.k.enc z.1 z.2) (a := (e, m)) rfl ?_ ⟨rfl, ?_⟩
    · have := b_size e; have := b_size m; have := a.μ
      change (code e).size + (code m).size + 1 + y.μ + 1 ≤ _; omega
    · rw [size_both, b_size, b_size]; norm_num
  dec d c := by
    refine ev_lent (f := fun z : _ × _ => x.k.dec z.1 z.2) (a := (d, c)) rfl ?_ ⟨rfl, (b_size _).le⟩
    have := b_size d; have := b_size c; have := a.μ
    change (code d).size + (code c).size + 1 + y.μ + 1 ≤ _; omega
theorem scheme_of (h : Hyps x D) (y : Prices) (i : ℕ) : Scheme (library x D y i) x (dues y) :=
  ⟨⟨h.ok, h.short⟩, ⟨rfl, fun _ => le_rfl⟩, ⟨rfl, fun _ => le_rfl⟩, ⟨rfl, fun _ => le_rfl⟩⟩
theorem gauss_of (h : Hyps x D) (a : Afford y φ) (i : ℕ) {δ : ENNReal} (e : x.ε ≤ δ) : Gauss (library x D y i) x δ φ where
  slack := by
    have := ENNReal.coe_le_coe.2 h.floor
    exact le_trans (by simpa [ENNReal.coe_inv] using this) e
  near Q R J two j u hu := by
    obtain ⟨h1, h2⟩ := h.samples two j u hu
    obtain ⟨hV, hD⟩ := (by decide : ∀ ρ ∈ Rime.rows, ρ.V ≤ 2 ^ 50 ∧ 1 ≤ ρ.L) _ h.row
    refine ⟨?_⟩
    change Sim _ _ _ (.draw _ .ret) (.draw ((D (code (two, j, u))).map code) _)
    refine Sim.nearBy 1 (fun s => (h2 s).trans (by simpa using add_le_add_right e _)) code fun z hz => .ret ⟨⟨rfl, ?_⟩, ?_⟩
    · have hV' : (x.ρ.V : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hV
      have hD' : (1 : ℝ) ≤ x.ρ.L := by exact_mod_cast hD
      have hj : ((j + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast j.isLt
      have m : |(u : ℝ) / (4 * x.ρ.L)| ≤ 2 ^ 38 := by
        have : |(u : ℝ)| ≤ 2 ^ 40 := by exact_mod_cast hu.le
        rw [abs_div, div_le_iff₀ (by positivity), abs_of_pos (show (0 : ℝ) < 4 * x.ρ.L by positivity)]
        linarith
      have s : √((j + 1 : ℕ) * if two then (x.ρ.V : ℝ) else 32 * x.ρ.V) ≤ 2 ^ 30 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have : (0 : ℝ) ≤ x.ρ.V := Nat.cast_nonneg _
        refine (mul_le_mul hj (show _ ≤ (2 : ℝ) ^ 55 by split_ifs <;> linarith) (by split_ifs <;> positivity) (by norm_num)).trans (by norm_num)
      have b : |(z : ℝ)| < 2 ^ 40 := by
        have := h1 z hz; have := abs_sub_abs_le_abs_sub (z : ℝ) (u / (4 * x.ρ.L)); linarith
      exact_mod_cast b
    · have := a.γ
      change y.γ + 1 + (0 + 1) ≤ _; omega
end Rime.Counted
