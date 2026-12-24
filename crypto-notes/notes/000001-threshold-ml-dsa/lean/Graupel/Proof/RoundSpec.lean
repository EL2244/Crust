import Graupel.Proof.FloodHopSpec
open Graupel.Proof.Flood
noncomputable section
namespace Graupel.Proof.Round
open Classical Finset Common Real
open Graupel.Proof.Flood (Div eps three ratio fold)
open Graupel (coined)
open Common.Hop (val)
open scoped ENNReal

def ideal (s : ℝ) (k : ℕ) (c : ℝ) : PMF (ℤ × ℤ) := coined (roundCoin k) fun e => gauss s (c + e / 2 ^ k)
def Shape : Prop := ∀ k : ℕ,
  (∀ e : ℤ, roundCoin k e = if -(2 ^ k / 2 : ℝ) < e ∧ (e : ℝ) ≤ 2 ^ k / 2 then (2 ^ k : ℝ≥0∞)⁻¹ else 0) ∧
  ∀ C d : ℤ, roundGrid k C d = ⌊((C : ℝ) + d + 2 ^ k / 2) / 2 ^ k⌋
def Modulo : Prop := ∀ (m : ℕ) (j : ℤ),
  (∀ (k : ℕ) (C d : ℤ), roundPair k (C + j * 2 ^ k * m) d = ((roundPair k C d).1, (roundPair k C d).2 + j * m)) ∧
  ∀ s c : ℝ, s ≠ 0 → (gauss s (c + j * m)).map (fun y : ℤ => (y : ZMod m)) = (gauss s c).map fun y : ℤ => (y : ZMod m)

def most : NoiseDraw → ℝ | .wide => 7887.7 | .narrow => 1315.1 | .place => 4.251 | .two => 2.0018 | .blind => 1.0006 * 2 ^ 74
def within1 : NoiseDraw → ℝ | .wide => -97.94 | .narrow => -97.22 | .place => -98.08 | .two => -98 | .blind => -98.56
def within2 : NoiseDraw → ℝ | .wide => -96.59 | .narrow => -95.58 | .place => -96.81 | .two => -96.68 | .blind => -98.56
def Table : Prop := ∀ d : NoiseDraw, d.least ≤ NoiseDraw.deviation d ∧ NoiseDraw.deviation d ≤ most d ∧ ∀ (c : ℝ) (C : ℤ),
  (|C - 2 ^ NoiseDraw.bits d * c| ≤ 1 → Flood.Div 16384 (roundedDraw (NoiseDraw.noise d) (NoiseDraw.bits d) C) (ideal (NoiseDraw.deviation d) (NoiseDraw.bits d) c) (2 ^ within1 d)) ∧
  (|C - 2 ^ NoiseDraw.bits d * c| ≤ 2 → Flood.Div 16384 (roundedDraw (NoiseDraw.noise d) (NoiseDraw.bits d) C) (ideal (NoiseDraw.deviation d) (NoiseDraw.bits d) c) (2 ^ within2 d))
def Sizes : Prop := ∀ d : NoiseDraw, ∀ v ∈ (NoiseDraw.noise d).support, |(v : ℝ)| < 2 ^ (if d = .blind then 78.1 else 59.9 : ℝ)
def Met : Prop := tableSampler.Samp

def Mend : Prop := ∀ (d : NoiseDraw) (η N : ℕ) [NeZero N] (c : Fin η → ℝ) (C : Fin η → ℤ) (X x : ℝ),
  1 ≤ η → η ≤ 128 → 2 ^ 10 ≤ N → (∀ j, |C j - 2 ^ NoiseDraw.bits d * c j| ≤ 2) → ∑ j, c j = X + x →
  let sum := shownSum fun j => roundedDraw (NoiseDraw.noise d) (NoiseDraw.bits d) (C j)
  let coins := each η fun _ => roundCoin (NoiseDraw.bits d)
  let cost := three 16384 (2 ^ within2 d) (NoiseDraw.deviation d) x η
  Flood.Div 4096 sum (coined coins fun e => gauss (NoiseDraw.deviation d * √η) (X + ∑ j, (e j : ℝ) / 2 ^ NoiseDraw.bits d)) ((1 + 1 / 4096) * cost) ∧
  Flood.Div 4096 sum (coined coins fun e => idealSum N d (NoiseDraw.deviation d) η (X + ∑ j, (e j : ℝ) / 2 ^ NoiseDraw.bits d))
    ((1 + 1 / 4096) * (cost + ratio 16384 Flood.fold))
end Graupel.Proof.Round
