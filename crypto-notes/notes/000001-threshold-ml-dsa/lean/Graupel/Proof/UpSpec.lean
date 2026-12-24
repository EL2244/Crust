import Graupel.Statement.Reductions.Messages
noncomputable section
namespace Graupel.Proof.Up
open Classical Common Real
open Common (Gains Sends)
open Graupel.Proof.Sign (Engine Caps Output)
open Graupel.Proof.Commit (Parts eSeed eSeal twoSeeds twoSeals deep)
variable (C : Caps) {E : Engine}

def tests (M : ℕ) : ℕ := 128 * (M + 2) + 2
def own (M : ℕ) : ℕ := 2 ^ 10 * (M + 2)
def xa (E : Engine) (v : Gains) (x : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  v.hideX 1 (tests M + own M) (eSeed (seals C E)) + x 1 (tests M + own M)
def ea (E : Engine) (v : Gains) (e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  v.hideE 1 (tests M + own M) (eSeed (seals C E)) + twoSeeds (seals C E) +
    (max 0 (v.search 1 (tests M + own M) (eSeal (seals C E))) + twoSeals (seals C E) (tests M)) + e 1 (tests M + own M)

end Graupel.Proof.Up
