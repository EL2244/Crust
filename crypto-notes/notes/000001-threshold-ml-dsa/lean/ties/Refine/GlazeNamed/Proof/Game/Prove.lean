import Refine.GlazeNamed.Proof.Game.Dry
import Refine.GlazeNamed.Proof.Game.Places
/-! # Lemmas for Prove -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

namespace Late
variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

theorem chal_list (c : Chal) : (chal c).toList = List.ofFn c := Vector.toList_ofFn
theorem inWindow {σ : Row} (K : Γ.level = σ.start ∧ Γ.window = Row.window) (S : Finset (Party G.ρ)) (os : Party G.ρ → Score) :
    InWindow Γ (across S fun j => field (os j)) ↔ σ.InWindow (∑ j ∈ S, os j) := by
  rw [InWindow, across_sum, ← map_sum, field_val, K.1, K.2]; rfl
theorem ofFn_at {α : Type} [Inhabited α] {n} (f : Fin n → α) (k : Fin n) : (List.ofFn f)[k.val]! = f k := by simp
theorem link_eq (x : Glaze.Game.Coin) (lam) : four (x.link lam) = (coin x).link (four lam) := by
  funext j; simp [four, coin, Coin.link, Glaze.Game.Coin.link]

end Late
end Refine.Glaze.Play
