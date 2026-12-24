import Refine.GlazeNamed.Proof.Game.May
import Refine.Glaze.Proof.Behind
import Refine.Glaze.Proof.Check
import Refine.Glaze.Proof.Pack
/-! # Shared facts for the join with the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

variable {G : Game}
variable {O : Outside} {Γ : Setting} {κ : Key} {i : Party G.ρ}
theorem str_inj {n} {x y : Fin n → Fin 256} : str x = str y ↔ x = y := List.ofFn_inj
@[simp] theorem str_length {n} (x : Fin n → Fin 256) : (str x).length = n := List.length_ofFn
/-- Bytes of length n are a string of the game. -/
theorem exists_str {n} {b : Bytes} (h : b.length = n) : ∃ x : Fin n → Fin 256, str x = b := by
  subst h; exact ⟨b.get, List.ofFn_get b⟩
theorem field_val (x : Score) : (field x).val = x.val := ZMod.ringEquivCongr_val _ x

end Refine.Glaze.Play
