import Refine.Glaze.Proof.Game.Answer
/-! # Retire, Prove and Answer follow the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}
theorem retire_next (_ : Shaped O Γ ρ) (_ : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {b} (e : σ.step O Γ κ (.retire b) = some (y, σ')) : Next O Γ κ T i σ (.retire b) y σ' s :=
  Late.retire_next hg hm e
theorem prove_next (_ : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m seed} (e : σ.step O Γ κ (.prove m seed) = some (y, σ')) : Next O Γ κ T i σ (.prove m seed) y σ' s :=
  Late.prove_next hT hg hm e
theorem answer_next (_ : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m} (e : σ.step O Γ κ (.answer m) = some (y, σ')) : Next O Γ κ T i σ (.answer m) y σ' s :=
  Late.answer_next hT hg hm e

end Refine.Glaze.Play
