import Refine.Glaze.Proof.Game.May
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

variable {G : Game} [Kit G]
/-- The party follows the call, and mirrors the next state. -/
def Next (O : Outside) (Γ : Setting) (κ : Key) (T : Table G) (i : Party G.ρ) (σ : Signer) (c : Call) (y : Except Abort Bytes)
    (σ' : Signer) (s : St G) : Prop := ∃ s', Follows O Γ κ T i σ c y σ' s s' ∧ Mirrors O Γ κ i σ' s'
variable {O : Outside} {Γ : Setting} {κ : Key} {T : Table G} {i : Party G.ρ}
/-- A refusal that keeps the pool needs no move. -/
theorem Next.stay {σ σ' c e s} (hm : Mirrors O Γ κ i σ s) (h : σ'.pool = σ.pool) : Next O Γ κ T i σ c (.error e) σ' s :=
  ⟨s, by unfold Follows; rw [if_pos (.inr ⟨rfl, h⟩)], hm.1, h ▸ hm.2⟩
/-- The key of the party stays if the public key, the part of the key and the pair keys do. -/
theorem Keyed.keep {s s' : St G} (k : Keyed O Γ κ i s) (h1 : s'.1.1 = s.1.1) (h2 : s'.1.2.2.key = s.1.2.2.key)
    (h3 : s'.1.2.2.pair = s.1.2.2.pair) : Keyed O Γ κ i s' :=
  ⟨k.sizes, k.window, h1 ▸ k.pk, h2 ▸ h3 ▸ k.key, h1 ▸ k.cells, k.fits, k.listed, h1 ▸ h2 ▸ k.lawful, k.plain⟩
theorem str_inj {n} {x y : Fin n → Fin 256} : str x = str y ↔ x = y := List.ofFn_inj
@[simp] theorem str_length {n} (x : Fin n → Fin 256) : (str x).length = n := List.length_ofFn
/-- Bytes of length n are a string of the game. -/
theorem exists_str {n} {b : Bytes} (h : b.length = n) : ∃ x : Fin n → Fin 256, str x = b := by
  subst h; exact ⟨b.get, List.ofFn_get b⟩
theorem field_val (x : Score) : (field x).val = x.val := ZMod.ringEquivCongr_val _ x

end Refine.Glaze.Play
