import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.StopAlgMoved
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Coin
open Classical Finset MoulinMajority Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Halt
variable {G : Setup} {t : Task G}
attribute [local irreducible] Check.instFintypeF4 instFintypeF8

theorem hidden_add {v : ℕ} {e e' : Vals} (he : Hidden t v e) (he' : Hidden t v e') : Hidden t v (e + e') := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases h : (e n).1 = 0
    · exact he'.1 n (by simpa [h] using hn)
    · exact he.1 n h
  · by_cases h : (e n).2 = 0
    · exact he'.2 n (by simpa [h] using hn)
    · exact he.2 n h

theorem Hidden.zero {v : ℕ} {e : Vals} (he : Hidden t v e) : Hidden t 0 e := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h := he.1 n hn
    have : 0 ≤ (if v = 1 then 8 else if v = 2 then 12 else 0) := Nat.zero_le _
    exact ⟨by simp; omega, h.2⟩
  · have h := he.2 n hn
    exact ⟨by decide, by decide, h.2.2⟩
theorem Hidden.one_of_two {e : Vals} (he : Hidden t 2 e) : Hidden t 1 e := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h := he.1 n hn
    simp only [OfNat.ofNat_ne_one, if_false, if_true] at h
    exact ⟨by simp only [if_true]; omega, h.2⟩
  · exact absurd rfl (he.2 n hn).2.1

theorem bad_moved (F : StopFacts) (ok : Ok t) {x : Bool → Party G → Vals} {γ : ℕ → Broadcast G} (hγ : Test t γ 3) {w : ℕ}
    {e : Vals} (he : Hidden t w e) :
    bad0 t (Halt.moved t x e) γ = bad0 t x γ ∧ Bad1 t (upTo t γ 1) (values t (Halt.moved t x e)) = Bad1 t (upTo t γ 1) (values t x) ∧
    Bad2 t (upTo t γ 2) (values t (Halt.moved t x e)) = Bad2 t (upTo t γ 2) (values t x) ∧ badQ t (Halt.moved t x e) = badQ t x := by
  have hS := F.shapes G t ok γ hγ
  have R := roots_congr (x := x) (x' := Halt.moved t x e) fun b j _ _ => err_moved ok b j
  have C := coinless_moved (x := x) ok he
  exact ⟨if_congr R.1 (C.bad (lists_of (y := upTo t γ 0) hS rfl rfl)).1 (by rw [R.2.1]),
    (C.bad (lists_of (y := upTo t γ 1) hS rfl rfl)).2.1, (C.bad (lists_of (y := upTo t γ 2) hS rfl rfl)).2.2, R.2.2⟩

theorem coinQ_shift (ok : Ok t) {x : Bool → Party G → Vals} {e : Vals} {u : Kq}
    (h : ∀ c : Fin 16, (e (2816 * t.candidates + 16 + c)).2 = coordsq u c) : coinQ t (Halt.moved t x e) = coinQ t x + u := by
  have a : (fun c : Fin 16 => (skip (0, 2816 * t.candidates + 16) (through G.point (core t true) (Halt.moved t x e true) 0) c).2) =
      (fun c : Fin 16 => (skip (0, 2816 * t.candidates + 16) (through G.point (core t true) (x true) 0) c).2) + coordsq u := by
    funext c
    simp only [skip, through_moved ok, zAt_zero, one_smul, Pi.add_apply, Prod.snd_add, h]
  simp only [coinQ, wide]
  rw [a, map_add, coordsq.symm_apply_apply]

theorem avoid {α : Type} [Fintype α] (S : Finset α) (h : #S < Fintype.card α) : ∃ a, a ∉ S := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  have := card_le_card (fun a _ => hne a : (univ : Finset α) ⊆ S)
  rw [card_univ] at this
  omega
end MoulinMajority.Packed.CoordinatorWitness.Coin
