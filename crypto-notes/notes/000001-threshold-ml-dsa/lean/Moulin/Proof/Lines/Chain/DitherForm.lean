import Moulin.Proof.Lines.Chain.DitherEval
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
open Shared.Gauss (Chal)
variable {κ κ' : Kernel} {W : Weight}

theorem Step.congr {V : Type} {a a' b b' : Ans V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = b x)
    (e' : ∀ x, (keys x.1.blocks).Nodup → a' x = b' x) (h : Step κ κ' W b b') : Step κ κ' W a a' := by
  intro F F' H t set k
  have run {κ : Kernel} {a b : Ans V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = b x) (F) :
      mean (fillT κ t) (fun u => mean (a (u, set)) F) = mean (fillT κ t) fun u => mean (b (u, set)) F := by
    rw [fillT, mean_map, mean_map]; exact mean_congr _ fun l hl => by rw [e _ (by rwa [keys_fill hl])]
  exact (run e F).trans_le ((h F F' H t set k).trans_eq (congrArg _ (run e' F').symm))
theorem step_form {C g pk} {a a' : (u : Use) → Ans u.Value} {blk blk' b1 b1' b2 b2' b3 b3'}
    (e : ∀ u x, (keys x.1.blocks).Nodup → a u x = form C g pk blk b1 b2 b3 u x)
    (e' : ∀ u x, (keys x.1.blocks).Nodup → a' u x = form C g pk blk' b1' b2' b3' u x)
    (h0 : ∀ no a, Step κ κ' W (onBlock C no (blk · a)) (onBlock C no (blk' · a)))
    (h1 : ∀ i m aw sh n, LocLe (κ i) (κ' i) (W n) (first1 C (muOf g pk m) (b1 m aw sh)) (first1 C (muOf g pk m) (b1' m aw sh)))
    (h2 : ∀ i c n, LocLe (κ i) (κ' i) (W n) (second c (b2 c)) (second c (b2' c)))
    (h3 : ∀ i n, LocLe (κ i) (κ' i) (W n) (third b3) (third b3')) (u : Use) : Step κ κ' W (a u) (a' u) := by
  cases u with
  | draw no => exact Step.congr (e _) (e' _) step_draw
  | block no x => exact Step.congr (e _) (e' _) (h0 no x)
  | commit no i m aw sh => exact step_try (e _) (e' _) (h1 i m aw sh)
  | test no i c => exact step_try (e _) (e' _) (h2 i c)
  | release no i => exact step_try (e _) (e' _) (h3 i)
def strip (τ : Attempt) : Attempt := { τ with gn := 0, gr := 0, y := 0 }
def stripped : Kernel := fun _ τ => PMF.pure (strip τ)
theorem keeps_stripped (i) : Keeps (stripped i) := fun _ _ h => (PMF.mem_support_pure_iff _ _).1 h ▸ rfl
theorem made_blank {p a τ} (h : τ ∈ (made p a).support) (i) : strip (τ i) = τ i ∧ (τ i).stage = .made := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨rfl, rfl⟩
end Moulin.Proof.Lines.Chain.Dither
