import Gyre.Party.Many.Proof.RuleGames
/-! # The place of a slot depends on slots of lower levels alone -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (level_pos mem_only level Tbl Fresh New only P₂ Hedged)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open scoped ENNReal
variable {p : Setup} {K : ℕ} {κ : Fixed} {g : Table} {wide : Bool} {ids : Fin p.N → Seed} {links : Fin K → Seed}

theorem mem_size {c : Committee} {i} (h : c.keys.length ≤ 128) (m : i ∈ c.all) : i ∈ upTo ((size c).val + 1) := by
  simp only [Committee.all, upTo, List.mem_range'_1, size, Fin.val_ofNat] at m ⊢; omega
theorem size_mem {c : Committee} {i} (h : 0 < c.keys.length) (m : i ∈ upTo ((size c).val + 1)) : i ∈ c.all := by
  simp only [Committee.all, upTo, List.mem_range'_1, size, Fin.val_ofNat] at m ⊢; omega
theorem place_level (x : Move p) (st : Drawn.State p) (gh : Ghost) (v : Seed) {d d' : Draw p} (j : Slot p.N)
    (h : ∀ i, level i < level j → d i = d' i) : place κ K g wide ids links x st gh v d j = place κ K g wide ids links x st gh v d' j := by
  have a (c : 1 < level j) : hsd d = hsd d' := by simp only [hsd, h (.hedgeSeed _) c]
  have b (c : 2 < level j) : hdg d = hdg d' ∧ d .session = d' .session := ⟨by simp only [hdg, h (.hedge _) c], h .session c⟩
  cases j
  case hedge u => cases x <;> simp only [place, a (by simp [level])]
  case sign y => cases x <;> simp only [place, (b (by simp [level])).1]
  case key l | coin l => cases x <;> simp only [place, (b (by simp [level])).2]
  all_goals cases x <;> simp only [place]
theorem at'_level (x : Move p) (u : St p K) {w w' : Fresh p} (j : Slot p.N) (e : w.1 = w'.1) (h : ∀ i, level i < level j → w.2 i = w'.2 i) :
    at' κ g wide ids links x u w j = at' κ g wide ids links x u w' j := by unfold at'; rw [e]; exact place_level x _ _ _ j h
theorem only_congr (L : ℕ) (x : Move p) (u : St p K) {w w' : Fresh p} (e : w.1 = w'.1) (h : ∀ i, level i < L → w.2 i = w'.2 i) :
    only L (at' κ g wide ids links x u w) = only L (at' κ g wide ids links x u w') := funext fun j => by
  unfold only; split
  · rename_i c; exact at'_level x u j e fun i hi => h i (c ▸ hi)
  · rfl
theorem pull_fst (L r x u) (w : Fresh p) : (pull κ g wide ids links L r x u w).1 = w.1 := rfl
theorem pull_off {L : ℕ} (r x u) (w : Fresh p) {j} (h : level j ≠ L) : (pull κ g wide ids links L r x u w).2 j = w.2 j := by
  simp only [pull, only, if_neg h, Option.elim]
theorem pullNew_fst (L r x u) (w : Fresh p) : (pullNew κ g wide ids links L r x u w).1 = w.1 := by unfold pullNew; split <;> rfl
theorem pullNew_off {L : ℕ} (r x u) (w : Fresh p) {j} (h : level j ≠ L) : (pullNew κ g wide ids links L r x u w).2 j = w.2 j := by
  unfold pullNew; split; exacts [pull_off r x u w h, rfl]
theorem above_fst (L r x u) (w : Fresh p) : (above κ g wide ids links L r x u w).1 = w.1 := by
  unfold above; dsimp only; split_ifs <;> rfl
theorem above_low {L : ℕ} (r x u) (w : Fresh p) {j} (h : level j ≤ L) : (above κ g wide ids links L r x u w).2 j = w.2 j := by
  have := (level_pos j).1
  unfold above; dsimp only
  split_ifs <;> (try omega) <;> (repeat rw [pull_off _ _ _ _ (by omega)]) <;> rfl
/-- The places of level `L` after the higher levels are read are those before. -/
theorem only_above (L : ℕ) (r x u) (w : Fresh p) :
    only L (at' κ g wide ids links x u (above κ g wide ids links L r x u w)) = only L (at' κ g wide ids links x u w) :=
  only_congr L x u (above_fst ..) fun _ h => above_low _ _ _ _ h.le
theorem only_pullNew (L : ℕ) (r x u) (w : Fresh p) :
    only L (at' κ g wide ids links x u (pullNew κ g wide ids links L r x u w)) = only L (at' κ g wide ids links x u w) :=
  only_congr L x u (pullNew_fst ..) fun _ h => pullNew_off _ _ _ _ h.ne
theorem pull_congr {L : ℕ} {r r' : Tbl} (x u) (w : Fresh p) (h : ∀ j, ∀ y ∈ only L (at' κ g wide ids links x u w) j, r y = r' y) :
    pull κ g wide ids links L r x u w = pull κ g wide ids links L r' x u w := Prod.ext rfl (funext fun j => by
  simp only [pull]
  cases e : only L (at' κ g wide ids links x u w) j with
  | none => rfl
  | some y => exact h j y e)
end Gyre.Party.Many.Seeds.Lifted
