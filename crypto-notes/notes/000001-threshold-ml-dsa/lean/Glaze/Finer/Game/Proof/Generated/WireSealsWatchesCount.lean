import Glaze.Finer.Game.Proof.Generated.WireSealsCostsStep
import Glaze.Finer.Game.Proof.Generated.WireSealsBase
-- A copy of `Glaze.Game.Proof.Generated.WireSealsWatchesCount` for cells of 11 bits and more signers.
/-! # How many digests of coins a move reads, and what it notes -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Watching
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Hybrid Hybrid.Count Costing Plant.Order
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr k : ℕ} {z : Stock π R₀}

def coinOra : Ora₅ Γ.ρ → ℕ | .coin .. => 1 | _ => 0
def coinHash : Hash₅ Γ → ℕ | .inr y => coinOra y | _ => 0
def coinCall : Hash₅ Γ ⊕ Ask₅ Γ → ℕ | .inl y => coinHash y | _ => 0
def coinOp : Op₅ Γ → ℕ | .ora y => coinOra y | .toss => 1 | _ => 0
def coinChan : Chan Γ → ℕ | .hash y => coinHash y | _ => 0
theorem operate_coins (i run x s) : Paid coinCall (operate₅ (Γ := Γ) test i run x s) (coinOp x) := by
  cases x with
  | ora | sign | check => exact map (one _ le_rfl)
  | toss => exact free (draw _) fun _ => map (one _ le_rfl)
  | deal => exact free (draw _) fun _ => free (spread_free fun _ => cond (one _ le_rfl) trivial) fun _ => trivial
  | digests =>
    exact free (spread_free fun _ => cond trivial (one _ le_rfl)) fun _ => cond (map (spread_free fun _ => elim trivial fun _ => one _ le_rfl)) trivial
  | commit =>
    exact free (spread_free fun _ => elim trivial fun _ => one _ le_rfl) fun _ =>
      free (spread_free fun _ => cond trivial (free (one _ le_rfl) fun _ => map (one _ le_rfl))) fun _ =>
      free (loop_free fun _ => one _ le_rfl) fun _ => free (draw _) fun _ => free (members_free fun _ => one _ le_rfl) fun _ =>
      free (draw _) fun _ => map (one _ le_rfl)
  | session => exact elim trivial fun _ => map (via (c := fun _ => 0) (fun | .inl _ => one _ le_rfl | .inr _ => one _ le_rfl) (zero _))
  | _ => trivial
theorem post_free (t b) : Paid coinOp (post (Γ := Γ) t b) 0 := free (one _ le_rfl) fun _ => trivial
theorem expand_free (t) : Paid coinOp (expand (Γ := Γ) t) 0 := free (one _ le_rfl) fun _ => free (one _ le_rfl) fun _ => trivial
theorem ideal_free (d : Desk π test) (c x) : Paid coinChan (d.ideal C c x) 0 := map (board_free ..)
theorem mixed_free (d : Desk π test) (v i l) : Paid coinChan (d.mixed v i l) 0 := elim trivial fun _ => map (one _ le_rfl)
theorem pads_free (d : Desk π test) (v i P) : Paid coinChan (d.pads C v i P) 0 :=
  spread_free fun _ => cond (free (mixed_free ..) fun _ => one _ le_rfl) trivial
theorem hosting_coins (i y) (d : Desk π test) : Paid coinChan (hosting C k z i y d) (coinCall y) := by
  rcases y with y | y
  · exact map (one _ le_rfl)
  cases y with
  | mask v l =>
    exact cond (free (mixed_free ..) fun _ => cond (ideal_free ..) (elim trivial fun _ => map (one _ le_rfl))) (cond (ideal_free ..) (map (one _ le_rfl)))
  | _ => exact ideal_free ..
section
variable (hN : Γ.ρ.N ≤ 25)
include hN
theorem advance_coins (i r es) : Paid coinOp (advance (Γ := Γ) True i r es) 25 := by
  have z {α} {p : Code₅ Γ α} (h : Paid coinOp p 0) : Paid coinOp p 25 := h.mono (Nat.zero_le _)
  refine free (loop_free fun _ => one _ le_rfl) fun ok => cond trivial ?_
  dsimp only
  split
  · exact z (free (one _ le_rfl) fun _ => trivial)
  · exact z (free (one _ le_rfl) fun _ => elim trivial fun _ => post_free ..)
  · exact z (cond (free (one _ le_rfl) fun _ => post_free ..) trivial)
  · exact rest (loop_le 25 1 hN le_rfl fun _ => one _ le_rfl) fun _ => cond (free (expand_free _) fun _ => free (one _ le_rfl) fun _ => post_free ..) trivial
  · exact z (post_free ..)
  · exact z (free (one _ le_rfl) fun _ => post_free ..)
  · exact z (free (loop_free fun _ => one _ le_rfl) fun _ => cond (free (expand_free _) fun _ => free (one _ le_rfl) fun _ =>
      cond (free (one _ le_rfl) fun _ => trivial) trivial) trivial)
  · trivial
theorem control_coins (i x r) : Paid coinOp (control₅ (Γ := Γ) True i x r) 25 := by
  have z {α} {p : Code₅ Γ α} (h : Paid coinOp p 0) : Paid coinOp p 25 := h.mono (Nat.zero_le _)
  rcases x with x | x
  · cases x with
    | keygen => exact rest (one _ (by simp [coinOp])) fun _ => post_free ..
    | sign => exact z (map (one _ le_rfl))
    | _ => trivial
  cases x with
  | next => exact elim trivial fun _ => advance_coins hN ..
  | «seal» => exact z (elim trivial fun _ => post_free ..)
  | last => exact z (elim trivial fun _ => free (loop_free fun _ => one _ le_rfl) fun _ => cond (free (one _ le_rfl) fun _ => trivial) trivial)
  | session => exact z (map (one _ le_rfl))
theorem play_coins (i run x) (d : Desk π test) : Paid coinChan (play C n Qr k z i run x d) 25 :=
  cond (map (serve (hosting_coins i) (map (serve (operate_coins i run) (control_coins hN ..) _)) _)) trivial
theorem acting_coins (i run x t) (d : Desk π test) : Paid coinChan (acting C n Qr k z i run x t d) 25 := by
  refine rest (play_coins hN ..) fun r => ?_
  dsimp only
  split
  exacts [free (shut _) fun _ => trivial, trivial, trivial, trivial]
theorem working_coins (i run x) (d : Desk π test) : Paid coinChan (working C n Qr k z i run x d) 50 := by
  have a (x t) (d : Desk π test) : Paid coinChan (acting C n Qr k z i run x t d) 50 := (acting_coins hN ..).mono (by omega)
  rcases x with x | x
  · cases x with
    | keygen => exact cond (free (loop_free fun _ => cond trivial (by split; exacts [trivial, map (shut _)])) fun _ => rest (a ..) fun _ => trivial) trivial
    | _ => exact a ..
  cases x with
  | session => exact a ..
  | last => exact elim (a ..) fun _ => cond (a ..) (a ..)
  | next =>
    refine elim trivial fun _ => cond ?_ (a ..)
    split
    · exact seq 25 25 le_rfl (play_coins hN ..) fun _ => free (pads_free ..) fun _ =>
        free (spread_free fun _ => cond trivial (cond trivial (cond (map (one _ le_rfl)) (draw _)))) fun _ => acting_coins hN ..
    split
    · exact free (pads_free ..) fun _ => free (spread_free fun _ => cond (one _ le_rfl) trivial) fun _ => a ..
    · exact a ..
end
/-- The price of a move. -/
def price (x : Move (scheme₆ π test)) : ℕ := 2 * x.isOracle.toNat + 2 ^ (Γ.ρ.N + 6) * (x matches .step .. | .ideal _ (.coins ..)).toNat
theorem price_step (i run x) : 64 ≤ price (.step i run x : Move (scheme₆ π test)) := by
  have := Nat.one_le_two_pow (n := Γ.ρ.N)
  simp only [price, Move.isOracle, pow_add, Bool.toNat_true, Bool.toNat_false]; omega
theorem desk_coins (hN : Γ.ρ.N ≤ 25) (x : Move (scheme₆ π test)) (d) : Paid coinChan (desk C n Qr k z x d) (price x) := by
  cases x with
  | oracle y =>
    rcases y with y | y
    · refine map (one _ (le_trans ?_ (one_le_two.trans (Nat.le_add_right ..))))
      rcases y with y | y
      · exact Nat.zero_le _
      · cases y <;> simp [coinChan, coinHash, coinOra]
    refine Paid.mono ?_ (Nat.zero_le _)
    cases y with
    | mask =>
      simp only [desk]
      refine cond (free (mixed_free ..) fun _ => ?_) (free trivial fun _ => ?_) <;> exact cond (ideal_free ..) (map (one (R := Chan.Ans) _ le_rfl))
    | _ => exact map (one _ le_rfl)
  | corrupt => trivial
  | ideal c x =>
    refine Paid.mono (cond ?_ trivial) (Nat.zero_le _)
    cases x with
    | coins => exact cond (map (ideal_free ..)) (map (listing_free ..))
    | _ => exact map (listing_free ..)
  | step i run x => exact cond (map ((working_coins hN ..).mono ((by omega : 50 ≤ 64).trans (price_step ..)))) trivial

/-! ## Digests and the flag -/
theorem working_still (i run x) (d : Desk π test) (h : ¬ x matches .inl (.keygen ..)) :
    Leaves (fun r => r.2.seen = d.seen ∧ r.2.clash = d.clash) (working C n Qr k z i run x d) := by
  have act (x t) (d' : Desk π test) (h : Calm d d') : Leaves (fun r => r.2.seen = d.seen ∧ r.2.clash = d.clash) (acting C n Qr k z i run x t d') :=
    lv_mono (acting_calm C n Qr k z i run x t d') fun _ c => ⟨(h.trans c).seen, (h.trans c).clash⟩
  unfold working; dsimp only; split
  · simp at h
  · exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · cases (d.view (i, run)).bind (·.2) with
    | none => exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    | some a => exact lv_ite (fun _ => act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩) fun _ => act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · cases d.view (i, run) with
    | none => exact ⟨rfl, rfl⟩
    | some t =>
      refine lv_ite (fun _ => ?_) fun _ => act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      split_ifs
      · exact lv_mono (dealing_calm C n Qr k z i run _ _) fun _ c => ⟨c.seen, c.clash⟩
      · exact lv_mono (reading_calm C n Qr k z i run _ _ _) fun _ c => ⟨c.seen, c.clash⟩
      · exact act _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem working_seen (i run x) (d : Desk π test) : Leaves (fun r => #r.2.seen ≤ #d.seen + 1) (working C n Qr k z i run x d) := by
  by_cases h : x matches .inl (.keygen ..)
  · rcases x with (_ | _ | _ | _ | _) | _ <;> simp only [reduceCtorEq, Bool.false_eq_true] at h
    refine lv_ite (fun _ => lv_seq _ fun e => lv_bind (acting_calm C n Qr k z i run _ _ _) fun r c => lv_pure ?_) fun _ => Nat.le_succ _
    dsimp only; split
    · exact (card_insert_le ..).trans (by rw [c.seen])
    · rw [c.seen]; exact Nat.le_succ _
  · exact lv_mono (working_still i run x d h) fun r e => by rw [e.1]; exact Nat.le_succ _
theorem desk_seen (x : Move (scheme₆ π test)) (d) : Leaves (fun r => #r.2.seen ≤ #d.seen + price x) (desk C n Qr k z x d) := by
  have same : #d.seen ≤ #d.seen + price x := Nat.le_add_right ..
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact lv_map (lv_all _ fun _ => same)
  · cases y <;> simp only [desk]
    · exact lv_map (lv_all _ fun _ => same)
    · exact lv_map (lv_all _ fun _ => same)
    · generalize (if _ ∈ C then _ else _ : Party Γ.ρ × Party Γ.ρ) = p
      split <;> refine lv_seq _ fun _ => ?_ <;> split <;>
        exact lv_map (lv_all _ fun _ => (card_insert_le ..).trans (Nat.add_le_add_left (one_le_two.trans (Nat.le_add_right ..)) _))
  · exact lv_ite (fun _ => lv_map (lv_mono (working_seen i run x d) fun _ h =>
      h.trans (Nat.add_le_add_left ((by omega : 1 ≤ 64).trans (price_step ..)) _))) fun _ => same
  · exact same
  · simp only [desk]
    refine lv_ite (fun _ => ?_) fun _ => same
    cases x <;> first | exact lv_map (lv_all _ fun _ => same) | skip
    exact lv_ite (fun _ => lv_map (lv_map (lv_all _ fun _ => same))) fun _ => lv_map (lv_all _ fun _ => same)
/-- Moves other than steps keep the log and the flag. -/
theorem desk_still (x : Move (scheme₆ π test)) (d) (h : ¬ x matches .step ..) :
    Leaves (fun r => r.2.log = d.log ∧ r.2.clash = d.clash) (desk C n Qr k z x d) := by
  have same : d.log = d.log ∧ d.clash = d.clash := ⟨rfl, rfl⟩
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact lv_map (lv_all _ fun _ => same)
  · cases y <;> simp only [desk]
    · exact lv_map (lv_all _ fun _ => same)
    · exact lv_map (lv_all _ fun _ => same)
    · generalize (if _ ∈ C then _ else _ : Party Γ.ρ × Party Γ.ρ) = p
      split <;> refine lv_seq _ fun _ => ?_ <;> split <;> exact lv_map (lv_all _ fun _ => same)
  · simp at h
  · exact same
  · simp only [desk]
    refine lv_ite (fun _ => ?_) fun _ => same
    cases x <;> first | exact lv_map (lv_all _ fun _ => same) | skip
    exact lv_ite (fun _ => lv_map (lv_map (lv_all _ fun _ => same))) fun _ => lv_map (lv_all _ fun _ => same)

end Glaze.Game.Generated.Seal.Watching
