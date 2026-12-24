import MoulinHelped.Witness.FastSigningOnBytes.Values
import MoulinHelped.Witness.NonzeroKeyFast.All
open Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign.Keyed
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Witness MoulinHelped.Witness.More
open MoulinHelped.Fast.Witness (afterW pickAt chOf muOf keeperKeep hubKeep bodyAt trueSum)

attribute [local irreducible] pickOffset least
variable (g : Oracles) (t : Task Tri) (p : ReadyBatch) (o : Sit → OutputShares) (ch : ℕ → Option Chal) (W X Y : Vals) (msg ρ : Bytes)
def flightAt (n : ℕ) (j : Sit) : Outgoing Tri OutputShares := match n with
  | 0 => sentW p.A [0] (p.on [0]) | 1 => sentGv t p.maskedKey ch [0] [0] W | 2 => sentAcc t j ch [0] X | _ => sentShut t j ch [0] X Y
def stepsAt (n : ℕ) (j : Sit) : Broadcast Tri → (Sit → Vals) → PostCommit Tri Unit := match n with
  | 0 => afterW t j p [0] (muOf g p msg) | 1 => fun r _ => shortAcc t j ch [0] r.sum
  | 2 => fun r _ => shortShut t j ch [0] X r.sum | _ => fun _ _ => .fail
def messageAt (n : ℕ) (j : Sit) : Message Tri := sentOf t (keeperKeep t p o) (flightAt t p ch W X Y n j) j
variable {g t p o ch W X Y msg}
theorem cut_sum (n : ℕ × ℕ) (v : Sit → Vals) : cut n (∑ j, cut n (v j)) = ∑ j, cut n (v j) := by
  funext k
  simp only [cut, Finset.sum_apply]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum] <;> split_ifs <;> simp
theorem true_eq (ks : t.signers = univ) (h : Sit) (n : ℕ) :
    trueSum t p o h (flightAt t p ch W X Y n) = ∑ j, (messageAt t p o ch W X Y n j).sum := by
  have e : hubKeep t p o = 0 := funext fun x => by
    simp [hubKeep, ks, show t.holders \ univ = ∅ from sdiff_eq_empty_iff_subset.2 (subset_univ _)]
  have z : ((flightAt t p ch W X Y n h).body 0).sum = 0 := by
    rcases n with _ | _ | _ | n
    exacts [(lin_sentW ..).map_zero, (lin_sentGv ..).map_zero, (lin_sentAcc ..).map_zero, by
      have l (τ) : lifted ((ch τ).getD 0) τ 0 = 0 := funext fun k => by
        simp only [lifted, ofP, Moulin.Engine.nth, Pi.zero_apply, Prod.snd_zero, show (fun _ : Fin (5 * 256) => (0 : Fq)) = 0 from rfl, Chain.scale_right]
        split_ifs <;> simp
      funext k
      simp [flightAt, sentShut, briefSent, cut, byTry_one, fieldShut_eq, l, Fast.Witness.shutter_zero]]
  rw [trueSum, e, z, add_zero, ks]
  exact sum_congr rfl fun j _ => by simp only [messageAt, sentOf, add_zero, bodyAt]
theorem sumOf_eq (ks : t.signers = univ) {n : ℕ} (u : n < 3) :
    sumOf (bf t n) (messageAt t p o ch W X Y n) = ∑ j, (messageAt t p o ch W X Y n j).sum := by
  have e (m : ℕ × ℕ) (h : sumOf (bf t n) (messageAt t p o ch W X Y n) = cut m (∑ j, (messageAt t p o ch W X Y n j).sum)) (v : Sit → Vals)
      (c : ∀ j, (messageAt t p o ch W X Y n j).sum = cut m (v j)) : sumOf (bf t n) (messageAt t p o ch W X Y n) = ∑ j, (messageAt t p o ch W X Y n j).sum := by
    rw [h, sum_congr rfl fun j _ => c j, cut_sum]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact e (0 * 1, 1536 * 1) (by simp [sumOf, bf, fastRounds, ks, Form.span, span]) _ fun _ => rfl
  · exact e (1 * 1, 8 * 1) (by simp [sumOf, bf, fastRounds, ks, Form.span, span]) _ fun _ => rfl
  · exact e (4 * 1, 8 * #t.signers * 1) (by simp [sumOf, bf, fastRounds, ks, Form.span, span]) _ fun _ => rfl
def briefAt (M : Vals) {c : Chal} (hc : ch = fun τ => if τ = 0 then some c else none)
    (hW : sumOf (bf t 0) (messageAt t p o ch W X Y 0) = W) (hX : sumOf (bf t 1) (messageAt t p o ch W X Y 1) = X)
    (hY : sumOf (bf t 2) (messageAt t p o ch W X Y 2) = Y) (pick : chOf (pickAt g t.row p.A (muOf g p msg) (tildes p [0] W)) = ch)
    (own : ∀ j k, ownAt t j [0] k → (Y k).2 + (bodyAt t p o (fun i => sentAcc t i ch [0] X) j k).2 = 0) : Bv g t (keeperKeep t p o) where
  f := flightAt t p ch W X Y
  k := stepsAt g t p ch X msg
  B := messageAt t p o ch W X Y
  r := sealedOf t M ch ρ (messageAt t p o ch W X Y)
  c₀ := ch
  body _ _ := rfl
  next n u j s c a hc' := by
    have live : [0].filter (ch · ≠ none) = [0] := List.filter_cons_of_pos (by simp [hc])
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · show fixed _ (State.fastSettle _ _ _ (shortGv t j p [0] _ (sumOf (bf t 0) _)) s) = _
      rw [hW]
      unfold shortGv
      rw [bare_picks s c a hc']
      show fixed _ (State.fastSettle _ _ _ (let c := chOf (pickAt g t.row p.A (muOf g p msg) (tildes p [0] W))
        if [0].filter (c · ≠ none) ≠ [] then PartySteps.send (sentGv t p.maskedKey c [0] ([0].filter (c · ≠ none)) W)
          fun r _ => shortAcc t j c ([0].filter (c · ≠ none)) r.sum else .fail) s) = _
      rw [pick]; dsimp only; rw [live, if_pos (by simp)]; rfl
    · show fixed _ (State.fastSettle _ _ _ (shortAcc t j ch [0] (sumOf (bf t 1) _)) s) = _
      rw [hX]; rfl
    · show fixed _ (State.fastSettle _ _ _ (shortShut t j ch [0] _ (sumOf (bf t 2) _)) s) = _
      rw [hY]; rfl
  holds n u j := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    exacts [trivial, trivial, fun k h => by rw [add_zero]; exact own j k h]
  gv n u j := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact (if_neg (by decide)).mpr nofun
    · refine (if_pos rfl).mpr ⟨rfl, ?_⟩
      rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simp [hc]), List.countP_eq_zero.2]
      intro τ m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp [hc]
    · exact (if_neg (by decide)).mpr nofun
    · exact (if_neg (by decide)).mpr nofun
  first j s a r' e := by
    have live : [0].filter (ch · ≠ none) = [0] := List.filter_cons_of_pos (by simp [hc])
    show fixed _ (State.peek _ _ _ (shortGv t j p [0] _ r'.sum)) = _
    rw [e.trans hW]
    unfold shortGv
    rw [peek_picks]
    show fixed _ (State.peek _ _ _ (let c := chOf (pickAt g t.row p.A (muOf g p msg) (tildes p [0] W))
      if [0].filter (c · ≠ none) ≠ [] then PartySteps.send (sentGv t p.maskedKey c [0] ([0].filter (c · ≠ none)) W)
        fun r _ => shortAcc t j c ([0].filter (c · ≠ none)) r.sum else .fail)) = _
    rw [pick]; dsimp only; rw [live, if_pos (by simp)]; exact Hop.fixed_pure ..
end MoulinHelped.ByteMove.Run.Sign.Keyed
