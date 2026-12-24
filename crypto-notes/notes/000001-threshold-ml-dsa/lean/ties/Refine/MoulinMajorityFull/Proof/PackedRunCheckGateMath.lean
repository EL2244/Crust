import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.PackedProgCheckBase
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Model.PackedSteps
import Refine.MoulinMajorityFull.Proof.Game.CheckFit
import MoulinMajority.Proof.Packed.SizeForms
open Common MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Shared.Games Moulin.Proof MoulinMajority Finset
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G} {i : Party G}

theorem one_p {n : ℕ} {v w : Vals} (h : ∀ e < n, (v e).1 = (w e).1) : MoulinMajority.pack [(false, n)] v = MoulinMajority.pack [(false, n)] w := by
  simp only [MoulinMajority.pack, Bool.false_eq_true, if_false]
  rw [sum_congr rfl fun e m => by rw [h e (mem_range.1 m)]]
theorem one_q {n : ℕ} {v w : Vals} (h : ∀ e < n, (v e).2 = (w e).2) : MoulinMajority.pack [(true, n)] v = MoulinMajority.pack [(true, n)] w := by
  simp only [MoulinMajority.pack, if_true]
  rw [sum_congr rfl fun e m => by rw [h e (mem_range.1 m)]]
theorem pack_next (x v) (l : Form) : MoulinMajority.pack (x :: l) v = MoulinMajority.pack [x] v ++ MoulinMajority.pack l (skip (span x) v) := by simp [MoulinMajority.pack]
theorem fitSum_fst {n a b : ℕ} {r} {v w : Vals} (h : ∀ k < n + 8, (v k).1 = (w k).1) (e : ℕ) :
    (fitSum (n, a) r v e).1 = (fitSum (n, b) r w e).1 := by
  simp only [fitSum, narrow, wide, skip, Prod.fst_add]
  rw [sum_congr rfl fun k m => by rw [h k (by have := mem_range.1 m; omega)]]
  congr 4; funext c; exact h _ (by omega)
theorem fitSum_snd {n a b : ℕ} {r} {v w : Vals} (h : ∀ k < n + 16, (v k).2 = (w k).2) (e : ℕ) :
    (fitSum (a, n) r v e).2 = (fitSum (b, n) r w e).2 := by
  simp only [fitSum, narrow, wide, skip, Prod.snd_add]
  rw [sum_congr rfl fun k m => by rw [h k (by have := mem_range.1 m; omega)]]
  congr 4; funext c; exact h _ (by omega)
theorem order_at {F : ℕ} (h : 8 ≤ F) (g q : ℕ) (x : Vals) (k : ℕ) : (cat (F - 8, q) x (cat (g, 0) (skip (F - 8 + 8, 0) x) (skip (F - 8, q) x)) k).1 =
    (x (if k < F - 8 then k else if k < F - 8 + g then F + (k - (F - 8)) else F - 8 + (k - (F - 8 + g)))).1 := by
  by_cases a : k < F - 8
  · simp only [cat, if_pos a]
  by_cases c : k < F - 8 + g
  · simp only [cat, skip, if_neg a, if_pos c, if_pos (show k - (F - 8) < g by omega), show F - 8 + 8 = F by omega]
  · simp only [cat, skip, if_neg a, if_neg c, if_neg (show ¬ k - (F - 8) < g by omega), Nat.sub_sub]
theorem fit_p (b : Bool) (r) (o : PartyState G) (e : ℕ) : (fitOf t i r b o e).1 =
    (fitSum ((count t b).1 - 8 + givenCount t b, 0) r (fitIn t (vals t i o) b) e).1 := by
  have := Check.four_le_count t b
  refine fitSum_fst (fun k _ => ?_) e
  exact order_at this _ _ _ k
theorem fit_q (r) (o : PartyState G) {vq : ℕ → Fq} (hq : ∀ m < (count t true).2, vq m = (Packed.points t i o true m).2) (e : ℕ) :
    (fitOf t i r true o e).2 = (fitSum (0, (count t true).2 - 32) r (fun k => (0, vq k)) e).2 := by
  have : (count t true).2 = 2816 * t.candidates + 32 := rfl
  refine fitSum_snd (fun k u => ?_) e
  simp only [cat, skip, Nat.not_lt_zero, if_false, Nat.sub_zero]
  rw [hq k (by omega)]
  split_ifs
  · rfl
  · congr 2; omega
theorem quad_at (x : Vals) {e : ℕ} (h : e < 8) : coords (quad x 0) (.ofNat 8 (16 + e)) = (x e).1 := by
  have : coords (quad x 0) = fun c : Fin 8 => (x c).1 := by
    simp only [quad, wide, skip, Nat.zero_add]; exact coords.apply_symm_apply _
  rw [this]
  interval_cases e <;> rfl
theorem entry_bytes (k : Prop) [Decidable k] (a b a' b' c' : Kp) (F F' : Vals) :
    MoulinMajority.pack ([(false, 16), (false, 8)] ++ if k then [(false, 24), (false, 8), (true, 16)] else [])
      (cat (24, 0) (ofP (flatten (nth ![a, b, quad F 0]))) (if k then cat (24, 0) (ofP (flatten (nth ![a', b', c']))) F' else 0)) =
      MoulinMajority.pack [(false, 16)] (ofP (flatten (nth ![a, b]))) ++ MoulinMajority.pack [(false, 8)] F ++
        if k then MoulinMajority.pack [(false, 24)] (ofP (flatten (nth ![a', b', c']))) ++ MoulinMajority.pack [(false, 8)] F' ++ MoulinMajority.pack [(true, 16)] F' else [] := by
  rw [List.cons_append, List.cons_append, List.nil_append, pack_next, pack_next (false, 8), List.append_assoc]
  refine congrArg₂ _ (one_p fun e u => ?_) (congrArg₂ _ (one_p fun e u => ?_) ?_)
  · simp only [cat, if_pos (show e < 24 by omega)]
    generalize quad F 0 = z
    interval_cases e <;> rfl
  · rw [← quad_at F u]
    simp only [skip, span, cat, Bool.false_eq_true, if_false, if_pos (show 16 + e < 24 by omega)]
    generalize quad F 0 = z
    interval_cases e <;> rfl
  · split_ifs with k
    swap; · rfl
    rw [pack_next, pack_next (false, 8), List.append_assoc]
    refine congrArg₂ _ (one_p fun e u => ?_) (congrArg₂ _ (one_p fun e u => ?_) (one_q fun e u => ?_))
    · simp only [skip, span, cat, Bool.false_eq_true, if_false, if_neg (show ¬ 16 + (8 + e) < 24 by omega),
        show 16 + (8 + e) - 24 = e by omega, if_pos u]
    · simp only [skip, span, cat, Bool.false_eq_true, if_false, if_neg (show ¬ 16 + (8 + (24 + e)) < 24 by omega),
        show 16 + (8 + (24 + e)) - 24 = 24 + e by omega, if_neg (show ¬ 24 + e < 24 by omega), Nat.add_sub_cancel_left]
    · simp only [skip, span, cat, Bool.false_eq_true, if_false, Nat.not_lt_zero, Nat.zero_add, Nat.sub_zero]
theorem gate_bytes (y : Course) (o : PartyState G) {vq : ℕ → Fq} (hq : ∀ m < (count t true).2, vq m = (Packed.points t i o true m).2) :
    let v := vals t i o; let c := c₅ t y v (G.point i); let c' := c₅' t y v
    MoulinMajority.pack ([(false, 16), (false, 8)] ++ if i ∈ t.signers then [(false, 24), (false, 8), (true, 16)] else []) (gate t y i o) =
      MoulinMajority.pack [(false, 16)] (ofP (flatten (nth ![c.x 0, c.y 0]))) ++
        MoulinMajority.pack [(false, 8)] (fitSum ((count t false).1 - 8 + givenCount t false, 0) y.r₀ (fitIn t v false)) ++
        if i ∈ t.signers then MoulinMajority.pack [(false, 24)] (ofP (flatten (nth ![c'.x 0, c'.y 0, c'.z]))) ++
          MoulinMajority.pack [(false, 8)] (fitSum ((count t true).1 - 8 + givenCount t true, 0) y.r₀ (fitIn t v true)) ++
          MoulinMajority.pack [(true, 16)] (fitSum (0, (count t true).2 - 32) y.r₀ fun k => (0, vq k)) else [] := by
  intro v c c'
  rw [← one_p fun e _ => fit_p false y.r₀ o e, ← one_p fun e _ => fit_p true y.r₀ o e, ← one_q fun e _ => fit_q y.r₀ o hq e]
  exact entry_bytes _ _ _ _ _ _ _ _
theorem gate_cut (y : Course) (o : PartyState G) : cut (if i ∈ t.signers then (56, 16) else (24, 0)) (gate t y i o) = gate t y i o := by
  funext e
  by_cases k : i ∈ t.signers
  · simp only [cut, k, if_true]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with u <;> try rfl
    · simp only [gate, cat, k, if_true, if_neg (show ¬ e < 24 by omega), if_neg (show ¬ e - 24 < 24 by omega), fitOf, fitSum,
        narrow, nth, dif_neg (show ¬ e - 24 - 24 < 8 by omega)]
    · simp only [gate, cat, k, if_true, Nat.not_lt_zero, if_false, Nat.sub_zero, fitOf, fitSum, narrow, nth, dif_neg u]
  · simp only [cut, k, if_false, Nat.not_lt_zero]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · split_ifs with u
      · rfl
      · simp only [gate, cat, k, if_false, if_neg u]; rfl
    · simp only [gate, cat, k, if_false, Nat.not_lt_zero]; rfl
end Refine.MoulinMajorityFull.Packed
