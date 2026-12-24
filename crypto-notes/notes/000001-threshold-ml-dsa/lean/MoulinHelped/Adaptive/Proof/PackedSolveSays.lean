import MoulinHelped.Adaptive.Proof.PackedSolveCheck
import MoulinHelped.Adaptive.Proof.PackedSolveOuts
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawAgree
/-! # What a party of a packed batch lists, audits and keeps under the move -/
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Packed.Solve
open Classical Finset Shared.Games Moulin.Proof
open MoulinHelped.Adaptive.Packed.Redraw
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {total : OutputShares}

theorem kept_cut : cut (count t true) (solution t γ total true) = solution t γ total true := by
  have := top_true (t := t)
  have q : (count t true).2 = 2816 * t.candidates + t.macCount.2 + 32 := rfl
  rw [solution, if_pos rfl, ← cut_blinded, cut_cut]
  congr 2 <;> dsimp only <;> omega
theorem kept_mid {n : ℕ} (h : n < (count t true).1 - 8) :
    (solution t γ total true n).1 = (withCheck t (course t γ) (outMove t γ total) n).1 := blinded_fst _ _ _ h
theorem kept_low {n : ℕ} (h : n < top t true) : (solution t γ total true n).1 = (outMove t γ total n).1 :=
  (kept_mid (by have := top_true (t := t); omega)).trans (if_neg (by omega))
theorem kept_keys {n : ℕ} (h : n < t.macCount.1) : (solution t γ total true (mid t + n)).1 = (outMove t γ total (mid t + n)).1 :=
  (kept_mid (by have := top_true (t := t); omega)).trans (if_neg (by omega))
theorem kept_high {n : ℕ} (h : (count t true).1 ≤ n) : (solution t γ total true n).1 = 0 := by
  rw [← kept_cut]; exact if_neg (not_lt.2 h)
theorem kept_coin (hS : Sized t) {n : ℕ} (h : n < 32) : (solution t γ total true (top t true + n)).1 = 0 := by
  have k1 : 0 < (plan t).k1 := hS.check.2.1.1
  have := top_true (t := t)
  rw [kept_mid (by omega)]
  simp only [withCheck, flatten, checkMove, Nat.add_sub_cancel_left]
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero]; rfl
theorem kept_q {n : ℕ} (h : n < 2816 * t.candidates) : (solution t γ total true n).2 = (nonceMove t γ total n).2 := by
  rw [solution, if_pos rfl, blinded_snd _ _ _ (h.trans_le (Nat.le_add_right _ _))]
  simp only [withCheck, outMove, if_pos h]
theorem kept_qkeys {n : ℕ} (h : n < t.macCount.2) : (solution t γ total true (2816 * t.candidates + n)).2 = (total .macKeys n).2 := by
  rw [solution, if_pos rfl, blinded_snd _ _ _ (Nat.add_lt_add_left h _)]
  simp only [withCheck, outMove, if_neg (Nat.not_lt.2 (Nat.le_add_right _ n)), Nat.add_sub_cancel_left]
theorem kept_qcoin (n : ℕ) : (solution t γ total true (2816 * t.candidates + t.macCount.2 + 16 + n)).2 = 0 := by
  rw [solution, if_pos rfl, ← cut_blinded]; exact if_neg (by dsimp only; omega)
theorem kept_fit : fitSum ((count t true).1 - 8, (count t true).2 - 32) (course t γ).r₀ (solution t γ total true) = 0 := fit_blinded _ _ _

variable (t γ total) in
/-- The move as values of a run. -/
def asDealt : Dealt := fun b n => if b then (solution t γ total true n).1 else 0
variable {i : Party G} {o o' : PartyState G} {s : Twin} (hS : Sized t) (sh : Shaped t γ) (goes : Goes t γ 17)
  (plain : points t i o' false = points t i o false) (kept : points t i o' true = points t i o true + s • solution t γ total true)
include plain kept
theorem vals_move : vals t i o' = vals t i o + s.1 • (asDealt t γ total - 0) := by
  funext b n
  cases b <;> simp [vals, plain, kept, asDealt]
include hS
theorem coins_move : (∀ n, n + 8 ≤ 32 → ch t (vals t i o') true n = ch t (vals t i o) true n) ∧
    (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o' true))).2 =
      (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2 := by
  refine ⟨fun n hn => congrArg ofCoords (funext fun c => ?_), congrArg coordsq.symm (funext fun c => ?_)⟩
  · simp only [vals, kept, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_mul, add_assoc,
      kept_coin hS (n := n + c) (by omega), mul_zero, add_zero]
  · simp only [skip, kept, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_mul, kept_qcoin, mul_zero, add_zero]
include sh goes
theorem gate_move : gate t (course t γ) i o' = gate t (course t γ) i o := by
  have hL := lists sh
  have tt := top_true (t := t)
  have p : vals t i o' false = vals t i o false := by funext n; simp only [vals, plain]
  have fp : fitOf t i (course t γ).r₀ false o' = fitOf t i (course t γ).r₀ false o := by simp only [fitOf, plain]
  have fk : fitOf t i (course t γ).r₀ true o' = fitOf t i (course t γ).r₀ true o :=
    fitOf_move _ _ kept (by omega) (fun e he => by simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_mul, kept_high he, mul_zero])
      (by rw [← fitSumL_apply, map_smul, fitSumL_apply, kept_fit, smul_zero])
  have c := checksKept G t (course t γ) (outMove t γ total) (asDealt t γ total) hS hL (test_sixteen.1 (goes 16 (by omega))).2
    (fun n hn => kept_mid hn) fun n hn => kept_high hn
  have a := c₅'_affine t (course t γ)
  have c0 : (c₅' t (course t γ) (asDealt t γ total)).x 0 = (c₅' t (course t γ) 0).x 0 := congrFun c 0
  have c1 : (c₅' t (course t γ) (asDealt t γ total)).y 0 = (c₅' t (course t γ) 0).y 0 := congrFun c 1
  have c2 : (c₅' t (course t γ) (asDealt t γ total)).z = (c₅' t (course t γ) 0).z := congrFun c 2
  simp only [gate, c₅_congr hS hL (ahead_of_eq p).1 (ahead_of_eq p).2, fp, fk]
  rw [vals_move plain kept, (a.1 0).move, (a.2.1 0).move, a.2.2.move, c0, c1, c2]
  simp only [sub_self, smul_zero, add_zero]
theorem entry_move (n : ℕ) : ((sentAt t γ i n).body o').entry = ((sentAt t γ i n).body o).entry := by
  have c := coins_move hS plain kept
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · rw [sentAt_two]
  · simp only [sentAt_three]
  · rw [sentAt_show l l']
    dsimp only
    split_ifs
    · simp only [Plan.audit]
    · rfl
  · rw [sentAt_eleven]
  · simp only [sentAt_twelve, listSent, c.1 0 (by omega), c.1 8 (by omega), c.2]
  · simp only [sentAt_thirteen, sumSent]
  · simp only [sentAt_fourteen, listSent, c.1 16 (by omega)]
  · simp only [sentAt_fifteen, sumSent]
  · simp only [sentAt_sixteen, listSent, c.1 24 (by omega)]
  · simp only [sentAt_seventeen, listSent, gate_move hS sh goes plain kept]
  · rw [sentAt_lock l]
omit plain sh in
theorem audit_move (hp : t.slots ≠ 0) : ((sentAt t γ i 4).body o').toCoordinator = ((sentAt t γ i 4).body o).toCoordinator := by
  have h3 : Test t γ 3 := goes 3 (by omega)
  rw [sentAt_show le_rfl (by omega)]
  simp only [if_true, Plan.audit]
  refine congrArg (cut _) (funext fun g => sum_congr rfl fun n hn' => ?_)
  have lt : n / 2816 < ((γ 3).audited.sort (· ≤ ·)).length := by
    have := mem_range.1 (mem_filter.1 hn').1
    rw [length_sort, h3.1]; omega
  have mem : ((γ 3).audited.sort (· ≤ ·)).getD (n / 2816) 0 ∈ (γ 3).audited := by
    rw [List.getD_eq_getElem _ _ lt]; exact (mem_sort _).1 (List.getElem_mem lt)
  generalize ((γ 3).audited.sort (· ≤ ·)).getD (n / 2816) 0 = a at mem
  have ha : a < t.candidates := mem_range.1 (h3.2 mem)
  have g : n % 2816 < 2816 := Nat.mod_lt _ (by omega)
  have m : 2816 * a + n % 2816 < 2816 * t.candidates := by omega
  have e1 : (solution t γ total true (cxAt t (2816 * a + n % 2816))).1 = 0 := by
    rw [kept_low ((cx_lt hS m).2.trans_le rest_le_top), outMove_cx hS m, nonceMove_audited mem g]; rfl
  have e2 : (solution t γ total true (2816 * a + n % 2816)).2 = 0 := by rw [kept_q m, nonceMove_audited mem g]; rfl
  rw [cxAt] at e1
  simp only [Plan.cx_packed hp, nonceMask, kept, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
    Prod.snd_mul, e1, e2, mul_zero, add_zero]
theorem out_move (hR : ∀ z k, sizeP t γ z ≤ k → (total z k).1 = 0)
    (hR' : ∀ z k, ¬ (∃ τ, z = .nonce τ ∧ (coinOf t γ τ).isSome ∧ k < 2816) → ¬ (z = .macKeys ∧ k < t.macCount.2) → (total z k).2 = 0) :
    (ended t γ).out i o' = (ended t γ).out i o + s • total := by
  have h3 : Test t γ 3 := goes 3 (by omega)
  funext z k
  refine Prod.ext ?_ ?_
  · have c := (read_affine ((outs t γ).shared z k)).move (vals t i o) 0 (asDealt t γ total) s.1
    rw [← vals_move plain kept] at c
    simp only [read] at c
    rw [outs_move hS sh h3 hR (U := asDealt t γ total) (fun n hn => kept_low hn) (fun n hn => kept_keys hn) fun n hn => kept_high hn] at c
    have e (o : PartyState G) : ((ended t γ).out i o z k).1 = (outs t γ).shared z k (vals t i o) := rfl
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, smul_eq_mul, Prod.fst_mul, e] at c ⊢
    exact c
  by_cases h : ∃ τ, z = .nonce τ ∧ (coinOf t γ τ).isSome ∧ k < 2816
  · obtain ⟨τ, rfl, h⟩ := h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h.1
    have few := (coin_form hS sh hf).1
    have l := (Redraw.live_lt h3 few).1
    have := h.2
    simp only [ended, if_pos h, kept, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_mul]
    rw [kept_q (by omega), nonceMove_live h3 few h.2]
  by_cases h' : z = .macKeys ∧ k < t.macCount.2
  · obtain ⟨rfl, h'⟩ := h'
    simp only [ended, if_pos h', kept, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_mul]
    rw [kept_qkeys h']
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_mul, hR' z k h h', mul_zero, add_zero]
    cases z
    case nonce τ => simp only [ended, if_neg fun x => h ⟨τ, rfl, x⟩]
    case macKeys => simp only [ended, if_neg fun x => h' ⟨rfl, x⟩]
    all_goals simp only [ended]
end MoulinHelped.Adaptive.Packed.Solve
