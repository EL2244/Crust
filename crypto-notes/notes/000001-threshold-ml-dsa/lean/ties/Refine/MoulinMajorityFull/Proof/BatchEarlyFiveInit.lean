import Refine.MoulinMajorityFull.Proof.BatchEarlyFiveStep
import Refine.MoulinMajorityFull.Proof.BatchEarlyFourBase
import Refine.MoulinMajorityFull.Proof.BatchEarlyThreeMeets
import Refine.MoulinMajorityFull.Proof.BatchRunGameDefs
import Refine.MoulinMajorityFull.Proof.KeyRunOnInit
import Refine.MoulinMajorityFull.Proof.KeyRunOnQ0
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup}

def fourModel (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (K : ℕ) (r : Broadcast G) : Prog :=
  ((afterTakes (startOf sz pts0 pt) (5632 * K)).land (landedSums sz.signs.val r)).testSquares

theorem fourModel_facts (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (K : ℕ) (r : Broadcast G) :
    let M := fourModel sz pts0 pt K r
    M.values = landedSums sz.signs.val r ∧
    M.claims = (List.range sz.signs.val).map (fun k => ⟨[(k, k)], none, false, none⟩) ∧
    M.landed = sz.signs.val ∧ M.count = sz.signs.val ∧
    M.taken false = sz.signs.val ∧ M.taken true = 5632 * K + 2816 ∧
    M.val = (startOf sz pts0 pt).val := by
  intro M
  have t1 : ∀ m : Prog, m.testSquares.values = m.values := fun m => (Key.ts_same m).1
  have t2 : ∀ m : Prog, m.testSquares.claims = m.claims := fun m => (Key.ts_same m).2.1
  have t3 : ∀ m : Prog, m.testSquares.landed = m.landed := fun m => (Key.ts_same m).2.2.1
  have t4 : ∀ m : Prog, m.testSquares.taken = m.taken := fun m => (Key.ts_same m).2.2.2.1
  have t5 : ∀ m : Prog, m.testSquares.val = m.val := fun m => (Key.ts_same m).2.2.2.2
  simp only [M, fourModel]
  unfold afterTakes startOf
  split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [t1, t2, t3, t4, t5, Prog.land, Prog.take, Prog.start, Prog.count, Function.update]

theorem fourModel_kept_getD (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (K : ℕ) (r : Broadcast G) (n : ℕ) :
    (fourModel sz pts0 pt K r).kept.getD n 0 =
      if (pts0.plain : alloc.vec.Vec field.Fp).val = [] then 0 else if n < sz.signs.val then (sqrtLow (r.sum n).1)⁻¹ else 0 := by
  have h0 : ∀ m : Prog, m.testSquares.kept = if m.follows then m.kept else
      (List.range m.signs).map fun n => (sqrtLow (m.values.getD n 0))⁻¹ := by
    intro m; unfold Prog.testSquares; split <;> rfl
  rw [fourModel, h0]
  unfold afterTakes startOf
  by_cases hp : (pts0.plain : alloc.vec.Vec field.Fp).val = []
  · simp [hp, Prog.land, Prog.take, Prog.start]
  · simp only [hp, if_false]
    simp only [Prog.land, Prog.take, Prog.start, Bool.false_eq_true, if_false, List.nil_append]
    by_cases hn : n < sz.signs.val
    · rw [if_pos hn, Key.getD_map_range _ _ _ hn, landedSums, Key.getD_map_range _ _ _ hn]
    · rw [if_neg hn, Key.getD_map_range_ge _ _ _ (by omega)]

theorem q0_eq_batch {S₀ : Finset (Party G)} {kr : KeyInfo} {K : ℕ} (_hK0 : 0 < K) {t : MoulinMajority.Task G} (htb : t = .batch S₀ kr K) {i : Party G}
    {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0 ∨ ((pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ ∀ n, (t.plan.points t i o false n).1 = 0))
    (r : Broadcast G) (hcut : ∀ n, t.plan.signs ≤ n → (r.sum n).1 = 0) :
    Key.q0 t i o r = batchingC t.row (Key.ptsG t i o true) ((fourModel sz pts0 (Key.ptsG t i o) K r).sign (Key.ptsG t i o))
      K (candidateOf t r) := by
  subst htb
  have hs : sz.signs.val = 62716 * K := hsz.1
  rw [show Key.ptsG (Task.batch S₀ kr K : MoulinMajority.Task G) i o true = rd' (Key.keptTw (Task.batch S₀ kr K) i o).p from by funext n; simp [Key.ptsG]]
  show batchingF _ _ _ _ _ = _
  rw [← batchingF_eq, batching_eq]
  refine congrArg (fun e => batchingC (Task.batch (G := G) S₀ kr K).row (rd' (Key.keptTw (Task.batch S₀ kr K) i o).p) e K
    (candidateOf (Task.batch S₀ kr K) r)) (funext fun n => ?_)
  rw [Prog.sign, fourModel_kept_getD]
  rcases hpts with hpts | ⟨hpl, hz⟩
  swap
  · rw [if_pos hpl, zero_mul]
    simp [Key.plainTw, Key.rd_tab, hz]
  obtain ⟨-, -, hp⟩ := hpts
  by_cases hd : i ∈ (Task.batch (G := G) S₀ kr K).dealers
  · rw [if_pos hd] at hp
    have hne : (pts0.plain : alloc.vec.Vec field.Fp).val ≠ [] := by
      intro e; rw [e] at hp; have h1 := hp.1.1; rw [List.length_nil] at h1; unfold Plan.count at h1; simp at h1
    rw [if_neg hne, hs]
    by_cases hn : n < 62716 * K
    · rw [if_pos hn]; rfl
    · rw [if_neg hn, hcut n (by simp [Task.plan]; omega), Key.root_zero, inv_zero, zero_mul, zero_mul]
  · rw [if_neg hd] at hp
    rw [if_pos hp, zero_mul]
    have : (Task.batch (G := G) S₀ kr K).plan.points (Task.batch S₀ kr K) i o false = 0 := by
      unfold Plan.points; rw [if_neg]; simpa [Task.holders] using hd
    simp [Key.plainTw, Key.rd_tab, this]

theorem batchingC_sends (r : Row) (kept e : ℕ → Fp) {K : ℕ} (hK : K % 4 = 0) (h0 : 0 < K) (live : ℕ → ℕ) :
    (batchingC r kept e K live).Flies := by
  have h := first_count r kept e hK h0 live
  cases hb : batchingC r kept e K live with
  | step c k => trivial
  | done b => rw [hb] at h; simp [Program.first] at h; omega
  | fail => rw [hb] at h; simp [Program.first] at h; omega

theorem eshows_shape (t : MoulinMajority.Task G) (i : Party G) (r3 : Broadcast G) (s : Outgoing G (PartyState G))
    (κ : Broadcast G → (Party G → Vals) → PreCommit G (Outputs Affine × List OpenedRelation × ℕ)) (h : Key.eshows t i r3 = .send s κ) :
    s.echo = ∅ ∧ s.lists = false ∧ s.spread = false ∧ s.step = .other ∧
      (∀ o', s.body o' = { (if t.attempts = 0 then {} else t.plan.audit t i o' r3) with sum := (s.body o').sum }) ∧
      ∀ r l, ShowRounds (κ r l) := by
  unfold Key.eshows at h
  cases hr : t.plan.program (fun n => (sqrtLow (r3.sum n).1)⁻¹ • cell false n) (candidateOf t r3) with
  | done b => rw [hr] at h; simp [Plan.openings] at h
  | fail => rw [hr] at h; simp [Plan.openings] at h
  | step c k =>
    rw [hr] at h
    simp only [Plan.openings, PartySteps.send.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, fun o' => rfl, fun r l => showRounds_shows t i _ _ _ _ _ _ fun _ => rfl⟩

theorem shows_init_batch {S₀ : Finset (Party G)} {kr : KeyInfo} {K : ℕ} {t : MoulinMajority.Task G} (htb : t = .batch S₀ kr K)
    (hK : K % 4 = 0 ∧ 0 < K ∧ K ≤ 32) {i : Party G} {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan)
    {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0 ∨ ((pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ ∀ n, (t.plan.points t i o false n).1 = 0))
    (r3 : Broadcast G) (hcut : ∀ n, t.plan.signs ≤ n → (r3.sum n).1 = 0) {M' : Prog} {made pq : ℕ → Ys → ℕ → Fp}
    (hst : ∀ ys, Prog.Steps (Key.ptsG t i o) ys (fourModel sz pts0 (Key.ptsG t i o) K r3) M'
      [batchingC t.row (Key.ptsG t i o true) ((fourModel sz pts0 (Key.ptsG t i o) K r3).sign (Key.ptsG t i o)) K (candidateOf t r3)]
      [stage5 t.row (Key.ptsG t i o true) ((fourModel sz pts0 (Key.ptsG t i o) K r3).sign (Key.ptsG t i o)) K (candidateOf t r3)
        (made · ys) (pq · ys)])
    (hg : M'.landed = (fourModel sz pts0 (Key.ptsG t i o) K r3).landed ∧
      M'.values = (fourModel sz pts0 (Key.ptsG t i o) K r3).values) :
    ∃ s κ4, Key.eshows t i r3 = .send s κ4 ∧
      (s.body o).sum = o.padded t i 4 M'.waiting (fun j => (M'.boarding (M'.path 0)).getD j 0) ∧
      ∀ r4 l4, ShowRounds (κ4 r4 l4) →
        ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (Key.plainTw t i o).p
          (Key.keptTw t i o).p
          (fun ys => stage5 t.row (Key.ptsG t i o true) ((fourModel sz pts0 (Key.ptsG t i o) K r3).sign (Key.ptsG t i o)) K
            (candidateOf t r3) (made · ys) (pq · ys))
          (κ4 r4 l4) (M'.land (landedSums M'.waiting r4)) 5 := by
  obtain ⟨hv, hcl, hld, hct, htf, htt, hval⟩ := fourModel_facts sz pts0 (Key.ptsG t i o) K r3
  have hsg : sz.signs.val = t.plan.signs := hsz.1
  have hfirst : t.plan.firstKeptMask = 5632 * K + 2816 := by subst htb; rfl
  refine shows_step_game t i o (Q := fun _ => batchingC t.row (Key.ptsG t i o true)
      ((fourModel sz pts0 (Key.ptsG t i o) K r3).sign (Key.ptsG t i o)) K (candidateOf t r3))
    (show Key.ptsG t i o false = rd' (Key.plainTw t i o).p from by funext n; simp [Key.ptsG])
    (show Key.ptsG t i o true = rd' (Key.keptTw t i o).p from by funext n; simp [Key.ptsG])
    (by rw [hv, hct]; simp [landedSums]) (by rw [hld, hct]) ?_ hst
    (fun _ => batchingC_sends _ _ _ hK.1 hK.2.1 _) hg
  intro v
  refine ⟨((Key.squaresSeen t r3).map (evalShown (t.plan.eval t i o))).toArray, ?_, ?_⟩
  · rw [htf, htt, hsg, ← hfirst, ← q0_eq_batch hK.2.1 htb hsz hpts r3 hcut]
    exact engine_agrees t i o (Key.plainTw t i o) (Key.keptTw t i o) (Key.plainTw_vals t i o) (Key.keptTw_vals t i o)
      (fun n => (sqrtLow (r3.sum n).1)⁻¹) (candidateOf t r3) (if · then t.plan.firstKeptMask else t.plan.signs) (Key.squaresSeen t r3) _ 4 _
      (by simp)
  · have hval' : ∀ ys k, k < t.plan.signs → (fourModel sz pts0 (Key.ptsG t i o) K r3).val ys k = (t.plan.points t i o false k).1 := by
      intro ys k hk
      rw [hval]
      exact start_val_batch htb hsz (hpts.imp id And.left) ys (by unfold sizesDealt; simp; omega)
    rw [List.toList_toArray, Prog.seen, hcl, hv]
    apply List.ext_getElem
    · simp [Key.squaresSeen, landedSums, hsg]
    · intro n h1 h2
      have hn : n < t.plan.signs := by simpa [Key.squaresSeen] using h1
      simp only [Key.squaresSeen, landedSums, List.getElem_map, List.getElem_zip, List.getElem_range, evalShown]
      simp [hval' _ n hn, Prog.added, Plan.eval, cell]
end Refine.MoulinMajorityFull.Batch
