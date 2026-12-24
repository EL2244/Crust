import LedgerRules.ChildJoinForm
/-! Scheduled formats, the slot's half: the number of reads may depend on the index. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe PrunedWindows
section
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} {two cv : Bool} {d m K : Nat}
theorem run_R (K') {vs} {s : Win W × Ch W} (r : Run o P (hQuad P two cv d m K) vs s) : Run o P (hQuad P two cv d m K') vs s := by
  revert s; intro (s : (hQuad P two cv d m K).S W) r
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact ih.snoc f e
variable (hP : P.Ok)
include hP
theorem runsQuad_app {hr tl} (f : Free o cv d P hr tl) : ∀ rs lv pv k, P.ok (runsQuad (val o) P cv d hr lv pv k rs) = true →
    P.ok (runsQuad (val o) P cv d hr lv pv k (rs ++ tl)) = true
  | [], _, _, _, _ => f ..
  | _ :: rs, _, _, _, h => have h := (runsQuad_cons o cv d hP ..).1 h; (runsQuad_cons o cv d hP ..).2 ⟨h.1, h.2.1, runsQuad_app f rs _ _ _ h.2.2⟩
/-- evidence at K reads is evidence at K + j reads; the new calls are those of one idle row -/
theorem padIdle {s x} {ps : Ps W} {rows} (j) (l : ps.length = P.C) (h : HistOk o P (hQuad P two cv d m K) s x ps rows) :
    let rows' := rows ++ .replicate j (idleQuad o d m)
    HistOk o P (hQuad P two cv d m (K + j)) s x ps rows' ∧
      rowsC o d (rows'.drop (m + P.C)) ⊆ rowsC o d (rows.drop (m + P.C)) ++ rowCQuad o d (idleQuad o d m) := by
  obtain ⟨sh, ok⟩ := h
  have n : m + P.C ≤ rows.length := by have := congrArg List.length sh; simp [hQuad] at this; omega
  refine ⟨⟨by rw [List.map_append, sh]; simp [hQuad, idleQuad, Row.shape], ?_⟩, fun c q => ?_⟩
  · simp only [hQuad] at ok ⊢
    rw [chkQuad, ok_appQ, Bool.and_eq_true, innerQuad_iff o cv d hP] at ok ⊢
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length n, List.drop_append_of_le_length (by omega)]
    have z : ∀ (a : Ps W) (b c : Rows W), a.length ≤ b.length → a.zip (b ++ c) = a.zip b := fun a => by
      induction a with
      | nil => simp
      | cons y a ih => intro b c h; cases b with | nil => simp at h | cons u b => simpa using ih b c (by simpa using h)
    rw [z _ _ _ (by simp; omega)]
    refine ⟨ok.1, ⟨List.forall_mem_append.2 ⟨ok.2.1.1, fun _ q => List.eq_of_mem_replicate q ▸ idleQuad_wid o d m⟩,
      runsQuad_app o hP (idleQuad_free o cv d m hP _ j) _ _ _ _ ok.2.1.2⟩, fun y my => ⟨fun t => ((ok.2.2 y my).1 t).imp fun _ u =>
      ⟨List.mem_append_left _ u.1, u.2⟩, List.forall_mem_append.2 ⟨(ok.2.2 y my).2, fun r q e => ?_⟩⟩⟩
    rw [List.eq_of_mem_replicate q, Row.ex, idleQuad_b] at e; cases e
  · rw [List.drop_append_of_le_length n, rowsC, List.flatMap_append] at q
    refine (List.mem_append.1 q).elim (List.mem_append_left _) fun q => List.mem_append_right _ ?_
    obtain ⟨r, a, b⟩ := List.mem_flatMap.1 q; exact List.eq_of_mem_replicate a ▸ b
/-- once, whatever number of reads K' each spend uses -/
theorem sched_once (hl : two = true → P.lag = 0) (ho : Gap.Ord o.lt) (hn : Safe.NumInj o) (sp : Split o P cv) {D vs s}
    (r : Run o P (hQuad P two cv d m K) vs s) (nc : NC o.H (zero o) D) (fc : filesCQuad o two (setOf P two vs) (P.x vs.length) ⊆ D) :
    (actsT vs).Pairwise fun g g' => ∀ K' mk (b : U) n sn ps rows, Shows o (hQuad P two cv d m K) mk g.2 →
      Shows o (hQuad P two cv d m K) mk g'.2 → (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length →
      P.x n = g'.2.1 → Run o P (hQuad P two cv d m K) (vs.take n) sn → (true, mk, b) ∈ ps → ps.length = P.C →
      rowsC o d (rows.drop (m + P.C)) ⊆ D → ¬ HistOk o P (hQuad P two cv d m K') sn g'.2.1 ps rows :=
  List.pairwise_iff_getElem.2 fun i j hi hj ij K' mk b n sn ps rows a1 a2 a3 a4 a5 a6 =>
    List.pairwise_iff_getElem.1 (hQuad_once o hP hl ho hn sp (run_R (K := K) o K' r) nc fc) i j hi hj ij mk b n sn ps rows a1 a2 a3 a4 a5 (run_R (K := K) o K' a6)
end
/-- format number and rows at index e: the first entry with C e <= R - 1, else the last -/
def fmtId (Rs : List Nat) (C e : Nat) : Nat := min (Rs.findIdx (C * e < ·)) (Rs.length - 1)
def fmtR (Rs : List Nat) (C e : Nat) : Nat := Rs.getD (fmtId Rs C e) 0
theorem fmtR_fits {Rs C e R} (m : R ∈ Rs) (h : C * e < R) : C * e < fmtR Rs C e := by
  have l : Rs.findIdx (C * e < ·) < Rs.length := List.findIdx_lt_length_of_exists ⟨R, m, by simpa using h⟩
  rw [fmtR, fmtId, Nat.min_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]
  simpa using List.findIdx_getElem (w := l)
/-- ids never fall, so each id holds an interval of indices -/
theorem fmtId_mono (Rs C) {e e'} (h : e ≤ e') : fmtId Rs C e ≤ fmtId Rs C e' := by
  have : Rs.findIdx (C * e < ·) ≤ Rs.findIdx (C * e' < ·) := List.findIdx_le_findIdx fun x _ q => by
    have := Nat.mul_le_mul_left C h; simp at q ⊢; omega
  unfold fmtId; omega
namespace ChildWeights
variable {P : Par}
/-- on bytes: the second spend may bring a table of any height -/
theorem sched_bytes (net chid pk Kp) (hP : P.Ok) (two K) (st : (hQuad P two true 13 8 K).start = true) {vs s}
    (r : Run (opsQuadK net chid pk Kp) P (hQuad P two true 13 8 K) vs s) : let o := opsQuadK net chid pk Kp; let Hs := hQuad P two true 13 8 K
    (actsT vs).Pairwise fun g g' => ∀ R T X, let L : Tab := ⟨R, T, X, pk, Kp⟩
      let D := (filesCQuad o two (setOf P two vs) (P.x vs.length) ++ rowsC o 13 L.rows).map fun c => lanesQuad pk c.1 c.2
      L.HoldsK → (∀ a ∈ D, ∀ b ∈ D, Kp a = Kp b → a = b) → (∀ a ∈ D, Kp a ≠ .z) →
      ∀ mk (b : U) n sn (ps : Ps W4) (hist : Rows W4), Shows o Hs mk g.2 → Shows o Hs mk g'.2 →
      (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length → P.x n = g'.2.1 → Run o P Hs (vs.take n) sn →
      (true, mk, b) ∈ ps → ps.length = P.C → hist.map Row.shape = (hQuad P two true 13 8 0).shape → Tie L o (Hs.root o sn) (hist.take 8) →
      ¬ P.ok (outerQuad (val o) two true (.ofNat g'.2.1) (hist.take 8) (ps.zip (hist.drop 8))) = true :=
  List.pairwise_iff_getElem.2 fun i j hi hj ij R T X H inj nz mk b n sn ps hist a1 a2 a3 a4 a5 a6 =>
    List.pairwise_iff_getElem.1 (join_bytes (L := ⟨R, T, X, pk, Kp⟩) net chid hP two st H (run_R (K := K) _ R r) inj nz) i j hi hj ij
      mk b n sn ps hist a1 a2 a3 a4 a5 (run_R (K := K) _ R a6)
/-- one-word rule: while some listed R exceeds C x, any C unspent keys fill the table of the scheduled format -/
theorem sched_table (net chid pk Kp nonce K) (Rs : List Nat) (hP : P.Ok) (hC : 0 < P.C) (st : (hQuad P false true 13 8 K).start = true) {vs s} {ps : Ps W4}
    (r : Run (opsQuadK net chid pk Kp) P (hQuad P false true 13 8 K) vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ P.room) (l : ps.length = P.C)
    {R} (m : R ∈ Rs) (c : P.C * P.x vs.length < R) :
    let o := opsQuadK net chid pk Kp; let x := P.x vs.length; let hr := (hQuad P false true 13 8 K).root o s
    (∀ p ∈ ps, p.1 = true → ∀ w, w < x → (w, nfAt o P p.2.1 w) ∉ shown (acts vs) ∧ nfAt o P p.2.1 w ≠ zero o ∧
      nfAt o P p.2.1 w ≠ oneQuad (val o)) →
    let L := mkTab o false (setOf P false vs) pk Kp nonce (fmtR Rs P.C x) x ps
    L.R = fmtR Rs P.C x ∧ L.HoldsK ∧ w4 L.X 0 = hr ∧ ∀ y ∈ ps.zipIdx, Duty L o hr x (y.1, if owesQuad x y.1 then some y.2 else none) := by
  have k := fmtR_fits m c
  obtain ⟨Q, e⟩ : ∃ Q, fmtR Rs P.C (P.x vs.length) = Q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  simp only [e] at k ⊢
  exact cap_table net chid pk Kp nonce Q hP false st (run_R _ _ r) h l
    ((Nat.le_div_iff_mul_le hC).2 (by rw [Nat.mul_comm]; omega))
end ChildWeights
-- C = 4: switches at 1,024 and 2,048; the last index served is 4,095, not 4,096
example : [1023, 1024, 2047, 2048, 4095, 4096].map (fun e => (fmtR [4096, 8192, 16384] 4 e, decide (4 * e < fmtR [4096, 8192, 16384] 4 e))) =
  [(4096, true), (8192, true), (8192, true), (16384, true), (16384, true), (16384, false)] := by decide
-- every anchor of a chain of 2^24 blocks has index <= 4,095
example (n) (h : n ≤ 2^24) : 4 * Par.x { lag := 512, L := 0 } n < 16384 := by simp [Par.x, Par.E]; omega
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.padIdle
#print axioms LedgerRules.ChainCircuits.sched_once
#print axioms LedgerRules.ChainCircuits.ChildWeights.sched_bytes
#print axioms LedgerRules.ChainCircuits.ChildWeights.sched_table
