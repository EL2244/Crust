import Model.QL.BlkB
import Model.QL.BlkC
/-! From the ideal pool to the functionality with phases, in superposition. -/
namespace E2E.QM.Bq
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2 E2E.PF2.Bk
open Lighter (CallS AnsS StS Vq)
attribute [local irreducible] unifT draws keyLaw
variable {R : HReg}

theorem read_two {α τ σ Q' A' : Type} (i : τ → Q2 → Prog Q' A' (A2 × τ)) (j : σ → Q' → Prog Bytes Y (A' × σ)) (t : τ) (s : σ)
    (O O' : Bytes → Y) (h : ∀ x G, Q.pv O G ((i t (.hash x)).via j s) = G ((.y (O' x), t), s)) (P : Prog Bytes Y α)
    (G : (α × τ) × σ → Rat) : Q.pv O G (((liftH2 P).via i t).via j s) = Q.pv O' (fun a => G ((a, t), s)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => simp only [liftH2, Prog.via, prog_via_bind, pv_bind]; rw [h]; exact ih _
  | coin d k ih => exact E_congr _ ih
section
variable (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (T : QF R)
theorem ideal_flat : val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n T)) ≤
    win ((pool n).idealGame (univ Y) (prog3 E k n (flatT T))) [] :=
  val_le_run fullY _ _ _ fun O => le_of_eq' (by
    have f := flat_two (liftH2 (readAll R.y0 R.pts)) (fun3 E k n) (fun _ => []) ((pool n).ideal (univ Y)) (·.ov) O (fun t s G => by
      rw [read_two (fun3 E k n) ((pool n).ideal (univ Y)) t s O (Skel.Q.over ([] ++ s.ov) O) (fun x G => by
        cases e : look s.ov x <;>
          simp only [fun3, askH, liftP, Prog.map, Prog.bind, Prog.via, Pool.ideal, Skel.Q.over, List.nil_append, e, Q.pv,
            Option.getD_none, Option.getD_some]), Br.pv_read]) T R.v0 ({}, {}, []) {}
    unfold poolIdeal Pool.idealGame prog3Q prog3 flatT QP.map Prog.map
    rw [QP.via_bind, QP.bind_assoc, prog_via_bind, prog_bind_assoc, pv_bind, f, ← pv_bind, ← QP.born_bind_ofProg]
    refine congrArg (fun G : QP R Bytes Y Bool => Q.pv O ind (G.born O R.v0)) (congrArg _ (funext fun r => ?_))
    rw [QP.via_ofProg, QP.ofProg_bind]
    rfl)
noncomputable abbrev iH := implH E.sib (cutA (E.xa k.rho)) (keyC k w)
theorem hashK (O : Bytes → Y) (t : SW) (σ : StS) (x : Bytes) (G) :
    Q.pv O G ((funK E k n t (.hash x)).via (iH E k w) σ) = G ((.y (Skel.Q.over (t.2.1 ++ []) O x), t), σ) := by
  cases e : look t.2.1 x <;>
    simp only [funW, askH, upH, Prog.map, Prog.bind, Prog.via, implH_hash, Skel.Q.over, List.append_nil, e, Q.pv,
      Option.getD_none, Option.getD_some]
theorem hashN (O : Bytes → Y) (t : SN) (σ : StS) (x : Bytes) (G) :
    Q.pv O G ((funN E k n t (.hash x)).via (iH E k w) σ) = G ((.y (Skel.Q.over (t.1.2.1 ++ []) O x), t), σ) := by
  unfold funN Prog.map
  rw [prog_via_bind, pv_bind, hashK]; rfl
theorem game_le : KL.winS0 E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 (advW E k.rho (tOf (E.xa k.rho) k.s) n (flatT T)) ≤
    val (univ Y) [] ((reOf (cutA (E.xa k.rho))).realG (gameRQ E k w n T)) := by
  refine Rat.le_trans (run_H E.sib (cutA (E.xa k.rho)) (keyC k w) _ (fun x σ => KL.finS E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 x σ.low)
    fun _ _ => (KL.fin_test ..).1) (Rat.le_trans (le_of_eq' ?_) (run_le_val fullY
      (((advW E k.rho (tOf (E.xa k.rho) k.s) n (flatT T)).via (iH E k w) stS0).bind
        (payH E.sib (cutA (E.xa k.rho)) (KL.abar (cutA (E.xa k.rho)) k.s))) _ [] fun O => le_of_eq' ?_))
  · rw [E_run_bind]
    exact E_congr _ fun r => (run_pay E.sib (cutA (E.xa k.rho)) (keyC k w) r.1.1 r.1.2 r.2).symm
  · have f := flat_two (liftH2 (readAll R.y0 R.pts)) (funK E k n) (·.2.1) (iH E k w) (fun _ => []) O (fun t s G => by
      rw [read_two (funK E k n) (iH E k w) t s O _ (hashK E k w n O t s), Br.pv_read]) T R.v0 sW0 stS0
    unfold Re.realG gameRQ advWQ advW flatT QP.map
    rw [QP.via_bind, via_via, QP.via_bind, prog_via_bind, prog_bind_assoc, pv_bind, f, ← pv_bind, ← QP.born_bind_ofProg]
    simp only [QP.bind_assoc]
    refine congrArg (fun G : QP R Bytes Y Bool => Q.pv O ind (G.born O R.v0)) (congrArg _ (funext fun r => ?_))
    rw [QP.via_ofProg, QP.ofProg_bind]
    refine congrArg _ (funext fun x => ?_)
    unfold payH Prog.map
    rw [QP.ofProg_bind, ← QP.via_ofProg (ov := fun _ => [])]
    rfl
noncomputable def findQ : QP R CallS AnsS (Bytes × Bytes) :=
  (T.via (funN E k n) (·.1.2.1) (sW0, [])).bind fun r => .ofProg (upH (finder E k r.2.1.2.2.2 r.1 r.2.2))
noncomputable def collQ : QP R Bytes Y (Bytes × Bytes) := ((findQ E k n T).via (iH E k w) (fun _ => []) stS0).map Prod.fst
theorem coll_le : ((coll2 E k n (flatT T)).run (stF E k w) stS0).E (fun r => ind r.1) ≤
    val (univ Y) [] ((collQ E k w n T).bind fun o => .ofProg (collP o)) := by
  refine Rat.le_trans (run_H E.sib (cutA (E.xa k.rho)) (keyC k w) _ (fun b _ => ind b) fun _ _ => ind_nonneg _)
    (Rat.le_trans (le_of_eq' (E_run_map _ _ Prod.fst _ fun r => ind r.1).symm) (run_le_val fullY
      (((coll2 E k n (flatT T)).via (iH E k w) stS0).map Prod.fst) _ [] fun O => le_of_eq' ?_))
  have f := flat_two (liftH2 (readAll R.y0 R.pts)) (funN E k n) (·.1.2.1) (iH E k w) (fun _ => []) O (fun t s G => by
    rw [read_two (funN E k n) (iH E k w) t s O _ (hashN E k w n O t s), Br.pv_read]) T R.v0 (sW0, []) stS0
  have e : ((collQ E k w n T).bind fun o => QP.ofProg (collP o)) = ((T.via (funN E k n) (·.1.2.1) (sW0, [])).via (iH E k w) (fun _ => []) stS0).bind
      fun r => .ofProg (((upH (finder E k r.1.2.1.2.2.2 r.1.1 r.1.2.2)).via (iH E k w) r.2).bind fun x => collP x.1) := by
    unfold collQ findQ QP.map
    rw [QP.via_bind]
    simp only [QP.bind_assoc]
    refine congrArg _ (funext fun r => ?_)
    rw [QP.via_ofProg, QP.ofProg_bind]
    rfl
  rw [e, QP.born_bind_ofProg, pv_bind, ← f]
  unfold coll2 flatT Prog.map
  rw [prog_via_bind, prog_bind_assoc, pv_bind]
  refine congrArg (fun G => Q.pv O G _) (funext fun r => ?_)
  rw [pv_bind, pv_bind, pv_upH, pv_upH, pv_bind]
  rfl
theorem scan_bud (tr : Y) (M₀ : Bytes) (μ : Y) (l : List Bytes) : Budget (fun _ => 1) (scan tr M₀ μ l) l.length := by
  induction l with
  | nil => trivial
  | cons M l ih =>
    refine ⟨Nat.le_add_left .., fun y => ?_⟩
    dsimp only
    split
    · trivial
    · exact ih
theorem finder_bud (kr : KSt) (o : Sg) (l : List Bytes) : Budget (fun _ => 1) (finder E k kr o l) (l.length + 2) := by
  unfold finder
  split
  · exact ((ask_bud _).bind fun _ => (ask_bud _).bind fun _ => scan_bud ..).mono (by omega)
  · trivial
theorem nt_len (x : Q2) (l : List Bytes) : (nt x l).length ≤ l.length + x.isMsg := by cases x <;> simp [nt, Q2.isMsg]
theorem coll_bud {q m : Nat} (h : Bud T q m) : (collQ E k w n T).Budget (fun _ => 1) 1 (q + 99 * m + 2) := by
  have a : T.Budget (fun x => cQ 1 32 x + x.isMsg) 1 (q + 99 * m) :=
    Budget_le (fun x => by cases x <;> simp [cQ, Q2.isHash, Q2.isMsg]) (Nat.le_refl _) (h.1.add (h.2.scale 99))
  have b : (findQ E k n T).Budget (cS 1 32) 1 (q + 99 * m + 0 + 2) :=
    via_pay (impl := funN E k n) (c₁ := cQ 1 32) (c' := Q2.isMsg) (g := 2) (φ := fun s : SN => s.2.length) (·.1.2.1)
      (fin := fun r => .ofProg (upH (finder E k r.2.1.2.2.2 r.1 r.2.2)))
      (fun s x => ⟨bud_map' (funW_cS _ _ _ n s.1 x) _, allres_map (P := fun r : A2 × SN => r.2.2.length ≤ s.2.length + x.isMsg)
        (fun _ => nt_len x s.2) _⟩)
      (fun r => .ofProg ((upH_cS (finder_bud E k r.2.1.2.2.2 r.1 r.2.2)).mono (Nat.le_of_eq (Nat.one_mul _)))) T _ a (sW0, [])
  exact (QP.Budget.via _ (implH_bud _ _ _) b _).map _
end
end E2E.QM.Bq
namespace E2E.QM
open MM Fields Classical Skel Skel.Dist Skel.Q E2E.PF2 Bq
theorem blocksq_of (st : ∀ E k w n q, PF2.Bk.StepAt E k w n q) : StBlocksQ := fun R E k n q m T h =>
  ⟨⟨.coin (draws Lighter.wideN 0 2865) fun w => collQ E k w n T, fun w _ => coll_bud E k w n T h, by
    refine Rat.le_trans (ideal_flat E k n T) (Rat.le_trans (blocks0 E k n (fun w q => st E k w n q) _) ?_)
    refine Rat.le_trans (E_mono _ fun w => add_le_add2 (game_le E k w n T) (coll_le E k w n T)) (le_of_eq' ?_)
    rw [E_add]
    exact congrArg _ (val_coin [] _ fun w => (collQ E k w n T).bind fun o => .ofProg (collP o)).symm⟩,
  fun w => game_bud E k w n h⟩
end E2E.QM
