import Model.AS.FB
import Model.AS.Stmt
import Model.AS.LaSafe
import Model.AS.VLift
import Model.AS.VMain
/-! The fits over ideal channels, with adaptive corruption. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AL E2E.AD E2E.AB
open E2E.PC (Wr)
open E2E.PB.Tr (Func)
variable {G : End} {E : Env} {nC : Nat} {cap : Caps} {α : Type}

theorem safe_func {T : Prog VQA VAA α} {g : VHA} {P : α → VHA → Prop} (a : SafeA G E nC cap T g P) (b : Func (flat g)) :
    SafeA G E nC cap T g fun x g' => P x g' ∧ Func (flat g') := by
  induction T generalizing g with
  | ret x => exact ⟨a, b⟩
  | coin d k ih => exact fun y hy => ih y (a y hy) b
  | ask q k ih =>
    refine ⟨a.1, fun y hy => ih y (a.2 y hy) fun x z m => ?_⟩
    rcases q with ⟨q, N⟩ | ⟨pl, ps⟩
    · cases y with
      | opened => exact hy.elim
      | a y =>
        rcases List.mem_cons.1 m with e | m
        · cases e; rw [flat, PA.tbl_hash, look, if_pos rfl]
        · exact (PA.ext_cons hy).tbl _ _ (b _ _ m)
    · rw [flat] at m ⊢; rw [remark_tbl]; exact b _ _ ((mem_remark (q := .hash x) nofun).1 m)
/-- Some run is out of line. -/
def Askew (g : VHA) (v : VSt) : Prop := Func (flat g) ∧ (∀ m j p k d, (flat g).Stored m j p k d → ∃ n0, (flat g).Root m n0) ∧
  ∃ n R, (flat g).pars[n]? = some R ∧ ¬ Lines (flat g) v n R
theorem askew_of {U : Setup} {s : World} {g : VHA} {v : VSt} (I : P.Inv U E s (flat g) cap) (w : Wr s) (fn : Func (flat g))
    (c : ¬ Fine U s v) : Askew g v := by
  refine ⟨fn, fun m j p k d st => ?_, byContradiction fun z => c ?_⟩
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, n0, _, -, -, rt, -⟩ := I.1.diskFact st
    exact ⟨n0, rt⟩
  have L : ∀ {n : Nat} {r}, s.runs[n]? = some r → Lines (flat g) v n (U.par r.hd) := fun e =>
    byContradiction fun y => z ⟨_, _, I.1.par e, y⟩
  have sd : ∀ {n : Nat} {r j w u}, s.runs[n]? = some r → (heard U s).Said n j w u → (U.par r.hd).C j = false ∧ (flat g).Formed n j w u :=
    fun e m => ⟨of_decide_eq_true (List.mem_filter.1 m).2 _ e, I.1.said _ _ _ _ (List.mem_filter.1 m).1⟩
  refine ⟨fun n r p a e => ?_, fun n r p u e => ⟨?_, ?_⟩, rooted I.1 w⟩
  · exact let ⟨m, fam, x, a1, a2⟩ := (L e).s p a
      ⟨m, fam, x, a1, fun i l ⟨_, _, f, y⟩ => a2 i l ⟨(sd e f).1, _, _, (sd e f).2, y⟩⟩
  · exact let ⟨fam, x, a1, a2⟩ := (L e).z p u
      ⟨fam, x, a1, fun i l ⟨_, _, _, _, _, _, _, f, y⟩ => a2 i l ⟨(sd e f).1, _, _, _, _, _, _, _, (sd e f).2, y⟩⟩
  · exact let ⟨m, fam, x, a1, a2⟩ := (L e).x p u
      ⟨m, fam, x, a1, fun i l ⟨_, _, _, _, f, y⟩ => a2 i l ⟨(sd e f).1, _, _, _, _, (sd e f).2, y⟩⟩

theorem fine_of (hE : StE) (hV : StVF) : StmtFine := fun U nC cap α A hS => by
  refine E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) fun E _ => ?_
  have H := safe_func (SafeA.via (G := .one) (safe_wr (E := E) (nC := nC) (cap := cap)) (A E) (U, {}) []
    ⟨⟨P.inv_init, rfl, hS⟩, Wr.init⟩) fun _ _ m => nomatch m
  generalize (A E).via (ctrlA cap E false) (U, {}) = T at H ⊢
  refine Rat.le_trans (safe_valS H (fun x v => ¬ Fine x.2.1 x.2.2 v) (fun _ g v => Askew g v) fun x g v p c => askew_of p.1.1.inv p.1.2 p.2 c)
    (Rat.le_trans (hE E nC cap _ _ T) (le_of_eq' ?_))
  obtain ⟨I, i0, hK, hB⟩ := hV E nC cap
  have z := val_zero (gv E nC cap) (fun s _ => ind (decide (Askew s.1 s.2.v))) I hK (fun s _ i => by
    rw [decide_eq_false fun ⟨a, b, n, R, e, c⟩ => c (lines_of (hB s i).1 (hB s i).2 a b e)]; rfl) T _ [] i0
  exact (congrArg (· + _) z).trans (Rat.zero_add _)
theorem hopFine : StmtFine := fine_of partE partVF

end E2E.AS
