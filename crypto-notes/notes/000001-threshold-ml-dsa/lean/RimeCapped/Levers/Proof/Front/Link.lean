import RimeCapped.Levers.Proof.Front.LinkRest
import RimeCapped.Levers.Proof.Front.LinkRefine
import RimeCapped.Levers.Proof.Front.LinkReveal
import RimeCapped.Levers.Proof.Front.LinkSign
/-! # The middle game lies below the core behind the front -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open RimeCapped.Mid (Hashes hashHost mean_each_succ folds folds_inv getD_set getD_snoc mean_each_pair mean_each_both)
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {t : St ρ} {f : Front.State D} {c : Core.State ρ}

theorem via_forged (k : PK) (o : Forgery) (new : Bytes → Bytes → Prop) :
    (forged (call : Bytes → P Out) k o new).via (Code.hash D) = forged (Code.hash D) k o new := by
  simp only [forged, via_bind, via_recompute', via_verify', via_call, via_pure]
/-- The test of the forgery. -/
theorem judge_le (a : Rho × Mat) (w : Win) (L : Tied t f c) (T : Table D) (o : Forgery) :
    mean (run (judge' D a w o t) T) (fun r => ind r.1) ≤ mean (lawWith hashHost (c.key.elim (pure False) fun v =>
      forged call (.of a v) o (RimeCapped.Core.New w c.aimed c.flagged)) T.hashes) fun r => ind r.1 := by
  rw [judge', L.key']
  rcases t.key with _ | v
  · simp only [Option.elim_none, mean_run_pure, mean_lawWith_pure, le_refl]
  simp only [Option.elim_some]
  rw [← mean_run_via _ T fun p _ _ => ind p, via_forged]
  simp only [forged, mean_run_bind, mean_run_pure]
  refine mean_mono _ fun r _ => mean_mono _ fun r' _ => ind_mono (And.imp_right ?_)
  unfold RimeCapped.Core.New
  split_ifs
  exacts [mt (L.aimed _), mt (L.flagged _)]

theorem link : Link := by
  intro ρ hn hK h1 h2 hP D i a x w p
  have step (m : Move ρ) (t : St ρ) (T : Table D) (f : Front.State D) (c : Core.State ρ) (L : Tied t f c) :
      Sim a.2 x (Mid.answer D i a x m (t, T)) (Front.answer D i a m) (world T f c) Moved := by
    cases m with
    | hash y => exact hash_sim i a x L T y
    | ask z => exact ask_sim i a x L T z
    | deal rest => exact deal_sim i a x L T rest
    | name g => exact name_sim i a x L T g
    | commit => exact commit_sim i a x L T
    | «open» h F list S => exact open_sim hn hK h1 h2 hP i a x L T h F list S
    | refine h sds es => exact refine_sim hn i a x L T h sds es
    | reveal h msg live => exact reveal_sim i a x hn L T h msg live
    | sign h sds => exact sign_sim hn i a x L T h sds
    | respond h j => exact respond_sim hn i a x L T h j
    | expire h => exact expire_sim i a x L T hn h
  have all (p : Prog (Move ρ) (Move.Reply D) Forgery) (t : St ρ) (T : Table D) (f : Front.State D) (c : Core.State ρ) (L : Tied t f c) :
      mean (lawWith (answer D i a x) p (t, T)) (fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1) ≤
      mean (lawWith (under (coreHost a.2 x D) (Front.answer D i a)) p (world T f c)) fun r => mean (lawWith hashHost (r.2.2.1.key.elim
        (pure False) fun v => forged call (.of a v) r.1 (RimeCapped.Core.New w r.2.2.1.aimed r.2.2.1.flagged)) r.2.2.2) fun r => ind r.1 := by
    induction p generalizing t T f c with
    | ret o => simp only [lawWith, mean_pure]; exact judge_le a w L T o
    | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b t T f c L
    | ask m k ih =>
      simp only [lawWith, mean_bind, under, mean_map]
      refine step m t T f c L _ (fun b s => mean (lawWith (under (coreHost a.2 x D) (Front.answer D i a)) (k b) s) _) ?_
      rintro ⟨b, t', T'⟩ _ _ ⟨rfl, f', c', rfl, L'⟩
      exact ih b t' T' f' c' L'
  have start : Tied (D := D) (.start : St ρ) ⟨fun _ => none, none, none, []⟩ ⟨none, .empty, fun _ => none, [], []⟩ := by
    constructor <;> simp [St.start, Books.empty]
  refine (all p _ _ _ _ start).trans_eq ?_
  rw [coreWin, law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map, Core.run]
  refine Eq.symm ((mean_lawWith_seq hashHost _ _ _ _).trans ?_)
  rw [mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  rfl
end RimeCapped.Levers.Mid
