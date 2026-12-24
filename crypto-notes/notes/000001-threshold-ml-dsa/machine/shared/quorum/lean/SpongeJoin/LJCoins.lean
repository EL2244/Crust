import Adaptive.JCoins
import SpongeJoin.LJBlind
/-! What depends on ML-KEM or on the pad in Adaptive/JCoins, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Classical
attribute [local irreducible] envLaw Orc.goodPads

variable {C τ α : Type} (G : Over C Lang.Store τ) (code : Entry → Lang.Proc) (W : Num → Com) (t : τ) (A : AdvA C α) {q n : Nat}
theorem coins_late (E : Env) (pad : Tbl) (fin : α × State Lang.Store τ → Orc Bool) (w : World Lang.Store) (hW : ∀ d, (W d).Fit)
    (a a' : Table Pt Big) (h : ∀ z, ¬ Blk.Own z → look a z = look a' z) (hf : Blk.Free W w a') :
    (((A.via (G.adaptive fun W w q => onto (askE E pad) (step (codeMachine code) W w q)) (W, w, t)).bind fun r => onto (askE E pad) (fin r)).run
        (lazy (univ Big)) a).E (fun r => ind r.1) ≤
      (((A.via (G.adaptive fun W => stepP code W E pad) (W, w, t)).bind fun r => onto (askE E pad) (fin r)).run (lazy (univ Big)) a').E
        fun r => ind r.1 := by
  induction A generalizing W w t a a' with
  | ret x =>
    exact Blk.run_pub _ (Blk.asks_onto _ (Blk.asks_askE E pad) _) (LazyTools.rets_true _) a a' h _ _ fun _ _ _ _ _ _ => Rat.le_refl
  | coin d k ih => simp only [via, Prog.bind, run, E_bind]; exact E_mono _ fun b => ih b W t w hW a a' h hf
  | ask c k ih =>
    cases c with
    | corrupt p =>
      simp only [via, Over.adaptive, Prog.bind]
      by_cases f : Corruptible W p
      · simp only [if_pos f]; exact ih _ _ t _ (fit_corruption hW f.2) a a' h fun x hx e => hf x (honest_corruption.1 hx).1 (by
          unfold World.shed at e
          split at e
          · exact (st_upd_ne _ _ (honest_corruption.1 hx).2).symm.trans e
          · exact e)
      · simp only [if_neg f]; exact ih _ W t w hW a a' h hf
    | base c =>
      simp only [via, Over.adaptive, Over.step]
      split
      · cases G.inn w t c with
        | none => exact ih _ W _ w hW a a' h hf
        | some q =>
          simp only [Orc.bind_bind, Orc.map_bind']
          rw [E_run_bind, E_run_bind]
          exact Blk.coins_step hW E pad q w a a' h hf _ _ fun x y y' h1 h2 => ih _ W _ x.2 hW y y' h1 h2
      · exact ih _ W t w hW a a' h hf
/-- m bounds the queries of play and end. -/
theorem to_ptA0 (hW : ∀ d, (W d).Fit) (fin : α → State Lang.Store τ → Orc Bool) {m : Nat}
    (hm : Budget (fun _ => 1) ((A.via (G.adaptive (step (codeMachine code))) (W, start _, t)).bind fun r => fin r.1 r.2) m) :
    chance (G.adaptive (step (codeMachine code))) (W, start _, t) fin A ≤
      fac m * (envLaw.E fun E => (tblLaw Orc.goodPads E).E fun pad => runP (gamePA G code W t E pad A fin) ind) + 1 / 2 ^ 278 := by
  unfold chance Dist.Pr
  refine env_pt _ hm ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via, onto_late]
  unfold runP gamePA
  exact coins_late G code W t A E pad (fun r => fin r.1 r.2) _ hW [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
end Threshold.Moulin.Ora
