import Glaze.Game.Quantum.At228.Proof.Argument.MirrorsHost
import Glaze.Game.Proof.Argument.Mirrors
/-! # The game over single draws has the events of world two -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (binds upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Mirror
export Glaze.Game.Argument.Mirror (Akin board_prove lazy_ro)
end Glaze.Game.At228.Argument.Mirror
namespace Glaze.Game.At228.Argument.Mirror.Akin
export Glaze.Game.Argument.Mirror.Akin (layers of_eq refl trans)
end Glaze.Game.At228.Argument.Mirror.Akin
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α β : Type}

namespace Mirror
/-- The root of an honest pool may be drawn first. -/
theorem acts_pool (id : B32) (i : Party Γ.ρ) (B : ℕ) : Acts ((fun m => (m.tree.top, m)) <$> lowPool id i B)
    (sample (Common.unif Dig) >>= fun root => (root, ·) <$> fakePool (id, i, root) B) := by
  simp only [lowPool, fakePool, map_bind, map_pure]
  refine Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  refine Acts.bind (Acts.each fun b => (Acts.fresh _).bind fun _ => (Acts.sample _).bind fun _ => (Acts.reads _).map _) fun blocks => ?_
  refine Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  refine Acts.bind (Acts.fresh _) fun leaves => ?_
  refine Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  refine Acts.bind (Acts.reads _) fun left => ?_
  refine Acts.same ?_ (Prog.Same.sample_comm _ _ _).symm
  exact Acts.bind (Acts.reads _) fun right k => Akin.refl _
theorem acts_toil {t : Start Γ} {q v} {f : More × ℕ × Finset (Fin 8192) → Work Γ α} {f' : More → ℕ × Finset (Fin 8192) → Pen Γ α}
    (e : ∀ more w, Acts (f (more, w)) (f' more w)) : Acts (low (.toil t q v) >>= f) (sample (Common.unif More) >>= fun more =>
      sample (Common.unif (Fin (2 ^ 63))) >>= fun n => reading (work t q (v, more) (2 ^ 20) n) >>= f' more) := by
  refine ((Acts.toil t q v).bind fun r => e r.1 r.2).same (.of_eq ?_)
  unfold labour
  generalize 2 ^ 20 = tries
  simp only [reading, via_bind, via_sample, via_map, bind_assoc, bind_map_left]
theorem acts_prove (m : Faked) (id : B32) (i : Party Γ.ρ) (s : Shown) : Acts (lowProve m id i s) (m.prove id i s) := by
  unfold lowProve Faked.prove
  dsimp only
  rcases m.block (s.1 / Γ.ρ.K) with _ | ⟨leaves, f⟩
  · exact Acts.pure _
  refine (Acts.sample _).bind fun ⟨x, salt⟩ => (Acts.write _ _).bind fun _ => (Acts.sample _).bind fun later => (Acts.read _).bind fun γ =>
    (Acts.sample _).bind fun q => (Acts.read _).bind fun e => (Acts.sample _).bind fun v => ?_
  refine acts_toil fun more ⟨nonce, places⟩ => (Acts.read _).bind fun γ' => (Acts.each fun p => ?_).bind fun _ => Acts.pure _
  split_ifs
  · exact (Acts.sample _).bind fun ⟨top, salt⟩ => (Acts.write _ _).bind fun _ => Acts.pure _
  · exact Acts.pure _

/-! ## The uses -/
variable (C : Finset (Party Γ.ρ))
theorem akin_use (n : Noted Γ) (x : Use Γ) (g : Ghost Γ) (k : Book Γ) :
    Akin Ora₃.law ((fun r => (r.1.1, r.2, r.1.2)) <$> (runLow C n x g).serve Mirror.plain k) (runTwo C n x (k, g)) := by
  cases x with
  | commit id i B e =>
    have := (acts_pool id i B k).map fun r => (r.1.1, r.2, { g with
      faked := update g.faked (id, i) (some (r.1.2, e)), board := binds g.board (id, i, r.1.1) (some i) (upTo (B * Γ.ρ.K) e) })
    refine (Akin.of_eq ?_).trans (this.trans ((Akin.of_eq ?_).trans (.of_same (Prog.Same.sample_map _ _ _).symm)))
    · simp only [runLow, serve_map, Functor.map_map]
    · rw [book_bind, map_bind]
      refine congrArg (Prog.draw _) (funext fun root => ?_)
      show _ <$> book (_ <$> _) k = _
      rw [book_map, Functor.map_map]; rfl
  | accept r B =>
    refine (Akin.of_eq ?_).trans (.of_same (.right _ fun e => (Prog.Same.sample_pure _ _).symm))
    rcases e : g.found r with _ | e
    · simp only [runLow, e, Option.elim_none, serve_map, low, serve_call, plain, Functor.map_map]; rfl
    · simp only [runLow, e, Option.elim_some]; rfl
  | prove id i c r =>
    rcases e : g.faked (id, i) with _ | ⟨m, v⟩
    · simp only [runLow, runTwo, e, Option.elim_none]; exact .refl _
    simp only [runLow, runTwo, e, Option.elim_some, board_prove, serve_map, Functor.map_map]
    refine Akin.trans ?_ (.of_same (Prog.Same.sample_pure _ _).symm)
    simp only [decide_eq_true_eq]
    split_ifs
    · exact (acts_prove m id i c.shown k).map _
    · exact .refl _
  | verify r c o =>
    simp only [runLow, runTwo, board_prove, serve_map, Functor.map_map]
    refine (Acts.reads _ k).bind fun y => ?_
    by_cases h : y.1
    · simp only [comp_def, if_pos h]
      refine Akin.trans (.of_eq ?_) (.of_same ((Prog.Same.sample_pure _ _).trans (Prog.Same.sample_pure _ _)).symm)
      simp only [decide_eq_true_eq, ne_eq, not_not]
      rfl
    · simp only [comp_def, if_neg h]; exact .refl _
theorem akin_serving (cap : ℕ) (x : Ora₃ Γ ⊕ Use Γ) (s : Noted Γ × Ghost Γ) (k : Book Γ) :
    Akin Ora₃.law ((fun r => (r.1.1, r.1.2.1, r.2, r.1.2.2)) <$> (serving C cap readLow (runLow C) x s).serve Mirror.plain k)
      (serving C cap readOne (runTwo C) x (s.1, k, s.2)) := by
  rcases x with z | x
  · simp only [serving, readLow, readOne, serve_map, Functor.map_map]
    exact (Acts.read z k).map _
  · simp only [serving]
    split_ifs
    · refine (Akin.of_eq ?_).trans ((akin_use C s.1 x s.2 k).map _)
      simp only [serve_map, Functor.map_map]
    · exact .refl _
end Mirror
open Mirror

theorem mirrors : Mirrors := fun Γ C cap D => by
  rw [two, chance, ← (Akin.layers (fun s k => (s.1, k, s.2)) (akin_serving C cap) D ({}, {}) {}).pr, Functor.map_map,
    Env.Pr, Env.law_random, lazy_ro, ← mean_ind_true, mean_map, mean_lawWith_map, mean_lawWith_serve]
  have := lawWith_abs Lab.tables lab_tables (played C cap D) {}
  rw [played, Lab.tables] at this
  rw [← this, mean_map]; rfl

end Glaze.Game.At228.Argument
