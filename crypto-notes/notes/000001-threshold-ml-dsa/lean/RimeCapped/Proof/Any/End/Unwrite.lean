import RimeCapped.Proof.Any.End.Terms
import RimeCapped.Proof.End.Unwrite
/-! # Any T of N: a written value and a value of H

A value that the simulator has written at an input may stand in the table of H instead. -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro hro_some hro_update)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {g : Bytes → Out} {y : Bytes} {o : Out}

theorem Loaded.update {T : Table} (h : Loaded g T) (hy : y.length ≠ 48) (o : Out) : Loaded g (update T y (some o)) := fun z hz => by
  rw [update_of_ne fun e : z = y => hy (e ▸ hz)]; exact h z hz
theorem look_unwrite {u : Joint S} (hw : u.s.written y = some o) (z : Bytes) (T : Table) :
    look (blank y u).s z (update T y (some o)) = (look u.s z T).map fun r => (r.1, update r.2 y (some o)) := by
  by_cases e : z = y
  · subst e
    simp only [look, blank, hw, update_self, Option.elim_some, Option.elim_none, PMF.pure_map]
    exact hro_some (update_self _ _ _)
  · simp only [look, blank, update_of_ne e]
    cases u.s.written z
    · simp only [Option.elim_none, hro_update e]
    · simp only [Option.elim_some, PMF.pure_map]
theorem blank_aimed (u : Joint S) (n : Name G) {z : Aiming G} (h : z.y ≠ y) (c : Challenge) :
    blank y (u.aimed n z c) = (blank y u).aimed n z c := by
  simp only [blank, Joint.aimed]
  cases z.t.val.o
  · rfl
  · simp only [Option.elim_some, update_comm h]; rfl

variable (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq)
theorem finish_unwrite {u : Joint S} (hw : u.s.written y = some o) (f : Forgery) (T : Table) (φ : Bytes × Bytes × Prop → ℝ≥0∞) :
    mean (lawWith hro (finish a f (blank y u).s) (update T y (some o))) (fun r => φ r.1) =
      mean (lawWith hro (finish a f u.s) T) fun r => φ r.1 := by
  have e (s : Sim.State G) : finish a f s = (finish a f { s with written := fun _ => none }).via (readP s) := by
    unfold finish
    cases s.key
    · rfl
    · simp only [Option.elim_some, via_bind, via_pure, via_recompute', via_verify', readP, Option.elim_none, via_call]; rfl
  rw [e u.s, e (blank y u).s, lawWith_via, lawWith_via,
    ← lawWith_abs (fun T => update T y (some o)) (h := fun z T => lawWith hro (readP u.s z) T)
      (fun z T => by rw [law_readP, law_readP, look_unwrite hw]), mean_map]
  rfl

theorem step_unwrite {T : Table} (hT : Loaded g T) {c : Core.Call G} {u : Joint S} (hw : u.s.written y = some o) (hy : y.length ≠ 48)
    (h : ∀ n aim z, c = .reveal n aim → aiming a.2 u.s.log n aim = some z → z.y ≠ y) :
    step a shown img c (unwrite y o (u, T)) = (step a shown img c (u, T)).map fun r => (r.1, unwrite y o r.2) := by
  have log_ : (blank y u).s.log = u.s.log := rfl
  have key_ : (blank y u).s.key = u.s.key := rfl
  have b_ : (blank y u).b = u.b := rfl
  unfold unwrite
  cases c with
  | hash z => rw [step_hash, step_hash, look_unwrite hw, PMF.map_comp, PMF.map_comp]; rfl
  | deal rest =>
    rw [step_deal, step_deal, PMF.pure_map, key_]
    split_ifs <;> rfl
  | books i => rw [step_books, step_books, PMF.pure_map]; rfl
  | slot i => rw [step_slot, step_slot, PMF.pure_map]; rfl
  | close i ℓ => rw [step_close, step_close, PMF.pure_map]; rfl
  | draw i ℓ join =>
    rw [step_draw a shown img _ _ (hT.update hy o), step_draw a shown img _ T hT, key_]
    cases u.s.key
    · exact Eq.symm (by exact PMF.pure_map _ _)
    simp only [Option.elim_some]
    by_cases f : Refuses u i ℓ join
    · rw [if_pos f, if_pos (c := Refuses (blank y u) i ℓ join) f, PMF.pure_map]
    rw [if_neg f, if_neg (c := Refuses (blank y u) i ℓ join) f]
    simp only [PMF.map_bind]
    congr 1; funext keys; congr 1; funext coins; congr 1; funext τ
    unfold place
    rw [b_]
    split_ifs
    · rw [PMF.map_comp]; rfl
    · rw [PMF.pure_map]; rfl
  | refine n how =>
    rw [step_refine, step_refine, log_, b_]
    generalize (u.s.log.attempts n).filter _ = w
    rcases w with _ | v
    · exact Eq.symm (by exact PMF.pure_map _ _)
    simp only [Option.elim_some]
    rcases u.s.log.choose a.2 v how with _ | _ | x
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · simp only [Option.elim_some, PMF.map_comp]; rfl
  | reveal n aim =>
    rw [step_reveal a shown img _ _ (hT.update hy o), step_reveal a shown img _ T hT, log_]
    rcases ez : aiming a.2 u.s.log n aim with _ | z
    · simp only [Option.elim_none, PMF.pure_map, plain, log_, b_]
      generalize (u.s.log.attempts n).filter _ = w
      cases w <;> rfl
    · simp only [Option.elim_some, challenge]
      split_ifs
      · simp only [PMF.pure_map, blank_aimed u n (h n aim z rfl ez)]
      · simp only [look_unwrite hw, PMF.map_comp, comp_def, blank_aimed u n (h n aim z rfl ez)]
  | flag n =>
    rw [step_flag, step_flag, log_, PMF.pure_map]
    cases u.s.log.member n .shown <;> rfl
  | respond n =>
    rw [step_respond, step_respond, log_, b_]
    rcases u.s.log.member n .flagged with _ | x
    · exact Eq.symm (by exact PMF.pure_map _ _)
    simp only [Option.elim_some]
    rcases ready u.b n x.2.1.val.c with _ | e
    · exact Eq.symm (by exact PMF.pure_map _ _)
    · simp only [Option.elim_some, PMF.map_comp]; rfl
end RimeCapped.Any.End
