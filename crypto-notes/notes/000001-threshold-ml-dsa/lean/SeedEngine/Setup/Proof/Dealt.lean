import SeedEngine.Setup.Proof.Hybrid
import SeedEngine.Setup.Proof.Promise
import SeedEngine.Setup.Proof.StoredTools
import SeedEngine.Setup.Statement.Stored
/-! A dealer gives the ideal step, at one term for each key in use. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Dealing
open Finset Classical Common Setting Promise
open Function hiding eval
open Common.Channels (wins Joint)
open scoped ENNReal
variable {P : Setting} {β D : Type} {seen : P.Dg × Sym2 P.H → D}

/-- The names of keys under which a run that has joined may read. -/
def used (s : P.Func) : Finset (P.Dg × Sym2 P.H) :=
  univ.biUnion fun p : P.Id × P.H => ((s.opened p.1).bind fun o => (s.name p.1).map fun n => (n, s(o.1, p.2))).toFinset
theorem mem_used {s : P.Func} {h} : h ∈ used s ↔ ∃ m l o n, s.opened m = some o ∧ s.name m = some n ∧ h = (n, s(o.1, l)) := by
  simp only [used, mem_biUnion, mem_univ, true_and, Option.mem_toFinset, Option.mem_def, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Prod.exists, eq_comm (a := h), exists_and_left]
theorem card_used (s : P.Func) : #(used s) ≤ Fintype.card P.Id * Fintype.card P.H := by
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) fun p _ => ?_).trans (by simp))
  generalize ((s.opened p.1).bind fun o => (s.name p.1).map fun n => (n, s(o.1, p.2))) = a
  cases a <;> simp
theorem used_next (c : P.Both) (s : P.Func) : used s ⊆ used (next c s) := fun _ k =>
  let ⟨m, l, o, n, a, b, e⟩ := mem_used.1 k
  mem_used.2 ⟨m, l, o, n, (le_next c s).opened _ _ a, (le_next c s).name _ _ b, e⟩

theorem step_facts (c : P.Both) (s : P.Func) (t) : Asks (·.1 ∈ used s) ((step c s).serve (dealing seen) t) ∧
    Leaves (fun r => r.1.2 = next c s) ((step c s).serve (dealing seen) t) := by
  rcases c with (⟨m, i, τ⟩ | m | ⟨m, l, y⟩) | (⟨m, n⟩ | ⟨m, k, u⟩)
  · exact ⟨trivial, rfl⟩
  · simp only [step]
    split
    · rename_i h _ _ _
      simp only [Prog.serve, dealing, SeedEngine.Keyed.fetch]
      cases t h.name
      exacts [⟨fun _ => trivial, fun _ => rfl⟩, ⟨trivial, rfl⟩]
    · exact ⟨trivial, rfl⟩
  · simp only [step]
    split
    · rename_i h _ _ e
      rw [kept_iff] at e
      split_ifs
      · exact ⟨trivial, rfl⟩
      · exact ⟨⟨mem_used.2 ⟨m, l, _, _, e.1, e.2.1, rfl⟩, fun _ => trivial⟩, fun _ => rfl⟩
      · exact ⟨trivial, rfl⟩
    · exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩

theorem handles (p : P.Uses β) (out : (β × P.Func) × (P.Dg → Option (P.S → P.K)) → Prop) (s : P.Func) (t) {W} (hW : W ⊆ used s) :
    Many.Handles (Y := fun y : D × P.X => P.Out y.2) (Fintype.card P.Id * Fintype.card P.H) (out <$> (p.serve step s).serve (dealing seen) t) W := by
  induction p generalizing s t W with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b s t hW
  | ask c k ih =>
    have e : out <$> ((Prog.ask c k).serve step s).serve (dealing seen) t =
        (step c s).serve (dealing seen) t >>= fun r => out <$> ((k r.1.1).serve step r.1.2).serve (dealing seen) r.2 := by
      rw [show (Prog.ask c k).serve step s = step c s >>= fun r => (k r.1).serve step r.2 from rfl, serve_seq, _root_.map_bind]
    rw [e]
    exact handles_bind (card_used s) (step_facts c s t).1 (step_facts c s t).2
      (fun r h V hV => ih r.1.1 r.1.2 r.2 (hV.trans (h ▸ used_next c s))) hW

/-- Two tables answer as the one table of the ideal step. -/
theorem split (p : Prog P.Draw (Draw.Ans P) β) (φ : β → ℝ≥0∞) :
    mean (lawWith (ro fun y : (P.Dg × Sym2 P.H) × D × P.X => unif (P.Out y.2.2)) (p.serve (dealing seen) fun _ => none) fun _ => none)
      (fun r => φ r.1.1) = mean (lawWith (ro (Draw.law P)) p fun _ => none) fun r => φ r.1 := by
  rw [mean_lawWith_serve]
  refine Stored.run_joint (Inv := fun u T => (∀ n, T (.inl n) = u.1 n) ∧ ∀ z, T (.inr z) = u.2 ((z.1, z.2.1), seen (z.1, z.2.1), z.2.2)) ?_ p φ
    ⟨fun _ => rfl, fun _ => rfl⟩
  rintro (n | z) ⟨t, U⟩ T ⟨a, b⟩ <;> dsimp only at a b
  · simp only [under, dealing, lawWith_fetch, Many.ro_pick, PMF.map_comp, a]
    refine .map _ fun v _ => ⟨fun n' => ?_, fun z => by simpa using b z⟩
    by_cases c : n' = n
    · subst c; simp
    · simpa [c] using a n'
  · simp only [under, dealing, lawWith, Many.ro_pick, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map, b]
    refine .map _ fun v _ => ⟨fun n => by simpa using a n, fun z' => ?_⟩
    dsimp only
    by_cases c : z' = z
    · subst c; simp
    · have d : ((z'.1, z'.2.1), seen (z'.1, z'.2.1), z'.2.2) ≠ ((z.1, z.2.1), seen (z.1, z.2.1), z.2.2) := fun k => c (by
        obtain ⟨_, _, _⟩ := z; obtain ⟨_, _, _⟩ := z'; simp only [Prod.mk.injEq] at k ⊢; exact ⟨k.1.1, k.1.2, k.2.2⟩)
      simp only [update, dif_neg d, dif_neg fun k : (Sum.inr z' : P.Draw) = .inr z => c (Sum.inr.inj k)]; exact b z'

end Dealing
open Finset Common Setting Dealing

theorem dealer : Dealer := fun P D seen F B RB opens S A => by
  classical
  have k := Many.many (F := F) (n := Fintype.card P.Id * Fintype.card P.H) (dealt opens S seen A)
    fun s => handles _ _ _ _ (empty_subset _)
  rw [terms_eq] at k
  refine k.trans (congrArg (· + _) ?_)
  · rw [Env.Pr, Env.law_true, Common.Channels.wins, dealt, mean_lawWith_sample_seq]
    simp only [idealWith, func, Env.served, Env.random, mean_bind, mean_map, mean_pure]
    refine congrArg _ (mean_congr _ fun s _ => ?_)
    rw [mean_lawWith_map]
    refine (split _ fun r : (Prop × S.σ) × P.Func => ind r.1.1).trans ?_
    rw [mean_lawWith_serve, mean_lawWith_serve (ψ := fun r => ind r.1.1)]
    rfl

theorem onDealt (h : Dealer) (h' : OnStored) : OnDealt := fun P G ok T D seen F B RB opens S A => by
  have a := h P D seen F B RB opens S (upper T A)
  have b := (abs_le.1 ((abs_apply_sub_le _ _ True).trans (h' P G ok T B RB opens S _ A))).2
  simp only [Env.Pr] at a ⊢
  linarith

end SeedEngine.Setup.Proof
