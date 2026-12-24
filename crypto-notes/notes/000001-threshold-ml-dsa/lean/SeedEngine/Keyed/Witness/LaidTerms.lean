import SeedEngine.Keyed.Main
import SeedEngine.Keyed.Witness.Terms
/-! # The PRF terms with pages and own lists are needed -/
noncomputable section
namespace SeedEngine.Keyed.Witness.Laid
open Common Finset Function Classical Setting Keyed.Proof Keyed.Witness
open scoped ENNReal
variable {G : Setting} [G.Chosen] {K : G.Keying} (X : G.Profile) {S : Finset G.Sets}

/-- A read under a label of another step. -/
def readL (Y : G.Paging) (a : G.KeyName) (x : K.Other) : K.Reader Y (Option (K.Out x)) :=
  call (R := Two (KCall.Ans K) Y.Ans) (.inl (.read a x))

/-- **One read under a hidden key, with all counts zero.** If each key gives a stream in `E`, the event holds surely on keys, it has the
chance of `E` in the ideal world, and the terms make up the difference. -/
theorem event_caught (Y : G.Paging) {a : G.KeyName} (h : a ∈ hiddenKeys S) (F : K.Fn) (fill : G.Fill) (M : G.Program → G.Matching)
    (x : K.Other) (E : K.Out x → Prop) (hF : ∀ κ, E (F κ (.inr (a, x)))) :
    let A : K.Reader Y Prop := do let u ← readL Y a x; pure (∃ v, u = some v ∧ E v)
    Counts.Laid ⟨0, 0, 0, 0, 0⟩ 0 A ∧ A.Calls (Y.mark (KCall.mark Call.reads)) 0 ∧
    laid X S F fill ∅ A True = 1 ∧ idealLaid X S F fill M A True = mean (unif (K.Out x)) (fun v => ind (E v)) ∧
      termsLaid X S F fill ∅ A = 1 - (mean (unif (K.Out x)) (fun v => ind (E v))).toReal := by
  intro A
  have run (g : K.Streams) : Y.oracle.law ((exposedLaid X S F fill A).via (answering g)) = .pure (E (g (.inr (a, x)))) := by
    simp only [A, exposedLaid, readL, serve_seq, serve_call, openedLaid, openedFilled, opened, if_pos h, throughPages, bind_map_left,
      serve_pure, map_bind, map_pure, via_bind, via_map, via_call, via_pure, answering, pure_bind, Env.law_pure, Option.some.injEq,
      exists_eq_left']
  have k : laid X S F fill ∅ A True = 1 := by
    simp only [laid, run, notMem_empty, if_false, hF, ← mean_ind_true, mean_bind, mean_pure, ind_true, mean_const]
  have u : mean (unif K.Streams) (fun g => ind (E (g (.inr (a, x))))) = mean (unif (K.Out x)) (fun v => ind (E v)) :=
    mean_at (Y := K.Ans) (.inr (a, x)) fun v => ind (E v)
  refine ⟨⟨⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
    fun _ => le_rfl⟩, ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩, k, ?_, ?_⟩
  · simp only [idealLaid, A, readL, via_bind, via_call, via_pure, dressPaged, dress, if_pos h, pure_bind, Env.law_pure, ← mean_ind_true,
      mean_bind, mean_pure, Option.some.injEq, exists_eq_left']
    exact u
  · rw [← laid_terms F (empty_subset _), k, laid_all]
    simp only [run, ← mean_ind_true, mean_bind, mean_pure]
    rw [u]; simp

/-- **Counter mode.** For a stream of `b` blocks of a cipher under distinct counters, the terms sum to the chance that `b` uniform blocks
repeat. -/
theorem counter_caught (Y : G.Paging) {a : G.KeyName} (h : a ∈ hiddenKeys S) (F : K.Fn) (fill : G.Fill) (M : G.Program → G.Matching)
    (x : K.Other) {Blk : Type} {b : ℕ} (join : (Fin b → Blk) ≃ K.Out x) (ctr : Fin b ↪ Blk) (enc : K.Key → Equiv.Perm Blk)
    (hF : ∀ κ, F κ (.inr (a, x)) = join fun i => enc κ (ctr i)) :
    ∃ A : K.Reader Y Prop, Counts.Laid ⟨0, 0, 0, 0, 0⟩ 0 A ∧ A.Calls (Y.mark (KCall.mark Call.reads)) 0 ∧
      termsLaid X S F fill ∅ A = 1 - (mean (unif (K.Out x)) (fun v => ind (Injective (join.symm v)))).toReal := by
  obtain ⟨a1, a2, -, -, a5⟩ := event_caught X Y h F fill M x (fun v => Injective (join.symm v)) fun κ => by
    rw [hF, Equiv.symm_apply_apply]
    exact (enc κ).injective.comp ctr.injective
  exact ⟨_, a1, a2, a5⟩

end SeedEngine.Keyed.Witness.Laid
