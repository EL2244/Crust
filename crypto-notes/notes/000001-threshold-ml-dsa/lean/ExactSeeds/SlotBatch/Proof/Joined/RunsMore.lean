import ExactSeeds.SlotBatch.Main
import ExactSeeds.SlotBatch.Proof.Joined.Runs
import ExactSeeds.SlotBatch.Proof.Joined.RunsCap
import ExactSeeds.SlotBatch.Statement.RunsMore
/-! # The further claims on the factor for started names -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setup.Setting (Wire)

theorem listed : Listed := fun _ _ _ C m i hi => congrArg card (Finset.ext fun rid => by
  simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_map]
  exact ⟨fun h => ⟨h i hi, h⟩, And.right⟩)

theorem limit_calls {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (i : G.H) (runs : ℕ) {α : Type} (B : S.Caller α) (n : ℕ)
    {o : S.Calls → Bool} (ho : o = fun | .inr (.start j _) => j = i | _ => false) :
    (B.serve (limit i runs) n).Calls o (runs - n) := by
  induction B generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b n
  | ask c k ih =>
    have other (c : S.Calls) (k : S.Answers c → S.Caller α) (ih : ∀ r n, ((k r).serve (limit i runs) n).Calls o (runs - n))
        (h : o c = false) (e : limit i runs c n = (·, n) <$> call c) : ((Prog.ask c k).serve (limit i runs) n).Calls o (runs - n) := by
      show (limit i runs c n >>= fun y => (k y.1).serve (limit i runs) y.2).Calls _ _
      rw [e]
      exact ⟨by simp [h], fun r => by simpa [h] using ih r n⟩
    rcases c with c | c
    · exact other _ k ih (by rw [ho]) rfl
    · cases c
      case start j x =>
        by_cases e : j = i
        · subst e
          have t : o (.inr (.start j x)) = true := by simp [ho]
          show (limit j runs (.inr (.start j x)) n >>= fun y => (k y.1).serve (limit j runs) y.2).Calls _ _
          by_cases l : n < runs
          · simp only [limit, if_true, l]
            exact ⟨by simp [t]; omega, fun r => by simpa [t, Nat.sub_sub] using ih r (n + 1)⟩
          · simp only [limit, if_true, l, if_false]
            exact ih _ n
        · exact other _ k ih (by simp [ho, e]) (by simp [limit, e])
      all_goals exact other _ k ih (by rw [ho]) rfl
theorem refusing : Refusing := fun H Γ G S C runs cap strong i hi B =>
  (oneCap H Γ G S C runs cap strong i hi).1 _ (.map (limit_calls i runs B 0 rfl))

theorem cappedReduce : CappedReduce := by
  intro H expandA Γ G S C cap k r strong B m n f g K i hi c
  have := runsReduce H expandA Γ G S C cap k r strong B m n f g K
  unfold gameRuns at this
  rwa [(oneCap H Γ G S C (r + 1) cap strong i hi).1 B c] at this

open WholeCounts in
theorem runsSolverCalls : RunsSolverCalls := by
  intro H Γ G S Y P T F W C runs cap q t l β strong B m n K shaped hβ ht hl A A'
  have old := WholeCounts.whole_counted (Y := Y) (H := H) (C := C) K cap strong
  have same := runsCalls H Γ G S Y P W C runs cap strong B
  have counted : SeedEngine.Setup.Setting.Counted A m (m.steps + m.tests) :=
    ⟨⟨(same _ _).2 old.1.1, (same _ _).2 old.1.2.1, (same _ _).2 old.1.2.2.1, (same _ _).2 old.1.2.2.2.1,
      few_map (few_serve WholeCounts.few_parties K.keyNames _)⟩, (same _ _).2 old.2⟩
  have streams : A.Calls (fun | .inr (.stream ..) => true | _ => false) (n.streams G β) := (same _ _).2
    ((streams_whole (u := fun _ => false) (fun _ => rfl) (fun _ _ => rfl) (fun _ h => h) K hβ (.none B 0) cap strong).mono (by simp))
  have up := SeedEngine.Setup.aboveCalls S.E Y.keying P T S.X F _ _ _ A
    (fun | .keys | .hash _ => false | _ => true) t (m.steps + m.tests) (l + n.streams G β)
    ((same _ _).2 (calls_whole (.none _) (fun _ => rfl) (fun c h => by rcases c with c | c <;> cases c <;> exact h)
      (fun _ _ => rfl) (fun _ _ _ => rfl) ht cap strong)) counted.2
    ((same _ _).2 (streams_whole (fun _ => rfl) (fun _ _ => rfl) (fun c h => by rcases c with c | c <;> cases c <;> exact h)
      K hβ hl cap strong))
  have wired := SeedEngine.Setup.wiredCalls P W A' t _
    (up.1.of_le fun c h => by rcases c with c | c <;> cases c <;> exact h)
    (up.2.of_le fun c h => by rcases c with c | c <;> cases c <;> exact h)
  refine ⟨streams, wired.1, wired.2.1, wired.2.2, fun a ha => ?_⟩
  have set := SeedEngine.Setup.setCalls S.E S.X shaped Y.keying P T F _ _ Wire.opens (SeedEngine.Setup.Setting.wiredSimulator W) _ a ha A
  exact ⟨set.2.1 _ _ counted.2 (streams.of_le fun c h => by rcases c with (c | c) | c <;> cases c <;> exact h), set.2.2.1 m counted.1⟩

theorem runsDeployed : RunsDeployed := by
  intro H expandA Γ I cap k r pairs ways δ η strong m n fit price D U hU I' C B K
  obtain ⟨f, b, -, t, -⟩ := wholeDeploys expandA Γ I k ways δ fit D U hU
  rw [← b m]
  exact wholeRunsReduce H expandA Γ _ I'.S I'.Y I'.P I'.T I'.F I'.W C cap k r pairs ways δ η strong B m n f.1 f.2 f.3 f.4 f.5 K
    fun A => (t A n).2.trans (price A)
theorem runsDeployedAtDesign_of (at' : WholeRunsAtDesign) : RunsDeployedAtDesign := by
  intro X Γ I strong brief Q l l' r pairs ways δ η m n pre solver fits price paired rings capped few sized hQ a b c' d e g' D U within I' C
  obtain ⟨f, -, -, terms, sizes, key⟩ := wholeDeploys _ Γ I _ ways δ fits D U within
  obtain ⟨p, g, c⟩ := key l m ⟨paired, rings, capped⟩
  exact ⟨fun A => Prep.Proof.deals _ _ (f.batches A).design, fun B keeps => at' X Γ _ I'.S _ I'.Y I'.P I'.T I'.F I'.W C strong brief Q l l' r
    pairs ways δ η B m n pre solver f.setUp f.key f.batches f.runs f.reads keeps (fun A => (terms A n).2.trans (price A))
    p g c few (sizes l' n brief sized) hQ a b c' d e g'⟩
end ExactSeeds.SlotBatch.Joined.Proof
