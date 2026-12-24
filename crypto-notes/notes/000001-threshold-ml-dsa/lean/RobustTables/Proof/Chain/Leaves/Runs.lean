import RobustTables.Proof.Chain.Leaves.Shape
import RobustTables.Proof.Batches.Leaves.RunsClosed
import RobustTools.MainBatches

/-! # From batches on messages to the functionality, beside the run for `u`

A move of the run calls the batches for results alone, which no count marks. So the counts of the adversary bound those of the environment of the batches. -/
noncomputable section
namespace RobustTables.Chain.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Leaves
open Common.Prog
open scoped ENNReal

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {Q α : Type} {A : Q → Type} {o : Q → Bool}

/-- Code that makes unmarked calls alone. -/
theorem calls_of_reads {S : Q → Prop} {x : Prog Q A α} (r : Reads S x) (h : ∀ c, S c → o c = false) (n : ℕ) : x.Calls o n := by
  induction x generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (r b) n
  | ask c k ih => exact ⟨by simp [h c r.1], fun v => ih v (r.2 v) _⟩
/-- The mark, on the calls of the code of a move. -/
abbrev inMove (o : Q → Bool) : Asks R C Q → Bool := Sum.elim (Sum.elim (inCode o) fun _ => false) fun _ => false
theorem calls_below {x : Code Y Q A α} {n} (h : x.Calls (inCode o) n) : (below x : Over R C Q A α).Calls (inMove o) n := calls_lift (calls_lift h)
theorem calls_tooled (ws : (R.words C).Table) (ts : (R.tallying C).Table) (s) {x : Over R C Q A α} {n} (h : x.Calls (inMove o) n) :
    (tooled (trueTools ws ts) s x).Calls (inCode o) n := by
  refine calls_aside _ (Calls.map ((Calls.serve (k := 1) ?_ h _).mono (by omega)))
  rintro (z | z | z) t
  · rw [one_mul]; exact (Calls.call z).map
  · trivial
  · exact calls_via (fun _ => calls_own _ 0) _ _

variable (X : Rules F C C') (N : ℕ) (spell : F.Dg → Bytes)
theorem calls_lately {o : E.Call → Bool} {c : Bytes ⊕ Act E R → Bool} (h : Passes (plain E) o fun x => c (x.map id .batch))
    (result : ∀ j n, o (.inr (.result j n)) = false) (ν) {P : KeyShown → Player E R (Bytes × Sig)} {n} (hP : ∀ w, Prog.Calls c (P w) n) :
    (lately X N spell ν P).Calls o n := by
  refine calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.sample_bind fun υ => Calls.sample_bind fun ws => Calls.sample_bind fun ts =>
    bind_zero (calls_tooled ws ts _ ((Calls.serve (k := 1) ?_ (hP w) _).mono (by omega))) fun r => (calls_via (fun z => calls_hashed z 0) _ 0).map)
  rintro (z | x) s
  · exact (calls_below (calls_hashed ..)).map
  by_cases e : Outer x
  · refine calls_of_reads (shape_act (W := plain E) spell key X N υ true true e s).2 ?_ _
    rintro (((c | z) | z) | z) t
    · obtain ⟨j, n, rfl⟩ := t; exact result j n
    all_goals rfl
  rcases x with x | x | ⟨j, c⟩
  · rw [one_mul]
    show (act X N true (plain E) spell key υ (.batch x) s).Calls _ _
    rw [act_inner spell key X N υ true e]
    exact (calls_below (calls_turn X N true key h υ x s.home)).map
  all_goals exact (e trivial).elim
/-- The counts of the game with late leaves, as an environment of the batches. -/
theorem counts (ν) {P : KeyShown → Player E R (Bytes × Sig)} {h h' h'' m b a} (hP : ∀ w, (P w).Calls h h' h'' m b a) :
    (⟨h'', h'', h'', h'', m, m, m, m, m, m, m⟩ : Extra.Counts).Bound (lately X N spell ν P) := by
  have hashes {o : E.Call → Bool} (e : ∀ z, o (.inr z) = false) : (lately X N spell ν P).Calls o h'' :=
    calls_lately X N spell ⟨fun _ => Calls.call_one _, fun _ _ => Calls.call_zero (e _) _, fun _ => Calls.call_zero (e _) _, fun _ _ => Calls.call_zero (e _) _,
      fun _ _ _ => Calls.call_zero (e _) _, fun _ _ => Calls.call_zero (e _) _, fun _ _ => Calls.pure _ _⟩ (fun _ _ => e _) ν fun w => (hP w).2.2.1
  have moves {o : E.Call → Bool} (e : ∀ z, o (.inl z) = false) (fix : ∀ k m, o (.inr (.fix k m)) = false) (result : ∀ j n, o (.inr (.result j n)) = false) :
      (lately X N spell ν P).Calls o m :=
    calls_lately X N spell ⟨fun _ => Calls.call_zero (e _) _, fun _ _ => Calls.call_zero (fix ..) _, fun _ => Calls.call_one _, fun _ _ => Calls.call_one _,
      fun _ _ _ => Calls.call_one _, fun _ _ => Calls.call_zero (result ..) _, fun _ _ => Calls.pure _ _⟩ result ν fun w => (hP w).2.2.2.1
  have starts := moves (o := isStart) (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have taken : ∀ (c : E.Call) (r : Extra.Call.Ans E c), isStart c = false → c.taken r = none := by
    rintro (z | z) r e
    · rfl
    · cases z <;> first | rfl | cases e
  refine ⟨hashes fun _ => rfl, hashes fun _ => rfl, hashes fun _ => rfl, hashes fun _ => rfl, moves ?_ ?_ ?_, moves ?_ ?_ ?_, moves ?_ ?_ ?_, moves ?_ ?_ ?_,
    moves ?_ ?_ ?_, moves ?_ ?_ ?_, few_of_calls taken starts⟩
  all_goals first | exact fun _ => rfl | exact fun _ _ => rfl
end Leaves
open Common

theorem toRuns : ToRuns := fun p F Y C C' E _ _ _ X spell N ε J ν P _ _ _ _ _ _ hP => by
  rw [← sub_le_iff_le_add']
  exact ((le_abs_self _).trans (abs_apply_sub_le _ _ True)).trans
    (Batch.fromTools RobustTools.batches p F Y C C' E X ε J.joined Prop _ _ (Leaves.counts X N spell ν hP))

end RobustTables.Chain
