import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Joined.Game.Clashes

/-! # Digests of summaries rarely collide -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Sworn.Clashing (list_union)
open RobustTables.Knitting.Clashing (ro_same ro_other lift_keeps marked Marks noted_cases clash_cons summaries summary_marks marked_calls)
namespace Clashing
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (ν : Laws) (key : Key)

/-- The record of calls, the state of the game below and the table of all oracles. -/
abbrev St (J : X.Knit) (C : Finset p.Party) := Note J C × Low J C × Tab (Oracle.Val (J := J) (C := C))
/-- The host of the calls of the simulator, under random oracles. -/
def drawing : (z : J.Inner C) → St J C → PMF (Inner.Val z × St J C) := under (under (ro (Knitting.laws J C ν)) (playing U w Q key)) Knitting.noting
theorem mean_simRun {α : Type} (A : J.Player C α) (test : X.Look α) (φ : Note J C × Trail J → ℝ≥0∞) : mean (Knitting.drawn ν (simRun U w Q key A test)) (fun r => φ r.2) =
    mean (lawWith (drawing U w Q ν key) (Knitting.core U A) ([], first J C, fun _ => none)) fun r => φ (r.2.1, r.2.2.1.2) := by
  rw [Knitting.drawn, MoulinCores.Blur.lazy_ro, mean_map, simRun, mean_lawWith_seq]
  simp only [mean_lawWith_map, mean_const]
  rw [mean_lawWith_serve, mean_lawWith_serve]
  rfl
theorem drawing_more (z : J.More C) (N s T) : drawing U w Q ν key (.inr (.inl z)) (N, s, T) =
    (ro (Knitting.laws J C ν) (.inr (.inl z)) T).map fun r => (r.1, Knitting.noted z r.1 N, s, r.2) := by
  simp only [drawing, under, Knitting.noting, playing, Knit.extra, own, lawWith_map, lawWith_call, PMF.map_comp]; rfl
/-- All other calls keep the record and these oracles. -/
theorem drawing_rest {x : J.Inner C} (hx : ∀ z, x ≠ .inr (.inl z)) (N s T) : ∀ r ∈ (drawing U w Q ν key x (N, s, T)).support,
    r.2.1 = N ∧ ∀ z, r.2.2.2 (.inr (.inl z)) = T (.inr (.inl z)) := by
  intro r hr
  rcases x with x | z | u
  · simp only [drawing, under, Knitting.noting, playing, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => lift_keeps ν _ T y hy _⟩
  · exact (hx z rfl).elim
  · simp only [drawing, under, Knitting.noting, playing, Knit.extra, own, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z => ro_other hy (by simp)⟩

section Marks
variable {D : Type} (f : (z : J.More C) × z.Val → Option D) (mark : J.More C → Bool) (γ : ℝ≥0∞)
/-- The marked entries are counted, and each drawn value of a marked oracle is recorded. -/
def Tallied (n k : ℕ) (s : St J C) : Prop :=
  (s.1.filter fun x => mark x.1).length + k ≤ n ∧ ∀ z v, mark z = true → s.2.2 (.inr (.inl z)) = some v → ⟨z, v⟩ ∈ s.1
variable {f mark γ ν}
theorem counted_step (h : Marks ν f mark γ) (n : ℕ) (x : J.Inner C) (s : St J C) (k : ℕ) (l : (marked mark x).toNat ≤ k) (i : Tallied mark n k s) :
    ∀ r ∈ (drawing U w Q ν key x s).support, Tallied mark n (k - (marked mark x).toNat) r.2 := by
  obtain ⟨N, s, T⟩ := s
  intro r hr
  by_cases e : ∃ z, x = .inr (.inl z)
  · obtain ⟨z, rfl⟩ := e
    rw [drawing_more] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have a := i.1
    have sub {i} (hw : i ∈ N) : i ∈ Knitting.noted z y.1 N := by rcases noted_cases z y.1 N with c | c <;> simp [c, hw]
    refine ⟨?_, fun o v m e => ?_⟩
    · simp only [marked] at l a ⊢
      rcases noted_cases z y.1 N with c | c <;> rw [c]
      · omega
      · rw [List.filter_cons]
        revert l
        cases mark z <;> simp <;> omega
    · by_cases c : o = z
      · subst c
        rw [h.kept _ _ _ m, Option.some.inj ((ro_same hy).symm.trans e)]
        exact List.mem_cons_self
      · exact sub (i.2 o v m ((ro_other hy (by simpa using c)).symm.trans e))
  · obtain ⟨a, b⟩ := drawing_rest U w Q ν key (fun z c => e ⟨z, c⟩) N s T r hr
    exact ⟨by rw [a]; have := i.1; dsimp only at this; omega, fun z v m c => a ▸ i.2 z v m ((b z).symm.trans c)⟩
theorem clash_step (h : Marks ν f mark γ) (n : ℕ) (x : J.Inner C) (s : St J C) (k : ℕ) (i : Tallied mark n k s) :
    mean (drawing U w Q ν key x s) (fun r => ind (Clash f r.2.1)) ≤ ind (Clash f s.1) + (marked mark x).toNat * (n * γ) := by
  obtain ⟨N, s, T⟩ := s
  by_cases e : ∃ z, x = .inr (.inl z)
  swap
  · exact mean_le _ fun r hr => le_trans (by rw [(drawing_rest U w Q ν key (fun z c => e ⟨z, c⟩) N s T r hr).1]) le_self_add
  obtain ⟨z, rfl⟩ := e
  rw [drawing_more, mean_map]
  dsimp only [marked]
  cases m : mark z with
  | false =>
    refine (mean_le _ fun r _ => ind_mono fun c => ?_).trans le_self_add
    rcases noted_cases z r.1 N with a | a <;> rw [a] at c
    · exact c
    · exact (clash_cons c).resolve_right fun ⟨_, _, _, b, _⟩ => b (h.off _ _ m)
  | true =>
    simp only [h.kept _ _ _ m, Bool.toNat_true, Nat.cast_one, one_mul]
    rcases t : T (.inr (.inl z)) with _ | v
    · rw [ro_none _ t, mean_map]
      calc _ ≤ mean (Knitting.laws J C ν (.inr (.inl z))) (fun v => ind (Clash f N) + ind (∃ y ∈ N.filter fun x => mark x.1, ∃ o, f y = some o ∧ f ⟨z, v⟩ = some o)) :=
            mean_mono _ fun v _ => (ind_mono fun c => (clash_cons c).imp_right fun ⟨_, y, hy, a, b⟩ => by
              obtain ⟨o, hw⟩ := Option.ne_none_iff_exists'.1 a
              refine ⟨y, List.mem_filter.2 ⟨hy, ?_⟩, o, b ▸ hw, hw⟩
              by_contra c
              exact a (b.trans (h.off y.1 y.2 (by simpa using c)))).trans (ind_or_le _ _)
        _ ≤ ind (Clash f N) + (N.filter fun x => mark x.1).length * γ := by
            rw [mean_add, mean_const]
            refine add_le_add le_rfl (list_union _ _ _ fun y _ => ?_)
            rcases e : f y with _ | o
            · simp
            · exact (mean_mono _ fun v _ => ind_mono fun ⟨u, a, b⟩ => Option.some.inj a ▸ b).trans (h.rare z o m)
        _ ≤ _ := by
            have : (N.filter fun x => mark x.1).length ≤ n := le_self_add.trans i.1
            gcongr
    · rw [ro_some _ t, mean_pure]
      exact (ind_mono fun c => (clash_cons c).resolve_right fun a => a.1 (i.2 z v m t)).trans le_self_add
/-- **The birthday bound on recorded calls.** -/
theorem clash_le (h : Marks ν f mark γ) {α : Type} {A : J.Player C α} {test : X.Look α} {n : ℕ} (hA : Law.Calls (marked mark) (Knitting.core U A) n) :
    mean (Knitting.drawn ν (simRun U w Q key A test)) (fun r => ind (Clash f r.2.1)) ≤ n * (n * γ) := by
  rw [mean_simRun U w Q ν key A test fun N => ind (Clash f N.1)]
  have := mean_lawWith_le_calls (h := drawing U w Q ν key) (Ψ := fun s => ind (Clash f s.1)) (Inv := Tallied mark n) (counted_step U w Q key h n)
    (fun x s k _ i => clash_step U w Q key h n x s k i) hA hA (s := ([], first J C, fun _ => none)) ⟨by simp, nofun⟩
  simpa [Knitting.Clash] using this
end Marks

end Clashing
open Clashing

theorem clashes : Clashes := fun p X J _ _ _ C U Q ε ν key α A test h h' m _ _ hA w => by
  rw [sq, div_eq_mul_inv, mul_assoc]
  exact clash_le U w Q key (summary_marks ν) (marked_calls U (d := 0) (e := 1) le_rfl (fun _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) hA)

end RobustTables.Passes.Onward
