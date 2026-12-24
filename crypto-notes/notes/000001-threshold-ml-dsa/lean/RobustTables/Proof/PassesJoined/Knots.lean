import RobustTables.Proof.PassesJoined.KnotsCount
import RobustTables.Proof.PassesJoined.Clashes
import RobustTables.Proof.Blame.ChainsTable

/-! # Chains of runs are rarely knotted -/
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
open MoulinCores (Costs)
open SeedEngine.Proof.Chain (Safe Rounds sz answer sz_empty ro_holds)
open RobustTools.Proof.Kept (step_le)
open RobustTables.Blame.Lucky (mean_le_left)
open RobustTables.Knitting.Clashing (ro_other)
set_option linter.unusedSectionVars false
namespace Knotting

/-! ## A potential on the record -/
variable (J) in
/-- No coin of the transcript meets a node. -/
abbrev Loose : Name × Bytes → J.R.Dg → List (J.R.Reply × J.R.Coins) → Prop := fun _ _ t => ∀ y ∈ t, ¬ SeedEngine.Meets J.R.node y.2.2
theorem loose_rounds (ok : J.R.Ok) : Rounds (Loose J) (15 / (J.R.least : ℝ≥0∞)) := fun x g t e h => by
  refine le_trans (mean_ind_mono _ (E' := fun c : J.R.Coins => SeedEngine.Meets J.R.node c.2) fun c _ n => by_contra fun k => n fun y hy => ?_) ?_
  · rcases List.mem_append.1 hy with a | a
    · exact h y a
    · rw [List.mem_singleton.1 a]; exact k
  refine (mean_unif_prod fun c : J.R.Coins => ind (SeedEngine.Meets J.R.node c.2)).le.trans (mean_le _ fun _ _ => ?_)
  refine le_trans (mean_ind_mono _ fun z _ ⟨m, hm, k⟩ => ?_) ((Proof.Check.mean_residue_mem
    ((fun m => IsLocalRing.residue _ (J.R.node m)) '' ↑(range 15)) 15 ((Set.encard_image_le ..).trans (Set.encard_coe_eq_coe_finsetCard _).le)).trans ?_)
  · exact ENNReal.div_le_div (by norm_num) (Nat.cast_le.2 ok.ring.2.2)
  · exact ⟨m, by simpa using hm, (not_not.1 ((Proof.Check.isUnit_sub_iff _ _).not.1 k)).symm⟩
/-- What is left of the chance, with `n` calls to come. -/
def worth (n : ℕ) (T : Trail J) : ℝ≥0∞ := if Knotted T then 1 else min 1 (n * (15 / (J.R.least : ℝ≥0∞)) + n * (2 * sz T + n) / Fintype.card J.R.Dg)
theorem worth_le_one (n) (T : Trail J) : worth n T ≤ 1 := by unfold worth; split_ifs; exacts [le_rfl, min_le_left ..]
theorem worth_mono (T : Trail J) (a b : ℕ) (h : a ≤ b) : worth a T ≤ worth b T := by
  unfold worth; split_ifs
  · exact le_rfl
  · gcongr
theorem knotted_le (T : Trail J) : ind (Knotted T) ≤ worth 0 T := by
  by_cases h : Knotted T
  · rw [worth, if_pos h]; exact ind_le_one _
  · rw [ind_neg h]; exact zero_le
theorem worth_start (n : ℕ) : worth (J := J) n (fun _ => none) ≤ n * (15 / (J.R.least : ℝ≥0∞)) + (n : ℝ≥0∞) ^ 2 / Fintype.card J.R.Dg := by
  have f : ¬ Knotted (J := J) (fun _ => none) := fun k => k ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ c => nomatch c.name⟩
  rw [worth, if_neg f, sz_empty, mul_zero, zero_add, sq]
  exact min_le_right ..
theorem worth_call (ok : J.R.Ok) (n : ℕ) (T : Trail J) (z) : mean (ro (answer J.R.Coins) z T) (fun r => worth n r.2) ≤ worth (n + 1) T := by
  by_cases f : Knotted T
  · rw [worth, if_pos f]; exact mean_le_one _ fun _ => worth_le_one ..
  rw [worth, if_neg f]
  have f := not_not.1 f
  refine le_min (mean_le_one _ fun _ => worth_le_one ..) (step_le (C := Loose J) (fun _ _ => nofun) (loose_rounds ok) f.1 f.2 z n _
    (fun _ => worth_le_one ..) fun r _ a b => ?_)
  rw [worth, if_neg fun k => k ⟨a, b⟩]
  exact min_le_right ..

/-! ## The record beside the table of all oracles -/
variable (ν : Laws)
variable (J C) in
abbrev Cells := Tab (Oracle.Val (J := J) (C := C))
/-- The cells of the chains of runs. -/
def part (T : Cells J C) : Trail J := fun z => T (.inl (.inr (.inl z)))
/-- The oracles of runs, in the table of all oracles. -/
def below' (z : J.R.Extra C) (T : Cells J C) : PMF (z.Val × Cells J C) := ro (Knitting.laws J C ν) (.inl (.inr z)) T
/-- The host of these calls under the record. -/
abbrev kept := under (below' (J := J) (C := C) ν) trailing
theorem kept_chain (z) (S : Trail J) (T : Cells J C) : kept ν (.inl z) (S, T) = (below' ν (.inl z) T).map fun r => (r.1, update S z (S z <|> some r.1), r.2) := by
  simp only [kept, under, trailing, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem kept_hash (z) (S : Trail J) (T : Cells J C) : kept ν (.inr z) (S, T) = (below' ν (.inr z) T).map fun r => (r.1, S, r.2) := by
  simp only [kept, under, trailing, lawWith_map, lawWith_call, PMF.map_comp]; rfl
variable {ν} in
theorem part_other {z : J.Oracle C} (h : ∀ y, z ≠ .inl (.inr (.inl y))) {T : Cells J C} {r} (hr : r ∈ (ro (Knitting.laws J C ν) z T).support) : part r.2 = part T :=
  funext fun y => ro_other hr (h y).symm
theorem kept_joined (z) (u : Trail J × Cells J C) (i : u.1 = part u.2) : ∀ r ∈ (kept ν z u).support, r.2.1 = part r.2.2 := by
  obtain ⟨S, T⟩ := u
  obtain rfl : S = part T := i
  intro r hr
  rcases z with z | z
  · rw [kept_chain] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    funext x
    by_cases e : x = z
    · subst e
      show update (part T) x (part T x <|> some y.1) x = y.2 (.inl (.inr (.inl x)))
      rw [update_self, ro_holds hy]
      cases k : part T x with
      | none => rfl
      | some b => exact congrArg some ((mem_ro _ hy).2 b k).symm
    · exact (update_of_ne e ..).trans (ro_other hy (by simpa using e)).symm
  · rw [kept_hash] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (part_other (fun _ => by simp) hy).symm
theorem kept_worth (ok : J.R.Ok) (z) (u : Trail J × Cells J C) (n : ℕ) (i : u.1 = part u.2) : mean (kept ν z u) (fun r => worth n r.2.1) ≤ worth (n + chained z) u.1 := by
  obtain ⟨S, T⟩ := u
  obtain rfl : S = part T := i
  rcases z with z | z
  · rw [kept_chain, mean_map]
    refine le_trans (le_of_eq ?_) (worth_call ok n (part T) z)
    cases e : part T z with
    | some a =>
      rw [below', ro_some _ (show T (.inl (.inr (.inl z))) = some a from e), ro_some _ e, mean_pure, mean_pure]
      exact congrArg (worth n) (update_eq_self_iff.2 e.symm)
    | none =>
      rw [below', ro_none _ (show T (.inl (.inr (.inl z))) = none from e), ro_none _ e, mean_map, mean_map]
      cases z <;> rfl
  · rw [kept_hash, mean_map]; exact mean_le _ fun _ _ => le_rfl

variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)
open Clashing (St drawing)
/-- A step of a run, under random oracles. -/
theorem drawing_turn (x : J.R.Turn C) (N : Note J C) (s : Low J C) (T : Cells J C) (φ : Trail J × Cells J C → ℝ≥0∞) :
    mean (drawing U w Q ν key (.inl (.inr (.inr x))) (N, s, T)) (fun r => φ (r.2.2.1.2, r.2.2.2)) =
      mean (lawWith (kept ν) (stepping U w s.1.1.1.1 (opened s.1.1.1) s.1.1.2.1 s.1.2 x) (s.2, T)) fun r => φ r.2 := by
  simp only [drawing, under, Knitting.noting, playing, below, lawWith_map, lawWith_call, mean_map, lift, via_map, via_via, lawWith_via, own, via_call]
  rw [mean_lawWith_serve]
  rfl
/-- All other calls leave the record and these cells. -/
theorem drawing_other {x : J.Inner C} (hx : ∀ y, x ≠ .inl (.inr (.inr y))) (N : Note J C) (s : Low J C) (T : Cells J C) :
    ∀ r ∈ (drawing U w Q ν key x (N, s, T)).support, r.2.2.1.2 = s.2 ∧ part r.2.2.2 = part T := by
  have two {α : Type} (c : X.Whole α) : ∀ r ∈ (lawWith (ro (Knitting.laws J C ν)) (lift (lift c) : J.Code C α) T).support, part r.2 = part T := by
    rw [lift, lift, lawWith_via, lawWith_via]
    refine lawWith_inv (Inv := fun T' : Cells J C => part T' = part T) (fun x T' h r hr => ?_) c rfl
    rw [lawWith_call, lawWith_call] at hr
    exact (part_other (fun _ => by simp) hr).trans h
  intro r hr
  rcases x with (z | x | x) | z | z
  on_goal 3 => exact (hx x rfl).elim
  all_goals simp only [drawing, under, Knitting.noting, playing, below, Knit.extra, own, lawWith_map, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr
  all_goals obtain ⟨y, hy, rfl⟩ := hr
  on_goal 3 => exact ⟨rfl, part_other (fun _ => by simp) hy⟩
  on_goal 3 => exact ⟨rfl, part_other (fun _ => by simp) hy⟩
  all_goals
    rw [lift, via_map] at hy
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨rfl, two _ v hv⟩
theorem drawing_joined (x) (u : St J C) (i : u.2.1.2 = part u.2.2) : ∀ r ∈ (drawing U w Q ν key x u).support, r.2.2.1.2 = part r.2.2.2 := by
  obtain ⟨N, s, T⟩ := u
  by_cases e : ∃ y, x = .inl (.inr (.inr y))
  · obtain ⟨y, rfl⟩ := e
    have := drawing_turn ν U w Q key y N s T fun a => ind (¬ a.1 = part a.2)
    intro r hr
    refine not_not.1 ((mean_ind_eq_zero _ fun r : _ × St J C => ¬ r.2.2.1.2 = part r.2.2.2).1 (this.trans (le_antisymm (mean_le _ fun v hv => ?_) zero_le)) r hr)
    exact (ind_neg (not_not.2 (lawWith_inv (Inv := fun a : Trail J × Cells J C => a.1 = part a.2) (kept_joined ν) _ (s := (s.2, T)) i v hv))).le
  · intro r hr
    obtain ⟨a, b⟩ := drawing_other ν U w Q key (fun y c => e ⟨y, c⟩) N s T r hr
    exact a.trans (Eq.trans i b.symm)
theorem drawing_worth (ok : J.R.Ok) (x) (u : St J C) (n : ℕ) (i : u.2.1.2 = part u.2.2) :
    mean (drawing U w Q ν key x u) (fun r => worth n r.2.2.1.2) ≤ worth (n + linked x) u.2.1.2 := by
  obtain ⟨N, s, T⟩ := u
  by_cases e : ∃ y, x = .inl (.inr (.inr y))
  · obtain ⟨y, rfl⟩ := e
    exact (drawing_turn ν U w Q key y N s T fun a => worth n a.1).le.trans (mean_le_left (Φ := fun n (a : Trail J × Cells J C) => worth n a.1)
      (I := fun a => a.1 = part a.2) (fun a => worth_mono a.1) (kept_joined ν) (kept_worth ν ok) (costs_stepping U w _ _ _ _ y) n (s := (s.2, T)) i)
  · exact mean_le _ fun r hr => by
      rw [(drawing_other ν U w Q key (fun y c => e ⟨y, c⟩) N s T r hr).1]
      exact worth_mono _ _ _ (Nat.le_add_right ..)
end Knotting
open Knotting

theorem knots : Knots := fun p X J _ _ _ C U Q ε ν key α A test h h' m _ ok hA w => by
  intro n
  rw [Clashing.mean_simRun U w Q ν key A test fun N => ind (Knotted N.2)]
  refine (mean_mono _ fun r _ => knotted_le _).trans ((mean_le_left (Φ := fun n (u : Clashing.St J C) => worth n u.2.1.2) (I := fun u => u.2.1.2 = part u.2.2)
    (fun u => worth_mono u.2.1.2) (drawing_joined ν U w Q key) (drawing_worth ν U w Q key ok.course) (costs_core U hA) 0
    (s := ([], first J C, fun _ => none)) rfl).trans ?_)
  rw [zero_add]
  exact worth_start n

end RobustTables.Passes.Onward
