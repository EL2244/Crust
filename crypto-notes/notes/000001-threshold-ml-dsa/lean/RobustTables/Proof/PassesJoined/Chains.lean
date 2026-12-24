import RobustTables.Proof.PassesJoined.ChainsCount
import RobustTables.Proof.PassesJoined.ChainsTable
import RobustTables.Proof.Blame.Chains

/-! # Blame with joined accounts and the run on messages: chains of accounts are rarely lucky -/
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
set_option linter.unusedSectionVars false
open MoulinCores (Costs costs_iff)
open RobustTables.Blame.Lucky (mean_le_left ro_ne or_some)
open SeedEngine.Proof.Chain (answer ro_holds)
namespace Lucky
variable (ν : Laws)

variable (J C) in
abbrev Cells := Tab (Oracle.Val (J := J) (C := C))
/-- The cells of names and steps. -/
def part (T : Cells J C) : Tb (Named' J) J.Y.Dg (J.accounting C).Part (J.accounting C).Coins
  | .name x => T (.inr (.inl (.name x.1 x.2)))
  | .step r d e => T (.inr (.inl (.step r d e)))
/-- The record holds these cells, and each name that was called has its values. -/
def Joined (R : Chains J C) (T : Cells J C) : Prop := R.1 = part T ∧ ∀ x, R.2 x = none → R.1 (.name x) = none
variable {ν} in
theorem part_other {z : J.Oracle C} (h : marks z = 0) {T : Cells J C} {r} (hr : r ∈ (ro (Knitting.laws J C ν) z T).support) : part r.2 = part T := by
  funext y
  cases y <;> simp only [part] <;> exact ro_ne hr (by rintro rfl; cases h)
variable {ν} in
theorem part_name {T : Cells J C} {j c r} (hr : r ∈ (ro (Knitting.laws J C ν) (.inr (.inl (.name j c))) T).support) :
    part r.2 = update (part T) (.name (j, c)) (some r.1) := by
  funext y
  by_cases e : y = .name (j, c)
  · subst e; rw [update_self]; exact ro_holds hr
  · rw [update_of_ne e]
    rcases y with ⟨i, y⟩ | _ <;> simp only [part]
    exacts [ro_ne hr fun k => e (by cases k; rfl), ro_ne hr (by simp)]
variable {ν} in
theorem part_step {T : Cells J C} {n d e r} (hr : r ∈ (ro (Knitting.laws J C ν) (.inr (.inl (.step n d e))) T).support) :
    part r.2 = update (part T) (.step n d e) (some r.1) := by
  funext y
  by_cases k : y = .step n d e
  · subst k; rw [update_self]; exact ro_holds hr
  · rw [update_of_ne k]
    cases y <;> simp only [part]
    exacts [ro_ne hr (by simp), ro_ne hr fun u => k (by cases u; rfl)]
/-- Code with no call on a name or a step leaves these cells. -/
theorem part_free {α : Type} {c : J.Code C α} (h : Costs marks c 0) (T : Cells J C) : ∀ r ∈ (lawWith (ro (Knitting.laws J C ν)) c T).support, part r.2 = part T := by
  induction c generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b hb) T r hr
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [ih y.1 ((h.2 y.1).le (Nat.sub_le ..)) y.2 r hr, part_other (Nat.le_zero.1 h.1) hy]

/-- The host of the calls under the record. -/
abbrev kept (v : Val J C) := under (ro (Knitting.laws J C ν)) (recording v)
theorem kept_other (v : Val J C) {z : J.Oracle C} (h : marks z = 0) (R T) : kept ν v z (R, T) = (ro (Knitting.laws J C ν) z T).map fun r => (r.1, R, r.2) := by
  have e : recording v z R = (·, R) <$> call (R := Oracle.Val) z := by
    rcases z with z | z | z
    on_goal 2 => cases z <;> first | rfl | cases h
    all_goals rfl
  simp only [kept, under, e, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem kept_name (v : Val J C) (j c R T) : kept ν v (.inr (.inl (.name j c))) (R, T) = (ro (Knitting.laws J C ν) (.inr (.inl (.name j c))) T).map fun r =>
    (r.1, (update R.1 (.name (j, c)) (R.1 (.name (j, c)) <|> some r.1), update R.2 (j, c) (R.2 (j, c) <|> some v)), r.2) := by
  simp only [kept, under, recording, Knit.extra, own, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem kept_step (v : Val J C) (n d e R T) : kept ν v (.inr (.inl (.step n d e))) (R, T) = (ro (Knitting.laws J C ν) (.inr (.inl (.step n d e))) T).map fun r =>
    (r.1, (update R.1 (.step n d e) (R.1 (.step n d e) <|> some r.1), R.2), r.2) := by
  simp only [kept, under, recording, Knit.extra, own, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem marks_cases (z : J.Oracle C) : marks z = 0 ∨ (∃ j c, z = .inr (.inl (.name j c))) ∨ ∃ n d e, z = .inr (.inl (.step n d e)) := by
  rcases z with z | z | z
  on_goal 2 => cases z <;> simp [marks]
  all_goals exact .inl rfl
theorem kept_joined (v : Val J C) (z) (u : Chains J C × Cells J C) (i : Joined u.1 u.2) : ∀ r ∈ (kept ν v z u).support, Joined r.2.1 r.2.2 := by
  obtain ⟨R, T⟩ := u
  intro r hr
  rcases marks_cases z with h | ⟨j, c, rfl⟩ | ⟨n, d, e, rfl⟩
  · rw [kept_other ν v h] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨i.1.trans (part_other h hy).symm, i.2⟩
  · rw [kept_name] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨?_, fun x hx => ?_⟩
    · show update R.1 _ _ = part y.2
      rw [part_name hy, or_some fun b k => (mem_ro _ hy).2 b ((congrFun i.1 (.name (j, c))).symm.trans k), show R.1 = part T from i.1]
    · replace hx : update R.2 (j, c) (R.2 (j, c) <|> some v) x = none := hx
      have ne : x ≠ (j, c) := by
        rintro rfl
        cases k : R.2 (j, c) <;> simp [k] at hx
      rw [update_of_ne ne] at hx
      exact (update_of_ne (by simpa using ne) ..).trans (i.2 x hx)
  · rw [kept_step] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨?_, fun x hx => (update_of_ne (by simp) ..).trans (i.2 x hx)⟩
    show update R.1 _ _ = part y.2
    rw [part_step hy, or_some fun b k => (mem_ro _ hy).2 b ((congrFun i.1 (.step n d e)).symm.trans k), show R.1 = part T from i.1]
/-- A call on one cell of all oracles is the call on the record. -/
theorem mean_cell {R : Tb (Named' J) J.Y.Dg (J.accounting C).Part (J.accounting C).Coins} {T : Cells J C} (z : Hashing (Named' J) J.Y.Dg (J.accounting C).Part)
    {μ : PMF (Hashing.Ans (J.accounting C).Coins z × Cells J C)} (h : (∀ a, R z = some a → μ = .pure (a, T)) ∧
      (R z = none → μ.map Prod.fst = answer (J.accounting C).Coins z)) (φ : Tb (Named' J) J.Y.Dg (J.accounting C).Part (J.accounting C).Coins → ℝ≥0∞) :
    mean μ (fun r => φ (update R z (R z <|> some r.1))) = mean (ro (answer (J.accounting C).Coins) z R) fun r => φ r.2 := by
  cases e : R z with
  | some a => rw [h.1 a e, ro_some _ e, mean_pure, mean_pure, ← e]; exact congrArg φ (by rw [e]; exact update_eq_self_iff.2 e.symm)
  | none => rw [ro_none _ e, mean_map, ← h.2 e, mean_map]; rfl
theorem kept_worth (ok : J.Ok C) (v : Val J C) (z) (u : Chains J C × Cells J C) (n : ℕ) (i : Joined u.1 u.2) :
    mean (kept ν v z u) (fun r => worth n r.2.1) ≤ worth (n + marks z) u.1 := by
  obtain ⟨R, T⟩ := u
  rcases marks_cases z with h | ⟨j, c, rfl⟩ | ⟨m, d, e, rfl⟩
  · rw [kept_other ν v h, mean_map, h]; exact Eq.le (mean_const _ (worth n R))
  · rw [kept_name, mean_map]
    have k : R.1 (.name (j, c)) = T (.inr (.inl (.name j c))) := congrFun i.1 (.name (j, c))
    refine (mean_cell (.name (j, c)) ⟨fun a w => ro_some _ (k.symm.trans w), fun w => ?_⟩ fun t => worth n (t, _)).le.trans
      (worth_call ok n R (safe_name i.2 (j, c) v) _)
    rw [ro_none _ (k.symm.trans w), PMF.map_comp]
    exact PMF.map_id _
  · rw [kept_step, mean_map]
    have k : R.1 (.step m d e) = T (.inr (.inl (.step m d e))) := congrFun i.1 (.step m d e)
    refine (mean_cell (.step m d e) ⟨fun a w => ro_some _ (k.symm.trans w), fun w => ?_⟩ fun t => worth n (t, _)).le.trans
      (worth_call ok n R (fun f => f.2) _)
    rw [ro_none _ (k.symm.trans w), PMF.map_comp]
    exact PMF.map_id _

variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)
/-- The host of the calls of the network. -/
abbrev seen := under (ro (Knitting.laws J C ν)) (watch U w Q key)
theorem seen_joined (x) (u : Sim J C × Cells J C) (i : Joined u.1.chains u.2) : ∀ r ∈ (seen ν U w Q key x u).support, Joined r.2.1.chains r.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨t, ht, hy⟩ := mem_lawWith_seq.1 hy
  obtain rfl := mem_lawWith_pure.1 hy
  exact lawWith_inv (Inv := fun s : Chains J C × Cells J C => Joined s.1 s.2) (kept_joined ν v.1) _
    (s := (u.1.chains, v.2)) ⟨i.1.trans (part_free ν (valuing_free _ x) _ v hv).symm, i.2⟩ (t.1.1, t.1.2, t.2) (Luck.mem_under.2 ht)
theorem seen_worth (ok : J.Ok C) (x) (u : Sim J C × Cells J C) (n : ℕ) (i : Joined u.1.chains u.2) :
    mean (seen ν U w Q key x u) (fun r => worth n r.2.1.chains) ≤ worth (n + fee x) u.1.chains := by
  rw [seen, under, mean_map, watch, mean_lawWith_seq]
  refine mean_le _ fun v hv => ?_
  rw [mean_lawWith_seq]
  simp only [mean_lawWith_pure]
  rw [mean_lawWith_serve]
  exact mean_le_left (Φ := fun n (s : Chains J C × Cells J C) => worth n s.1) (I := fun s => Joined s.1 s.2) (fun s => worth_mono s.1) (kept_joined ν v.1)
    (kept_worth ν ok v.1) (costs_whole w Q key x u.1.up) n (s := (u.1.chains, v.2)) ⟨i.1.trans (part_free ν (valuing_free _ x) _ v hv).symm, i.2⟩
end Lucky
open Lucky

theorem rarely : Rarely := fun p X J _ _ _ C U Q ε ν key α A test h h' m _ ok hA => by
  intro w n
  rw [Knitting.drawn, MoulinCores.Blur.lazy_ro, mean_map, watched, mean_lawWith_sample_seq]
  refine mean_le _ fun b _ => ?_
  rw [watchedFrom, mean_lawWith_seq]
  simp only [mean_lawWith_map, mean_const]
  rw [mean_lawWith_serve]
  refine (mean_mono _ fun r _ => freed_le _).trans ((mean_le_left (Φ := fun n (s : Sim J C × Cells J C) => worth n s.1.chains)
    (I := fun s => Joined s.1.chains s.2) (fun s => worth_mono s.1.chains) (seen_joined ν U w Q key) (seen_worth ν U w Q key ok) (costs_fee hA) 0
    (s := (.start b, fun _ => none)) ⟨funext fun z => by cases z <;> rfl, fun _ _ => rfl⟩).trans ?_)
  rw [zero_add]
  exact worth_start n

end RobustTables.Passes.Onward
