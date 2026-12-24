import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Joined.Game.KeepsTurnTools

/-! # What the true tools do to seats and to the record of calls on chains -/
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
open RobustTools (Committing)
open RobustTables.Knitting.Turning (put_seat)
set_option linter.unusedSectionVars false
namespace Turning
variable {U : Sets p.Party p.f} (w : Hid J C) (c : Links J C)

/-- The true entries of tallies, under fixed functions. -/
abbrev tallied (x : (J.R.tallying C).commits.Act (J.R.tallying C).Own) (u : Seats J C) :=
  fixed (fun z => c (.inr z)) (Tallying.steps (fun x _ => .pure (Tallying.real w.2 x, ())) (fun _ _ _ _ _ => True) False x u)
/-- The tools as a host, with the record of calls on chains. -/
def tooling : (z : (Empty ⊕ J.R.Extra C) ⊕ J.R.Tool C) → Seats J C × Trail J →
    PMF (Two (Two (fun _ : Empty => Unit) Course.Extra.Val) Course.Tool.Reply z × Seats J C × Trail J)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr z), s => .pure (c z, s.1, trod c z s.2)
  | .inr (.inl m), s => .pure (Wording.real w.1 m, s)
  | .inr (.inr x), s => (tallied w c x s.1).map fun r => (r.1, r.2, s.2)
/-- Drops the empty family of calls. -/
abbrev dropped : (z : Empty ⊕ J.R.Extra C) → Prog (J.R.Extra C) Course.Extra.Val (Two (fun _ : Empty => Unit) Course.Extra.Val z) :=
  fun | .inl z => z.elim | .inr z => call z
theorem fixed_hashes {α : Type} (x : (J.R.tallying C).commits.Code α) (T : Trail J) :
    fixed c (((x.via fun z => own (A := fun _ : Empty => Unit) (V := Course.Extra.Val) (.inr z)).via dropped).serve trailing T) = (fixed (fun z => c (.inr z)) x).map (·, T) := by
  induction x with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_tools {α : Type} (x : J.R.Over C Empty (fun _ => Unit) α) (S : Seats J C) (T : Trail J) :
    fixed c (((x.serve (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ : Empty => Unit) Course.Extra.Val) z | .inr z, s => Course.trueTools w.1 w.2 z s) S).via
      dropped).serve trailing T) = (lawWith (tooling w c) x (S, T)).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction x using Prog.induction_do generalizing S T with
  | hp a => exact (PMF.pure_map (fun r : α × Seats J C × Trail J => ((r.1, r.2.1), r.2.2)) (a, S, T)).symm
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, fixed_bind, fixed_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [serve_seq, serve_call, via_bind, serve_seq, fixed_bind, lawWith_call_seq, PMF.map_bind]
    simp only [ih]
    rcases z with (e | z) | m | y
    · exact e.elim
    · rw [tooling, PMF.pure_bind]
      rw [show fixed c (((((·, S) <$> call (R := Two (fun _ : Empty => Unit) Course.Extra.Val) (.inr z))).via dropped).serve trailing T) = .pure ((c z, S), trod c z T) by
        cases z <;> rfl, PMF.pure_bind]
    · rw [tooling, PMF.pure_bind]; exact PMF.pure_bind _ _
    · rw [tooling, PMF.bind_map]
      exact (congrArg (PMF.bind · _) (fixed_hashes c _ T)).trans (PMF.bind_map ..)
theorem trailed_eq (s : Low J C) (x : J.R.Turn C) : trailed U w s c x =
    (lawWith (tooling w c) (Course.running U s.1.1.1.1 (blanked (opened s.1.1.1)) s.1.1.2.1 x) (s.1.2, s.2)).map fun r => ((r.1, r.2.1), r.2.2) := fixed_tools ..
theorem extra_seq {β : Type} (z : J.R.Extra C) (f : z.Val → J.R.Over C Empty (fun _ => Unit) β) (S T) :
    lawWith (tooling w c) (Course.extra z >>= f) (S, T) = lawWith (tooling w c) (f (c z)) (S, trod c z T) :=
  (lawWith_call_seq (tooling w c) (.inl (.inr z)) f (S, T)).trans (PMF.pure_bind _ _)
theorem send_seq {β : Type} (m : (J.R.words C).Send) (f : J.R.Msg → J.R.Over C Empty (fun _ => Unit) β) (s) :
    lawWith (tooling w c) (Course.tool (.inl m) >>= f) s = lawWith (tooling w c) (f (Wording.real w.1 m)) s :=
  (lawWith_call_seq (tooling w c) (.inr (.inl m)) f s).trans (PMF.pure_bind _ _)
theorem law_act (x : (J.R.tallying C).commits.Act (J.R.tallying C).Own) (s : Seats J C × Trail J) :
    lawWith (tooling w c) (Course.tool (.inr x)) s = (tallied w c x s.1).map fun r => (r.1, r.2, s.2) := lawWith_call (tooling w c) (.inr (.inr x)) s

/-! ## The record of calls -/
variable {c} {T T' : Trail J}
/-- The second record holds the first. -/
def Trod (T T' : Trail J) : Prop := ∀ z a, T z = some a → T' z = some a
/-- The record holds values of the functions. -/
def Held (c : Links J C) (T : Trail J) : Prop := ∀ z a, T z = some a → c (.inl z) = a
theorem trod_grows (z : J.R.Extra C) : Trod T (trod c z T) := fun y a h => by
  cases z with
  | inr _ => exact h
  | inl z =>
    by_cases e : y = z
    · subst e; simp only [trod, update_self, h]; rfl
    · simp only [trod, update_of_ne e, h]
theorem trod_held (h : Held c T) (z : J.R.Extra C) : Held c (trod c z T) := fun y a e => by
  cases z with
  | inr _ => exact h y a e
  | inl z =>
    by_cases d : y = z
    · subst d
      simp only [trod, update_self] at e
      cases k : T y with
      | none => rw [k] at e; exact Option.some.inj e
      | some b => rw [k] at e; exact h y a (k.trans e)
    · simp only [trod, update_of_ne d] at e; exact h y a e
theorem trod_self (h : Held c T) (z) : trod c (.inl z) T z = some (c (.inl z)) := by
  simp only [trod, update_self]
  cases k : T z with
  | none => rfl
  | some b => rw [h z b k]; rfl

/-! ## Seats -/
/-- Each seat keeps its entry and its frame, and a new seat stands at `y` alone. -/
def Lasts (y : Option (J.R.Dg × p.Party)) (u u' : Seats J C) : Prop :=
  (∀ κ l x, u.1.seat κ l = some x → ∃ x', u'.1.seat κ l = some x' ∧ x'.m = x.m ∧ x'.frame = x.frame) ∧ ∀ κ l, u'.1.seat κ l ≠ none → u.1.seat κ l ≠ none ∨ y = some (κ, l)
theorem Lasts.refl (y) (u : Seats J C) : Lasts y u u := ⟨fun _ _ x e => ⟨x, e, rfl, rfl⟩, fun _ _ => .inl⟩
theorem lasts_put {y} {u u' : Seats J C} {v : (J.R.tallying C).commits.State} {κ j x} (e : v.seat = u.1.seat) (e' : u'.1 = v.put κ j x)
    (h : ∀ z, u.1.seat κ j = some z → x.m = z.m ∧ x.frame = z.frame) (new : u.1.seat κ j ≠ none ∨ y = some (κ, j)) : Lasts y u u' := by
  refine ⟨fun κ' l z d => ?_, fun κ' l d => ?_⟩ <;> rw [e', put_seat, e] at *
  · split_ifs with k
    · obtain ⟨rfl, rfl⟩ := k
      exact ⟨x, rfl, h z d⟩
    · exact ⟨z, d, rfl, rfl⟩
  · split_ifs at d with k
    · obtain ⟨rfl, rfl⟩ := k; exact new
    · exact .inl d
variable {w}
theorem mem_commit {κ j fr d} {u : Seats J C} {r} (hr : r ∈ (tallied w c (.commit κ j fr d) u).support) :
    (r.1 = none ∧ r.2 = u) ∨ r.1 ≠ none ∧ Lasts (some (κ, j)) u r.2 ∧ ∃ x, r.2.1.seat κ j = some x ∧ x.m = Tallying.real w.2 (.enter κ j fr d) ∧ x.frame = fr := by
  obtain ⟨u, ⟨⟩⟩ := u
  simp only [tallied, Tallying.steps] at hr
  split_ifs at hr with k
  · obtain ⟨y, hy, hr⟩ := Pairs.mem_seq.1 hr
    rw [fixed_sample, PMF.mem_support_pure_iff] at hy
    subst hy
    obtain ⟨v, hv, hr⟩ := Pairs.mem_seq.1 hr
    obtain ⟨salt, -, hv⟩ := Pairs.mem_seq.1 hv
    obtain ⟨h, -, hv⟩ := Pairs.mem_seq.1 hv
    rw [Pairs.mem_pure.1 hr, Pairs.mem_pure.1 hv]
    exact .inr ⟨nofun, lasts_put (v := { u with tight := update u.tight κ True }) (κ := κ) (j := j) rfl rfl (fun y e => nomatch k.2.1.symm.trans e) (.inr rfl),
      _, (put_seat ..).trans (if_pos ⟨rfl, rfl⟩), rfl, rfl⟩
  · rw [Pairs.mem_pure.1 hr]
    exact .inl ⟨rfl, rfl⟩
theorem mem_root {κ j ρ} {u : Seats J C} {r} (hr : r ∈ (tallied w c (.root κ j ρ) u).support) :
    Lasts none u r.2 ∧ ∀ e, r.1 = some e → ∃ x, u.1.seat κ j = some x ∧ e.1 = x.m := by
  obtain ⟨u, ⟨⟩⟩ := u
  rw [Pairs.mem_pure.1 hr]
  simp only [Committing.State.reveal]
  rcases e : u.seat κ j with _ | x
  · exact ⟨.refl _ _, nofun⟩
  · dsimp only
    split_ifs
    · exact ⟨lasts_put rfl rfl (fun y k => by rw [e] at k; cases k; exact ⟨rfl, rfl⟩) (.inl (e.trans_ne nofun)), fun _ k => by cases k; exact ⟨x, rfl, rfl⟩⟩
    · exact ⟨.refl _ _, nofun⟩
theorem mem_list {κ j E} {u : Seats J C} {r} (hr : r ∈ (tallied w c (.list κ j E) u).support) : Lasts none u r.2 := by
  obtain ⟨u, ⟨⟩⟩ := u
  obtain ⟨v, hv, rfl⟩ := Pairs.mem_map.1 hr
  simp only [Committing.State.test] at hv
  rcases e : u.seat κ j with _ | x <;> simp only [e] at hv
  · rw [Pairs.mem_pure.1 hv]; exact .refl _ _
  rcases e' : x.root with _ | ρ <;> simp only [e'] at hv
  · rw [Pairs.mem_pure.1 hv]; exact .refl _ _
  split_ifs at hv
  · obtain ⟨ok, -, rfl⟩ := Pairs.mem_map.1 hv
    exact lasts_put rfl rfl (fun y k => by rw [e] at k; cases k; exact ⟨rfl, rfl⟩) (.inl (e.trans_ne nofun))
  · rw [Pairs.mem_pure.1 hv]; exact .refl _ _

/-! ## The values under a run -/
theorem mem_ground {s : J.Inside C} {b : Name} {G : J.R.Ground} : G ∈ groundOf s b ↔ ∃ k o, s.1.2.1.known = some k ∧ s.1.2.1.offers b = some o ∧
    G = ⟨blanked (opened s.1.1), k, o.1, o.2, fun a => s.1.1.1.at' (some (.attempt a))⟩ := by
  rcases hk : s.1.2.1.known with _ | k <;> rcases ho : s.1.2.1.offers b with _ | o <;> simp [groundOf, hk, ho, eq_comm]
theorem ground_eq {s : J.Inside C} {b : Name} {G G'} (e : G ∈ groundOf s b) (e' : G' ∈ groundOf s b) : G = G' := Option.some.inj ((Option.mem_def.1 e).symm.trans e')
/-- A step on a batch is refused, or runs on the values that stand, for a party that is ready. -/
theorem onBatch_cases (s : J.Inside C) (j : p.Party) (b : Name) :
    (∀ (β : Type 1) (no : β) f, Course.onBatch s.1.1.1 (blanked (opened s.1.1)) s.1.2.1 j b no f = no) ∨
    ∃ G ∈ groundOf s b, s.1.1.1.stage j b = .ready ∧ ∀ (β : Type 1) (no : β) f, Course.onBatch s.1.1.1 (blanked (opened s.1.1)) s.1.2.1 j b no f = f G := by
  rcases hk : s.1.2.1.known with _ | k
  · exact .inl fun _ _ _ => by simp [Course.onBatch, hk]
  rcases ho : s.1.2.1.offers b with _ | o
  · exact .inl fun _ _ _ => by simp [Course.onBatch, hk, ho]
  by_cases k' : s.1.1.1.stage j b = .ready
  · exact .inr ⟨_, mem_ground.2 ⟨k, o, hk, ho, rfl⟩, k', fun _ _ _ => by simp only [Course.onBatch, hk, ho, if_pos k']⟩
  · exact .inl fun _ _ _ => by simp only [Course.onBatch, hk, ho, if_neg k']
end Turning

end RobustTables.Passes.Onward
