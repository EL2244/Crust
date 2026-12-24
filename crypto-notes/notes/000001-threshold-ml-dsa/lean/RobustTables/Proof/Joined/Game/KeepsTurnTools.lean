import RobustTables.Proof.Joined.Game.Below
import RobustTables.Proof.Joined.Game.KeepsCore

/-! # What the true tools do to the seats of tallies -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTools (Committing)
namespace Turning
variable {U : Sets p.Party p.f} (w : Hid J C) {key : Key} (a : Under J C)

/-- The tools as a host. -/
def tooling : (z : (Course.Oracle X ⊕ J.R.Extra C) ⊕ J.R.Tool C) → Seats J C →
    PMF (Two (Two Course.Oracle.Val Course.Extra.Val) Course.Tool.Reply z × Seats J C) := fun z u => fixed a (tools w z u)
theorem turned_eq (x : J.R.Turn C) (s : J.Inside C) : turned U w key a x s =
    lawWith (tooling w a) (Course.running U s.1.1.1 (Course.trueUnder key s.1.1.2.2) s.1.2.1 x) s.2 := Pairs.fixed_serve ..
theorem gives_extra (z : J.R.Extra C) : Gives (tooling w a) (Course.extra z) (a.links z) := fun u =>
  lawWith_call (tooling w a) (.inl (.inr z)) u
theorem gives_send (c : (J.R.words C).Send) : Gives (tooling w a) (Course.tool (.inl c)) (Wording.real w.1 c) := fun u =>
  lawWith_call (tooling w a) (.inr (.inl c)) u
theorem law_act (x : (J.R.tallying C).commits.Act (J.R.tallying C).Own) (u : Seats J C) : lawWith (tooling w a) (Course.tool (.inr x)) u =
    fixed (fun z => a.links (.inr z)) (Tallying.steps (fun x _ => .pure (Tallying.real w.2 x, ())) (fun _ _ _ _ _ => True) False x u) :=
  (lawWith_call (tooling w a) (.inr (.inr x)) u).trans (fixed_via a _ _ (fun _ => rfl) _)

/-- Each seat keeps its entry. -/
def Lasts (u u' : Seats J C) : Prop := ∀ κ l x, u.1.seat κ l = some x → ∃ x', u'.1.seat κ l = some x' ∧ x'.m = x.m
theorem Lasts.refl (u : Seats J C) : Lasts u u := fun _ _ x e => ⟨x, e, rfl⟩
theorem put_seat (u : (J.R.tallying C).commits.State) (κ j x κ' j') :
    (u.put κ j x).seat κ' j' = if κ' = κ ∧ j' = j then some x else u.seat κ' j' := by
  by_cases e : κ' = κ <;> simp [Committing.State.put, e, update_apply]
theorem lasts_put {u u' : Seats J C} {v : (J.R.tallying C).commits.State} {κ j x} (e : v.seat = u.1.seat) (e' : u'.1 = v.put κ j x)
    (h : ∀ y, u.1.seat κ j = some y → x.m = y.m) : Lasts u u' := fun κ' l y c => by
  rw [e', put_seat, e]
  split_ifs with d
  · obtain ⟨rfl, rfl⟩ := d
    exact ⟨x, rfl, h y c⟩
  · exact ⟨y, c, rfl⟩
variable {w a}
theorem mem_commit {κ j fr d} {u : Seats J C} {r} (hr : r ∈ (lawWith (tooling w a) (Course.tool (.inr (.commit κ j fr d))) u).support) :
    Lasts u r.2 ∧ (r.1 ≠ none → ∃ x, r.2.1.seat κ j = some x ∧ x.m = Tallying.real w.2 (.enter κ j fr d)) := by
  obtain ⟨u, ⟨⟩⟩ := u
  rw [law_act] at hr
  simp only [Tallying.steps] at hr
  split_ifs at hr with c
  · obtain ⟨y, hy, hr⟩ := Pairs.mem_seq.1 hr
    rw [fixed_sample, PMF.mem_support_pure_iff] at hy
    subst hy
    obtain ⟨v, hv, hr⟩ := Pairs.mem_seq.1 hr
    obtain ⟨salt, -, hv⟩ := Pairs.mem_seq.1 hv
    obtain ⟨h, -, hv⟩ := Pairs.mem_seq.1 hv
    rw [Pairs.mem_pure.1 hr, Pairs.mem_pure.1 hv]
    exact ⟨lasts_put (v := { u with tight := update u.tight κ True }) (κ := κ) (j := j) rfl rfl fun y e => (nomatch c.2.1.symm.trans e), fun _ => ⟨_, (put_seat ..).trans (if_pos ⟨rfl, rfl⟩), rfl⟩⟩
  · rw [Pairs.mem_pure.1 hr]
    exact ⟨.refl _, fun e => (e rfl).elim⟩
theorem mem_root {κ j ρ} {u : Seats J C} {r} (hr : r ∈ (lawWith (tooling w a) (Course.tool (.inr (.root κ j ρ))) u).support) :
    Lasts u r.2 ∧ ∀ e, r.1 = some e → ∃ x, u.1.seat κ j = some x ∧ e.1 = x.m := by
  obtain ⟨u, ⟨⟩⟩ := u
  rw [law_act] at hr
  rw [Pairs.mem_pure.1 hr]
  simp only [Committing.State.reveal]
  rcases e : u.seat κ j with _ | x
  · exact ⟨.refl _, nofun⟩
  · dsimp only
    split_ifs
    · exact ⟨lasts_put rfl rfl fun y c => by rw [e] at c; cases c; rfl, fun _ c => by cases c; exact ⟨x, rfl, rfl⟩⟩
    · exact ⟨.refl _, nofun⟩
theorem mem_list {κ j E} {u : Seats J C} {r} (hr : r ∈ (lawWith (tooling w a) (Course.tool (.inr (.list κ j E))) u).support) : Lasts u r.2 := by
  obtain ⟨u, ⟨⟩⟩ := u
  rw [law_act] at hr
  obtain ⟨v, hv, rfl⟩ := Pairs.mem_map.1 hr
  simp only [Committing.State.test] at hv
  rcases e : u.seat κ j with _ | x <;> simp only [e] at hv
  · rw [Pairs.mem_pure.1 hv]; exact .refl _
  rcases e' : x.root with _ | ρ <;> simp only [e'] at hv
  · rw [Pairs.mem_pure.1 hv]; exact .refl _
  split_ifs at hv
  · obtain ⟨ok, -, rfl⟩ := Pairs.mem_map.1 hv
    exact lasts_put rfl rfl fun y c => by rw [e] at c; cases c; rfl
  · rw [Pairs.mem_pure.1 hv]; exact .refl _
/-- A step on a batch is refused, or runs on the values that stand, for a party that is ready. -/
theorem onBatch_cases (key : Key) (s : J.Inside C) (j : p.Party) (b : Name) :
    (∀ (β : Type 1) (no : β) f, Course.onBatch s.1.1.1 (Course.trueUnder key s.1.1.2.2) s.1.2.1 j b no f = no) ∨
    ∃ G ∈ groundOf key s b, s.1.1.1.stage j b = .ready ∧
      ∀ (β : Type 1) (no : β) f, Course.onBatch s.1.1.1 (Course.trueUnder key s.1.1.2.2) s.1.2.1 j b no f = f G := by
  rcases hk : s.1.2.1.known with _ | k
  · exact .inl fun _ _ _ => by simp [Course.onBatch, hk]
  rcases ho : s.1.2.1.offers b with _ | o
  · exact .inl fun _ _ _ => by simp [Course.onBatch, hk, ho]
  by_cases c : s.1.1.1.stage j b = .ready
  · exact .inr ⟨_, Keeping.mem_ground.2 ⟨k, o, hk, ho, rfl⟩, c, fun _ _ _ => by simp only [Course.onBatch, hk, ho, if_pos c]⟩
  · exact .inl fun _ _ _ => by simp only [Course.onBatch, hk, ho, if_neg c]
end Turning

end RobustTables.Knitting
