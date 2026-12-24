import LedgerRules.DeviceAccounts
import LedgerRules.LanePort
/-! The press is pressL: account, payment protocol's chk (required; chkEmpty is for games), and the lane's reader R. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (d : Nat) (sd : W) (R : Reads W)
/-- A press that holds the change or signs the lane opens the section x; the screen adds all of x (vin counts as spent)
    and the surplus, beside the cap. Other presses read no section.
    A shared account presses whole bundles only. -/
def pressN (chk : W → W → SReq W → Option (List (Shown W))) (c : Card W) (en : W) (ln : Option Nat) (q : SReq W) (x : Option R.Sec) :
    Option ((Display (Note W) W × List (Shown W) × List (W × W)) × Option (Option R.Sec × Int)) := do
  let s ← if !P.off (.slot 73) && (q.fee.isSome || ln.isSome) then (R.surplus o P q.hd x).map fun s => some (x, s) else some none
  pure (← (press o P d sd chk c en ln q).filter fun r => P.off (.slot 75) || c.single || r.1.rest == 0, s)
theorem pressN_inv {chk c en ln q x r} (on : ∀ k, P.off k = false) (h : pressN o P d sd R chk c en ln q x = some r) :
    press o P d sd chk c en ln q = some r.1 ∧ (q.fee.isSome || ln.isSome → ∃ s, R.surplus o P q.hd x = some s ∧ r.2 = some (x, s)) ∧
    (c.single || r.1.1.rest == 0) := by
  simp only [pressN, on, Bool.not_false, Bool.true_and, Bool.false_or] at h
  obtain ⟨s, a, b, e⟩ : ∃ s, (q.fee.isSome || ln.isSome → (R.surplus o P q.hd x).map (fun s => some (x, s)) = some s) ∧
      (press o P d sd chk c en ln q).filter (fun r => c.single || r.1.rest == 0) = some r.1 ∧ r.2 = s := by
    split at h <;> obtain ⟨s, a, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, b, h⟩ := Option.bind_eq_some_iff.1 h <;> cases h
    · exact ⟨s, fun _ => a, b, rfl⟩
    · exact ⟨s, fun e => absurd e ‹_›, b, rfl⟩
  have b := Option.filter_eq_some_iff.1 b
  exact ⟨b.1, fun k => by obtain ⟨t, c, rfl⟩ := Option.map_eq_some_iff.1 (a k); exact ⟨t, c, e⟩, b.2⟩
/-- With the lane's answer: the txid on which lane keys sign (ln's, or own: the card's), only if a section was opened and shown.
    A section with digest 0 is refused. -/
def pressL (chk : W → W → SReq W → Option (List (Shown W))) (c : Card W) (en : W) (ln : Option Nat) (own : Bool) (q : SReq W) (x : Option R.Sec) :=
  ((pressN o P d sd R chk c en ln q x).filter fun _ => P.off (.slot 76) || x.all (R.dig · != zero o)).map fun r =>
    (r, if r.2.isSome && x.isSome && (ln.isSome || own) then some (q.hd.m o P) else none)
theorem pressL_inv {chk c en ln own q x r} (on : P.off (.slot 76) = false) (h : pressL o P d sd R chk c en ln own q x = some r) :
    pressN o P d sd R chk c en ln q x = some r.1 ∧ (∀ y ∈ x, R.dig y ≠ zero o) ∧ ∀ m ∈ r.2, m = q.hd.m o P ∧ r.1.2.isSome ∧ x.isSome := by
  obtain ⟨s, a, rfl⟩ := Option.map_eq_some_iff.1 h
  have a := Option.filter_eq_some_iff.1 a
  refine ⟨a.1, fun y e => by cases e; simpa [on] using a.2, fun m e => ?_⟩
  simp only [Option.mem_def, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq] at e
  exact ⟨e.2.symm, e.1.1⟩
theorem pressN_shown {chk c en ln q x r y} (h : pressN o P d sd R chk c en ln q x = some r) (e : r.2 = some y) :
    y.1 = x ∧ R.surplus o P q.hd x = some y.2 := by
  unfold pressN at h
  split at h <;> obtain ⟨s, a, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, b, h⟩ := Option.bind_eq_some_iff.1 h <;> cases h
  · obtain ⟨t, c, rfl⟩ := Option.map_eq_some_iff.1 a; cases e; exact ⟨rfl, c⟩
  · cases a; cases e
/-- The enrolment: lz other than 0 is opened by the lane's reader (text from seeds and template, own key at its place) -/
def enrolN (KL : W → W × W) (r : Nat) (lz : W → Roster W → Bool) (Ro : Roster W) : Option (Card W × W) :=
  if P.off (.slot 74) || Ro.lz == zero o || lz sd Ro then enrol o P KL r d sd Ro else none
end LedgerRules.ChainCircuits
