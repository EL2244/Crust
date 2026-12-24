import RobustTables.Proof.PassesJoined.KeepsTools
import RobustTables.Proof.Joined.Game.KeepsCore
import RobustTables.Proof.Joined.Game.KeepsMove

/-! # A move of the holders keeps what holds of runs -/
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
open RobustTables.Knitting.Keeping (Grew entry_congr named_by)
namespace Staying
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {c : Links J C} {s s' : Low J C} {K : Records J} {ε : ℝ}

theorem mem_ground {s : J.Inside C} {b G} : G ∈ groundOf s b ↔ ∃ k o, s.1.2.1.known = some k ∧ s.1.2.1.offers b = some o ∧
    G = ⟨blanked (opened s.1.1), k, o.1, o.2, fun n => s.1.1.1.at' (some (.attempt n))⟩ := by
  simp only [groundOf, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨k, e, o, u, v⟩ => ⟨k, o, e, u, v.symm⟩, fun ⟨k, o, e, u, v⟩ => ⟨k, e, o, u, v.symm⟩⟩
/-- The messages and entries of a batch that stands do not change. -/
theorem ground_stays (k : Runs U w key c s K) (h : Grew s.1 s'.1) {b G} (e : G ∈ groundOf s.1 b) : ∃ G' ∈ groundOf s'.1 b,
    ∀ j (u : J.R.Sight), u.sending C U.1 G' b j = u.sending C U.1 G b j ∧ u.entering C G' b j U = u.entering C G b j U := by
  obtain ⟨n, o, e₁, e₂, rfl⟩ := mem_ground.1 e
  have c₁ : s.1.1.2.1.known ≠ none := e₁.trans_ne nofun
  have c₂ : s.1.1.2.1.offers b ≠ none := e₂.trans_ne nofun
  refine ⟨_, mem_ground.2 ⟨n, o, (h.known c₁).trans e₁, (h.offers b c₂).trans e₂, rfl⟩, fun j u => ?_⟩
  have rd : Run.Reads J.R C U := by apply Run.reads
  refine rd _ _ b j u (fun i hi => ?_) rfl rfl rfl rfl
  have d := (k.offers b c₂).2 i hi
  have v := h.nonces i (k.run.named _ d)
  simp only [blanked, opened, Pi.neg_apply, v, Front.at', h.named d, and_self]
/-- What the records say of messages and entries stays true. -/
theorem records_stay (k : Runs U w key c s K) (h : Grew s.1 s'.1) {j b} {r : J.Record} (e : ∃ G ∈ groundOf s.1 b,
    (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = Knitting.entryOf U w G b j r.now ()) :
    ∃ G ∈ groundOf s'.1 b, (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = Knitting.entryOf U w G b j r.now () := by
  obtain ⟨G, e, c, d⟩ := e
  obtain ⟨G', e', same⟩ := ground_stays k h e
  exact ⟨G', e', fun y hy => by rw [(same j y.1).1]; exact c y hy, fun x hx => by rw [entry_congr (same j r.now).2]; exact d x hx⟩
/-- The facts on runs after a change that leaves the runs and the seats. -/
theorem runs_of (k : Runs U w key c s K) (h : Grew s.1 s'.1) (run : Run.Kept C key s'.1.1.1)
    (slots : ∀ n m, s'.1.1.1.1.names (some (.attempt n)) = some m → m.slot = J.R.slotOf n)
    (offers : ∀ b, s'.1.1.2.1.offers b ≠ none → s.1.1.2.1.offers b ≠ none ∨
      s'.1.1.2.1.known ≠ none ∧ ∀ n ∈ X.attempts b, s'.1.1.1.1.names (some (.attempt n)) ≠ none)
    (runs : s'.1.1.2.1.runs = s.1.1.2.1.runs) (seats : s'.1.2.1.seat = s.1.2.1.seat) (trail : ∀ z a, s'.2 z = some a → c (.inl z) = a)
    (grow : ∀ z a, s.2 z = some a → s'.2 z = some a) : Runs U w key c s' K where
  run := run
  slots := slots
  offers b e := (offers b e).elim (fun c => let ⟨d₁, d₂⟩ := k.offers b c
    ⟨(h.known d₁).trans_ne d₁, fun n hn => (h.named (d₂ n hn)).trans_ne (d₂ n hn)⟩) id
  trail := trail
  leads j b u ph e := by
    rw [runs] at e
    obtain ⟨x, l⟩ := k.leads j b u ph e
    exact ⟨x, l.mono grow⟩
  seats j b u e := by
    rw [runs] at e
    obtain ⟨G, c, x, d₁, d₂, d₃⟩ := k.seats j b u e
    obtain ⟨G', c', same⟩ := ground_stays k h c
    exact ⟨G', c', x, by rw [seats]; exact d₁, d₂.trans (entry_congr (same j u).2).symm, d₃⟩
  seated κ j e := by rw [seats] at e; rw [runs]; exact k.seated κ j e
  records j b r e := by
    obtain ⟨c₁, c₂, c₃, c₄⟩ := k.records j b r e
    exact ⟨c₁, (h.named c₂).trans_ne c₂, by rw [runs]; exact c₃, records_stay k h c₄⟩
/-- One move of the holders that names the slots of the layout. -/
theorem runs_move {a : All X} (k : Runs U w key c s K) {x : X.Move} (hx : ∀ i m n, x = .name (some (.attempt i)) m n → m.slot = J.R.slotOf i) {r}
    (hr : r ∈ (fixed a (Firm.move C U.1 Q key x s.1.1.1)).support) : Runs U w key c (((r.2, s.1.1.2), s.1.2), s.2) K := by
  obtain ⟨-, n₂⟩ := Run.noted X C Unit (byFun a) U.1 Q key
  obtain ⟨r₁, r₂, -⟩ := n₂ x s.1.1.1 () k.run (r, ()) (by rw [Sworn.law_byFun]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  refine runs_of k ⟨r₂.names, r₂.nonces, fun _ => rfl, fun _ _ => rfl⟩ r₁ (fun n m e => ?_) (fun b e => .inl e) rfl rfl k.trail fun _ _ => id
  rcases named_by x s.1.1.1 hr e with c | ⟨i, c⟩
  exacts [k.slots n m c, hx _ _ _ c]
theorem runs_first (c : Links J C) : Runs U w key c (first J C) fun _ _ => none :=
  ⟨(Run.noted X C Unit (byFun fun z => (Luck.cellLaw (fun _ => 0) (fun _ => pure 0) z).support_nonempty.some) U.1 0 key).1, nofun, fun _ e => (e rfl).elim, nofun, nofun, nofun,
    fun _ _ e => (e rfl).elim, nofun⟩
end Staying

end RobustTables.Passes.Onward
