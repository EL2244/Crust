import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Blame.SmallKeeps
import RobustTables.Proof.Sound.Keeps

/-! # What stays while the simulated run grows -/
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
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {u u' u'' : Sim J C} {ε : ℝ}

theorem keeps_of (a : KeepsProve) (b : KeepsAnswer) (t : KeepsTurn) (c : KeepsRest) : Keeps := fun p X J _ _ _ C U w Q ε key g fine ok x u r u' _ => by
  by_cases h : ∃ j c, x = .inr (.prove j c)
  · exact a p X J C U w Q ε key g fine ok x u r u' h
  by_cases h' : ∃ l s σ, x = .inr (.answer l s σ)
  · exact b p X J C U w Q ε key g fine ok x u r u' h'
  by_cases h'' : ∃ y, x = .inr (.move (.inr y))
  · exact t p X J C U w Q ε key g fine ok x u r u' h''
  · exact c p X J C U w Q ε key g fine ok x u r u' ⟨fun j c e => h ⟨j, c, e⟩, fun l s σ e => h' ⟨l, s, σ, e⟩, fun y e => h'' ⟨y, e⟩⟩
theorem later_refl (s : X.State) : Later s s :=
  ⟨fun _ => id, subset_rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ => subset_rfl,
    fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩
theorem Grows.refl (u : Sim J C) : Grows u u :=
  ⟨le_rfl, later_refl _, fun _ _ => id, List.Subset.refl _, fun _ _ => id, fun _ _ => id, rfl, List.Subset.refl _, subset_rfl, fun _ => id,
    fun _ _ _ _ => id, fun _ => id, fun _ _ => id, fun _ _ => id⟩
theorem Grows.trans (h : Grows u u') (h' : Grows u' u'') : Grows u u'' :=
  ⟨h.count.trans h'.count, Sound.Keep.later_trans h.later h'.later, fun j c e => h'.told j c (h.told j c e), List.Subset.trans h.note h'.note,
    fun z a e => h'.table z a (h.table z a e), fun z a e => h'.vals z a (h.vals z a e), h'.key.trans h.key, List.Subset.trans h.signed h'.signed, h.shown.trans h'.shown,
    fun k e => h'.fixed k (h.fixed k e), fun j s l v e => h'.said j s l v (h.said j s l v e), fun k e => h'.known k (h.known k e),
    fun b o e => h'.offers b o (h.offers b o e), fun z a e => h'.trail z a (h.trail z a e)⟩

namespace Staying
theorem stay {α : Type} {a b : Option α} (h : ∀ x, a = some x → b = some x) (n : a ≠ none) : b = a := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 n
  rw [h x e, e]
/-- Named sources and runs stay named. -/
theorem named_stays (gr : Grows u u') {src runs} (n : Named u.inside src runs) : Named u'.inside src runs :=
  ⟨⟨(stay (gr.later.names none) n.1.1).trans_ne n.1.1, fun y hy => (stay (gr.later.names (some y)) (n.1.2 y hy)).trans_ne (n.1.2 y hy)⟩,
    (stay gr.known n.2.1).trans_ne n.2.1, fun b hb => (stay (gr.offers b) (n.2.2 b hb)).trans_ne (n.2.2 b hb)⟩
/-- The values of a matter that stand on the board are named in the game below. -/
theorem named_of_stands (tr : Tracks u.up.1.1 u.inside) {src runs} (h : u.board.Stands src runs) : Named u.inside src runs := by
  have e : u.board.front.names = u.state.1.names := tr.1.1
  refine ⟨⟨e ▸ h.1.1, e ▸ h.1.2.1⟩, tr.2.1 ▸ h.2.1, fun b hb c => h.2.2 b hb ?_⟩
  rw [show u.board.offers = _ from tr.2.2]
  show Option.map _ (u.inside.1.2.1.offers b) = none
  rw [c]; rfl
/-- Once a source is named, the streams stay. -/
theorem streams_stay (up : Upheld U w key g u) (gr : Grows u u') {src} (n : Sworn.Named u.state.1 src) : streams u'.oath = streams u.oath := by
  have e₁ : u.front.names = u.state.1.names := up.tracks.1.1
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 (up.first (e₁ ▸ n.1)).1
  simp only [streams, e, gr.fixed k e]
theorem worldAt_stays (up : Upheld U w key g u) (gr : Grows u u') (tr : Tracks u'.up.1.1 u'.inside) {src runs} (n : Named u.inside src runs) :
    worldAt g u' src runs = worldAt g u src runs := by
  have e (side) : Ledger.named u'.board.front src side = Ledger.named u.board.front src side :=
    (Sworn.Fitting.named_congr tr.1.1 tr.1.2.1 _ _).trans ((Blame.Small.named_stays gr.later n.1 side).trans
      (Sworn.Fitting.named_congr up.tracks.1.1 up.tracks.1.2.1 _ _).symm)
  have k : u'.board.known = u.board.known := tr.2.1.trans ((stay gr.known n.2.1).trans up.tracks.2.1.symm)
  have o : (fun b => if b ∈ runs then (u'.board.offers b).map (·, (0 : J.R.Masks)) else none) = fun b => if b ∈ runs then (u.board.offers b).map (·, 0) else none :=
    funext fun b => if_ctx_congr Iff.rfl (fun hb => by
      rw [show u'.board.offers = _ from tr.2.2, show u.board.offers = _ from up.tracks.2.2]
      exact congrArg (fun y => Option.map _ (Option.map _ y)) (stay (gr.offers b) (n.2.2 b hb))) fun _ => rfl
  simp only [worldAt, streams_stay up gr n.1, falseOf, Sworn.falseOf, e, k, o]
/-- The statement for a named matter stays while names stay. -/
theorem claim_stays (a : All X) {F F' : X.Front} (h : ∀ y m, F.names y = some m → F'.names y = some m) (j : p.Party) {c : J.Matter}
    (n : Sworn.Named F (sourcesOf c).1) (k : Proper' c) : claimOf a F' j c = claimOf a F j c := by
  rcases c with c | y
  · exact congrArg (fun S r => Groups.lone (wider S r)) (Blame.Small.statement_stays (Y := J.Y) a h j n k)
  · rfl
theorem trueVal_stays (up : Upheld U w key g u) (gr : Grows u u') (tr : Tracks u'.up.1.1 u'.inside) {x : Named' J}
    (n : Named u.inside (sourcesOf x.2).1 (sourcesOf x.2).2) (k : Proper' x.2) : trueVal U g u' x = trueVal U g u x := by
  have e : claimOf (low g) u'.front x.1 x.2 = claimOf (low g) u.front x.1 x.2 :=
    (claimOf_congr _ tr.1.1 _ _).trans ((claim_stays _ gr.later.names _ n.1 k).trans (claimOf_congr _ up.tracks.1.1 _ _).symm)
  simp only [trueVal, streams_stay up gr n.1, e, worldAt_stays up gr tr n]
theorem pointsOf_stays (up : Upheld U w key g u) (gr : Grows u u') (tr : Tracks u'.up.1.1 u'.inside) {z : J.Summary C} (n : Named u.inside z.sources z.runs) :
    pointsOf U g u' z = pointsOf U g u z := by
  simp only [pointsOf, streams_stay up gr n.1, worldAt_stays up gr tr n]
theorem passes_mono (gr : Grows u u') {j m σ} (h : Blame.Passes (Y := J.Y) u.book j m σ) : Blame.Passes (Y := J.Y) u'.book j m σ :=
  ⟨gr.key ▸ h.1, h.2.imp (fun a => gr.shown a) fun a => gr.signed a⟩
theorem given_of_eq (gr : Grows u u') {j c t σ} (e : claimOf (low g) u'.state.1 j c = claimOf (low g) u.state.1 j c) (h : Given g u j c t σ) : Given g u' j c t σ := by
  refine ⟨h.leads, e ▸ h.goes, e ▸ h.length, ?_⟩
  rw [summaryAt, e]
  exact passes_mono gr h.passes
theorem given_stays (gr : Grows u u') {j c t σ} (n : Sworn.Named u.state.1 (sourcesOf c).1) (k : Proper' c) (h : Given g u j c t σ) : Given g u' j c t σ :=
  given_of_eq gr (claim_stays _ gr.later.names j n k) h
theorem said_stays (gr : Grows u u') {j} {c : J.Matter} (h : Said u.state j c) : Said u'.state j c := by
  cases c with
  | inl c => exact gr.told j c h
  | inr _ => trivial
/-- A claim that was told reads named sources, on a view within its list. -/
theorem named_of_told (fine : X.Fine C U.1 ε) (ok : J.Ok C) {a : All X} {s : X.State} (k : Sworn.Kept C U.1 key a s) {j c} (t : Sworn.Told s j c) :
    Sworn.Named s.1 (Ledger.sourcesOf c) ∧ Blame.Proper' c :=
  ⟨((Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X J.Y C U.1 ε key a 0 s j fine ok.ledger k).1 c t).1, Blame.Small.proper_of_told k t⟩
/-- The statement for a matter that was said stays. -/
theorem claim_said (fine : X.Fine C U.1 ε) (ok : J.Ok C) (k : Sworn.Kept C U.1 key (low g) u.state) (gr : Grows u u') {j} {c : J.Matter} (h : Said u.state j c) :
    claimOf (low g) u'.state.1 j c = claimOf (low g) u.state.1 j c := by
  cases c with
  | inl c => exact let n := named_of_told fine ok k h; claim_stays (c := .inl c) _ gr.later.names j n.1 n.2
  | inr _ => rfl
theorem given_said (fine : X.Fine C U.1 ε) (ok : J.Ok C) (k : Sworn.Kept C U.1 key (low g) u.state) (gr : Grows u u') {j c t σ} (s : Said u.state j c)
    (h : Given g u j c t σ) : Given g u' j c t σ := given_of_eq gr (claim_said fine ok k gr s) h
/-- A step that gives no account and no answer. -/
theorem upheld_of (fine : X.Fine C U.1 ε) (ok : J.Ok C) (up : Upheld U w key g u) (gr : Grows u u')
    (kept : Sworn.Kept C U.1 key (low g) u'.state) (sane : Sane C key u'.state) (runs : Runs U w key (mid g).links u'.low u'.board.records) (tr : Tracks u'.up.1.1 u'.inside)
    (first : u'.front.names none ≠ none → u'.oath.fixed ≠ none ∧ u'.board.known ≠ none) (table : ∀ z a, u'.chains.1 z = some a → full g z = some a)
    (vals : ∀ x v, u'.chains.2 x = some v → u.chains.2 x = some v ∨ Named u.inside (sourcesOf x.2).1 (sourcesOf x.2).2 ∧ v = trueVal U g u x)
    (proved : u'.oath.proved = u.oath.proved) (said : u'.log.said = u.log.said) : Upheld U w key g u' := by
  refine ⟨kept, sane, runs, tr, first, table, fun x v e => ?_, fun j => gr.key ▸ up.keys j, fun j c r e => ?_, fun j sm l e => ?_⟩
  · obtain ⟨n, k'⟩ : Named u.inside (sourcesOf x.2).1 (sourcesOf x.2).2 ∧ (Proper' x.2 → v = trueVal U g u x) :=
      (vals x v e).elim (up.vals x v) fun a => ⟨a.1, fun _ => a.2⟩
    exact ⟨named_stays gr n, fun k => (k' k).trans (trueVal_stays up gr tr n k).symm⟩
  · obtain ⟨a, b, t, σ, rfl, k⟩ := up.proved j c r (proved ▸ e)
    exact ⟨a, said_stays gr b, t, σ, rfl, given_said fine ok up.kept gr b k⟩
  · rw [said] at e ⊢
    obtain ⟨z, a, b, c, n, k⟩ := up.said j sm l e
    exact ⟨z, a, gr.note b, c, named_stays gr n, by rw [pointsOf_stays up gr tr n]; exact k⟩
theorem table_update {T : Tb (Named' J) J.Y.Dg (J.accounting C).Part (J.accounting C).Coins} (h : ∀ z a, T z = some a → full g z = some a) (y) :
    ∀ z a, update T y (T y <|> full g y) z = some a → full g z = some a := fun z a e => by
  by_cases c : z = y
  · subst c
    rw [update_self] at e
    cases k : T z with
    | none => rw [k] at e; exact e
    | some v => rw [k] at e; exact h z a (k.trans e)
  · rw [update_of_ne c] at e; exact h z a e
end Staying

end RobustTables.Passes.Onward
