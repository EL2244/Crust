import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.PassesJoined.KeepsTools

/-! # The run in both worlds: code that the cheaters of the ideal run carry out -/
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
open RobustTables.Blame (coupled_supp until_bind mem_path)
open MoulinCores (coupled_seq)
set_option linter.unusedSectionVars false
namespace Settling

section General
variable {Z α β γ : Type} {V : Z → Type}
theorem bind_safe {P : α → Prop} {c : Prog Z V α} (h : Safely (fun _ => True) P c) {f f' : α → Prog Z V β} (e : ∀ a, P a → f a = f' a) : c >>= f = c >>= f' := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h.2 r))
theorem safely_any (c : Prog Z V α) : Safely (fun _ => True) (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem safely_via {Z' : Type} {V' : Z' → Type} {P : α → Prop} {c : Prog Z V α} (k : (x : Z) → Prog Z' V' (V x)) (h : Safely (fun _ => True) P c) :
    Safely (fun _ => True) P (c.via k) := by
  induction c with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact (safely_any (k x)).bind fun r _ => ih r (h.2 r)
/-- Further steps on the right side alone. -/
theorem coupled_then {R : α → β → Prop} {R' : α → γ → Prop} {μ : PMF α} {ν : PMF β} {f : β → PMF γ} (c : Coupled R 1 0 μ ν)
    (h : ∀ a b, R a b → ∀ y ∈ (f b).support, R' a y) : Coupled R' 1 0 μ (ν.bind f) := by
  rw [← PMF.bind_pure μ]
  refine coupled_seq c fun a b r F F' _ hF => ?_
  rw [one_mul, add_zero, mean_pure]
  exact le_mean _ fun y hy => hF a y (h a b r y hy)
end General

variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {α β : Type}
theorem inside_front (e : Extras J C) (told) (x) (s : J.Oath C × J.Board) : Safely (fun _ => True) (fun r => r.2.2.front = s.2.front) (inside U e told x s) := by
  rcases x with z | x
  · exact (safely_any _).map fun _ _ => rfl
  cases x with
  | move y =>
    rcases y with y | y
    · exact (safely_any _).map fun _ _ => rfl
    · refine safely_via _ (safely_via _ ((safely_any _).bind fun r _ => (safely_any _).bind fun K _ => ?_))
      cases y with
      | offer b o => show (followed (s.2, ∅, False) (.inr (.offer b o)) r).1.front = _; simp only [followed]; split_ifs <;> rfl
      | _ => rfl
  | _ => exact (safely_any _).map fun _ _ => rfl
theorem within_bind (e : Extras J C) (F v told) (c : J.Player C α) (f : α → J.Player C β) (h : Held' J C) :
    within U w e F v told (c >>= f) h = within U w e F v told c h >>= fun r => within U w e F v told (f r.1) r.2 := by
  have safe : Safely (fun _ => True) (fun r => r.2.2.front = F) (c.serve (inside U e told) (h.1, { h.2.2.2.1 with front := F })) :=
    Safely.serve (I := fun s : J.Oath C × J.Board => s.2.front = F) (fun x s i => (inside_front e told x s).mono (fun _ => id) fun _ k => k.trans i) c rfl
  rw [within, serve_seq, bind_safe safe (f' := fun r => (f r.1).serve (inside U e told) (r.2.1, { r.2.2 with front := F })) (fun r k => by rw [← k])]
  simp only [within, lowered, serve_seq, _root_.map_bind, bind_map_left]
theorem within_pure (e : Extras J C) (F v told) (a : α) (u : Sim J C) : within U w e F v told (pure a) (heldOf u) = pure (a, heldOf u) := rfl

variable (U ε) in
/-- The premises, and the claims on calls. -/
structure Kit (J : X.Knit) (C : Finset p.Party) : Prop where
  (fine : X.Fine C U.1 ε) (ok : J.Ok C) (inside : Inside) (listed : TakesList) (tells : Tells) (keeps : Keeps) (recorded : Recorded) (turn : OnTurn) (quiet : Quietly)
  (fits : OpeningFits) (opening : Opening) (lists : Lists) (accounts : AccountsFit) (verdicts : Verdicts) (summed : Summed)
theorem Kit.stays (k : Kit U ε J C) (x) (u : Sim J C) (h : u.Bad) : ∀ r ∈ (onDeed U w Q key g x u).support, r.2.Bad := fun r hr =>
  (k.recorded p X J C U w Q ε key g k.fine k.ok x u r.1 r.2 hr).2.1 h

variable (U w Q key g) in
/-- Code of the simulated network beside the same code in the hands of the cheaters. -/
def In (M : Set Item) (u₀ : Sim J C) (c : J.Player C α) (u : Sim J C) (t : X.Asked × Ideal X) (R : α → Sim J C → X.Asked × Ideal X → Prop) : Prop :=
  Coupled (fun r r' => r.2.Bad ∨ (r.1 = r'.1.1 ∧ heldOf r.2 = r'.1.2) ∧ R r.1 r.2 r'.2) 1 0 (lawWith (onDeed U w Q key g) c u)
    (lawWith (onPeep U Q key g M) (within U w (extras g) u₀.front (opened u₀.state) (fun _ => False) c (heldOf u)) t)
variable {M : Set Item} {u₀ u u' : Sim J C} {t : X.Asked × Ideal X} {c : J.Player C α} {R R' : α → Sim J C → X.Asked × Ideal X → Prop}
theorem In.pure {a : α} (h : R a u t) : In U w Q key g M u₀ (pure a) u t R := Coupled.pure (.inr ⟨⟨rfl, rfl⟩, h⟩)
theorem In.mono (h : In U w Q key g M u₀ c u t R) (e : ∀ a u t, R a u t → u.Bad ∨ R' a u t) : In U w Q key g M u₀ c u t R' :=
  Coupled.mono h (fun _ _ r => r.elim .inl fun r => (e _ _ _ r.2).imp_right fun k => ⟨r.1, k⟩) le_rfl le_rfl
theorem In.bind (k : Kit U ε J C) {f : α → J.Player C β} {R₁ : β → Sim J C → X.Asked × Ideal X → Prop} (h : In U w Q key g M u₀ c u t R)
    (e : ∀ a u t, R a u t → In U w Q key g M u₀ (f a) u t R₁) : In U w Q key g M u₀ (c >>= f) u t R₁ := by
  unfold In
  rw [within_bind]
  refine until_bind (B := Sim.Bad) k.stays h ?_
  rintro ⟨a, u⟩ ⟨⟨_, _⟩, t⟩ ⟨⟨rfl, rfl⟩, r⟩
  exact e a u t r
theorem In.path (h : In U w Q key g M u₀ c u t R) : In U w Q key g M u₀ c u t fun a u' t' => R a u' t' ∧ Acts U w Q key g c u a u' :=
  Coupled.mono (coupled_supp h) (fun _ _ e => e.1.imp_right fun r => ⟨r.1, r.2, mem_path.1 e.2.1⟩) le_rfl le_rfl

variable (U w key g) in
/-- The relation while no party has passed. -/
structure Link (D : ℤ) (u₀ u : Sim J C) (v : Ideal X) : Prop where
  up : Upheld U w key g u
  near : Near D u v
  calm : Calm u₀.state u.state
  front : u.front = u₀.front
  grows : Grows u₀ u
variable {D : ℤ} {v : Ideal X}
theorem calm_front {s s' : X.State} (h : Calm s s') : s'.1 = s.1 := by obtain ⟨T, h⟩ := h; exact congrArg (·.1) h
theorem calm_opened {s s' : X.State} (h : Calm s s') : opened s' = opened s := by obtain ⟨T, h⟩ := h; exact (congrArg (fun s : X.State => opened s) h :)
theorem offers_stay (a : Upheld U w key g u) (b : Upheld U w key g u') (h : Grows u u') {n} (e : u.board.offers n ≠ none) : u'.board.offers n ≠ none := by
  have e₁ : u.board.offers n = (u.track.offers n).map (·.1) := congrFun a.tracks.2.2 n
  have e₂ : u'.board.offers n = (u'.track.offers n).map (·.1) := congrFun b.tracks.2.2 n
  rw [e₁] at e; rw [e₂]
  cases k : u.track.offers n with
  | none => exact (e (by rw [k]; rfl)).elim
  | some o => rw [h.offers n o k]; nofun
/-- Code whose calls fit. -/
theorem Link.fits (k : Kit U ε J C) (h : Link U w key g D u₀ u t.2) {O : Set Name} {post : α → Prop} (safe : Safely (Fitting M O u₀.state u₀.front fun _ => False) post c)
    (named : ∀ y, u₀.front.names (some y) ≠ none → y ∈ M) (begun : ∀ n ∈ O, u.board.offers n ≠ none) :
    In U w Q key g M u₀ c u t fun a u' t' => (post a ∧ Link U w key g D u₀ u' t'.2 ∧ Grows u u') ∧ Acts U w Q key g c u a u' := by
  refine In.path ?_
  have := k.inside p X J C U w Q ε key g k.fine k.ok α c post M O u₀.state (fun _ => False) D u t.1 t.2 (h.front ▸ safe) h.up h.near h.calm (h.front ▸ named) begun
  rw [h.front, calm_opened h.calm] at this
  exact Coupled.mono this (fun _ _ e => e.imp_right fun ⟨a, b, c, d, e, f, i, j⟩ => ⟨⟨a, c⟩, b, ⟨d, e, i, j, h.grows.trans f⟩, f⟩) le_rfl le_rfl

/-- Batches, runs and records are the same. -/
def Same (u u' : Sim J C) : Prop := u'.state.1.spoiled = u.state.1.spoiled ∧ u'.state.1.chosen = u.state.1.chosen ∧ u'.track.offers = u.track.offers ∧
  u'.track.string = u.track.string ∧ u'.track.runs = u.track.runs ∧ u'.seats = u.seats ∧ u'.board.records = u.board.records
theorem quiet_path (k : Kit U ε J C) {P : α → Prop} (safe : Safely Quiet P c) {a} (h : Acts U w Q key g c u a u') : Same u u' := by
  induction c generalizing u with
  | ret b => obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | draw l c ih => obtain ⟨x, -, h⟩ := h; exact ih x (safe x) h
  | ask x c ih =>
    obtain ⟨r, u₁, s, h⟩ := h
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := k.quiet p X J C U w Q ε key g k.fine k.ok x u r u₁ safe.1 s
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := ih r (safe.2 r) h
    exact ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆, b₇.trans a₇⟩
theorem Same.fresh (h : Same u u') {S : Set Name} (f : Fresh S u) : Fresh S u' := fun b hb => by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, -⟩ := h
  rw [a₁, a₂, a₃, a₄, a₅]; exact f b hb
theorem quiet_of_peeping {x : Bytes ⊕ J.Deed C} (h : Peeping x) : Quiet x := by
  rcases x with z | x
  · trivial
  cases x with
  | move y =>
    rcases y with y | y
    · cases y <;> first | trivial | exact h.elim
    · cases y <;> first | exact .inl ⟨_, rfl⟩ | exact h.elim
  | _ => trivial
/-- An offer on a batch whose items are named stands, and changes nothing else. -/
theorem offer_step (k : Kit U ε J C) (up : Upheld U w key g u) {n o r} (h : Step U w Q key g (.inr (.move (.inr (.offer n o)))) u r u') (known : u.track.known ≠ none)
    (new : u.track.offers n = none) (named : ∀ a ∈ X.attempts n, u.state.1.names (some (.attempt a)) ≠ none) :
    u'.state = u.state ∧ u'.track.string = u.track.string ∧ u'.track.runs = u.track.runs ∧ ∃ μ, u'.track.offers = update u.track.offers n (some (o, μ)) := by
  obtain ⟨-, -, -, -, -, y, hy, -, e, -⟩ := k.turn p X J C U w Q ε key g k.fine k.ok u u' _ r up h
  have c : u.track.known ≠ none ∧ u.track.offers n = none ∧ ∀ a ∈ X.attempts n, u.state.1.names (some (.attempt a)) ≠ none := ⟨known, new, named⟩
  rw [trailed, stepping, Course.running, if_pos c] at hy
  obtain ⟨μ, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  have e₁ : u'.state = u.state := congrArg (·.1.1) e
  have e₂ : u'.track = _ := congrArg (·.1.2.1) e
  exact ⟨e₁, by rw [e₂]; rfl, by rw [e₂]; rfl, μ, by rw [e₂]; rfl⟩
end Settling

end RobustTables.Passes.Onward
