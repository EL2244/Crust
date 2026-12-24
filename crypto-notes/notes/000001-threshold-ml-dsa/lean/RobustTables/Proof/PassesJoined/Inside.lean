import RobustTables.Proof.PassesJoined.InsideDeeds
import RobustTables.Proof.PassesJoined.InsideTells

/-! # Code whose calls fit runs alike under the simulator and under the cheaters of the ideal run -/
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
open MoulinCores (coupled_seq coupled_binds)
open RobustTables.Blame (coupled_supp coupled_left coupled_exists mem_path)
namespace Peeping
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {M : Set Item} {O : Set Name} {F : X.Front} {told : p.Party → Prop} {s : X.State} {ε : ℝ} {D : ℤ}

theorem opened_calm {t : X.State} (h : Calm s t) : opened t = opened s := by
  obtain ⟨A, h⟩ := h
  unfold opened
  rw [Blame.bare_vault h]
theorem fair_of_fit {u : Sim J C} (up : Upheld U w key g u) (begun : ∀ n ∈ O, u.board.offers n ≠ none) {x} (h : Fitting (J := J) (C := C) M O s u.front told x) : Fair u x := by
  rcases x with z | x
  · trivial
  cases x with
  | ask z =>
    cases z with
    | name j c => exact ⟨h.1, (up.first h.1.1).2, fun n hn => begun n (h.2 n hn)⟩
    | _ => trivial
  | move y =>
    rcases y with y | y
    · cases y with
      | name => exact h.elim
      | _ => trivial
    · trivial
  | _ => trivial
theorem near_step {u u' : Sim J C} {v v' : Ideal X} {x : Bytes ⊕ J.Deed C} (h : Near D u v) (c : u'.count = u.count + deedFee x) (k : v'.1 ≤ v.1 + cost x)
    (e : bare u'.state = bare v'.2) : Near D u' v' := by
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  obtain ⟨k₁, k₂, k₃⟩ := k
  have k₃ : (v'.1.2.2 : ℤ) ≤ (v.1 + cost x).2.2 := by exact_mod_cast k₃
  rcases x with z | x
  · simp only [cost, deedFee, Prod.fst_add, Prod.snd_add, add_zero] at c k₁ k₂ k₃
    refine ⟨e, ?_, ?_, ?_⟩ <;> rw [c] <;> simp only [Prod.fst_add, Prod.snd_add, add_zero] <;> omega
  · simp only [cost, deedFee] at c k₁ k₂ k₃
    split_ifs at c k₁ k₂ k₃ <;> simp only [Prod.fst_add, Prod.snd_add, add_zero] at k₁ k₂ k₃ <;>
      refine ⟨e, ?_, ?_, ?_⟩ <;> rw [c] <;> simp only [Prod.fst_add, Prod.snd_add, add_zero] <;> first | omega | (push_cast at k₃ ⊢; linarith)
theorem offers_stay {u u' : Sim J C} (up : Upheld U w key g u) (up' : Upheld U w key g u') (gr : Grows u u') {n} (h : u.board.offers n ≠ none) : u'.board.offers n ≠ none := by
  have a : u.board.offers n = (u.track.offers n).map Prod.fst := congrFun up.tracks.2.2 n
  have a' : u'.board.offers n = (u'.track.offers n).map Prod.fst := congrFun up'.tracks.2.2 n
  rw [a] at h
  obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 (show u.track.offers n ≠ none from fun e => h (by rw [e]; rfl))
  rw [a', gr.offers n o e]; nofun
variable (U w key g F O s D) in
/-- The relation between two calls. -/
structure Link (u : Sim J C) (a : Below J C) : Prop where
  held : ((u.oath, u.board), u.log, u.book, (u.track, u.seats)) = (a.1, a.2.1, a.2.2.1, a.2.2.2.1)
  upheld : Upheld U w key g u
  near : Near D u a.2.2.2.2.2
  calm : Calm s u.state
  front : u.front = F
  begun : ∀ n ∈ O, u.board.offers n ≠ none
/-- From the call of the simulator to the call with the record. -/
theorem of_right (marg : ∀ x u, (onDeed U w Q key g x u).map (fun r => (r.1, r.2.up)) =
      (right U w Q key g x (u.up.1, u.log, u.book, u.note, u.low, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1))
    {x u} {β : Type} {μ : PMF β} {P : Two (fun _ => Out) Knit.Deed.Reply x × Right J C → β → Prop}
    (h : Coupled P 1 0 (right U w Q key g x (u.up.1, u.log, u.book, u.note, u.low, ())) μ) :
    Coupled (fun r r' => P (r.1, r.2.up.1, r.2.log, r.2.book, r.2.note, r.2.low, ()) r') 1 0 (onDeed U w Q key g x u) μ := by
  have two : Coupled (fun (y : Two (fun _ => Out) Knit.Deed.Reply x × Upper J C) r' => P (y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, ()) r') 1 0
      ((onDeed U w Q key g x u).map fun r => (r.1, r.2.up)) (μ.map id) := by
    rw [marg]
    exact Coupled.map h
  exact two.of_map
section
variable (marginal : Marginal) (recorded : Recorded) (keeps : Keeps) (fine : X.Fine C U.1 ε) (ok : J.Ok C) (named : ∀ y, F.names (some y) ≠ none → y ∈ M)
include marginal recorded keeps fine ok named
theorem link_call {x u a} (fit : Fitting (J := J) (C := C) M O s F told x) (h : Link U w key g O F s D u a) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Link U w key g O F s D r.2 r'.2 ∧ Grows u r.2) 1 0 (onDeed U w Q key g x u) (inHost U w Q key g M F (opened s) told x a) := by
  obtain ⟨B, L, b, R, T, n, t⟩ := a
  obtain ⟨held, up, near, calm, rfl, begun⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ : (u.oath, u.board) = B ∧ u.log = L ∧ u.book = b ∧ (u.track, u.seats) = R := by simpa only [Prod.mk.injEq] using held
  have one := twin (w := w) (Q := Q) (u := u.up.1.1) (s₁ := u.low) (O := u.oath) (L := u.log) (b := u.book) (N := u.note) (T := T) (n := n) fine ok up.kept up.tracks.1.1
    named calm near.state fit
  rw [opened_calm calm] at one
  refine (coupled_supp (of_right (marginal p X J C U w Q ε key g fine ok) one)).mono (fun r r' ⟨⟨e, k⟩, hr, _⟩ => ?_) le_rfl le_rfl
  obtain ⟨grows, bad | up'⟩ := keeps p X J C U w Q ε key g fine ok x u r.1 r.2 trivial up (fair_of_fit up begun fit) hr
  · exact .inl bad
  · exact .inr ⟨e, ⟨Prod.ext (Prod.ext k.holds.oath k.holds.board) (Prod.ext k.holds.log (Prod.ext k.holds.book k.holds.runs)), up',
      near_step near (recorded p X J C U w Q ε key g fine ok x u r.1 r.2 hr).1 k.count k.state, k.calm, k.front, fun n hn => offers_stay up up' grows (begun n hn)⟩, grows⟩
theorem link_run {α : Type} {post : α → Prop} (c : J.Player C α) (safe : Safely (Fitting M O s F told) post c) {u a} (h : Link U w key g O F s D u a) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ post r.1 ∧ Link U w key g O F s D r.2 r'.2 ∧ Grows u r.2) 1 0
      (lawWith (onDeed U w Q key g) c u) (lawWith (inHost U w Q key g M F (opened s) told) c a) := by
  induction c generalizing u a with
  | ret y => exact .pure (.inr ⟨rfl, safe, h, .refl u⟩)
  | draw l k ih => exact coupled_binds l fun y _ => ih y (safe y) h
  | ask x k ih =>
    refine coupled_seq (link_call marginal recorded keeps fine ok named safe.1 h) ?_
    rintro ⟨y, u'⟩ ⟨y', a'⟩ (bad | ⟨rfl, h', grows⟩)
    · exact coupled_left _ fun r hr _ => .inl (lawWith_inv (Inv := Sim.Bad)
        (fun x u e r hr => (recorded p X J C U w Q ε key g fine ok x u r.1 r.2 hr).2.1 e) _ bad r hr)
    · exact (ih y (safe.2 y) h').mono (fun _ _ e => e.imp_right fun e => ⟨e.1, e.2.1, e.2.2.1, grows.trans e.2.2.2⟩) le_rfl le_rfl
end
theorem law_within {α : Type} (v) (c : J.Player C α) (h : Held' J C) (t : X.Asked × Ideal X) :
    lawWith (onPeep U Q key g M) (within U w (extras g) F v told c h) t =
      (lawWith (inHost U w Q key g M F v told) c ((h.1, { h.2.2.2.1 with front := F }), h.2.1, h.2.2.1, h.2.2.2.2, t)).map fun r =>
        ((r.1, r.2.1.1, r.2.2.1, r.2.2.2.1, { r.2.1.2 with front := {} }, r.2.2.2.2.1), r.2.2.2.2.2) := by
  rw [within, lowered, lawWith_map, lawWith_serve, lawWith_serve, lawWith_serve, lawWith_serve, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl
end Peeping
open Peeping

theorem inside_of (marginal : Marginal) (recorded : Recorded) (keeps : Keeps) : Inside := by
  intro p X J _ _ _ C U w Q ε key g fine ok α c post M O s told D u T v safe up near calm named begun
  rw [law_within, ← PMF.map_id (lawWith (onDeed U w Q key g) c u), opened_calm calm]
  refine Coupled.map ((link_run marginal recorded keeps fine ok named c safe (a := ((u.oath, u.board), u.log, u.book, (u.track, u.seats), T, v))
    ⟨rfl, up, near, calm, rfl, begun⟩).mono (fun r r' e => e.imp_right fun e => ?_) le_rfl le_rfl)
  obtain ⟨e₁, e₂, k, grows⟩ := e
  refine ⟨e₁, e₂, ?_, k.upheld, k.near, grows, k.calm, k.front⟩
  obtain ⟨a, b, c, d⟩ : (r.2.oath, r.2.board) = r'.2.1 ∧ r.2.log = r'.2.2.1 ∧ r.2.book = r'.2.2.2.1 ∧ (r.2.track, r.2.seats) = r'.2.2.2.2.1 := by
    simpa only [Prod.mk.injEq] using k.held
  simp only [id, heldOf, ← a, ← b, ← c, ← d]

theorem takesList_of (marginal : Marginal) : TakesList := by
  intro p X J _ _ _ C U w Q ε key g fine ok j n E M told u T v up ready
  rw [law_within, ← PMF.map_id (onDeed U w Q key g _ u)]
  have one := twin_turn (U := U) (w := w) (Q := Q) (key := key) (g := g) (M := M) (told := told) (u := u.up.1.1) (s₁ := u.low) (O := u.oath) (L := u.log) (b := u.book)
    (N := u.note) up.tracks.1.1 (x := .list j n E) ready (T, v)
  have e : lawWith (inHost U w Q key g M u.front (opened u.state) told) (turn (.list j n E)) ((u.oath, u.board), u.log, u.book, (u.track, u.seats), T, v) =
      inHost U w Q key g M u.front (opened u.state) told (.inr (.move (.inr (.list j n E)))) ((u.oath, u.board), u.log, u.book, (u.track, u.seats), T, v) := lawWith_call _ _ _
  refine Coupled.map (e ▸ ((of_right (marginal p X J C U w Q ε key g fine ok) one).mono (fun r r' ⟨a, h, i, _⟩ => ⟨a, ?_, i⟩) le_rfl le_rfl))
  simp only [id, heldOf, ← h.oath, ← h.board, ← h.log, ← h.book, ← h.runs]

theorem along_of (inside : Inside) : Along := fun p X J _ _ _ C U w Q ε key g fine ok α c post M O s told u a u' safe up calm named begun acts => by
  obtain ⟨r, h⟩ := coupled_exists (inside p X J C U w Q ε key g fine ok α c post M O s told 0 u (fun _ => none) (0, u.state) safe up
    ⟨rfl, Nat.zero_le _, Nat.zero_le _, by simp; positivity⟩ calm named begun) (a := (a, u')) (mem_path.2 acts)
  exact h.imp_right fun h => ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end RobustTables.Passes.Onward
