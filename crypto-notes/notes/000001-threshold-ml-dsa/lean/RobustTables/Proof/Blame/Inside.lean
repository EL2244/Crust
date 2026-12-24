import RobustTables.Proof.Blame.InsideCalls
import RobustTables.Proof.Blame.InsideTells

/-! # Code whose calls fit runs alike under the simulator and under the cheaters of the ideal run -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_seq coupled_binds)
namespace Peeping
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {M : Set Item} {F : X.Front} {told : p.Party → Prop} {s : X.State} {ε : ℝ} {D : ℤ}

theorem later_trans {s t u : X.State} (a : Later s t) (b : Later t u) : Later s u where
  key k h := b.key k (a.key k h)
  made := a.made.trans b.made
  names y m h := b.names y m (a.names y m h)
  points x h := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
    rw [b.points x (by rw [a.names _ m e]; nofun), a.points x h]
  desk y m h := b.desk y m (a.desk y m h)
  nonces x h := (b.nonces x (a.made h)).trans (a.nonces x h)
  kits x h := (b.kits x (a.made h)).trans (a.kits x h)
  coins x h := (b.coins x (a.made h)).trans (a.coins x h)
  shifts x y h := b.shifts x y (a.shifts x y h)
  called j := (a.called j).trans (b.called j)
  seen j n o h := let ⟨o', h', e, k⟩ := a.seen j n o h; let ⟨o'', h'', e', k'⟩ := b.seen j n o' h'; ⟨o'', h'', e'.trans e, k.trans k'⟩
theorem grows_trans {u u' u'' : Sim Y C} (a : Grows u u') (b : Grows u' u'') : Grows u u'' :=
  ⟨a.count.trans b.count, later_trans a.later b.later, fun j c h => b.told j c (a.told j c h), List.Subset.trans a.note b.note, fun z x h => b.table z x (a.table z x h),
    fun z x h => b.vals z x (a.vals z x h), b.key.trans a.key, List.Subset.trans a.signed b.signed, a.shown.trans b.shown, fun k h => b.fixed k (a.fixed k h),
    fun j sm l v h => b.said j sm l v (a.said j sm l v h)⟩
theorem fair_of_fit {u : Sim Y C} {x} (h : Fitting (Y := Y) (C := C) M s u.front told x) : Fair u x := by
  rcases x with z | x
  · trivial
  cases x with
  | ask z => cases z <;> first | exact h | trivial
  | move y =>
    cases y with
    | name => exact h.elim
    | _ => trivial
  | _ => trivial
theorem near_step {u u' : Sim Y C} {v v' : Ideal X} {x : Bytes ⊕ Y.Deed C} (h : Near D u v) (c : u'.count = u.count + deedFee x) (k : v'.1 ≤ v.1 + cost x)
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
variable (C' key g F s D) in
/-- The relation between two calls. -/
structure Link (u : Sim Y C) (a : Below Y C) : Prop where
  held : heldOf u = (a.1, a.2.1, a.2.2.1)
  upheld : Upheld C' key g u
  near : Near D u a.2.2.2.2
  calm : Calm s u.state
  front : u.front = F
section
variable (marginal : Marginal) (recorded : Recorded) (keeps : Keeps) (fine : X.Fine C C' ε) (ok : Y.Ok C)
  (named : ∀ y, F.names (some y) ≠ none → y ∈ M)
include marginal recorded keeps fine ok named
theorem link_call {x u a} (fit : Fitting (Y := Y) (C := C) M s F told x) (h : Link C' key g F s D u a) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Link C' key g F s D r.2 r'.2 ∧ Grows u r.2) 1 0 (onDeed C' Q key g x u) (inHost C' Q key g M F told x a) := by
  obtain ⟨O, L, b, T, n, w⟩ := a
  obtain ⟨held, up, near, calm, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ : u.oath = O ∧ u.log = L ∧ u.book = b := by simpa only [heldOf, Prod.mk.injEq] using held
  have one := twin (Q := Q) (O := u.oath) (L := u.log) (b := u.book) (N := u.note) (T := T) (n := n) fine ok up.kept up.tracks.1 named calm near.state fit
  have two : Coupled (fun y r' => y.1 = r'.1 ∧ Same u.front s (n + cost x) (y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, ()) r'.2) 1 0
      ((onDeed C' Q key g x u).map fun r => (r.1, r.2.up)) ((inHost C' Q key g M u.front told x (u.oath, u.log, u.book, T, n, w)).map id) := by
    rw [marginal p X Y C C' Q ε key g fine ok x u]
    exact Coupled.map one
  refine (coupled_supp two.of_map).mono (fun r r' ⟨⟨e, k⟩, hr, _⟩ => ?_) le_rfl le_rfl
  obtain ⟨grows, bad | up'⟩ := keeps p X Y C C' Q ε key g fine ok x u r.1 r.2 trivial up (fair_of_fit fit) hr
  · exact .inl bad
  · exact .inr ⟨e, ⟨Prod.ext k.oath (Prod.ext k.log k.book), up',
      near_step near (recorded p X Y C C' Q ε key g fine ok x u r.1 r.2 hr).1 k.count k.state, k.calm, k.front⟩, grows⟩
theorem link_run {α : Type} {post : α → Prop} (c : Y.Player C α) (safe : Safely (Fitting M s F told) post c) {u a} (h : Link C' key g F s D u a) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ post r.1 ∧ Link C' key g F s D r.2 r'.2 ∧ Grows u r.2) 1 0
      (lawWith (onDeed C' Q key g) c u) (lawWith (inHost C' Q key g M F told) c a) := by
  induction c generalizing u a with
  | ret y => exact .pure (.inr ⟨rfl, safe, h, .refl u⟩)
  | draw l k ih => exact coupled_binds l fun y _ => ih y (safe y) h
  | ask x k ih =>
    refine coupled_seq (link_call marginal recorded keeps fine ok named safe.1 h) ?_
    rintro ⟨y, u'⟩ ⟨y', a'⟩ (bad | ⟨rfl, h', grows⟩)
    · exact coupled_left _ fun r hr _ => .inl (lawWith_inv (Inv := Sim.Bad)
        (fun x u e r hr => (recorded p X Y C C' Q ε key g fine ok x u r.1 r.2 hr).2.1 e) _ bad r hr)
    · exact (ih y (safe.2 y) h').mono (fun _ _ e => e.imp_right fun e => ⟨e.1, e.2.1, e.2.2.1, grows_trans grows e.2.2.2⟩) le_rfl le_rfl
end
theorem law_within {α : Type} (c : Y.Player C α) (h : Held' Y C) (t : X.Asked × Ideal X) :
    lawWith (onPeep C' Q key g M) (within C' (extras g) F told c h) t =
      (lawWith (inHost C' Q key g M F told) c (h.1, h.2.1, h.2.2, t)).map fun r => ((r.1, r.2.1, r.2.2.1, r.2.2.2.1), r.2.2.2.2) := by
  rw [within, lowered, lawWith_map, lawWith_serve, lawWith_serve, lawWith_serve, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl
end Peeping
open Peeping

theorem inside_of (marginal : Marginal) (recorded : Recorded) (keeps : Keeps) : Inside := by
  intro p X Y C C' Q ε key g fine ok α c post M s told D u T v safe up near calm named
  rw [law_within, ← PMF.map_id (lawWith (onDeed C' Q key g) c u)]
  refine Coupled.map ((link_run marginal recorded keeps fine ok named c safe (a := (u.oath, u.log, u.book, T, v)) ⟨rfl, up, near, calm, rfl⟩).mono
    (fun r r' e => e.imp_right fun e => ?_) le_rfl le_rfl)
  obtain ⟨e₁, e₂, k, grows⟩ := e
  exact ⟨e₁, e₂, k.held, k.upheld, k.near, grows, k.calm, k.front⟩

end RobustTables.Blame
