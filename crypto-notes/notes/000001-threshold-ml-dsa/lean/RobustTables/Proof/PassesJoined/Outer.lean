import RobustTables.Proof.PassesJoined.OrdersBase
import RobustTables.Proof.Blame.Bare

/-! # Code of honest parties runs alike in both runs -/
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
namespace Outside
open MoulinCores (coupled_seq coupled_binds)
open RobustTables.Blame (coupled_supp coupled_left move_coupled)
open RobustTables.Knitting (tower_port tower_port_map)
open Ordering (grows_refl grows_trans)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {u u' : Sim J C} {D : ℤ} {v : Ideal X}

theorem moved_passed {σ : Type} {M : Type → Type 1} [Monad M] (play : (x : X.Move) → σ → M (x.Reply × σ)) {x : X.Move} (hx : Passed (.inr x)) (s : σ) :
    Course.shownMoved J.R play x s = play x s := by
  cases x with
  | pass j b K => exact (hx.2.1 _ _ _ rfl).elim
  | name y m n => exact (hx.1.2 _ _ _ rfl).elim
  | late y =>
    cases y with
    | call z n => cases z <;> first | rfl | exact (hx.2.2 _ _ _ rfl).elim
    | _ => rfl
  | _ => rfl
/-- The simulator plays a move. -/
theorem right_move {x : X.Move} (hx : Blame.Passed (.inr x)) (t : J.Board × Set Item × Prop) (O : J.Oath C) (L b N) (s : Low J C) :
    (right U w Q key g (.inr (.move (.inl x))) ((t, O), L, b, N, s, ())).map (fun r => (r.1, r.2.2.2.2.2.1.1.1.1)) =
      (fixed (low g) (Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1.1)).map fun r => (some r.1, r.2) := by
  have c : Knit.moving (C := C) (falsePorts t.1) t.1 (fun x => (fun r => (r, followed t x r)) <$> Knit.play x) t (.inl x) =
      (fun r => (some r.1, r.2, t.1.records)) <$> (fun r => (r, followed t (.inl x) r)) <$> Knit.play (.inl x) := by
    cases x <;> first | exact if_neg hx.1 | exact (hx.2 _ _ _ rfl).elim
  simp only [right, under, Knit.feigned, c]
  rw [lawWith_map, tower_port, lawWith_map, lawWith_map, inner_play, below_move]
  simp only [PMF.map_comp]; rfl
theorem right_hash (z : Bytes) (t : J.Board × Set Item × Prop) (O : J.Oath C) (L b N s) :
    right U w Q key g (.inl z) ((t, O), L, b, N, s, ()) = .pure (low g (.inl (.inl (.inl z))), (t, O), L, b, N, s, ()) := by
  simp only [right, under, Knit.feigned]
  rw [tower_port_map _ _ _ _ _ (inner_hash U w Q key g N s z), PMF.pure_map]
theorem near_after (most : 1 ≤ J.Y.most) (near : Near D u v) {v' : Ideal X} {n : Count} (hn : n = (1, 0, 0) ∨ n = (0, 1, 0) ∨ n = (0, 0, 1))
    (e : bare u'.state = bare v'.2) (e' : v'.1 = v.1 + n) (c : u'.count = u.count + n) : Near D u' v' := by
  obtain ⟨-, a₁, a₂, a₃⟩ := near
  have m : (1 : ℤ) ≤ J.Y.most := by exact_mod_cast most
  refine ⟨e, ?_, ?_, ?_⟩ <;> rw [e', c] <;> rcases hn with rfl | rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;>
    first | omega | nlinarith
/-- The form of `Marginal` in one setting. -/
def Lowers (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) : Prop := ∀ x u, (onDeed U w Q key g x u).map (fun r => (r.1, r.2.up)) =
  (right U w Q key g x (u.up.1, u.log, u.book, u.note, u.low, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)
theorem deed_move (marg : Lowers U w Q key g) {x : X.Move} (hx : Blame.Passed (.inr x)) (u : Sim J C) :
    (onDeed U w Q key g (.inr (.move (.inl x))) u).map (fun r => (r.1, r.2.state)) =
      (fixed (low g) (Course.shownMoved J.R (Firm.move C U.1 Q key) x u.state)).map fun r => (some r.1, r.2) := by
  have h := congrArg (PMF.map fun r : Option x.Reply × Upper J C => (r.1, r.2.2.2.2.2.1.1.1)) (marg (.inr (.move (.inl x))) u)
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h.trans (right_move hx u.up.1.1 u.oath u.log u.book u.note u.low)
theorem move_step (marg : Lowers U w Q key g) {x : X.Move} (hx : Passed (.inr x)) (e : bare u.state = bare v.2) :
    Coupled (fun r r' => r.1 = some r'.1 ∧ bare r.2.state = bare r'.2.2 ∧ r'.2.1 = v.1 + moveFee (.inr x)) 1 0
      (onDeed U w Q key g (.inr (.move (.inl x))) u) (onMove U Q key g (.inr x) v) := by
  have c : Coupled (fun (r : Option x.Reply × X.State) (r' : x.Reply × Ideal X) => r.1 = some r'.1 ∧ bare r.2 = bare r'.2.2 ∧ r'.2.1 = v.1 + moveFee (.inr x)) 1 0
      ((onDeed U w Q key g (.inr (.move (.inl x))) u).map fun r => (r.1, r.2.state)) ((onMove U Q key g (.inr x) v).map id) := by
    rw [deed_move marg hx.1, moved_passed _ hx, PMF.map_id]
    exact Coupled.map ((move_coupled (low g) hx.1.1 e).mono (fun r r' c => ⟨congrArg some c.1, c.2, rfl⟩) le_rfl le_rfl)
  exact c.of_map
theorem hash_step (marg : Lowers U w Q key g) (z : Bytes) (e : bare u.state = bare v.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ bare r.2.state = bare r'.2.2 ∧ r'.2.1 = v.1 + moveFee (X := X) (.inl z)) 1 0 (onDeed U w Q key g (.inl z) u) (onMove U Q key g (.inl z) v) := by
  have h := marg (.inl z) u
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl, right_hash, PMF.pure_map] at h
  have c : Coupled (fun (r : Out × Upper J C) (r' : Out × Ideal X) => r.1 = r'.1 ∧ bare r.2.2.2.2.2.1.1.1 = bare r'.2.2 ∧ r'.2.1 = v.1 + moveFee (X := X) (.inl z)) 1 0
      ((onDeed U w Q key g (.inl z) u).map fun r => (r.1, r.2.up)) ((onMove U Q key g (.inl z) v).map id) := by
    rw [h, PMF.map_id, show onMove U Q key g (.inl z) v = .pure (low g (.inl (.inl (.inl z))), v.1 + moveFee (X := X) (.inl z), v.2) from PMF.pure_map _ _]
    exact .pure ⟨rfl, e, rfl⟩
  exact c.of_map
end Outside
open Outside Ordering
open MoulinCores (coupled_seq coupled_binds)
open RobustTables.Blame (coupled_supp coupled_left)

theorem outer_of (marginal : Marginal) (recorded : Recorded) (keeps : Keeps) (moves : OnMoves) : Outer := by
  intro p X J _ _ _ C U w Q ε key g fine ok α c D u v safe up near
  have marg : Lowers U w Q key g := marginal p X J C U w Q ε key g fine ok
  have rec' := recorded p X J C U w Q ε key g fine ok
  have kp := keeps p X J C U w Q ε key g fine ok
  have mv := moves p X J C U w Q ε key g fine ok
  have stays (x) (u : Sim J C) (b : u.Bad) : ∀ r ∈ (onDeed U w Q key g x u).support, r.2.Bad := fun r hr => (rec' x u r.1 r.2 hr).2.1 b
  induction c generalizing u v with
  | ret a => exact .pure (.inr ⟨rfl, up, near, grows_refl u, rfl, rfl, rfl⟩)
  | draw l k ih => exact coupled_binds l fun b _ => ih b u v (safe b) up near
  | ask x k ih =>
    have next {y : Bytes ⊕ J.Deed C} {r : Two (fun _ => Out) Knit.Deed.Reply y × Sim J C} {r' : Two (fun _ => Out) Firm.Move.Reply x × Ideal X}
        (fair : Fair u y) (fee : deedFee y = moveFee x) (hr : r ∈ (onDeed U w Q key g y u).support) (e : bare r.2.state = bare r'.2.2) (e' : r'.2.1 = v.1 + moveFee x)
        (same : heldOf r.2 = heldOf u ∧ r.2.front = u.front ∧ opened r.2.state = opened u.state) :
        Coupled (fun y y' => y.2.Bad ∨ y.1 = some y'.1 ∧ Upheld U w key g y.2 ∧ Near D y.2 y'.2 ∧ Grows u y.2 ∧ heldOf y.2 = heldOf u ∧ y.2.front = u.front ∧
            opened y.2.state = opened u.state) 1 0
          (lawWith (onDeed U w Q key g) (passed (k r'.1)) r.2) (lawWith (onMove U Q key g) (k r'.1) r'.2) := by
      obtain ⟨grows, bad | up'⟩ := kp y u r.1 r.2 trivial up fair hr
      · exact coupled_left _ fun y hy _ => .inl (lawWith_inv stays _ bad y hy)
      have n : Near D r.2 r'.2 := near_after ok.ledger.room.2.2.1 near (by rcases x with _ | x <;> simp only [moveFee] <;> (try split_ifs) <;> simp) e e'
        (fee ▸ (rec' y u r.1 r.2 hr).1)
      exact (ih r'.1 r.2 r'.2 (safe.2 _) up' n).mono (fun y y' e => e.imp_right fun e =>
        ⟨e.1, e.2.1, e.2.2.1, grows_trans grows e.2.2.2.1, e.2.2.2.2.1.trans same.1, e.2.2.2.2.2.1.trans same.2.1, e.2.2.2.2.2.2.trans same.2.2⟩) le_rfl le_rfl
    rcases x with z | x
    · refine coupled_seq (coupled_supp (hash_step marg z near.state)) ?_
      rintro r r' ⟨⟨e, e₁, e₂⟩, hr, -⟩
      have s := ((mv u r.2 up).1 z r.1 hr).2
      rw [e]
      exact next trivial rfl hr e₁ e₂ (by simp only [heldOf, Sim.oath, Sim.log, Sim.book, Sim.board, Sim.track, Sim.seats, Sim.front, Sim.state, s, and_self])
    · refine coupled_seq (coupled_supp (move_step marg safe.1 near.state)) ?_
      rintro r r' ⟨⟨e, e₁, e₂⟩, hr, -⟩
      have fair : Fair u (.inr (.move (.inl x))) := by
        cases x with
        | name y m n => exact (safe.1.1.2 _ _ _ rfl).elim
        | _ => trivial
      have s := (mv u r.2 up).2.1 x r.1 hr
      rw [e]; exact next fair rfl hr e₁ e₂ ⟨s.1, (s.2.2.2.2 safe.1).1, (s.2.2.2.2 safe.1).2.1⟩

end RobustTables.Passes.Onward
