import RobustTables.Proof.Blame.Bare

/-! # Code of honest parties runs alike in both runs -/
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
namespace Outside
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {u u' u'' : Sim Y C}

theorem later_trans {s t w : X.State} (a : Later s t) (b : Later t w) : Later s w where
  key k h := b.key k (a.key k h)
  made := a.made.trans b.made
  names y m h := b.names y m (a.names y m h)
  points n h := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
    rw [b.points n (by rw [a.names _ m e]; nofun), a.points n h]
  desk y m h := b.desk y m (a.desk y m h)
  nonces n h := (b.nonces n (a.made h)).trans (a.nonces n h)
  kits n h := (b.kits n (a.made h)).trans (a.kits n h)
  coins n h := (b.coins n (a.made h)).trans (a.coins n h)
  shifts x y h := b.shifts x y (a.shifts x y h)
  called j := (a.called j).trans (b.called j)
  seen j n o h := by
    obtain ⟨o', e, l, c⟩ := a.seen j n o h
    obtain ⟨o'', e', l', c'⟩ := b.seen j n o' e
    exact ⟨o'', e', l'.trans l, c.trans c'⟩
theorem grows_trans (a : Grows u u') (b : Grows u' u'') : Grows u u'' :=
  ⟨a.count.trans b.count, later_trans a.later b.later, fun j c h => b.told j c (a.told j c h), List.Subset.trans a.note b.note, fun z x h => b.table z x (a.table z x h),
    fun z x h => b.vals z x (a.vals z x h), b.key.trans a.key, List.Subset.trans a.signed b.signed, a.shown.trans b.shown, fun k h => b.fixed k (a.fixed k h),
    fun j sm l v h => b.said j sm l v (a.said j sm l v h)⟩

/-- The simulator plays a move. -/
theorem right_move {x : X.Move} (hx : Passed (.inr x)) (w : X.Front × Set Item × Prop) (O : Y.Oath C) (L b N s) :
    right C' Q key g (.inr (.move x)) ((w, O), L, b, N, s, ()) =
      (fixed (low g) (Firm.move C C' Q key x s)).map fun r => (some r.1, ((w.1, seenBy w.2 x r.1), O), L, b, N, r.2, ()) := by
  have c : feigned' C' (.inr (.move x)) (w, O) = (fun r => (some r, (w.1, seenBy w.2 x r), O)) <$> port (Ledger.play x) := by
    cases x <;> first | exact if_neg hx.1 | exact (hx.2 _ _ _ rfl).elim
  simp only [Sworn.right, under, c]
  rw [lawWith_map, tower_port, inner_play]
  simp only [PMF.map_comp]; rfl
theorem right_hash (z : Bytes) (w : X.Front × Set Item × Prop) (O : Y.Oath C) (L b N s) :
    right C' Q key g (.inl z) ((w, O), L, b, N, s, ()) = .pure (low g (.inl (.inl (.inl z))), (w, O), L, b, N, s, ()) := by
  simp only [Sworn.right, under, feigned']
  rw [tower_port_map _ _ _ _ _ (inner_hash C' Q key g N s z), PMF.pure_map]; rfl

variable {D : ℤ} {v : Ideal X}
/-- What one call leaves, beside the invariant. -/
def Same (u : Sim Y C) (v : Ideal X) (n : Count) (u' : Sim Y C) (v' : Ideal X) : Prop :=
  bare u'.state = bare v'.2 ∧ heldOf u' = heldOf u ∧ u'.front = u.front ∧ v'.1 = v.1 + n
theorem near_after (most : 1 ≤ Y.most) (near : Near D u v) {v' : Ideal X} {n : Count} (hn : n = (1, 0, 0) ∨ n = (0, 1, 0) ∨ n = (0, 0, 1))
    (same : Same u v n u' v') (c : u'.count = u.count + n) : Near D u' v' := by
  obtain ⟨-, a₁, a₂, a₃⟩ := near
  have m : (1 : ℤ) ≤ Y.most := by exact_mod_cast most
  refine ⟨same.1, ?_, ?_, ?_⟩ <;> rw [same.2.2.2, c] <;> rcases hn with rfl | rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;>
    first | omega | nlinarith
theorem move_step (marg : ∀ x u, (onDeed C' Q key g x u).map (fun r => (r.1, r.2.up)) =
      (right C' Q key g x (u.up.1, u.log, u.book, u.note, u.state, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1))
    {x : X.Move} (hx : Passed (.inr x)) (e : bare u.state = bare v.2) :
    Coupled (fun r r' => r.1 = some r'.1 ∧ Same u v (moveFee (.inr x)) r.2 r'.2) 1 0 (onDeed C' Q key g (.inr (.move x)) u) (onMove C' Q key g (.inr x) v) := by
  have h := marg (.inr (.move x)) u
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl, right_move hx, PMF.map_comp] at h
  have c : Coupled (fun (r : Option x.Reply × Upper Y C) (r' : x.Reply × Ideal X) => r.1 = some r'.1 ∧ bare r.2.2.2.2.2 = bare r'.2.2 ∧
      (r.2.1.2, r.2.2.1, r.2.2.2.1) = heldOf u ∧ r.2.1.1.1 = u.front ∧ r'.2.1 = v.1 + moveFee (.inr x)) 1 0
      ((onDeed C' Q key g (.inr (.move x)) u).map fun r => (r.1, r.2.up)) ((onMove C' Q key g (.inr x) v).map id) := by
    rw [h, PMF.map_id]
    exact Coupled.map ((move_coupled (low g) hx.1 e).mono (fun r r' c => ⟨congrArg some c.1, c.2, rfl, rfl, rfl⟩) le_rfl le_rfl)
  exact c.of_map
theorem hash_step (marg : ∀ x u, (onDeed C' Q key g x u).map (fun r => (r.1, r.2.up)) =
      (right C' Q key g x (u.up.1, u.log, u.book, u.note, u.state, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1))
    (z : Bytes) (e : bare u.state = bare v.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Same u v (moveFee (X := X) (.inl z)) r.2 r'.2) 1 0 (onDeed C' Q key g (.inl z) u) (onMove C' Q key g (.inl z) v) := by
  have h := marg (.inl z) u
  rw [show u.up.1 = (u.up.1.1, u.oath) from rfl, right_hash, PMF.pure_map] at h
  have c : Coupled (fun (r : Out × Upper Y C) (r' : Out × Ideal X) => r.1 = r'.1 ∧ bare r.2.2.2.2.2 = bare r'.2.2 ∧
      (r.2.1.2, r.2.2.1, r.2.2.2.1) = heldOf u ∧ r.2.1.1.1 = u.front ∧ r'.2.1 = v.1 + moveFee (X := X) (.inl z)) 1 0
      ((onDeed C' Q key g (.inl z) u).map fun r => (r.1, r.2.up)) ((onMove C' Q key g (.inl z) v).map id) := by
    rw [h, PMF.map_id, show onMove C' Q key g (.inl z) v = .pure (low g (.inl (.inl (.inl z))), v.1 + moveFee (X := X) (.inl z), v.2) from PMF.pure_map _ _]
    exact .pure ⟨rfl, e, rfl, rfl, rfl⟩
  exact c.of_map
end Outside
open Outside

theorem outer_of (marginal : Marginal) (recorded : Recorded) (keeps : Keeps) : Outer := by
  intro p X Y C C' Q ε key g fine ok α c D u v safe up near
  have marg := marginal p X Y C C' Q ε key g fine ok
  have rec' := recorded p X Y C C' Q ε key g fine ok
  have kp := keeps p X Y C C' Q ε key g fine ok
  have stays (x) (u : Sim Y C) (b : u.Bad) : ∀ r ∈ (onDeed C' Q key g x u).support, r.2.Bad := fun r hr => (rec' x u r.1 r.2 hr).2.1 b
  induction c generalizing u v with
  | ret a => exact .pure (.inr ⟨rfl, up, near, .refl u, rfl, rfl⟩)
  | draw l k ih => exact coupled_binds l fun b _ => ih b u v (safe b) up near
  | ask x k ih =>
    have next {y : Bytes ⊕ Y.Deed C} {r : Two (fun _ => Out) Ledger.Deed.Reply y × Sim Y C} {r' : Two (fun _ => Out) Firm.Move.Reply x × Ideal X}
        (fair : Fair u y) (fee : deedFee y = moveFee x) (hr : r ∈ (onDeed C' Q key g y u).support) (same : Same u v (moveFee x) r.2 r'.2) :
        Coupled (fun w w' => w.2.Bad ∨ w.1 = some w'.1 ∧ Upheld C' key g w.2 ∧ Near D w.2 w'.2 ∧ Grows u w.2 ∧ heldOf w.2 = heldOf u ∧ w.2.front = u.front) 1 0
          (lawWith (onDeed C' Q key g) (passed (k r'.1)) r.2) (lawWith (onMove C' Q key g) (k r'.1) r'.2) := by
      obtain ⟨grows, bad | up'⟩ := kp y u r.1 r.2 trivial up fair hr
      · exact coupled_left _ fun w hw _ => .inl (lawWith_inv stays _ bad w hw)
      have n : Near D r.2 r'.2 := near_after ok.room.2.2.1 near (by rcases x with _ | x <;> simp only [moveFee] <;> (try split_ifs) <;> simp) same
        (fee ▸ (rec' y u r.1 r.2 hr).1)
      exact (ih r'.1 r.2 r'.2 (safe.2 _) up' n).mono (fun w w' e => e.imp_right fun e =>
        ⟨e.1, e.2.1, e.2.2.1, grows_trans grows e.2.2.2.1, e.2.2.2.2.1.trans same.2.1, e.2.2.2.2.2.trans same.2.2.1⟩) le_rfl le_rfl
    rcases x with z | x
    · refine coupled_seq (coupled_supp (hash_step marg z near.state)) ?_
      rintro r r' ⟨⟨e, same⟩, hr, -⟩
      rw [e]; exact next trivial rfl hr same
    · refine coupled_seq (coupled_supp (move_step marg safe.1 near.state)) ?_
      rintro r r' ⟨⟨e, same⟩, hr, -⟩
      have fair : Fair u (.inr (.move x)) := by
        cases x with
        | name y m n => exact (safe.1.2 _ _ _ rfl).elim
        | _ => trivial
      rw [e]; exact next fair rfl hr same

end RobustTables.Blame
