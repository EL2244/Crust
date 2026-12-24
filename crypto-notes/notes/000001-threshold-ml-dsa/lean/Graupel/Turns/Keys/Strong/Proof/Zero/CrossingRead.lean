import Graupel.Turns.Keys.Proof.FormZero.Runs
import Graupel.Turns.Keys.Strong.Proof.Zero.Values
/-! # After key generation, form 0 by turns: an adversary that also reads the commitments behind the picked points -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Sizes Cells Here Conf mem_fixed)
open Graupel.Turns.Crew.Pass (Noted Host)
open Graupel.Tamper (Change)
open Graupel.OneMore.Up (yields_mapM)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Text (lazy_of_fixed leaves_then leaves_via)
open FormZero (gameOf dealt)
open scoped ENNReal

/-! ## A program that keeps a list -/
section
variable {Q V α β σ : Type} {R : Q → Type} (note : (x : Q) → R x → List V) (last : α → List V → Prog Q R β)
/-- The program p, which adds note to a list at each call and ends with last. -/
def keeping : Prog Q R α → List V → Prog Q R β
  | .ret a, l => last a l
  | .draw p k, l => .draw p fun b => keeping (k b) l
  | .ask x k, l => .ask x fun r => keeping (k r) (note x r ++ l)
variable {note last}
theorem val_keeping {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {fin' : β → σ → ℝ≥0∞} (seen : σ → List V)
    (step : ∀ x s, ∀ r ∈ (h x s).support, seen r.2 = note x r.1 ++ seen s) (done : ∀ a s, val h fin' (last a (seen s)) s = fin a s)
    (p s) : val h fin' (keeping note last p (seen s)) s = val h fin p s := by
  induction p generalizing s with
  | ret a => exact (done a s).trans (val_ret ..).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x k ih =>
    refine (val_ask ..).trans (Eq.trans (le_antisymm ?_ ?_) (val_ask ..).symm) <;> refine avg_le_avg fun r m => ?_ <;>
      rw [← step x s r m, ih]
theorem calls_keeping {c : Q → Bool} {k n m : ℕ} (size : List V → ℕ) (grow : ∀ x r l, size (note x r ++ l) ≤ (!c x).toNat + size l)
    (done : ∀ a l, Law.Calls c (last a l) (k * size l)) {p : Prog Q R α} (u : Law.Calls c p n) (v : Law.Calls (!c ·) p m) (l) :
    Law.Calls c (keeping note last p l) (n + k * (m + size l)) := by
  induction p generalizing n m l with
  | ret a => exact Law.calls_mono (done a l) (le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))
  | draw q f ih => exact fun b hb => ih b (u b hb) (v b hb) l
  | ask x f ih =>
    refine ⟨le_add_right u.1, fun r => Law.calls_mono (ih r (u.2 r) (v.2 r) _) ?_⟩
    have a := u.1
    have b : m - (!c x).toNat + size (note x r ++ l) ≤ m + size l := by have := v.1; have := grow x r l; dsimp only at *; omega
    have := Nat.mul_le_mul_left k b
    dsimp only
    omega
theorem sends_keeping {c : Q → Bool} {n : ℕ} (done : ∀ a l, Law.Calls c (last a l) 0) {p : Prog Q R α} (u : Law.Calls c p n) (l) :
    Law.Calls c (keeping note last p l) n := by
  induction p generalizing n l with
  | ret a => exact Law.calls_mono (done a l) n.zero_le
  | draw q f ih => exact fun b hb => ih b (u b hb) l
  | ask x f ih => exact ⟨u.1, fun r => ih r (u.2 r) _⟩
theorem calls_list {c : Q → Bool} {f : α → Prog Q R β} {k : ℕ} (h : ∀ a, Law.Calls c (f a) k) (l : List α) :
    Law.Calls c (l.mapM f) (k * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact calls_le (h a) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by rw [List.length_cons]; ring_nf; omega)
end

/-! ## The adversary that reads the commitments -/
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {o : Origin} {α σ : Type}
/-- A point of the oracle for commitments to w, and a list of such points with their answers. -/
abbrev Spot := Digest × Attempt × Party × Opener
abbrev Answers := List (Spot × Digest × Rounded)
def Spot.oracle (q : Spot) : Graupel.Oracle := .wCommit q.1 q.2.1 q.2.2.1 q.2.2.2
/-- The points that a second online round reads. -/
def spotsAt (w : Log (Crew.scheme F Z)) : Event (Crew.scheme F Z) → List Spot
  | .step c run (.inr (.openers u)) .. => (openedAt F Z w c run).elim [] fun y =>
      (List.finRange 56 ×ˢ List.finRange 128).map fun (a, j) => (y.2.2.1, a, j, (u a j).getD 0)
  | _ => []
def spots (w : Log (Crew.scheme F Z)) : List Spot := w.events.flatMap (spotsAt w)
/-- The event that a move adds to the log. -/
def added' : (x : Move (Crew.scheme F Z)) → x.Reply → List (Event (Crew.scheme F Z))
  | .step i run x, some y => [.step i run x y.1 y.2]
  | _, _ => []
def noted : (x : (Move (Crew.scheme F Z) ⊕ Change) ⊕ o.Choice) → Reply o (Crew.Moves F Z) Change x → List (Event (Crew.scheme F Z))
  | .inl (.inl x), r => added' x r
  | _, _ => []
def asking (pub : Table) (a : α) (l : List (Event (Crew.scheme F Z))) : Prog _ (Reply o (Crew.Moves F Z) Change) (α × Answers) :=
  (a, ·) <$> (spots ⟨pub, l⟩).mapM fun q => (q, ·) <$>
    call (R := Reply o (Crew.Moves F Z) Change) (Sum.inl (Sum.inl (Move.oracle (Sum.inl q.oracle))))
variable (C : Finset Party)
/-- It runs A, keeps the events, and reads these points at the end. -/
def reading (A : Caller F Z o α) : Caller F Z o (α × Answers) := fun i => keeping noted (asking i.1) (A i) (C.toList.map .corrupt)
def isStep : Event (Crew.scheme F Z) → Bool | .step .. => true | _ => false
theorem length_spots (w : Log (Crew.scheme F Z)) : (spots w).length ≤ 7168 * w.events.countP isStep := by
  have all (l : List (Event (Crew.scheme F Z))) : (l.flatMap (spotsAt w)).length ≤ 7168 * l.countP isStep := by
    induction l with
    | nil => exact le_rfl
    | cons e l ih =>
      have one : (spotsAt w e).length ≤ 7168 * (if isStep e then 1 else 0) := by
        unfold spotsAt
        split
        swap; · exact Nat.zero_le _
        next c run _ _ _ => cases openedAt F Z w c run <;> simp [isStep, List.length_product]
      rw [List.flatMap_cons, List.length_append, List.countP_cons]
      omega
  exact all _
theorem bounded_reading {A : Caller F Z o α} {qH M} (h : Bounded o A qH M) : Bounded o (reading C A) (qH + 2 ^ 14 * M) M := fun i => by
  have none : (C.toList.map (Event.corrupt (S := Crew.scheme F Z))).countP isStep = 0 :=
    List.countP_eq_zero.2 fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun
  refine ⟨Law.calls_mono (calls_keeping (k := 7168) (List.countP isStep) ?_ (fun a l => Law.calls_map.2 (Law.calls_mono
    (calls_list (k := 1) (fun _ => Law.calls_map.2 (calls_one _)) _) ?_)) (h i).1 (h i).2 _) (by rw [none]; omega),
    sends_keeping (fun a l => Law.calls_map.2 (Law.calls_mono (calls_list (k := 0)
      (fun _ => Law.calls_map.2 (calls_call _ le_rfl)) _) (by omega))) (h i).2 _⟩
  · rintro (((_ | _ | _ | _) | _) | _) r l <;> try exact Nat.le_add_left ..
    cases r
    exacts [Nat.le_add_left .., (List.countP_cons ..).trans_le (add_comm ..).le]
  · exact (one_mul _).trans_le (length_spots ⟨i.1, l⟩)

/-! ## The games do not see the reading -/
/-- The answers at the table g. -/
def answers (g : (c : Cells) → c.Ans) (w : Log (Crew.scheme F Z)) : Answers := (spots w).map fun q => (q, g (.inl (.inl q.oracle)))
theorem chance_reading (u : σ) (h : Host F Z Crew.Cells.Ans σ) (turn) (last : α → Noted → Conf F Z × σ → Here Bool)
    (last' : α × Answers → Noted → Conf F Z × σ → Here Bool)
    (logs : ∀ x s, Leaves (fun r => r.2.1.log.events = added' x r.1 ++ s.1.log.events) (h x s))
    (ora : ∀ g z s, fixed g (h (.oracle (.inl z)) s) = .pure (g (.inl (.inl z)), s))
    (same : ∀ g a l s, fixed g (last' (a, answers g s.1.log) l s) true = fixed g (last a l s) true) (A) :
    (gameOf F Z o C u h last' turn).chance (reading C A) = (gameOf F Z o C u h last turn).chance A := by
  have at' (g : (c : Cells) → c.Ans) : fixed g (FormZero.Runs.run (dealt F Z C) o C Crew.oracles u h (FormZero.noting F Z Tamper.Release.Opens)
      last' false turn (reading C A)) true = fixed g (FormZero.Runs.run (dealt F Z C) o C Crew.oracles u h
        (FormZero.noting F Z Tamper.Release.Opens) last false turn A) true := by
    have start : Leaves (fun y => y.2.2.log.events = C.toList.map (Event.corrupt (S := Crew.scheme F Z)))
        (((dealt F Z C).opening C).via Crew.oracles) := by
      refine leaves_via ?_ _
      exact leaves_map (dealt F Z C).deal fun _ => rfl
    rw [FormZero.Runs.fixed_run, FormZero.Runs.fixed_run]
    refine le_antisymm ?_ ?_ <;> refine avg_le_avg fun y m => le_of_eq ?_
    swap; symm
    all_goals
      rw [Hop.fixed_run, Hop.fixed_run, reading, ← mem_fixed start g y m]
      refine val_keeping (fun s : Staged (Dealt.Held (Crew.scheme F Z) σ Release.Entry) => s.2.2.1.2.1.log.events)
        (fun x s => mem_fixed ?_ g) (fun a s => ?_) _ (some (), none, (y.2.1, y.2.2, u), [])
      · rcases x with (x | d) | c <;> simp only [Dealt.hosted, staged] <;> split_ifs
        · exact leaves_then (leaves_then (logs x _) fun _ v => v) fun _ v => v
        · rcases x with _ | _ | _ | _ <;> rfl
        exacts [rfl, rfl, fun _ => rfl, rfl]
      · refine (congrArg (val _ _ · s) (bind_pure _).symm).trans (((yields_mapM (ev := (val _ _ · s))
          (w := fun q : Spot => (q, g (.inl (.inl q.oracle)))) (fun q => Yields.map _ fun k => ?_) _).map _ pure).trans
          ((val_ret ..).trans ?_))
        · refine (val_ask ..).trans ?_
          rw [Dealt.hosted, staged_live (.inr rfl), Dealt.kept, fixed_map, fixed_map, ora, PMF.pure_map, PMF.pure_map]
          exact avg_pure ..
        · simp only [FormZero.Runs.closing, fixed_ended, worth]
          exact if_congr Iff.rfl (same g a _ _) rfl
  refine (FormZero.Runs.chance_gameOf ..).trans (Eq.trans ?_ (FormZero.Runs.chance_gameOf ..).symm)
  exact congrArg ENNReal.toReal (le_antisymm (lazy_of_fixed _ fun g => (at' g).le) (lazy_of_fixed _ fun g => (at' g).ge))
end Graupel.Turns.Keys.Strong.Zero
