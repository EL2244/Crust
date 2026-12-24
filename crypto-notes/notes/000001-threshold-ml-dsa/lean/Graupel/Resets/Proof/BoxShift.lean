import Graupel.Adaptive.Whole.Proof.BoxGate
import Graupel.Resets.Proof.Boxes
/-! # The gate with known parts of keys: the bound

The caller of these games is run as a caller of the games with no known part. On each view, the value of the least other
honest signer takes up the known part of a key. -/
noncomputable section
namespace Graupel.Resets.Shifted
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Gate (Edge edgeOf keyOf reads reads_eq tabReal endR xor_twice edge_inj box_whole mean_pair)
open Graupel.Falls.Wide (lead)
open scoped ENNReal

/-- A call, answered by one call of the games with no known part. -/
def route : (x : Call) → Prog Gate.Call Gate.Call.Reply x.Reply
  | .ask d i κ a => call (Gate.Call.ask d i κ a)
  | .send d i H δ I r => (fun y => (y.1, Wide.shifted H δ i y.2)) <$> call (Gate.Call.send d i H I r)
  | .free d i a o => call (Gate.Call.free d i a o)
def wrap (B : Caller Call.Reply) : Caller Gate.Call.Reply := fun _ => (B ()).via route

theorem late_eq (B : Caller Call.Reply) : Gate.late.chance (wrap B) = late.chance B := by
  have e {Z : Type} {V : Z → Type} (cell : Gate.Cell → Prog Z V Opener) :
      (fun x s => (route x).serve (Gate.lateHost cell) s) = lateHost cell := by
    funext x s
    cases x <;> simp only [route, serve_map, serve_call] <;> rfl
  rw [Gate.late, late, Hop.box, Hop.box, chance_on, chance_on]
  simp only [play, wrap, serve_via, e]

/-! ## Uniform tables -/
theorem mean_flip {A : Type} [Fintype A] [Nonempty A] {f : A → A} (h : Involutive f) (F : A → ℝ≥0∞) :
    mean (unif A) F = mean (unif A) fun a => F (f a) := by
  have e := congrArg (mean · F) (Reprogram.unif_equiv h.toPerm PMF.pure)
  simp only [mean_bind, mean_pure] at e
  exact e.symm
theorem mean_mix {A : Type} [Fintype A] [Nonempty A] (mix : A → A → A) (h : ∀ a b, mix (mix a b) (mix b a) = a) (F : A → ℝ≥0∞) :
    mean (unif A) F = mean (unif A) fun a => mean (unif A) fun b => F (mix a b) := by
  have e := mean_flip (A := A × A) (f := fun y => (mix y.1 y.2, mix y.2 y.1)) (fun y => Prod.ext (h ..) (h ..)) fun y => F y.1
  rw [mean_pair, mean_pair] at e
  simpa only [mean_const] using e

/-- The signers and known parts named for each view. -/
abbrev Seen := Digest → Option (Finset Party × (Party → Key))
/-- The table a on the views that c marks, and b on the others. -/
def mix (c : Digest → Prop) (a b : Edge → Key) (e : Edge) : Key := if c e.2.1 then a e else b e
/-- The known part of each key is added to the value of the least other signer. -/
def move (seen : Seen) (g : Edge → Key) (e : Edge) : Key := match seen e.2.1 with
  | none => g e
  | some y => if e = edgeOf e.2.1 e.2.2 (lead (y.1.erase e.2.2)) then xor (g e) (y.2 e.2.2) else g e
theorem move_inv (seen : Seen) : Involutive (move seen) := fun g => funext fun e => by
  unfold move
  cases seen e.2.1 with
  | none => rfl
  | some y => simp only; split_ifs; exacts [xor_twice .., rfl]
theorem move_congr {seen seen' : Seen} {g g' e} (h : seen e.2.1 = seen' e.2.1) (h' : g e = g' e) : move seen g e = move seen' g' e := by
  unfold move; rw [h, h']
/-- For all values on the views named so far, the left side lies below the right side at the moved table. -/
def Under (seen : Seen) (L R : (Edge → Key) → ℝ≥0∞) : Prop := ∀ a, mean (unif (Edge → Key)) (fun g => L (mix (fun d => (seen d).isSome) a g)) ≤
  mean (unif (Edge → Key)) fun g => R (move seen (mix (fun d => (seen d).isSome) a g))
theorem Under.name {seen : Seen} {d y L R} (n : seen d = none) (h : Under (update seen d (some y)) L R) : Under seen L R := fun a => by
  have sw (a b) : mix (· = d) (mix (· = d) a b) (mix (· = d) b a) = a := funext fun e => by unfold mix; split_ifs <;> rfl
  rw [mean_mix _ sw, mean_mix _ sw fun g => R _, mean_flip (move_inv (update seen d (some y))) fun b => mean _ fun g => R _]
  refine mean_mono _ fun b _ => ?_
  have one (g) : mix (fun d => (seen d).isSome) a (mix (· = d) b g) =
      mix (fun d' => (update seen d (some y) d').isSome) (mix (· = d) b a) g := funext fun e => by
    by_cases c : e.2.1 = d
    · simp [mix, c, n]
    · simp [mix, c]
  have two (g) : move seen (mix (fun d => (seen d).isSome) a (mix (· = d) (move (update seen d (some y)) b) g)) =
      move (update seen d (some y)) (mix (fun d' => (update seen d (some y) d').isSome) (mix (· = d) b a) g) := funext fun e => by
    by_cases c : e.2.1 = d
    · simp [move, mix, c, n]
    · exact move_congr (update_of_ne c ..).symm (by simp [mix, c])
  simp only [one, two]
  exact h _

theorem lead_mem {H : Finset Party} (h : H.Nonempty) : lead H ∈ H := by
  obtain ⟨a, e⟩ := min_of_nonempty h
  rw [lead, e]; exact mem_of_min e
section
variable {seen : Seen} {d : Digest} {H : Finset Party} {δ : Party → Key} (g : Edge → Key) (c : seen d = some (H, δ))
include c
theorem move_at (i j : Party) : move seen g (edgeOf d i j) =
    if j = lead (H.erase i) then xor (g (edgeOf d i j)) (δ i) else g (edgeOf d i j) := by
  have e : edgeOf d i j = edgeOf d i (lead (H.erase i)) ↔ j = lead (H.erase i) := ⟨fun h => (edge_inj h).2.2, fun h => congrArg _ h⟩
  unfold move
  rw [show seen (edgeOf d i j).2.1 = some (H, δ) from c]
  exact if_congr e rfl rfl
theorem key_move {i : Party} (n : (H.erase i).Nonempty) : keyOf (move seen g) d i H = xor (keyOf g d i H) (δ i) := by
  rw [← Gate.keyOf_shift (lead_mem n)]
  refine Gate.total_congr fun j _ => congrArg some ?_
  rw [move_at g c]
  split_ifs with e
  · rw [e, update_self]
  · rw [update_of_ne fun h => e (edge_inj h).2.2]
theorem values_move (i : Party) (l : List Party) :
    Wide.shifted H δ i (reads (move seen g) (fun j => edgeOf d j i) l) = reads g (fun j => edgeOf d j i) l := by
  funext k
  simp only [Wide.shifted, reads_eq, move_at g c]
  split_ifs <;> simp [xor_twice]
end

/-! ## The real games on fixed tables -/
variable (G : Point → Opener)
/-- The reply on fixed tables. -/
def reply (g : Edge → Key) : (x : Call) → x.Reply
  | .ask d i κ a => G (d, i, κ, a)
  | .send d i H δ I r => (fun a => if a ∈ I then some (xor (r a) (G (d, i, xor (keyOf g d i H) (δ i), a))) else none,
      reads g (fun j => edgeOf d j i) (H.erase i).sort)
  | .free .. => ()
theorem noDraw_answer {Z : Type} {V : Z → Type} {value : Edge → Prog Z V Key} {mask : Point → Prog Z V Opener}
    (h : ∀ e, NoDraw (value e)) (h' : ∀ z, NoDraw (mask z)) (x) : NoDraw (answer value mask x) := by
  cases x with
  | ask => exact h' _
  | free => trivial
  | send =>
    refine noDraw_bind (noDraw_each fun _ => ?_) fun _ => noDraw_bind (noDraw_each fun _ => ?_) fun _ =>
      noDraw_map _ (noDraw_each fun _ => ?_) <;> split_ifs <;> first | exact noDraw_map _ (h _) | exact noDraw_map _ (h' _) | trivial
theorem answer_at (g : Edge → Key) (x) : Hop.eval (tabReal (G, g))
    (answer (fun e => call (R := Cell.Ans) (Sum.inl e)) (fun z => call (R := Cell.Ans) (Sum.inr z)) x) = reply G g x := by
  cases x with
  | send d i H δ I r =>
    have t1 (z) : tabReal (G, g) (.inr z) = G z := rfl
    have t2 (z) : tabReal (G, g) (.inl z) = g z := rfl
    simp only [answer, eval_bind, eval_each, eval_pure, apply_ite (Hop.eval _), eval_map, eval_call, reply, reads_eq, mem_sort, t1, t2,
      keyOf, Gate.total]
  | _ => rfl
def endL (b : Bool) (s : Record) : ℝ≥0∞ := ind (b ∧ ¬ s.gate.bad ∧ ¬ s.bad)
theorem after_bad {s : Record} (h : s.bad) (x) : (s.after x).bad := by cases x <;> simp [Record.after, h]
/-- The values of a run in the two real games. -/
def left (g : Edge → Key) : Prog Call Call.Reply Bool → Record → ℝ≥0∞ := val (fun x s => .pure (reply G g x, s.after x)) endL
def right (g : Edge → Key) (p : Prog Call Call.Reply Bool) : Gate.Record → ℝ≥0∞ :=
  val (fun x s => .pure (Gate.realAt G g x s)) endR (p.via route)
theorem left_ask (g x k s) : left G g (.ask x k) s = left G g (k (reply G g x)) (s.after x) := (val_ask ..).trans (avg_pure ..)
theorem gate_ask (g x) (k : _ → Prog Gate.Call Gate.Call.Reply Bool) (s) : val (fun x s => .pure (Gate.realAt G g x s)) endR (.ask x k) s =
    val (fun x s => .pure (Gate.realAt G g x s)) endR (k (Gate.realAt G g x s).1) (Gate.realAt G g x s).2 := (val_ask ..).trans (avg_pure ..)
theorem right_ask (g d i κ a k s) : right G g (.ask (.ask d i κ a) k) s = right G g (k (G (d, i, κ, a))) s :=
  gate_ask G g (.ask d i κ a) (fun r => (k r).via route) s
theorem right_free (g d i a o k s) : right G g (.ask (.free d i a o) k) s = right G g (k ()) (s.release d i a o) :=
  gate_ask G g (.free d i a o) (fun r => (k r).via route) s
theorem right_send {seen : Seen} {d i H δ} (c : seen d = some (H, δ)) (n : (H.erase i).Nonempty) (g I r k) (s : Record) :
    right G (move seen g) (.ask (.send d i H δ I r) k) s.gate =
      right G (move seen g) (k (reply G g (.send d i H δ I r))) (s.after (.send d i H δ I r)).gate := by
  have e := gate_ask G (move seen g) (.send d i H I r) (fun y => (k (y.1, Wide.shifted H δ i y.2)).via route) s.gate
  simp only [Gate.realAt, key_move g c n, values_move g c] at e
  exact e
theorem lost (g : Edge → Key) (p : Prog Call Call.Reply Bool) (s : Record) (h : s.bad) : left G g p s = 0 := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans (ind_neg fun c => c.2.2 h)
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s h)).trans (avg_const ..))
  | ask x k ih => rw [left_ask]; exact ih _ _ (after_bad h x)
theorem under_run (p : Prog Call Call.Reply Bool) : ∀ s : Record, Under s.seen (left G · p s) (right G · p s.gate) := by
  induction p with
  | ret a =>
    intro s a
    simp only [left, right, Prog.via, val_ret, mean_const]
    exact ind_mono fun c => ⟨c.1, c.2.1⟩
  | draw q k ih =>
    intro s a
    simp only [left, right, Prog.via, val_draw, Common.avg_eq_mean]
    rw [mean_comm, mean_comm (unif _)]
    exact mean_mono _ fun b _ => ih b s a
  | ask x k ih =>
    intro s
    cases x with
    | ask d i κ a => simp only [left_ask, right_ask]; exact ih _ s
    | free d i a o => simp only [left_ask, right_free]; exact ih () (s.after (.free d i a o))
    | send d i H δ I r =>
      by_cases bad : (s.after (.send d i H δ I r)).bad
      · intro a
        simp only [left_ask, lost G _ _ _ bad, mean_const, zero_le]
      have fine : (H.erase i).Nonempty ∧ ∀ y ∈ s.seen d, y = (H, δ) := by
        simp only [Record.after, Bool.or_eq_true, decide_eq_true_eq, not_or, not_exists, not_and, not_not] at bad
        exact ⟨nonempty_iff_ne_empty.2 bad.2.2.1, bad.2.2.2⟩
      have c : update s.seen d (some (H, δ)) d = some (H, δ) := update_self ..
      have next : Under (update s.seen d (some (H, δ))) (left G · (.ask (.send d i H δ I r) k) s)
          (right G · (.ask (.send d i H δ I r) k) s.gate) := fun a => by
        have m (g i j) : mix (fun d' => (update s.seen d (some (H, δ)) d').isSome) a g (edgeOf d i j) = a (edgeOf d i j) :=
          if_pos (show (update s.seen d (some (H, δ)) d).isSome = true by rw [c]; rfl)
        have same (g) : reply G (mix (fun d' => (update s.seen d (some (H, δ)) d').isSome) a g) (.send d i H δ I r) =
            reply G a (.send d i H δ I r) := by simp only [reply, reads_eq, keyOf, Gate.total, m]
        simp only [left_ask, right_send G c fine.1, same]
        exact ih _ (s.after (.send d i H δ I r)) a
      cases o : s.seen d with
      | none => exact .name o next
      | some y => rwa [update_eq_self_iff.2 (by rw [o, fine.2 y o])] at next
theorem tabled_eq (ok : Record → Prop) (B : Caller Call.Reply) : (tabled ok).chance B =
    (mean (unif (Point → Opener)) fun G => mean (unif (Edge → Key)) fun g =>
      val (fun x s => .pure (reply G g x, s.after x)) (fun (b : Bool) s => ind (b ∧ ok s)) (B ()) .start).toReal := by
  rw [tabled, box_whole (fun | .inl _ | .inr _ => rfl) tabReal, mean_pair]
  refine congrArg _ (congrArg _ (funext fun G => congrArg _ (funext fun g => congrArg (val · _ _ _) (funext fun x => funext fun s => ?_))))
  rw [fixed_eval, eval_map, answer_at]
  refine noDraw_map _ (noDraw_answer (fun _ => ?_) (fun _ => ?_) x) <;> exact noDraw_call _
theorem real_le (B : Caller Call.Reply) : real.chance B ≤ Gate.real.chance (wrap B) := by
  rw [real, tabled_eq, Gate.real, box_whole (fun | .inl _ | .inr _ => rfl) tabReal, mean_pair]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  refine mean_mono _ fun G _ => ?_
  simp only [Gate.real_at]
  have u := under_run G (B ()) .start 0
  have m (g) : mix (fun d => (Record.start.seen d).isSome) 0 g = g := funext fun e => if_neg nofun
  simp only [m] at u
  exact u

theorem bound : Bound := fun B n m a b => by
  have ask : Law.Calls Gate.Call.isAsk (wrap B ()) (1 * n) :=
    calls_via a fun | .ask .. => ⟨le_rfl, fun _ => trivial⟩ | .send .. | .free .. => ⟨le_rfl, fun _ => trivial⟩
  have send : Law.Calls Gate.Call.isSend (wrap B ()) (1 * m) :=
    calls_via b fun | .send .. => ⟨le_rfl, fun _ => trivial⟩ | .ask .. | .free .. => ⟨le_rfl, fun _ => trivial⟩
  rw [one_mul] at ask send
  exact (real_le B).trans (late_eq B ▸ Gate.bound (wrap B) n m ask send)
end Graupel.Resets.Shifted
