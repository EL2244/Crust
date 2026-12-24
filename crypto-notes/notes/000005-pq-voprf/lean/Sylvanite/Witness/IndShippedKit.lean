import Sylvanite.Spec.Ind.Shipped
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Machine
import Sylvanite.Proof.Math.Ind.HolderStops
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! Scripts for the games of Spec/Ind/Shipped.lean, and pairs of scripts that no simulator tells apart. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped.Weak
open Final hiding Bytes
open Final.Model Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {X D Leak : Type} {g : Config}

inductive Move | step (n : ℕ) (i : In) | tell (n : ℕ) (c : U64) (x : alloc.vec.Vec V) | ask (x : Ask)

def Move.run : Move → M.Adv Wire Wire.Ans Shown
  | .step n i => call (RG := Wire.Ans) (.step n i)
  | .tell n c x => (fun _ => unmade) <$> call (RG := Wire.Ans) (.tell n c x)
  | .ask x => (fun _ => unmade) <$> call (RG := Wire.Ans) (.ask x)

/-- Makes the moves in turn and returns the last answer. -/
def script : List Move → Shown → M.Adv Wire Wire.Ans Shown
  | [], y => pure y
  | m :: ms, _ => m.run >>= script ms

theorem script_append (a c : List Move) (y) : script (M := M) (a ++ c) y = script a y >>= script c := by
  induction a generalizing y with
  | nil => simp [script]
  | cons m a ih => simp only [List.cons_append, script, bind_assoc]; exact congrArg _ (funext ih)

/-- Clients whose steps are functions. -/
structure Plain (X : Type) where
  init : X
  move : Move → X → Shown × X

def Plain.run (P : Plain X) : List Move → Shown × X → Shown × X
  | [], x => x
  | m :: ms, x => P.run ms (P.move m x.2)
def Plain.last (P : Plain X) (ms : List Move) : Shown := (P.run ms (unmade, P.init)).1

variable (M D Leak) in
/-- Two scripts that these clients tell apart, and no simulator of the ideal client does. -/
def Unrealised (P : Plain X) (g : Config) : Prop := ∃ a c : List Move, P.last a ≠ P.last c ∧
  ∀ shows (one : D) (Y : Keeper M D Leak),
    Ideal.play shows one Y g (script a unmade) = Ideal.play shows one Y g (script c unmade)

def weight : In → ℕ | .on _ (.Finalize ..) _ => 1 | _ => 0
def jobNo : Call → Option U64 | .Blind c .. | .Finalize c .. | .Cancel c => some c | _ => none

/-- Inputs that open, close or call an object other than 0 and do not name job 0. `Here` holds of those that open or call
object 0 and name no job but 0. -/
def Aside : In → Prop
  | .open v | .close v => v ≠ 0
  | .on v c _ => v ≠ 0 ∧ ∀ j ∈ jobNo c, j.val ≠ 0
  | _ => False
def Here : In → Prop
  | .open v => v = 0
  | .on v c _ => v = 0 ∧ ∀ j ∈ jobNo c, j.val = 0
  | _ => False

/-- Alike for object 0 and job 0, with room for `k` and `k'` more failures. -/
structure Pair (k k' : ℕ) (x x' : Ideal g) : Prop where
  link : x.link 0 = x'.link 0
  job : x.job 0 = x'.job 0
  lens : ((x.inputs 0).getD []).map List.length = ((x'.inputs 0).getD []).map List.length
  period : x.period = x'.period
  left : x.count.val + k < g.limit.val
  right : x'.count.val + k' < g.limit.val

def aged (x : Ideal g) (k : Link) (e : Host) : Link :=
  if e.read && decide (k.era < x.period) then { k with era := x.period, due := 0 } else k
def up (e : Host) (o : Bool) : ℕ := (e.first.wrote && !(e.first.saved && o && e.second.wrote)).toNat
theorem up_le (e o) : up e o ≤ 1 := Bool.toNat_le _

theorem act_sent {x : Ideal g} {v k e o c y n r t} (j : x.job c.val = .sent v r t) (u : x.count.val < g.limit.val)
    (d : (aged x k e).due < g.burst.val) (z : e.read = true) : x.act v k e true o (.Finalize c y n) = { x with
      link := update x.link v (some (some { aged x k e with due := (aged x k e).due + up e o }))
      job := update x.job c.val (if !e.first.saved then .sent v r t else if o then .got r t () else .over)
      count := ⟨x.count + up e o, by have := up_le e o; omega⟩ } := by
  simp only [Ideal.act]
  split
  · rename_i q _; rw [j] at q; cases q; rw [if_neg (by simp)]; rfl
  · rename_i q; exact (q _ _ _ j (by simpa [u, aged, z] using d)).elim

theorem act_other {x : Ideal g} {v k e o c y n w r t} (j : x.job c.val = .sent w r t) (u : x.count.val < g.limit.val)
    (d : (aged x k e).due < g.burst.val) (z : e.read = true) (h : w ≠ v) : x.act v k e true o (.Finalize c y n) = x := by
  simp only [Ideal.act]
  split
  · rename_i q _; rw [j] at q; cases q; rw [if_pos h]
  · rename_i q; exact (q _ _ _ j (by simpa [u, aged, z] using d)).elim

theorem act_stays {x : Ideal g} {v k e a o c y n} (h : ¬ ((∃ w r t, x.job c.val = .sent w r t) ∧ a = true ∧ e.read = true ∧
    x.count.val < g.limit.val ∧ (aged x k e).due < g.burst.val)) :
    x.act v k e a o (.Finalize c y n) = { x with link := update x.link v (some (some (aged x k e))) } := by
  simp only [Ideal.act]
  split
  · rename_i q p; exact (h ⟨⟨_, _, _, q⟩, by simpa [aged, and_assoc] using p⟩).elim
  · simp [aged]

theorem act_aside (x : Ideal g) {v} (k e a o) {c} (hv : v ≠ 0) (hc : ∀ j ∈ jobNo c, j.val ≠ 0) (f : x.job 0 = .fresh) :
    let y := x.act v k e a o c
    y.link 0 = x.link 0 ∧ y.job 0 = .fresh ∧ y.inputs = x.inputs ∧ y.period = x.period ∧
      y.count.val ≤ x.count.val + weight (.on v c e) := by
  cases c <;> simp only [jobNo, Option.mem_def, Option.some.injEq, forall_eq'] at hc <;> simp only [Ideal.act, weight]
  · simp [f]
  · simp [f]
  · simp [f, hv.symm, hc.symm]
  · split
    · split
      · simp [f]
      · simp [f, hv.symm, hc.symm, Bool.toNat_le]
    · simp [f, hv.symm, hc.symm]
  · simp [f, hv.symm, hc.symm]

theorem act_here {n} {x x' : Ideal g} (k e a o) {c} (hc : ∀ j ∈ jobNo c, j.val = 0) (h : Pair (weight (.on 0 c e) + n) (weight (.on 0 c e) + n) x x') :
    x.see k c = x'.see k c ∧ (Barred x.job 0 c ↔ Barred x'.job 0 c) ∧ Pair n n (x.act 0 k e a o c) (x'.act 0 k e a o c) := by
  obtain ⟨l, j, s, p, r, r'⟩ := h
  have u : x.count.val < g.limit.val := by omega
  have u' : x'.count.val < g.limit.val := by omega
  cases c <;> simp only [jobNo, Option.mem_def, Option.some.injEq, forall_eq'] at hc <;>
    simp only [weight, zero_add] at r r'
  · exact ⟨rfl, .rfl, l, j, s, p, r, r'⟩
  · exact ⟨rfl, .rfl, l, j, s, p, r, r'⟩
  · refine ⟨by simp [Ideal.see, hc, s, p, u, u'], by simp [Barred, hc, j], ?_⟩
    constructor <;> simp [Ideal.act, hc, j, s, p, r, r']
  · refine ⟨by simp [Ideal.see, p, u, u'], .rfl, ?_⟩
    rename_i c y m
    have g' : aged x' k e = aged x k e := by simp [aged, p]
    have jc : x'.job c.val = x.job c.val := by rw [hc, j]
    by_cases q : (∃ w r t, x.job c.val = .sent w r t) ∧ a = true ∧ e.read = true ∧ x.count.val < g.limit.val ∧ (aged x k e).due < g.burst.val
    · obtain ⟨⟨w, r₁, t, q⟩, rfl, z, -, d⟩ := q
      by_cases hw : w = 0
      · subst hw
        rw [act_sent q u d z, act_sent (jc.trans q) u' (g' ▸ d) z]
        have := up_le e o
        exact ⟨by simp [g'], by simp [hc], s, p, by dsimp only; omega, by dsimp only; omega⟩
      · rw [act_other q u d z hw, act_other (jc.trans q) u' (g' ▸ d) z hw]
        exact ⟨l, j, s, p, by omega, by omega⟩
    · rw [act_stays q, act_stays (by rw [jc, g']; simpa [u, u'] using q)]
      exact ⟨by simp [g'], j, s, p, by dsimp only; omega, by dsimp only; omega⟩
  · refine ⟨rfl, .rfl, ?_⟩
    constructor <;> simp [Ideal.act, hc, j, s, p, r, r']

variable {shows : Bool} {one : D} {Y : Keeper M D Leak}

theorem aside {ms : List In} (o : ∀ i ∈ ms, Aside i) {k n y} {d : ℕ → Ideal g} {z s}
    (h : Pair k ((ms.map weight).sum + n) (d 0) (d 1)) (f : (d 1).job 0 = .fresh) :
    Holder.All (fun w => Pair k n (w.2.1 0) (w.2.1 1))
      (wrap (Ideal.world shows one Y) (script (ms.map (.step 1)) y) (d, z, s)) := by
  induction ms generalizing y d z s with
  | nil => exact Holder.All.pure (by simpa using h)
  | cons i ms ih =>
    have a := o i (by simp)
    have go : ∀ {x : Ideal g} y z s, x.link 0 = (d 1).link 0 → x.job 0 = .fresh → x.inputs = (d 1).inputs →
        x.period = (d 1).period → x.count.val ≤ (d 1).count.val + weight i → Holder.All (fun w => Pair k n (w.2.1 0) (w.2.1 1))
          (wrap (Ideal.world shows one Y) (script (ms.map (.step 1)) y) (update d 1 x, z, s)) := fun y z s l j u p c =>
      ih (fun i m => o i (by simp [m])) ⟨by simp [l, h.link], by simp [j, h.job, f], by simp [u, h.lens], by simp [p, h.period],
        by simpa using h.left, by have := h.right; simp at this ⊢; omega⟩ (by simpa using j)
    have same y := update_eq_self 1 d ▸ go y z s rfl f rfl rfl (by omega)
    simp only [List.map_cons, script, Move.run, wrap_bind]
    erw [wrap_call]
    cases i <;> simp only [Aside] at a <;> simp only [Ideal.world]
    · split
      · rw [pure_bind]; exact go _ _ _ (by simp [a.symm]) f rfl rfl (by simp)
      · rw [pure_bind]; exact same _
    · split
      · rw [pure_bind]; exact same _
      · rw [pure_bind]; exact go _ _ _ (by simp [a.symm]) (by simp [f, Stage.close]) rfl rfl (by simp)
    · split
      · rw [pure_bind]; exact same _
      · split
        · rw [pure_bind]; exact same _
        · rw [bind_map_left]
          refine Bis.bind (Bis.refl _) fun _ _ e => e ▸ ?_
          obtain ⟨l, j, u, p, c⟩ := act_aside (d 1) _ _ _ _ a.1 a.2 f
          exact go _ _ _ l j u p c

theorem here {ms : List In} (o : ∀ i ∈ ms, Here i) {n n' y} {d d' : ℕ → Ideal g} {z s}
    (h : Pair (ms.map weight).sum (ms.map weight).sum (d n) (d' n')) :
    Bis (fun a a' => a.1 = a'.1) (wrap (Ideal.world shows one Y) (script (ms.map (.step n)) y) (d, z, s))
      (wrap (Ideal.world shows one Y) (script (ms.map (.step n')) y) (d', z, s)) := by
  induction ms generalizing y d d' z s with
  | nil => exact Bis.pure rfl
  | cons i ms ih =>
    have a := o i (by simp)
    have t : ∀ i ∈ ms, Here i := fun i m => o i (by simp [m])
    have low : Pair (ms.map weight).sum (ms.map weight).sum (d n) (d' n') :=
      { h with left := by have := h.left; simp at this ⊢; omega, right := by have := h.right; simp at this ⊢; omega }
    simp only [List.map_cons, script, Move.run, wrap_bind]
    erw [wrap_call, wrap_call]
    cases i <;> simp only [Here] at a <;> simp only [Ideal.world]
    · subst a; rw [← h.link]
      split
      · rw [pure_bind, pure_bind]
        exact ih t (by rw [update_self, update_self]; exact { low with link := by simp [h.period] })
      · rw [pure_bind, pure_bind]; exact ih t low
    · obtain ⟨rfl, a⟩ := a
      rw [← h.link]
      split
      · rw [pure_bind, pure_bind]; exact ih t low
      · rename_i c e _ k _
        have x a' o := act_here (n := (ms.map weight).sum) k e a' o a (by simpa using h)
        rw [← (x true true).1]
        by_cases b : Barred (d n).job 0 c
        · rw [if_pos b, if_pos ((x true true).2.1.1 b), pure_bind, pure_bind]; exact ih t low
        · rw [if_neg b, if_neg fun c => b ((x true true).2.1.2 c), bind_map_left, bind_map_left]
          refine Bis.bind (Bis.refl _) fun _ _ e => e ▸ ih t ?_
          rw [update_self, update_self]; exact (x _ _).2.2

/-- The list is published; clients 0 and 1 get inputs for job 0, and client 1 for jobs 8 and 9; client 1 has a history on
other objects; then object 0 is opened at one of them. -/
structure Attack where
  (list x y : alloc.vec.Vec V)
  (history probe : List In)

def Attack.moves (a : Attack) (n : ℕ) : List Move :=
  [.ask (.publish a.list), .tell 0 0#u64 a.x, .tell 1 0#u64 a.y, .tell 1 8#u64 a.y, .tell 1 9#u64 a.y] ++
    (a.history.map (.step 1) ++ a.probe.map (.step n))

theorem Attack.unrealised {P : Plain X} (a : Attack) (h : ∀ i ∈ a.history, Aside i) (p : ∀ i ∈ a.probe, Here i)
    (l : a.x.val.map (·.length) = a.y.val.map (·.length))
    (r : (a.history.map weight).sum + (a.probe.map weight).sum < g.limit.val)
    (ne : P.last (a.moves 0) ≠ P.last (a.moves 1)) : Unrealised M D Leak P g := by
  refine ⟨_, _, ne, fun shows one Y => ?_⟩
  simp only [Ideal.play, moves, List.cons_append, List.nil_append, script, Move.run, wrap_bind, wrap_map, script_append]
  simp only [Model.wrap_call, Ideal.world, map_bind, bind_map_left, pure_bind, map_pure]
  refine congrArg _ (funext fun o => ?_)
  refine (Bis.bind (aside (k := (a.probe.map weight).sum) (n := (a.probe.map weight).sum) h ?_ ?_) fun w _ e =>
    e.1 ▸ (here p e.2).map fun _ _ e => e).eq
  · constructor <;> simp [b, Impl.bytesV, Function.comp_def] at l ⊢ <;> first | exact l | omega
  · simp

end Sylvanite.Ind.Shipped.Weak
