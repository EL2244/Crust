import Ogive.Proof.Pairs.DeadSame
import Ogive.Proof.Pairs.DeadLaw
/-! # Live places keep the rest of a reply uniform -/
noncomputable section
namespace Ogive.Pairs.Sym.Flat
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β : Type} {K : Host slots Γ}
variable (A : Mat) (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w : ℕ)
theorem ex_congr {p : Code slots Γ α} {t ℓ T} {F F' : Gain slots Γ α} (h : ∀ a t ℓ T, F a t ℓ T = F' a t ℓ T) : ex K p t ℓ T F = ex K p t ℓ T F' :=
  congrArg _ (funext fun a => funext fun t => funext fun ℓ => funext fun T => h a t ℓ T)
def _root_.Ogive.Pairs.Sym.Run.live (r : Run) (y : Place) (m : ℕ) (flag : Bool) (pad : ZMod 2 × Key) (key : Key) (z : Vec 5 ℤ) (q : Option Key × Slot × Option Hash) : Run :=
  let sent : Bool := w = 0 ∨ r.used < w; let full : Bool := 0 < w ∧ sent ∧ flag
  { r with
    used := if full then r.used + 1 else r.used, out := put r.out m r.used sent full flag pad key (pack20 (partOf p z) + q.2.1)
    c := { r.c with ch := q.2.2.getD r.c.ch, kept := update r.c.kept y.1 (some ⟨q.1.getD 0, flag, sent, y.2.1, y.2.2⟩) }
    node := if q.2.2.isSome then none else some (.root r.c.ch y.1), sym := update r.sym y.1 (if q.1.isSome then none else some (.inl r.c.ch)) }
theorem alive_cons (live : List Bool) (y : Place) (l : List Place) (m : ℕ) (r : Run) (o : Bodies) :
    alive A rest pid S p x w live (y :: l) m { r with out := o } =
    check (r.node = none ∧ y.1 < 64) >>= fun _ => run (H (.body r.c.ch (S p) x)) >>= fun pad => via pid S p x (.key r.c.d y.1 (live.getD y.1 false)) >>= fun key =>
    (if live.getD y.1 false then response S y.2.1 y.2.2.c else pure 0) >>= fun z =>
    (if live.getD y.1 false then passed A rest pid S p x r.c y (0 < w ∧ decide (w = 0 ∨ r.used < w) ∧ live.getD y.1 false) else
      (fun ch => (none, 0, some ch)) <$> run (H (.chain r.c.ch false 0))) >>= fun q =>
    alive A rest pid S p x w live l (m + 1) (Run.live p w { r with out := o } y m (live.getD y.1 false) pad key z q) := by
  rw [alive]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  generalize live.getD y.1 false = flag
  cases flag <;> simp only [Bool.false_eq_true, if_false, if_true, pure_bind, Run.live]
/-- The bodies from m on and before n, where fill stands, and the slots from used on. -/
abbrev ahead (w m n : ℕ) (e : Fin 64) : Prop := w ≠ 0 ∧ m ≤ e.val ∧ e.val < n
abbrev spare (w used : ℕ) (e : Fin 8) : Prop := used ≤ e.val ∧ e.val < w
theorem spare_step {w used : ℕ} {flag : Bool} (e : Fin 8) : let full : Bool := 0 < w ∧ decide (w = 0 ∨ used < w) ∧ flag
    (spare w (if full then used + 1 else used) e ∨ full ∧ e.val = used) ↔ spare w used e := by
  intro full
  by_cases c : full
  · have : used < w := by simp only [full, decide_eq_true_eq] at c; omega
    simp only [spare, c, if_true, true_and]; omega
  · simp only [spare, c, Bool.false_eq_true, if_false, false_and, or_false]
def _root_.Ogive.Pairs.Sym.Run.mixed (r : Run) (w m n : ℕ) (v : Bodies) : Run := { r with out := mix (ahead w m n) (spare w r.used) v r.out }
theorem _root_.Ogive.Pairs.Sym.Run.mixed_node (r : Run) (w m n v) : (r.mixed w m n v).node = r.node := rfl
theorem _root_.Ogive.Pairs.Sym.Run.mixed_c (r : Run) (w m n v) : (r.mixed w m n v).c = r.c := rfl
theorem _root_.Ogive.Pairs.Sym.Run.mixed_used (r : Run) (w m n v) : (r.mixed w m n v).used = r.used := rfl
theorem alive_law (live : List Bool) (n : ℕ) (l : List Place) (F : Gain slots Γ Run) : ∀ m (r : Run) t ℓ T, m + l.length ≤ n →
    (mean (unif Bodies) fun v => ex K (alive A rest pid S p x w live l m (r.mixed w m n v)) t ℓ T F) =
    mean (unif Bodies) fun v => ex K (alive A rest pid S p x w live l m (r.mixed w m n v)) t ℓ T fun r₁ t ℓ T =>
      mean (unif Bodies) fun u => F (r₁.mixed w (m + l.length) n u) t ℓ T := by
  induction l with
  | nil =>
    intro m r t ℓ T _
    simp only [alive, ex_pure, Run.mixed, List.length_nil, add_zero]
    rw [mean_merge fun b => F { r with out := b } t ℓ T]
    simp only [or_self]
  | cons y l ih =>
    intro m r t ℓ T hm
    have e (v) : alive A rest pid S p x w live (y :: l) m (r.mixed w m n v) = _ := alive_cons A rest pid S p x w live y l m r _
    simp only [e, ex_bind, ex_comm]
    refine ex_congr fun _ t ℓ T => ex_congr fun pad t ℓ T => ex_congr fun key t ℓ T => ex_congr fun z t ℓ T => ex_congr fun q t ℓ T => ?_
    generalize live.getD y.1 false = flag
    let full : Bool := 0 < w ∧ decide (w = 0 ∨ r.used < w) ∧ flag
    have split (φ : Run → ℝ≥0∞) : (mean (unif Bodies) fun v => φ (Run.live p w { r with out := mix (ahead w m n) (spare w r.used) v r.out } y m flag pad key z q)) =
        mean (unif Bodies) fun u => mean (unif Bodies) fun v => φ (Run.mixed (Run.live p w
          { r with out := mix (fun e => w ≠ 0 ∧ e.val = m) (fun e => full ∧ e.val = r.used) u r.out } y m flag pad key z q) w (m + 1) n v) := by
      have := mean_merge (P := ahead w (m + 1) n) (M := fun e => w ≠ 0 ∧ e.val = m) (Q := spare w (if full then r.used + 1 else r.used))
        (N := fun e => full ∧ e.val = r.used) (fun b => φ (Run.live p w { r with out := b } y m flag pad key z q)) r.out
      rw [mix_congr (P' := ahead w m n) (Q' := spare w r.used) (fun e => by simp only [List.length_cons, ahead] at hm ⊢; omega) spare_step] at this
      rw [← this]
      refine congrArg (mean _) (funext fun u => congrArg (mean _) (funext fun v => congrArg φ ?_))
      simp only [Run.live, Run.mixed]
      rw [put_mix (fun e c => by omega) fun e c f => by rw [if_pos f] at c; omega]
    rw [split fun r' => ex K (alive A rest pid S p x w live l (m + 1) r') t ℓ T F, split fun r' => ex K (alive A rest pid S p x w live l (m + 1) r') t ℓ T _]
    refine congrArg _ (funext fun u => (ih _ _ _ _ _ (by simp only [List.length_cons] at hm; omega)).trans ?_)
    simp only [List.length_cons, add_assoc, add_comm 1]

end Ogive.Pairs.Sym.Flat
