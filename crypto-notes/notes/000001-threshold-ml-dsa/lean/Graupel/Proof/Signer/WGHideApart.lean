import Common.Hops.Proof.HiddenRelay
import Common.Tools.Prog
open Common.Hop Common.Hop.Key Common.Hop.Keyed
noncomputable section
namespace Graupel.Proof.Signer.W.Up.Hide
open Classical Function Common
open scoped ENNReal
variable {N H X α β : Type} {Y : X → Type} {may : H → X → Prop}

def Apart (may : H → X → Prop) : Prop := ∀ h h' x, may h x → may h' x → h = h'
section
variable [Fintype H] {f : H → N}
theorem who_one (inj : Apart may) {h : H} {x : X} (ok : may h x) : who may f (f h) x = some h := by
  have u : ∃ h', f h' = f h ∧ may h' x := ⟨h, rfl, ok⟩
  rw [who, dif_pos u, inj _ _ _ u.choose_spec.2 ok]
theorem reader_one (inj : Apart may) {l : List (H × N)} (fit : ∀ p ∈ l, p.2 = f p.1) (n : N) (x : X) :
    reader may true (f, l) n x = who may f n x := by
  unfold reader shownAt
  cases o : l.find? fun p => p.2 = n ∧ may p.1 x with
  | some p =>
    have m := List.find?_some o
    simp only [decide_eq_true_eq] at m
    rw [← m.1, fit p (List.mem_of_find?_eq_some o), who_one inj m.2]; rfl
  | none =>
    simp only [List.find?_eq_none, decide_eq_true_eq] at o
    simp only [Option.map_none, Option.none_or]
    split
    · next u => obtain ⟨-, e, ok⟩ := u.2.choose_spec; exact ((congrArg (who may f · x) e.symm).trans (who_one inj ok)).symm
    · next u =>
      cases w : who may f n x with
      | none => rfl
      | some h =>
        refine absurd ⟨trivial, h, fun m => ?_, who_spec w⟩ u
        obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
        exact o p m' ⟨(fit p m').trans (who_spec w).1, (who_spec w).2⟩
variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))
theorem early_one (inj : Apart may) (fin : α → ℝ≥0∞) (p : Prog _ (Keyed.Call.Reply (N := N) Y may) α) :
    ∀ (l : List (H × N)) T T', (∀ p ∈ l, p.2 = f p.1) → Key.Rel may f T T' →
    lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) p () T =
      lv (Cell.law ν) (trueCall may) (fun a _ => fin a) p (f, l) T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => by rw [lv_ret, lv_ret]
  | draw q k ih => exact fun l T T' fit r => by rw [lv_draw, lv_draw]; exact congrArg _ (funext fun b => ih b l T T' fit r)
  | ask c k ih =>
    intro l T T' fit r
    have one (n : N) (x : X) (g : Y x → c.Reply Y may)
        (e : trueCall (Y := Y) may c (f, l) = (fun y => (g y.1, y.2)) <$> rd n x (f, l) (who may f n x)) :
        cell (Cell.law ν) (.base n x) T (fun y T => lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) (k (g y)) () T) =
          lv (Cell.law ν) (trueCall may) (fun a _ => fin a) (.ask c k) (f, l) T' := by
      have u := r.cells n x
      cases w : who may f n x with
      | none =>
        rw [w] at e u
        rw [lv_cell (c := Cell.base n x) (g := fun y => (g y, f, l)) k e]
        unfold cell; rw [u, Key.held]
        cases T' (.base n x) with
        | some y => exact ih _ l T T' fit r
        | none => exact congrArg (avg (ν x)) (funext fun y => ih (g y) l _ _ fit ((r.put n x y).2 w))
      | some h =>
        rw [w] at e u
        rw [lv_cell (c := Cell.own h x) (g := fun y => (g y, f, l)) k e]
        unfold cell; rw [u, Key.held]
        cases T' (.own h x) with
        | some y => exact ih _ l T T' fit r
        | none => exact congrArg (avg (ν x)) (funext fun y => ih (g y) l _ _ fit ((r.put n x y).1 h w))
    rcases c with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
    · exact (lv_cell k rfl).trans (one n x id (by rw [trueCall, reader_one inj fit]; cases who may f n x <;> rfl))
    · refine Eq.trans ?_ (one (f h) x id (by rw [who_one inj ok]; rfl))
      refine Eq.trans ?_ (lv_cell (μ := Cell.law ν) (h := earlyCall may) (x := .ask (f h) x) (s := ()) k rfl)
      exact congrArg (avg · _) (lazy_ask_some (z := Cell.name h) _ (r.names h))
    · have e : lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) (.ask (.show h) k) () T =
          lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) (k (f h)) () T :=
        congrArg (avg · _) (lazy_ask_some (z := Cell.name h) _ (r.names h))
      rw [e]
      cases o : l.find? (·.1 = h) with
      | some p =>
        have m := List.find?_some o
        simp only [decide_eq_true_eq] at m
        rw [lv_now (r := (f h, f, l)) k (by simp only [trueCall, send, o, fit p (List.mem_of_find?_eq_some o), m])]
        exact ih _ l T T' fit r
      | none =>
        rw [lv_now (r := (f h, f, l ++ [(h, f h)])) k (by simp only [trueCall, send, o])]
        refine ih _ _ T T' (fun p m => ?_) r
        rcases List.mem_append.1 m with m | m
        exacts [fit p m, by rw [List.mem_singleton.1 m]]
end
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
theorem early_is (inj : Apart may) (B : Caller (Keyed.Call.Reply (N := N) Y may)) : (early may ν).chance B =
    Hide.chance (host may ν) true ((B ()).via (Key.pass may)) fun a _ => .ret a := by
  have e : early may ν = box (Cell.law ν) () (earlyCall (N := N) may) fun _ => True := by
    unfold early; congr 1
  rw [e, box_eq, Key.chance_eq may ν true _ fun a _ => a, lv, planted ν _ _ Finset.univ]
  refine congrArg (fun F => (avg _ F).toReal) (funext fun f => ?_)
  rw [lv, serve_pass may (h' := trueCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]
  exact early_one ν inj indB (B ()) [] _ _ (by simp) ⟨fun h => by simp [plant], fun n x => by cases who may f n x <;> rfl⟩
theorem late_is (B : Caller (Keyed.Call.Reply (N := N) Y may)) :
    Hide.chance (host may ν) false ((B ()).via (Key.pass may)) (fun a _ => .ret a) = (late may ν).chance B := by
  have e : late may ν = box (Cell.law ν) [] (lateCall (N := N) may) fun _ => True := by
    unfold late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  have u := late_eq may ν (fun a _ => indB a) (fun _ _ _ _ _ => rfl) ((B ()).via (Key.pass may)) [] (fun _ => none)
    (fun f => f) fun _ _ _ => rfl
  simp only [Key.avg_const] at u
  rw [lv, serve_pass may (h' := lateCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl] at u
  rw [e, box_eq, Key.chance_eq may ν false _ fun a _ => a, u, lv]
theorem keyed_apart (inj : Apart may) (B : Caller (Keyed.Call.Reply (N := N) Y may)) (v : Gains)
    (bounds : v.Bounds (· matches .ask ..) B) : let μ : ℝ := 1 / Fintype.card N
    Near ((early may ν).chance B) ((late may ν).chance B) (v.hideX 1 0 μ) (v.hideE 1 0 μ) := by
  intro μ
  have hid := Key.hidden (N := N) may ν 1 fun x => Finset.card_le_one.2 fun h a h' b =>
    inj h h' x (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 b).2
  rw [Nat.cast_one] at hid
  have near := ((bounds 1 0).1 μ (by positivity)).1 _ _ _ _ (relay may)
    (relay_fits may B (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _ (host may ν)
    (fun a _ => .ret a) (host_ok may ν) hid
  rw [relay_run] at near
  rw [early_is ν inj, ← late_is]
  exact near
end Graupel.Proof.Signer.W.Up.Hide
