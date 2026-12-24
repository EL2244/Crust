import Common.Hops.Proof.Eval
import Common.Hops.Proof.ToolsHold
import Common.Tools.Prog
import Moulin.Proof.Circuit.Base1
import MoulinMajority.Proof.SharpBox
open Common.Hop Common.Hop.Key Common.Hop.Keyed
noncomputable section
namespace MoulinMajority.Sharp
open Classical Function Common
open scoped ENNReal
variable {N H X α I Q : Type} {Y : X → Type} {R : Q → Type} (may : H → X → Prop) [Nonempty N] [Fintype H]

def isAsk {may : H → X → Prop} : Keyed.Call N may → Bool | .ask .. => true | _ => false
def trueCall : (c : Keyed.Call N may) → (H → N) × List (H × X) → Code N H Y (c.Reply Y may × (H → N) × List (H × X))
  | .ask n x, s => rd n x s (who may s.1 n x)
  | c, s => world may true (.send c) s
variable {may} {f : H → N}
omit [Nonempty N] in
theorem who_alone {h : H} {x : X} (ok : may h x) (t : ¬ Twin may f (h, x)) : who may f (f h) x = some h := by
  have u : ∃ h', f h' = f h ∧ may h' x := ⟨h, rfl, ok⟩
  rw [who, dif_pos u]
  exact congrArg some (by_contra fun e => t ⟨_, e, u.choose_spec⟩)
variable [Fintype N] (ν : (x : X) → PMF (Y x))
omit [Fintype H] in
theorem one_cell {c : Cell N H X} {T} {F : c.Ans Y → _ → ℝ≥0∞} (u : ∀ y T, 1 ≤ F y T) : 1 ≤ cell (Cell.law ν) c T F := by
  unfold cell
  cases T c with
  | some v => exact u _ _
  | none => exact (Key.avg_const _ _).ge.trans (Key.avg_mono _ fun v => u _ _)
theorem twin_stays (p : Prog _ (Keyed.Call.Reply (N := N) Y may) Bool) : ∀ (l : List (H × X)) T, (∃ q ∈ l, Twin may f q) →
    1 ≤ lv (Cell.law ν) (trueCall may) (fun a s => indB (wide may a s)) p (f, l) T := by
  induction p with
  | ret a => exact fun l T t => by rw [lv_ret]; simp [wide, t, indB]
  | draw q k ih => exact fun l T t => by rw [lv_draw]; exact (Key.avg_const _ _).ge.trans (Key.avg_mono _ fun b => ih b l T t)
  | ask c k ih =>
    intro l T t
    rcases c with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
    · cases w : who may f n x with
      | none =>
        rw [lv_cell (c := Cell.base n x) (g := fun y => (y, f, l)) k (by simp only [trueCall, w]; rfl)]
        exact one_cell ν fun y T => ih y l T t
      | some h =>
        rw [lv_cell (c := Cell.own h x) (g := fun y => (y, f, l)) k (by simp only [trueCall, w]; rfl)]
        exact one_cell ν fun y T => ih y l T t
    · rw [lv_cell (c := Cell.own h x) (g := fun y => (y, f, (h, x) :: l)) k rfl]
      exact one_cell ν fun y T => ih y _ T (t.imp fun q m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩)
    · rw [lv_now (r := (Classical.arbitrary N, f, l)) k rfl]; exact ih _ l T t
theorem soon_le_true (p : Prog _ (Keyed.Call.Reply (N := N) Y may) Bool) : ∀ (l : List (H × X)) T T', Key.Rel may f T T' →
    lv (Cell.law ν) (soonCall may) (fun a _ => indB a) p () T ≤
      lv (Cell.law ν) (trueCall may) (fun a s => indB (wide may a s)) p (f, l) T' := by
  induction p with
  | ret a => exact fun _ _ _ _ => by rw [lv_ret, lv_ret]; cases a <;> simp [wide, indB]
  | draw q k ih => exact fun l T T' r => by rw [lv_draw, lv_draw]; exact Key.avg_mono _ fun b => ih b l T T' r
  | ask c k ih =>
    intro l T T' r
    have one (n : N) (x : X) (g : Y x → c.Reply Y may) (l' : List (H × X))
        (e : trueCall (Y := Y) may c (f, l) = (fun y => (g y.1, y.2)) <$> rd n x (f, l') (who may f n x)) :
        cell (Cell.law ν) (.base n x) T (fun y T => lv (Cell.law ν) (soonCall may) (fun a _ => indB a) (k (g y)) () T) ≤
          lv (Cell.law ν) (trueCall may) (fun a s => indB (wide may a s)) (.ask c k) (f, l) T' := by
      have u := r.cells n x
      cases w : who may f n x with
      | none =>
        rw [w] at e u
        rw [lv_cell (c := Cell.base n x) (g := fun y => (g y, f, l')) k e]
        unfold cell; rw [u, Key.held]
        cases T' (.base n x) with
        | some y => exact ih _ l' T T' r
        | none => exact Key.avg_mono (ν x) fun y => ih (g y) l' _ _ ((r.put n x y).2 w)
      | some h =>
        rw [w] at e u
        rw [lv_cell (c := Cell.own h x) (g := fun y => (g y, f, l')) k e]
        unfold cell; rw [u, Key.held]
        cases T' (.own h x) with
        | some y => exact ih _ l' T T' r
        | none => exact Key.avg_mono (ν x) fun y => ih (g y) l' _ _ ((r.put n x y).1 h w)
    rcases c with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
    · rw [lv_cell (h := soonCall may) (c := Cell.base n x) (g := fun y => (y, ())) k rfl]
      exact one n x id l (by rw [trueCall]; dsimp only; cases who may f n x <;> rfl)
    · by_cases t : Twin may f (h, x)
      · refine (lv_le_one _ fun _ _ => Key.ind_le _).trans ?_
        rw [lv_cell (c := Cell.own h x) (g := fun y => (y, f, (h, x) :: l)) k rfl]
        exact one_cell ν fun y T => twin_stays ν _ _ T ⟨_, List.mem_cons_self, t⟩
      · refine le_of_eq_of_le ?_ (one (f h) x id ((h, x) :: l) (by rw [who_alone ok t]; rfl))
        refine Eq.trans ?_ (lv_cell (μ := Cell.law ν) (h := soonCall may) (x := .ask (f h) x) (s := ()) k rfl)
        exact congrArg (avg · _) (lazy_ask_some (z := Cell.name h) _ (r.names h))
    · rw [lv_now (r := (Classical.arbitrary N, ())) k rfl, lv_now (r := (Classical.arbitrary N, f, l)) k rfl]
      exact ih _ l T T' r
omit [Fintype H] in
theorem log_le (c : ℝ≥0∞) (p : Prog _ (Keyed.Call.Reply (N := N) Y may) Bool) : ∀ (l : List (H × X)) T n, Law.Calls isEval p n →
    lv (Cell.law ν) (lastCall may) (fun a l => indB a + l.length * c) p l T ≤
      lv (Cell.law ν) (lastCall may) (fun a _ => indB a) p l T + (l.length + n : ℕ) * c := by
  have both {z : Cell N H X} {T} {F F' : z.Ans Y → _ → ℝ≥0∞} {d : ℝ≥0∞} (u : ∀ y T, F y T ≤ F' y T + d) :
      cell (Cell.law ν) z T F ≤ cell (Cell.law ν) z T F' + d := by
    unfold cell
    cases T z with
    | some v => exact u _ _
    | none => exact (Key.avg_mono _ fun v => u _ _).trans_eq (by rw [Key.avg_add, Key.avg_const]; rfl)
  induction p with
  | ret a => exact fun l T n _ => by rw [lv_ret, lv_ret]; gcongr; exact Nat.le_add_right ..
  | draw q k ih =>
    intro l T n u
    rw [lv_draw, lv_draw]
    exact (avg_le_avg fun b m => ih b l T n (u b m)).trans_eq (by rw [Key.avg_add, Key.avg_const])
  | ask x k ih =>
    intro l T n u
    rcases x with ⟨m, x⟩ | ⟨h, x, ok⟩ | h
    · rw [lv_cell (c := Cell.base m x) (g := fun y => (y, l)) k rfl, lv_cell (c := Cell.base m x) (g := fun y => (y, l)) k rfl]
      exact both fun y T => ih y l T n (u.2 y)
    · rw [lv_cell (c := Cell.own h x) (g := fun y => (y, (h, x) :: l)) k rfl,
        lv_cell (c := Cell.own h x) (g := fun y => (y, (h, x) :: l)) k rfl]
      have one : 1 ≤ n := u.1
      refine both fun y T => (ih y _ T (n - 1) (u.2 y)).trans_eq ?_
      rw [List.length_cons, show l.length + 1 + (n - 1) = l.length + n by omega]
    · rw [lv_now (r := (Classical.arbitrary N, l)) k rfl, lv_now (r := (Classical.arbitrary N, l)) k rfl]
      exact ih _ l T n (u.2 _)
theorem soon_le (B : Caller (Keyed.Call.Reply (N := N) Y may)) : (soon may ν).chance B ≤
    Hide.chance (host may ν) true ((B ()).via (Key.pass may)) fun a s => .ret (wide may a s) := by
  rw [soon, box_eq, chance_eq may ν true _ (wide may)]
  refine ENNReal.toReal_mono (((Key.avg_mono _ fun _ => lv_le_one _ fun _ _ => Key.ind_le _).trans_eq
    (Key.avg_const _ _)).trans_lt ENNReal.one_lt_top).ne ?_
  rw [lv, planted ν _ _ Finset.univ]
  refine Key.avg_mono _ fun f => ?_
  rw [lv, serve_pass may (h' := trueCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]
  exact soon_le_true ν (B ()) [] _ _ ⟨fun h => by simp [plant], fun n x => by cases who may f n x <;> rfl⟩
theorem later_le {b n : ℕ} (few : ∀ x, (Finset.univ.filter (may · x)).card ≤ b) (B : Caller (Keyed.Call.Reply (N := N) Y may))
    (u : Law.Calls isEval (B ()) n) : Hide.chance (host may ν) false ((B ()).via (Key.pass may)) (fun a s => .ret (wide may a s)) ≤
      (later may ν).chance B + n * (b / Fintype.card N) := by
  rw [later, box_eq, chance_eq may ν false _ (wide may), false_eq, lv,
    serve_pass may (h' := lastCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal
    ((lv_le_one _ fun _ _ => Key.ind_le _).trans_lt ENNReal.one_lt_top).ne, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have w := log_le ν (.ofReal (b / Fintype.card N)) (B ()) [] (fun _ => none) n u
  rw [List.length_nil, Nat.zero_add] at w
  exact le_trans (Key.avg_mono _ fun r => wide_le few r.1 r.2) w
theorem sharp_atop {b : ℕ} (few : ∀ x, (Finset.univ.filter (may · x)).card ≤ b)
    (L : Layer I R α Unit (Keyed.Call.Reply (N := N) Y may) Bool) [Nonempty L.σ] {o : Q → Bool} {w M : ℕ}
    (pro : L.Profile o isAsk fun k => max k 1) (pro' : L.Profile o (!isEval ·) fun k => max k 1)
    (st : L.Steps o (onBelow isAsk) (fun _ => True) w) (st' : L.Steps o (onBelow fun x => !!isEval x) (fun _ => True) w)
    {B : I → Prog Q R α} {v : Gains} (hv : v.Bounds o B) (hM : Sends o B M) {n : ℕ} (hn : w * (M + 2) ≤ n) :
    Near ((soon may ν).chance (L.run B)) ((later may ν).chance (L.run B)) (v.hideX 1 n (b / Fintype.card N))
      (v.hideE 1 n (b / Fintype.card N) + n * (b / Fintype.card N)) := by
  have ow c := tools.owns _ _ _ _ _ _ _ _ L o c B M hM
  have bounds := (tools.passes _ _ _ _ _ _ _ _ L o _ _ pro).1 ‹_› B v _ ((ow _).2.2 _ _ hn ((ow _).1 _ _ st)) hv
  have evals := (tools.passes _ _ _ _ _ _ _ _ L o _ _ pro').2.1 B n ((ow _).2.2 _ _ hn ((ow _).1 _ _ st')) ()
  simp only [Bool.not_not] at evals
  have near := ((bounds 1 0).1 (b / Fintype.card N) (by positivity)).1 _ _ _ _ (relay may)
    (relay_fits may (L.run B) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _ (host may ν)
    (fun a s => .ret (wide may a s)) (host_ok may ν) (hidden ν few)
  rw [relay_run] at near
  simp only [Gains.under, max_self, zero_add, one_mul] at near
  have u := later_le ν few (L.run B) evals
  exact (Real.sqrt_le_sqrt (soon_le ν _)).trans (near.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))
end MoulinMajority.Sharp
