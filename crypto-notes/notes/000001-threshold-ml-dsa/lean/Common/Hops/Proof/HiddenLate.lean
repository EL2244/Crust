import Common.Hops.Proof.HiddenBase
/-! # Hidden names: world false is the late world, and its set is hidden -/
noncomputable section
namespace Common.Hop.Key
open Classical Function Keyed
open scoped ENNReal
variable {N H X α : Type} {Y : X → Type} (may : H → X → Prop) [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))

def lateCall : (c : Keyed.Call N may) → List (H × N) → Code N H Y (c.Reply Y may × List (H × N))
  | .ask n x, l => rd n x l (shownAt may l n x)
  | .eval h x _, l => .ask (.own h x) fun y => .ret (y, l)
  | .show h, l => match l.find? (·.1 = h) with
    | some p => .ret (p.2, l)
    | none => .draw (unif N) fun n => .ret (n, l ++ [(h, n)])
def lateHide : (c : Hide.Call (Keyed.Call N may) (N × X)) → List (H × N) →
    Code N H Y (c.Reply (Keyed.Call.Reply Y may) (At N Y) × List (H × N))
  | .send c, l => lateCall may c l
  | .ask p, l | .look p, l => rd p.1 p.2 l (shownAt may l p.1 p.2)
omit [Fintype N] [Nonempty N] [Fintype H] in
theorem reader_false (s : (H → N) × List (H × N)) (n : N) (x : X) : reader may false s n x = shownAt may s.2 n x := by
  simp [reader]
theorem late_eq (fin : α → (H → N) × List (H × N) → ℝ≥0∞)
    (hfin : ∀ a f f' l, (∀ h ∉ l.map (·.1), f h = f' h) → fin a (f, l) = fin a (f', l))
    (p : Hide.Player (Keyed.Call.Reply (N := N) Y may) (At N Y) α) : ∀ (l : List (H × N)) T (φ : (H → N) → H → N),
    (∀ f, ∀ h ∉ l.map (·.1), φ f h = f h) →
    avg (unif (H → N)) (fun f => lv (Cell.law ν) (world may false) fin p (φ f, l) T) =
      lv (Cell.law ν) (lateHide may) (fun a l => avg (unif (H → N)) fun f => fin a (f, l)) p l T := by
  induction p with
  | ret a => exact fun l T φ u => by simp only [lv_ret]; exact congrArg _ (funext fun f => hfin _ _ _ _ (u f))
  | draw q k ih => exact fun l T φ u => by simp only [lv_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b l T φ u)
  | ask c k ih =>
    intro l T φ u
    have one (z : Cell N H X) (g : z.Ans Y → c.Reply (Keyed.Call.Reply Y may) (At N Y))
        (e : ∀ f, world (Y := Y) may false c (f, l) = .ask z fun y => .ret (g y, f, l))
        (e' : lateHide may c l = .ask z fun y => .ret (g y, l)) :
        avg (unif (H → N)) (fun f => lv (Cell.law ν) (world may false) fin (.ask c k) (φ f, l) T) =
          lv (Cell.law ν) (lateHide may) (fun a l => avg (unif (H → N)) fun f => fin a (f, l)) (.ask c k) l T := by
      simp only [fun f => lv_cell (μ := Cell.law ν) (fin := fin) (T := T) k (e (φ f)), lv_cell k e']
      rw [avg_cell]
      exact congrArg _ (funext fun y => funext fun T => ih _ l T φ u)
    rcases c with (⟨n, x⟩ | ⟨h, x, ok⟩ | h) | p | p
    · cases o : shownAt may l n x with
      | none =>
        exact one (.base n x) id (fun f => by simp only [world, send, reader_false, o]; rfl)
          (by simp only [lateHide, lateCall, o]; rfl)
      | some h =>
        exact one (.own h x) id (fun f => by simp only [world, send, reader_false, o]; rfl)
          (by simp only [lateHide, lateCall, o]; rfl)
    · exact one (.own h x) id (fun _ => rfl) rfl
    · cases o : l.find? (·.1 = h) with
      | some p =>
        have e (f : H → N) : world (Y := Y) may false (.send (.show h)) (f, l) = .ret (p.2, f, l) := by
          simp only [world, send, o]
        have e' : lateHide (Y := Y) may (.send (.show h)) l = .ret (p.2, l) := by simp only [lateHide, lateCall, o]
        simp only [fun f => lv_now (μ := Cell.law ν) (fin := fin) (T := T) k (e (φ f)), lv_now k e']
        exact ih _ l T φ u
      | none =>
        have new : h ∉ l.map (·.1) := by
          simp only [List.find?_eq_none, decide_eq_true_eq] at o
          simpa using fun n m => o _ m rfl
        have e (f : H → N) : world (Y := Y) may false (.send (.show h)) (f, l) = .ret (f h, f, l ++ [(h, f h)]) := by
          simp only [world, send, o]
        have e' : lateHide (Y := Y) may (.send (.show h)) l = .draw (unif N) fun n => .ret (n, l ++ [(h, n)]) := by
          simp only [lateHide, lateCall, o]
        simp only [fun f => lv_now (μ := Cell.law ν) (fin := fin) (T := T) k (e (φ f)), lv_coin k e', u _ h new]
        rw [avg_redraw h]
        refine congrArg _ (funext fun n => ?_)
        simp only [update_self]
        refine ih n (l ++ [(h, n)]) T (fun f => φ (update f h n)) fun f h' m => ?_
        simp only [List.map_append, List.mem_append, not_or, List.map_cons, List.map_nil, List.mem_singleton] at m
        rw [u _ h' m.1, update_of_ne m.2]
    · cases o : shownAt may l p.1 p.2 with
      | none =>
        exact one (.base p.1 p.2) id (fun f => by simp only [world, reader_false, o]; rfl)
          (by simp only [lateHide, o]; rfl)
      | some h =>
        exact one (.own h p.2) id (fun f => by simp only [world, reader_false, o]; rfl)
          (by simp only [lateHide, o]; rfl)
    · cases o : shownAt may l p.1 p.2 with
      | none =>
        exact one (.base p.1 p.2) id (fun f => by simp only [world, reader_false, o]; rfl)
          (by simp only [lateHide, o]; rfl)
      | some h =>
        exact one (.own h p.2) id (fun f => by simp only [world, reader_false, o]; rfl)
          (by simp only [lateHide, o]; rfl)
theorem avg_sum {ι β : Type} (p : PMF β) (s : Finset ι) (F : ι → β → ℝ≥0∞) :
    avg p (fun b => ∑ i ∈ s, F i b) = ∑ i ∈ s, avg p (F i) := by
  unfold avg; simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem avg_point (n : N) : avg (unif N) (fun m => indB (decide (m = n))) = (Fintype.card N : ℝ≥0∞)⁻¹ := by
  unfold avg
  rw [tsum_eq_single n fun m e => by simp [indB, e]]
  simp [indB]
theorem avg_name (h : H) (n : N) : avg (unif (H → N)) (fun f => indB (decide (f h = n))) = (Fintype.card N : ℝ≥0∞)⁻¹ := by
  rw [avg_redraw h]; simp only [update_self, avg_const]; exact avg_point n
theorem hidden (b : ℕ) (few : ∀ x, (Finset.univ.filter (may · x)).card ≤ b) :
    Hide.Hidden (host (N := N) may ν) (b / Fintype.card N) := fun P => by
  let out (o : Option (N × X)) (s : (H → N) × List (H × N)) : Bool := o.any fun p => decide (Waits may s p.1 p.2)
  have e : (fun (o : Option (N × X)) s => o.elim (pure false) ((host may ν).hit s)) = fun o s => .ret (out o s) := by
    funext o s; cases o <;> rfl
  unfold Hide.names
  rw [e, chance_eq, late_eq may ν _ ?_ P [] _ (fun f => f) fun _ _ _ => rfl]
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((avg_mono _ fun r => ?_).trans_eq (avg_const _ _))
    rcases r with ⟨_ | p, l⟩
    · simp [out, indB, avg_const]
    · calc _ ≤ avg (unif (H → N)) fun f => ∑ h ∈ Finset.univ.filter (may · p.2), indB (decide (f h = p.1)) := by
            refine avg_mono _ fun f => ?_
            by_cases w : Waits may (f, l) p.1 p.2
            · obtain ⟨h, -, e, m⟩ := w
              refine le_trans ?_ (Finset.single_le_sum (f := fun h => indB (decide (f h = p.1))) (fun _ _ => zero_le)
                (Finset.mem_filter.2 ⟨Finset.mem_univ h, m⟩))
              simp only [indB, show f h = p.1 from e, decide_true, if_true]; split <;> simp
            · simp [out, indB, w]
        _ ≤ _ := by
            rw [avg_sum]
            simp only [avg_name, Finset.sum_const, nsmul_eq_mul]
            rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
              div_eq_mul_inv]
            exact mul_le_mul' (by exact_mod_cast few p.2) le_rfl
  · intro a f f' l u
    have : ∀ n x, Waits may (f, l) n x ↔ Waits may (f', l) n x := fun n x =>
      exists_congr fun h => and_congr_right fun m => by rw [show (f, l).1 h = f' h from u h m]
    simp only [out, this]
end Common.Hop.Key
