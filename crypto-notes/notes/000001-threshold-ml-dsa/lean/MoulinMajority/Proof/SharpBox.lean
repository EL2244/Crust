import Common.Hops.Proof.HiddenRelay
open Common.Hop Common.Hop.Key Common.Hop.Keyed
noncomputable section
namespace MoulinMajority.Sharp
open Classical Function Common
open scoped ENNReal
variable {N H X α : Type} {Y : X → Type} (may : H → X → Prop)

def Twin (f : H → N) (p : H × X) : Prop := ∃ h, h ≠ p.1 ∧ f h = f p.1 ∧ may h p.2
def wide (a : Bool) (s : (H → N) × List (H × X)) : Bool := a || decide (∃ p ∈ s.2, Twin may s.1 p)
def isEval {may : H → X → Prop} : Keyed.Call N may → Bool | .eval .. => true | _ => false
variable [Nonempty N] [Fintype H]
def soonCall : (c : Keyed.Call N may) → Unit → Code N H Y (c.Reply Y may × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show _, s => .ret (Classical.arbitrary N, s)
def lastCall : (c : Keyed.Call N may) → List (H × X) → Code N H Y (c.Reply Y may × List (H × X))
  | .ask n x, l => .ask (.base n x) fun y => .ret (y, l)
  | .eval h x _, l => .ask (.own h x) fun y => .ret (y, (h, x) :: l)
  | .show _, l => .ret (Classical.arbitrary N, l)
def world (b : Bool) : (c : Hide.Call (Keyed.Call N may) (N × X)) → (H → N) × List (H × X) →
    Code N H Y (Up may N Y c × (H → N) × List (H × X))
  | .send c, s => (fun r => (r.1, s.1, r.2)) <$> lastCall may c s.2
  | .ask p, s | .look p, s => rd p.1 p.2 s (if b then who may s.1 p.1 p.2 else none)
def lastHide : (c : Hide.Call (Keyed.Call N may) (N × X)) → List (H × X) → Code N H Y (Up may N Y c × List (H × X))
  | .send c, l => lastCall may c l
  | .ask p, l | .look p, l => .ask (.base p.1 p.2) fun y => .ret (y, l)
theorem serve_false (f : H → N) (p : Prog _ (Up may N Y) α) :
    ∀ l, p.serve (world may false) (f, l) = (fun r => (r.1, f, r.2)) <$> p.serve (lastHide may) l := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun l => congrArg _ (funext fun b => ih b l)
  | ask c k ih =>
    intro l
    rcases c with (_ | _ | _) | _ | _
    · exact congrArg (Prog.ask _) (funext fun y => ih y l)
    · exact congrArg (Prog.ask _) (funext fun y => ih y _)
    · exact ih _ l
    · exact congrArg (Prog.ask _) (funext fun y => ih y l)
    · exact congrArg (Prog.ask _) (funext fun y => ih y l)
variable [Fintype N] (ν : (x : X) → PMF (Y x))
def soon : Game Unit (Call.Reply (N := N) Y may) Bool := box (Cell.law ν) () (soonCall may) fun _ => True
def later : Game Unit (Call.Reply (N := N) Y may) Bool := box (Cell.law ν) [] (lastCall may) fun _ => True
def host : Hide.Host (Keyed.Call.Reply (N := N) Y may) (At N Y) (Cell.Ans (N := N) (H := H) Y) where
  σ := (H → N) × List (H × X)
  ν := Cell.law ν
  start := .draw (unif (H → N)) fun f => .ret (f, [])
  send c s := world may false (.send c) s
  read b s p := Prod.fst <$> rd p.1 p.2 () (if b then who may s.1 p.1 p.2 else none)
  hit s p := .ret (decide (∃ h, s.1 h = p.1 ∧ may h p.2))
theorem host_ok : (host (N := N) may ν).Ok := by
  refine ⟨fun b s p => ?_, fun _ _ => trivial, fun g s p e => ?_⟩
  · show NoDraw (Prod.fst <$> rd p.1 p.2 () (if b then who may s.1 p.1 p.2 else none))
    cases (if b then who may s.1 p.1 p.2 else none) <;> exact fun _ => trivial
  · have u : ¬ ∃ h, s.1 h = p.1 ∧ may h p.2 := fun u => by
      have := congrArg (· true) e
      simp [host, fixed, u] at this
    show fixed g (Prod.fst <$> rd p.1 p.2 () (if true then who may s.1 p.1 p.2 else none)) =
      fixed g (Prod.fst <$> rd p.1 p.2 () (if false then who may s.1 p.1 p.2 else none))
    simp only [who, dif_neg u, ite_self]
theorem answer_eq (b : Bool) : (host (N := N) may ν).answer b = world may b := by
  have (s : (H → N) × List (H × X)) (p : N × X) (o : Option H) : (·, s) <$> Prod.fst <$> (rd p.1 p.2 () o : Code N H Y _) =
      rd p.1 p.2 s o := by cases o <;> rfl
  funext c s
  rcases c with c | p | p
  exacts [rfl, this s p _, this s p _]
theorem chance_eq (b : Bool) (D : Hide.Player (Keyed.Call.Reply (N := N) Y may) (At N Y) α)
    (out : α → (H → N) × List (H × X) → Bool) :
    Hide.chance (host may ν) b D (fun a s => .ret (out a s)) = (avg (unif (H → N)) fun f =>
      lv (Cell.law ν) (world may b) (fun a s => indB (out a s)) D (f, []) fun _ => none).toReal := by
  unfold Hide.chance
  rw [answer_eq]
  congr 1
  refine (PMF.bind_apply ..).trans (tsum_congr fun f => congrArg _ ?_)
  exact lazy_end D out
theorem false_eq (fin : α → (H → N) × List (H × X) → ℝ≥0∞) (p : Prog _ (Up may N Y) α) (l T) :
    avg (unif (H → N)) (fun f => lv (Cell.law ν) (world may false) fin p (f, l) T) =
      lv (Cell.law ν) (lastHide may) (fun a l => avg (unif (H → N)) fun f => fin a (f, l)) p l T := by
  simp only [lv, serve_false, lazy_map, Key.avg_map]
  exact avg_comm _ _ _
variable {may} {b : ℕ} (few : ∀ x, (Finset.univ.filter (may · x)).card ≤ b)
include few
theorem some_le (x : X) (P : (H → N) → H → Prop) (u : ∀ h, avg (unif (H → N)) (fun f => indB (decide (P f h))) ≤ (Fintype.card N : ℝ≥0∞)⁻¹) :
    avg (unif (H → N)) (fun f => indB (decide (∃ h, P f h ∧ may h x))) ≤ .ofReal (b / Fintype.card N) :=
  calc _ ≤ avg (unif (H → N)) fun f => ∑ h ∈ Finset.univ.filter (may · x), indB (decide (P f h)) := by
        refine Key.avg_mono _ fun f => ?_
        by_cases w : ∃ h, P f h ∧ may h x
        · obtain ⟨h, e, m⟩ := w
          refine le_trans ?_ (Finset.single_le_sum (f := fun h => indB (decide (P f h))) (fun _ _ => zero_le)
            (Finset.mem_filter.2 ⟨Finset.mem_univ h, m⟩))
          simp only [e, decide_true]; exact Key.ind_le _
        · simp [indB, w]
    _ ≤ _ := by
        rw [avg_sum]
        refine (Finset.sum_le_sum fun h _ => u h).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, div_eq_mul_inv]
        exact mul_le_mul' (by exact_mod_cast few x) le_rfl
theorem hidden : Hide.Hidden (host (N := N) may ν) (b / Fintype.card N) := fun P => by
  let out (o : Option (N × X)) (s : (H → N) × List (H × X)) : Bool := o.any fun p => decide (∃ h, s.1 h = p.1 ∧ may h p.2)
  have e : (fun (o : Option (N × X)) s => o.elim (pure false) ((host may ν).hit s)) = fun o s => .ret (out o s) := by
    funext o s; cases o <;> rfl
  unfold Hide.names
  rw [e, chance_eq, false_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((Key.avg_mono _ fun r => ?_).trans_eq (Key.avg_const _ _))
  rcases r with ⟨_ | p, l⟩
  · simp [out, indB, Key.avg_const]
  · exact some_le few p.2 (fun f h => f h = p.1) fun h => (avg_name h p.1).le
theorem twin_le (p : H × X) : avg (unif (H → N)) (fun f => indB (decide (Twin may f p))) ≤ .ofReal (b / Fintype.card N) := by
  have := some_le (N := N) few p.2 (fun f h => h ≠ p.1 ∧ f h = f p.1) fun h => by
    by_cases e : h = p.1
    · simp [e, indB, Key.avg_const]
    · simp only [ne_eq, e, not_false_eq_true, true_and]
      rw [avg_redraw h, avg_comm]
      simp only [update_self, update_of_ne (Ne.symm e), avg_point, Key.avg_const, le_rfl]
  refine le_of_eq_of_le (congrArg _ (funext fun f => congrArg indB (decide_eq_decide.2 ?_))) this
  simp only [Twin, and_assoc]
theorem wide_le (a : Bool) (l : List (H × X)) :
    avg (unif (H → N)) (fun f => indB (wide may a (f, l))) ≤ indB a + l.length * .ofReal (b / Fintype.card N) := by
  induction l with
  | nil => simp [wide, Key.avg_const]
  | cons p l ih =>
    calc _ ≤ avg (unif (H → N)) fun f => indB (wide may a (f, l)) + indB (decide (Twin may f p)) := Key.avg_mono _ fun f => by
          by_cases t : Twin may f p
          · exact (Key.ind_le _).trans (by simp [t, indB])
          · simp [wide, t, indB]
      _ ≤ _ := by
          rw [Key.avg_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
          exact add_le_add ih (twin_le few p)
end MoulinMajority.Sharp
