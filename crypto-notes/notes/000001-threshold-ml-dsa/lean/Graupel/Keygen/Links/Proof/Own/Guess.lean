import Graupel.Keygen.Links.Proof.Own.Net
/-! # A test that passes only on a value that was read changes a chance by one guess -/
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Common.Channels Classical Function
open scoped ENNReal
variable {X Y Tag : Type} [Fintype Y] [Nonempty Y] [Fintype Tag] [Nonempty Tag] (φ : Y → Tag)

def tables (real : Bool) : (c : Probe X Tag) → (X → Option Y) → PMF (Probe.Ans Y c × (X → Option Y))
  | .inl x, T => value (unif Y) T x
  | .inr x, T => if real then (value (unif Y) T x.1).map fun r => (φ r.1 = x.2, r.2) else .pure ((T x.1).map φ = some x.2, T)
omit [Fintype Tag] [Nonempty Tag] in
theorem early (A : Prog (Probe X Tag) (Probe.Ans Y) Prop) {T : X → Option Y} {x : X} (h : T x = none) :
    win (tables φ true) A T = mean (unif Y) fun v => win (tables φ true) A (update T x (some v)) := by
  induction A generalizing T with
  | ret a => simp only [win_ret, mean_const]
  | draw p k ih => simp only [win_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b h
  | ask c k ih =>
    simp only [win_ask]
    rcases c with z | z
    · exact value_early _ h z _ fun y T h => ih y h
    · simp only [tables, if_true, mean_map]
      exact value_early _ h z.1 (fun r => win (tables φ true) (k (φ r.1 = z.2)) r.2) fun y T h => ih _ h
variable {φ} (hφ : (unif Y).map φ = unif Tag)
include hφ
theorem real_le (A : Prog (Probe X Tag) (Probe.Ans Y) Prop) {n : ℕ} (hA : A.Calls Sum.isRight n) (T : X → Option Y) :
    win (tables φ true) A T ≤ win (tables φ false) A T + n * (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
  induction A generalizing T n with
  | ret a => simp only [win_ret]; exact le_self_add
  | draw p k ih => simp only [win_draw]; rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b (hA b) T
  | ask c k ih =>
    simp only [win_ask]
    rcases c with z | ⟨z, t⟩
    · rw [← mean_add_const]; exact mean_mono _ fun r _ => ih r.1 (hA.2 r.1) r.2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hA.1)
    have ih' (p : Prop) := ih p (n := n) (hA.2 p) T
    simp only [tables, if_true, mean_map, Bool.false_eq_true, if_false, mean_pure]
    cases hz : T z with
    | some y =>
      rw [value_some_r _ hz, mean_pure, show ((some y).map φ = some t) = (φ y = t) by simp]
      exact (ih' _).trans (by gcongr; exact Nat.le_succ n)
    | none =>
      rw [value_none_r _ hz, mean_map, show ((none : Option Y).map φ = some t) = False by simp]
      refine (mean_le_add_bad _ (g' := fun v => win (tables φ true) (k False) (update T z (some v))) (B := (φ · = t))
        (fun _ => win_le_one ..) fun v _ e => by rw [eq_false e]).trans ?_
      rw [← early φ _ hz, ← mean_map (unif Y) φ fun a => ind (a = t), hφ]
      refine (add_le_add (ih' False) ((mean_ind_eq _ _).trans (unif_apply _)).le).trans_eq ?_
      push_cast; ring
theorem ideal_le (A : Prog (Probe X Tag) (Probe.Ans Y) Prop) {n : ℕ} (hA : A.Calls Sum.isRight n) (T : X → Option Y) :
    win (tables φ false) A T ≤ win (tables φ true) A T + n * (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
  have one (b) : win (tables φ b) A T + win (tables φ b) (Not <$> A) T = 1 := by
    rw [win, win, mean_lawWith_map]; exact mean_ind_add_not ..
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one (tables φ false) (Not <$> A) T))).1 ?_
  rw [one, ← one true, add_assoc, add_comm (_ * _)]
  exact add_le_add_right (real_le hφ _ hA.map T) _
omit hφ

theorem guesses : Guesses := fun O X Y Tag RO _ _ _ _ φ E p n hφ hp => by
  have real (e : E.σ) : mean (lawWith E.answer (aside (fun _ => unif Y) (p.via (forget φ))) e) (fun r => ind r.1) =
      win (tables φ true) (Apart.closing E p e) fun _ => none := by
    have look (x : X) (T : X → Option Y) : keeps (V := RO) (fun _ => unif Y) (.inr x) T = Suite.lookup T x := by
      unfold Suite.lookup; simp only [keeps]; cases T x <;> rfl
    rw [aside, serve_via]
    refine Apart.serve_closing E _ (fun _ _ => rfl) ?_ p _ e
    rintro (x | x) T e
    · exact (congrArg (lawWith _ · e) ((serve_call ..).trans (look x T))).trans (Apart.lookup_law E T x e)
    · rw [forget, Apart.ask_serve, look, lawWith_map, Apart.lookup_law, tables, if_pos rfl, PMF.map_comp, PMF.map_comp]; rfl
  have idl (e : E.σ) : mean (lawWith E.answer (Prod.fst <$> p.serve (ideal φ) fun _ => none) e) (fun r => ind r.1) =
      win (tables φ false) (Apart.closing E p e) fun _ => none := by
    refine Apart.serve_closing E _ (fun _ _ => rfl) ?_ p _ e
    rintro (x | x) T e
    exacts [Apart.lookup_law E T x e, (PMF.pure_map (·, e) _).symm]
  have calls (e) : (Apart.closing E p e).Calls Sum.isRight n := calls_inside _ _ (hp.of_le fun y => by cases y <;> exact id) e
  have fin : (n * (Fintype.card Tag : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have val : (n * (Fintype.card Tag : ℝ≥0∞)⁻¹).toReal = n / Fintype.card Tag := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [Env.pr_eq_mean, Env.pr_eq_mean, funext real, funext idl, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', ← val]
  exact ⟨toReal_le_add (mean_ne_top _ fun _ => win_le_one ..) fin ((mean_mono _ fun e _ => real_le hφ _ (calls e) _).trans_eq (mean_add_const ..)),
    toReal_le_add (mean_ne_top _ fun _ => win_le_one ..) fin ((mean_mono _ fun e _ => ideal_le hφ _ (calls e) _).trans_eq (mean_add_const ..))⟩
end MoulinUnaided.EngineWire.Probed
