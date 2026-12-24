import Graupel.Adaptive.Statement.Simulator
import Graupel.Adaptive.Proof.Hidden
import Common.Tools.Law
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Common.Gauss
open scoped ENNReal
variable {N : ℕ} {α S : Type} {ok : Value N → Prop}

/-! ## The simulator's box -/
/-- Centres that differ by a multiple of m reach the simulator as one value. -/
theorem wrap_add (m : ℕ) (x : ℝ) (k : ℤ) : wrap m (x + m * k) = wrap m x := by
  by_cases h : (m : ℝ) = 0
  · simp [h]
  rw [wrap, wrap, show (x + m * k) / m = x / m + k by field_simp, Int.floor_add_intCast]
  push_cast; ring
theorem gauss_wrap {s : ℝ} (hs : s ≠ 0) (m : ℕ) (u : ℝ) (G : ℤ → ℝ → ℝ≥0∞) :
    mean (gauss s (wrap m u)) (fun y => G (y % m) (y - wrap m u)) = mean (gauss s u) fun y => G (y % m) (y - u) := by
  have e : u = wrap m u + ((m * ⌊u / m⌋ : ℤ) : ℝ) := by simp only [wrap]; push_cast; ring
  conv_rhs => rw [e, ← gauss_map_add hs, mean_map]
  refine congrArg _ (funext fun y => ?_)
  rw [Int.add_mul_emod_self_left]
  congr 1
  push_cast; ring

/-- What the simulator keeps of an entry of the hidden box. -/
def rest (a : Value N × ℤ) : Rest N := ⟨a.1.σ, a.1.υ, a.1.H, a.2 - (∑ j ∈ a.1.H, a.1.c j + a.1.e)⟩

theorem simFall_eq (i : Fin N) : ∀ (s : List (Value N × ℤ)) (G : List (Option ℤ) × List (Rest N) → ℝ≥0∞),
    mean (simFall i (s.map fun a => (rest a, a.1.c i))) G =
      mean (fallAll (fun x => link x.σ x.υ x.c x.e x.H) i s) fun r => G (r.1, r.2.map rest)
  | [], G => by simp [simFall, fallAll]
  | (x, R) :: s, G => by
    by_cases g : x.Falls i
    · have g' : i ∈ (rest (x, R)).H ∧ 2 ≤ #(rest (x, R)).H := g
      simp only [List.map_cons, simFall, fallAll, if_pos g, if_pos g', mean_bind, mean_map, simFall_eq i s]
      refine congrArg _ (funext fun y => congrArg _ (funext fun r => ?_))
      have := add_sum_erase x.H x.c g.1
      simp only [rest, Value.less]
      congr 4
      push_cast
      linarith
    · have g' : ¬ (i ∈ (rest (x, R)).H ∧ 2 ≤ #(rest (x, R)).H) := g
      simp only [List.map_cons, simFall, fallAll, if_neg g, if_neg g', mean_map, simFall_eq i s]

theorem after_keeps {β : Type} (f : Value N → β) (h : ∀ x i, f (x.less i) = f x) (i : Fin N) (l : List (Value N)) :
    (l.map (after i)).map f = l.map f := by
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [comp, after]
  split_ifs
  exacts [h x i, rfl]

theorem boxBlind_holds : BoxBlind := by
  intro N α ok p hok
  suffices h : ∀ (g : α → ℝ≥0∞) (s : List (Value N × ℤ)), mean (lawWith (wired (hiddenBox ok)) p s) (fun r => g r.1) =
      mean (lawWith simBox (p.serve (tell ok) ((s.map Prod.fst).map Value.c)) (s.map rest)) fun r => g r.1.1 from
    ext_mean fun g => by simpa [result, simulated] using h g []
  intro g
  induction p with
  | ret a => intro s; simp only [Prog.serve, lawWith_ret, mean_pure]
  | draw d k ih => intro s; simp only [Prog.serve, lawWith_draw, mean_bind, ih]
  | ask z k ih =>
    intro s
    cases z with
    | corrupt i =>
      have z : (s.map rest).zip (((s.map Prod.fst).map Value.c).map (· i)) = s.map fun a => (rest a, a.1.c i) := by
        rw [List.map_map, List.map_map, List.zip_map']; rfl
      show mean (PMF.bind _ _) _ = mean (PMF.bind (simFall i _) _) _
      simp only [mean_bind, wired, hiddenBox, z, simFall_eq, ih]
      exact mean_congr _ fun r hr => by rw [fallAll_values _ i s r hr, after_keeps _ fun _ _ => rfl]; rfl
    | close x =>
      by_cases f : ok x
      swap
      · simp only [Prog.serve, tell, lawWith_ask, wired, hiddenBox, if_neg f, mean_bind, mean_map, mean_pure]
        exact ih _ s
      obtain ⟨h0, h1, h2⟩ := hok x f
      simp only [Prog.serve, tell, lawWith_ask, wired, hiddenBox, if_pos f, mean_bind, mean_map]
      show _ = mean (PMF.bind x.ν fun V => PMF.bind (simBox _ _) _) _
      simp only [mean_bind, simBox, mean_map]
      refine congrArg _ (funext fun V => Eq.trans ?_ (gauss_wrap (left_pos h0 h1 (card_pos.2 h2)).ne' x.m _ fun y n =>
        mean (lawWith simBox ((k y).serve (tell ok) (x.c :: (s.map Prod.fst).map Value.c)) (⟨x.σ, x.υ, x.H, n⟩ :: s.map rest))
          fun r => g r.1.1).symm)
      rw [add_assoc]
      exact congrArg _ (funext fun R => ih _ _)

/-! ## Sums modulo m as a change of the program -/
def cut : Prog (Ask N) Ask.Reply α → Prog (Ask N) Ask.Reply α
  | .ret a => .ret a
  | .draw d k => .draw d fun b => cut (k b)
  | .ask (.close x) k => .ask (.close x) fun R => cut (k (R % x.m))
  | .ask (.corrupt i) k => .ask (.corrupt i) fun r => cut (k r)

theorem Adds.cut {w : Ask N → ℝ} : ∀ {p : Prog (Ask N) Ask.Reply α} {W : ℝ}, Adds w p W → Adds w (cut p) W
  | .ret _, _, h => h
  | .draw _ _, _, h => fun b => (h b).cut
  | .ask (.close _) _, _, h => fun _ => (h _).cut
  | .ask (.corrupt _) _, _, h => fun _ => (h _).cut

theorem result_wired (box : (z : Ask N) → List S → PMF (z.Reply × List S)) (p : Prog (Ask N) Ask.Reply α) :
    result (wired box) p = result box (cut p) := by
  suffices h : ∀ s, lawWith (wired box) p s = lawWith box (cut p) s by rw [result, result, h]
  induction p with
  | ret a => intro s; rfl
  | draw d k ih => intro s; simp only [cut, lawWith_draw, ih]
  | ask z k ih => intro s; cases z <;> simp only [cut, lawWith_ask, wired, PMF.bind_map, comp_def, ih]

end Graupel.Adaptive
