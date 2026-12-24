import LookupBox.GaussianStep
/-! The hop lemma with k secrets: one flood f, beta bounding each secret's part of N alone. Fixed (W, N), ideal samplers. -/
open Matrix
set_option linter.unusedSectionVars false
namespace LookupBox.Gauss
noncomputable section
variable {r n0 : ℕ} {U U0 Kk : Type} [AddCommGroup U] [Fintype U] [AddCommGroup U0] [Fintype U0] [AddCommGroup Kk]
/-- A share secret x_j = (S_j, its errors): samples La x + m (m = the word carried, g S_(j-1)), part N of the hint, g x carried by the next. -/
structure Layer (U : Type) [AddCommGroup U] (r : ℕ) where
  n : ℕ
  La : V n →+ U × Unit
  N : Matrix (Fin r) (Fin n) ℤ
  g : V n → U
abbrev Tl (U : Type) (r : ℕ) := PMF (List (U × Unit) × V r)
variable (s a b : ℝ)
/-- real samples for the listed secrets, then k -/
def wrap : List (Layer U r) → (U → Tl U r) → U → Tl U r
  | [], k, m => k m
  | c :: l, k, m => (sph c.n a).bind fun x => (wrap l k (c.g x)).map fun p => ((c.La x + (m, 0)) :: p.1, p.2 + c.N *ᵥ x)
/-- uniform samples; the secrets still enter the hint -/
def other : List (Layer U r) → Tl U r
  | [] => PMF.pure ([], 0)
  | c :: l => (other l).bind fun p => (PMF.uniformOfFintype U).bind fun u => (sph c.n a).map fun x => ((u, ()) :: p.1, c.N *ᵥ x + p.2)
def ideal (l : List (Layer U r)) : Tl U r := (other a l).bind fun p => (sph r b).map fun f => (p.1, f + p.2)
/-- the reduction inside the hop on c -/
def inner (c : Layer U r) (suf : List (Layer U r)) (ch : U × Unit) (m : U) : Tl U r :=
  (other a suf).bind fun p => (red c.N s a b c.La m ch).map fun y => (y.1 :: p.1, y.2 + p.2)
variable (La0 : V n0 →+ U0 × Kk) (N0 : Matrix (Fin r) (Fin n0) ℤ) (g0 : V n0 → U)
/-- the secret s outside: rows with the message mu, own keys, then k -/
def out (μ : U0) (k : U → Tl U r) : PMF ((U0 × Kk) × List (U × Unit) × V r) :=
  (sph n0 a).bind fun x => (k (g0 x)).map fun p => (La0 x + (μ, 0), p.1, p.2 + N0 *ᵥ x)
/-- A's view (w, h), real on pre, uniform on suf; hyb mu L [] is the real view -/
def hyb (μ : U0) (pre suf : List (Layer U r)) := out a La0 N0 g0 μ (wrap a pre fun _ => ideal a b suf)
def redS (μ : U0) (pre : List (Layer U r)) (c : Layer U r) (suf : List (Layer U r)) (ch : U × Unit) := out a La0 N0 g0 μ (wrap a pre (inner s a b c suf ch))
def red0 (μ : U0) (L : List (Layer U r)) (ch : U0 × Kk) : PMF ((U0 × Kk) × List (U × Unit) × V r) :=
  (other a L).bind fun p => (red N0 s a b La0 μ ch).map fun y => (y.1, p.1, y.2 + p.2)
/-- signed advantages of the reductions on S_k, .., S_1 (the list is reversed); signed, so that they average over (W, N, mu) -/
def advS (μ : U0) (E : Set ((U0 × Kk) × List (U × Unit) × V r)) : List (Layer U r) → List (Layer U r) → ℝ
  | [], _ => 0
  | c :: rp, suf => Pr ((chReal s c.La).bind (redS s a b La0 N0 g0 μ rp.reverse c suf)) E
      - Pr ((chIdeal s c.La).bind (redS s a b La0 N0 g0 μ rp.reverse c suf)) E + advS μ E rp (c :: suf)
def adv0 (μ : U0) (E : Set ((U0 × Kk) × List (U × Unit) × V r)) (L : List (Layer U r)) : ℝ :=
  Pr ((chReal s La0).bind (red0 s a b La0 N0 μ L)) E - Pr ((chIdeal s La0).bind (red0 s a b La0 N0 μ L)) E

theorem wrap_app (l l' : List (Layer U r)) (k m) : wrap a (l ++ l') k m = wrap a l (wrap a l' k) m := by
  induction l generalizing m with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, wrap, ih]
theorem wrap_cl {x y} (l : List (Layer U r)) {k k'} (h : ∀ m, Cl x y (k m) (k' m)) (m) : Cl x y (wrap a l k m) (wrap a l k' m) := by
  induction l generalizing m with
  | nil => exact h m
  | cons c l ih => exact Cl.under _ fun x => (ih _).bind _
theorem wrap_bind {α : Type} (p : PMF α) (l : List (Layer U r)) (k : α → U → Tl U r) (m) :
    (p.bind fun ch => wrap a l (k ch) m) = wrap a l (fun m => p.bind fun ch => k ch m) m := by
  induction l generalizing m with
  | nil => rfl
  | cons c l ih => simp only [wrap, ← ih, PMF.map_bind]; exact PMF.bind_comm ..
theorem bind_redS (p : PMF (U × Unit)) (μ pre c suf) : p.bind (redS s a b La0 N0 g0 μ pre c suf) =
    out a La0 N0 g0 μ (wrap a pre fun m => (other a suf).bind fun q => (p.bind (red c.N s a b c.La m)).map fun y => (y.1 :: q.1, y.2 + q.2)) := by
  have t : (fun m => p.bind fun ch => inner s a b c suf ch m) =
      fun m => (other a suf).bind fun q => (p.bind (red c.N s a b c.La m)).map fun y => (y.1 :: q.1, y.2 + q.2) := by
    funext m; simp only [inner, PMF.map_bind]; exact PMF.bind_comm ..
  rw [← t]
  simp only [out, ← wrap_bind, PMF.map_bind]; exact PMF.bind_comm ..

def Ok (β : ℝ) {n : ℕ} (N : Matrix (Fin r) (Fin n) ℤ) : Prop := ∀ w, (NR N *ᵥ w) ⬝ᵥ (NR N *ᵥ w) ≤ β ^ 2 * (w ⬝ᵥ w)
variable {s a b} {β t lam : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hl : s⁻¹ + t⁻¹ ≤ lam) (he : eps lam < 1)
  (hw : a⁻¹ + β ^ 2 / b ≤ (s + t)⁻¹)
include hs ha hb ht hl he hw

/-- The hop on S_j: real side within the Gaussian step, ideal side EXACTLY the next hybrid (the same f). -/
theorem hopS (μ pre) (c : Layer U r) (suf) (hc : Ok β c.N) :
    Cl (lo lam ^ c.n) (hi lam ^ c.n) (hyb a b La0 N0 g0 μ (pre ++ [c]) suf) ((chReal s c.La).bind (redS s a b La0 N0 g0 μ pre c suf)) ∧
    (chIdeal s c.La).bind (redS s a b La0 N0 g0 μ pre c suf) = hyb a b La0 N0 g0 μ pre (c :: suf) := by
  rw [bind_redS, bind_redS]
  constructor
  · refine Cl.under _ fun x => Cl.bind ?_ _
    rw [wrap_app]
    refine wrap_cl a pre (fun m => ?_) _
    have : wrap a [c] (fun _ => ideal a b suf) m = (other a suf).bind fun q => (view c.N a b c.La m).map fun y => (y.1 :: q.1, y.2 + q.2) := by
      simp only [wrap, ideal, view, real, PMF.map_bind, PMF.map_comp, Function.comp_def, add_right_comm _ _ (c.N *ᵥ _)]
      exact PMF.bind_comm ..
    rw [this, red_real]
    exact Cl.under _ fun q => ((gauss_step hs ha hb ht hl he hc hw).bind _).bind _
  · unfold hyb; congr 2; funext m
    have : (chIdeal s c.La).bind (red c.N s a b c.La m) =
        ((sim c.N s a b).map Prod.snd).bind fun h => (PMF.uniformOfFintype U).map fun u => ((u, ()), h) := by
      rw [red_ideal, PMF.bind_map]; rfl
    simp only [this, sim_snd, ideal, other, real, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, add_assoc]
    congr 1; funext q
    rw [PMF.bind_comm (PMF.uniformOfFintype U)]
    congr 1; funext x
    exact PMF.bind_comm ..

theorem chain (μ E) : ∀ (rp suf : List (Layer U r)), (∀ c ∈ rp, Ok β c.N) →
    |Pr (hyb a b La0 N0 g0 μ rp.reverse suf) E - Pr (hyb a b La0 N0 g0 μ [] (rp.reverse ++ suf)) E
      - advS s a b La0 N0 g0 μ E rp suf| ≤ 2 * ((rp.map (·.n)).sum * eps lam)
  | [], suf, _ => by simp [advS]
  | c :: rp, suf, h => by
    obtain ⟨h1, h2⟩ := hopS La0 N0 g0 hs ha hb ht hl he hw μ rp.reverse c suf (h c (.head _))
    have i := abs_le.1 (chain μ E rp (c :: suf) fun d m => h d (.tail _ m))
    have j := abs_le.1 (h1.dist (lt_of_lt_of_le (by positivity) hl) he E)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, advS, h2, List.map_cons, List.sum_cons, Nat.cast_add]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The views (w, h) for mu and for 0 differ by the 2k signed advantages, up to 4 eps, eps = (dim x) eps(lam), for the WHOLE key set. -/
theorem hint_hiding (L : List (Layer U r)) (hL : ∀ c ∈ L, Ok β c.N) (h0 : Ok β N0) (μ E) :
    |Pr (hyb a b La0 N0 g0 μ L []) E - Pr (hyb a b La0 N0 g0 0 L []) E -
      (advS s a b La0 N0 g0 μ E L.reverse [] + adv0 s a b La0 N0 μ E L - adv0 s a b La0 N0 0 E L - advS s a b La0 N0 g0 0 E L.reverse [])|
        ≤ 4 * ((n0 + (L.map (·.n)).sum) * eps lam) := by
  have c (μ) := abs_le.1 (chain La0 N0 g0 hs ha hb ht hl he hw μ E L.reverse [] fun c m => hL c (List.mem_reverse.1 m))
  simp only [List.reverse_reverse, List.append_nil, List.map_reverse, List.sum_reverse] at c
  have bd (p : PMF (U0 × Kk)) (μ) : p.bind (red0 s a b La0 N0 μ L) =
      (other a L).bind fun q => (p.bind (red N0 s a b La0 μ)).map fun y => (y.1, q.1, y.2 + q.2) := by
    simp only [PMF.map_bind]; exact PMF.bind_comm ..
  have l (μ) : |Pr (hyb a b La0 N0 g0 μ [] L) E - Pr ((chReal s La0).bind (red0 s a b La0 N0 μ L)) E| ≤ 2 * (n0 * eps lam) := by
    have : hyb a b La0 N0 g0 μ [] L = (other a L).bind fun q => (view N0 a b La0 μ).map fun y => (y.1, q.1, y.2 + q.2) := by
      simp only [hyb, out, wrap, ideal, view, real, PMF.map_bind, PMF.map_comp, Function.comp_def, add_right_comm _ _ (N0 *ᵥ _)]
      exact PMF.bind_comm ..
    rw [this, bd, red_real]
    exact (Cl.under _ fun q => ((gauss_step hs ha hb ht hl he h0 hw).bind _).bind _).dist (lt_of_lt_of_le (by positivity) hl) he E
  have e : (chIdeal s La0).bind (red0 s a b La0 N0 μ L) = (chIdeal s La0).bind (red0 s a b La0 N0 0 L) := by rw [bd, bd, red_ideal, red_ideal]
  rw [adv0, adv0, e]
  have l1 := abs_le.1 (l μ); have l2 := abs_le.1 (l 0)
  exact abs_le.2 ⟨by linarith [c μ, c 0], by linarith [c μ, c 0]⟩
end
end LookupBox.Gauss
