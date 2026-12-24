import Flurry.Proof.ClockHook
import Flurry.Proof.Shift
/-! # The piece with the number `τ₀` may be drawn before the run -/
noncomputable section
open Common
namespace Flurry.Clock
open Classical Finset Function Shift
open scoped ENNReal
variable {G : Setting} {α ρ ρ' : Type} (g : Ora G) (A : Mat)

abbrev KeyPart (G : Setting) := Vec 6 Fq → Kept G → Prog (Bytes ⊕ Own G) (Plain G) (Vec 6 Fq × Kept G)
/-- The simulator with its own hints and the part `key` for a last opener. -/
abbrev keyed (key : KeyPart G) : Code G (Kept G) (Plain G) := guard (sim A { solo (trueKey A) with key := key })
/-- The distribution `T` does not read `key`, or it runs `key` once, at the count `n`, and then raises the count. -/
def Once (n : ℕ) (cnt : ρ → ℕ) (T : KeyPart G → PMF ρ) : Prop := (∀ k k', T k = T k') ∨
  ∃ (rest : Vec 6 Fq) (K : Kept G) (e : Seed → Vec 6 Fq × Kept G → ρ), K.count = n ∧
    (∀ k, T k = (unif Seed).bind fun y => (Common.fixed g (k rest K)).map (e y)) ∧ ∀ y r, cnt (e y r) = r.2.count + 1
theorem Once.map {n : ℕ} {cnt : ρ → ℕ} {cnt' : ρ' → ℕ} {T : KeyPart G → PMF ρ} (h : Once g n cnt T) (e : ρ → ρ')
    (he : ∀ r, cnt' (e r) = cnt r) : Once g n cnt' fun k => (T k).map e := by
  rcases h with h | ⟨rest, K, f, c, h, h'⟩
  · exact .inl fun k k' => congrArg _ (h k k')
  · exact .inr ⟨rest, K, fun y r => e (f y r), c, fun k => by simp only [h, PMF.map_bind, PMF.map_comp]; rfl,
      fun y r => (he _).trans (h' y r)⟩
theorem once_open (m : Mem G) (o : ℕ) (k : Key G) (K : Kept G) :
    Once g K.count (·.2.count) fun key => Common.fixed g (((keyed A key).open m o k).run K) := by
  dsimp only [keyed, guard, sim]
  simp only [act_run_bind, test_run, fx_bind, fx_pure, PMF.pure_bind]
  split_ifs with h1 h2
  · have pad := each_known (g := g)
      (v := fun j => if j ∈ k.D ∩ G.C then g (.inr (.pad (.piece k.grp j) (k.ds j))) else K.opens k.kid j)
      (f := fun j => if j ∈ k.D ∩ G.C then up (own (.pad (.piece k.grp j) (k.ds j))) else pure (K.opens k.kid j)) K fun j => by
        split_ifs <;> rfl
    refine .inr ⟨?t, K, ?fin, rfl, fun key => ?_, ?_⟩
    case' refine_1 =>
      simp only [act_run_bind, up_run, turnsOf, act_run_map, fx_bind, fx_map, fx_sample, fx_pure, get_run,
        PMF.bind_map, PMF.pure_bind, Function.comp_def, Option.map, pad, act_act_run, modify_run, act_run_pure]
      refine congrArg _ (funext fun sp => ?_)
      erw [fx_own, PMF.pure_bind]
      rfl
    exact fun _ _ => rfl
  all_goals exact .inl fun _ _ => rfl
theorem step_open {Q σ : Type} {R : Q → Type} (c : Code G σ R) (op) (rho : Rho) (x : Call G) : (¬ x matches .open ..) →
    step { c with «open» := op } rho A x = step c rho A x := by
  cases x <;> first | exact fun h => (h rfl).elim | exact fun _ => rfl
theorem keyed_eq (k k' : KeyPart G) : keyed A k = { keyed A k' with «open» := (keyed A k).open } := by
  dsimp only [keyed, guard, sim, solo]
theorem once_step (rho : Rho) (x : Call G) (s : Mem G × Kept G) :
    Once g s.2.count (·.2.2.count) fun key => atFixed g (keyed A key) rho A x s := by
  obtain ⟨m, K⟩ := s
  by_cases hx : (fun y : Call G => y matches .open ..) x
  swap
  · exact .inl fun k k' => by simp only [atFixed]; rw [keyed_eq A k k', step_open A _ _ rho x hx]
  cases x with
  | «open» o e' sum =>
    refine Eq.mpr (congrArg _ (funext fun key => (congrArg (Common.fixed g) (step_run (keyed A key) rho A m _ K)).trans
      (fx_map ..))) (Once.map g (cnt := fun r => r.2.count) ?_ _ fun _ => rfl)
    simp only [inner, act_run_bind, need_run, test_run, fx_bind, fx_pure, PMF.pure_bind]
    cases m.offers o with
    | none => exact .inl fun _ _ => rfl
    | some a =>
      simp only [fx_bind, fx_pure, PMF.pure_bind]
      split_ifs
      · have e (key : KeyPart G) : Common.fixed g (((keyed A key).callG (.key e')).run K) =
            .pure (some (g (.inr (.g (.key e')))), { K with log := (.inl (.key e'), g (.inr (.g (.key e')))) :: K.log }) := rfl
        simp only [fx_bind, e, PMF.pure_bind]
        refine Eq.mp (congrArg _ (funext fun key => ?_)) ((once_open g A m o (newKey e' a sum (g (.inr (.g (.key e')))))
          { K with log := (.inl (.key e'), g (.inr (.g (.key e')))) :: K.log }).map g (cnt' := fun r => r.2.count)
          (fun r => (r.1.map (·, m.afterOpen o (newKey e' a sum (g (.inr (.g (.key e')))))), r.2)) fun _ => rfl)
        refine congrArg _ (funext fun r => ?_)
        rcases r with ⟨_ | _, _⟩ <;> rfl
      · exact .inl fun _ _ => rfl
  | _ => simp at hx

variable (rho : Rho) (fin : α → Mem G × Kept G → ℝ≥0∞) {τ₀ : ℕ} {mk : Maker} (same : ∀ i, i ≠ τ₀ → mk i = trueKey A i)
include same
theorem step_same (b : Pair × Vec 6 Fq) (x : Call G) (s : Mem G × Kept G) (e : s.2.count ≠ τ₀) :
    atFixed g (own' A τ₀ b.1 b.2) rho A x s = atFixed g (code A mk) rho A x s := by
  rcases once_step g A rho x s with h | ⟨rest, K, f, c, h, -⟩
  · exact h (given A τ₀ b.1 b.2).key (ownKey mk)
  · refine (h (given A τ₀ b.1 b.2).key).trans (.trans ?_ (h (ownKey mk)).symm)
    simp only [given, if_neg (c ▸ e : K.count ≠ τ₀), ownKey, same _ (c ▸ e : K.count ≠ τ₀)]
theorem later (b : Pair × Vec 6 Fq) (p : Prog (Call G) Call.Reply α) : ∀ s : Mem G × Kept G, τ₀ < s.2.count →
    worth (atFixed g (own' A τ₀ b.1 b.2) rho A) fin p s = worth (atFixed g (code A mk) rho A) fin p s := by
  induction p with
  | ret a => intro s _; rw [worth_ret, worth_ret]
  | draw q k ih => intro s e; simp only [worth_draw, ih _ s e]
  | ask x k ih =>
    intro s e
    rw [worth_ask, worth_ask, step_same g A rho same b x s e.ne']
    exact mean_congr _ fun r hr => ih r.1 r.2 (e.trans_le (count_le g A rho mk x s r hr))
theorem ahead (l : PMF (Pair × Vec 6 Fq))
    (law : ∀ rest, ((gauss₂ G.π1 G.π2).bind fun s => (mk τ₀ rest s).map (s, ·)) = l) (p : Prog (Call G) Call.Reply α) :
    ∀ s, (mean l fun b => worth (atFixed g (own' A τ₀ b.1 b.2) rho A) fin p s) = worth (atFixed g (code A mk) rho A) fin p s := by
  induction p with
  | ret a => intro s; simp only [worth_ret, mean_const]
  | draw q k ih => intro s; simp only [worth_draw]; rw [mean_comm]; simp only [ih]
  | ask x k ih =>
    intro s
    simp only [worth_ask]
    have calm (e : ∀ b : Pair × Vec 6 Fq, atFixed g (own' A τ₀ b.1 b.2) rho A x s = atFixed g (code A mk) rho A x s) :
        (mean l fun b => mean (atFixed g (own' A τ₀ b.1 b.2) rho A x s) fun r =>
          worth (atFixed g (own' A τ₀ b.1 b.2) rho A) fin (k r.1) r.2) =
        mean (atFixed g (code A mk) rho A x s) fun r => worth (atFixed g (code A mk) rho A) fin (k r.1) r.2 := by
      simp only [e]; rw [mean_comm]; simp only [ih]
    by_cases hτ : s.2.count = τ₀
    swap
    · exact calm fun b => step_same g A rho same b x s hτ
    rcases once_step g A rho x s with h | ⟨rest, K, e, c, h, h'⟩
    · exact calm fun b => h (given A τ₀ b.1 b.2).key (ownKey mk)
    have h1 (b : Pair × Vec 6 Fq) : atFixed g (own' A τ₀ b.1 b.2) rho A x s = _ := h (given A τ₀ b.1 b.2).key
    have h2 : atFixed g (code A mk) rho A x s = _ := h (ownKey mk)
    have c' : K.count = τ₀ := c.trans hτ
    have past (b : Pair × Vec 6 Fq) (y : Seed) (t : Vec 6 Fq) (s' : Pair) := later g A rho fin same b (k (e y (t, { K with secret := update K.secret K.count s' })).1)
      (e y (t, { K with secret := update K.secret K.count s' })).2 (by
        exact ((Nat.lt_succ_self _).trans_eq (congrArg (· + 1) c'.symm)).trans_eq
          (h' y (t, { K with secret := update K.secret K.count s' })).symm)
    simp only [h1, h2, given, if_pos c', ownKey, fx_pure, fx_bind, fx_sample, mean_bind, mean_map, mean_pure, past, ← law rest]
    rw [c']
    refine .trans (congrArg _ (funext fun _ => mean_comm ..)) (mean_comm ..)
end Flurry.Clock
