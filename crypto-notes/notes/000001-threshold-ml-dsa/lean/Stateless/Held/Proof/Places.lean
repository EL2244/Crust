import Stateless.Held.Statement.Places
import Stateless.Held.Proof.Tables
import Stateless.Proof.Widened
/-! # The two simulators have one law -/
noncomputable section
namespace Stateless.Held
open Classical Function Common Stateless.Steps
open Nunatak.Engine (B64 relCap Weights)
open scoped ENNReal
variable {P : Setup} {Z α τ : Type} {V : Z → Type}

/-- The point of the weights. -/
abbrev wAt (a : B64 × B64) : Own P := .inl (.weights a.1 a.2)
/-- Calls for weights read the function `G`. -/
def setW (G : B64 × B64 → Weights P.F) : (x : Z ⊕ Own P) → Prog (Z ⊕ Own P) (Two V (Own.Reply P)) (Two V (Own.Reply P) x)
  | .inr (.inl (.weights VP h)) => pure (G (VP, h))
  | x => call x
theorem setW_other (G : B64 × B64 → Weights P.F) {x : Own P} (h : ∀ a, x ≠ wAt a) : 
    setW (V := V) G (.inr x) = call (R := Two V (Own.Reply P)) (Sum.inr x) := by
  rcases x with x | x
  · cases x <;> first | rfl | exact absurd rfl (h (_, _))
  · rfl
/-- The function `G` under the weights of a table. -/
def under (U : Tab (Own.Reply P)) (G : B64 × B64 → Weights P.F) : B64 × B64 → Weights P.F := fun a => (U (wAt a)).getD (G a)
theorem wAt_inj {a b : B64 × B64} (h : wAt (P := P) a = wAt b) : a = b := by
  simp only [wAt, Sum.inl.injEq, Call.weights.injEq] at h; exact Prod.ext h.1 h.2

variable [Fintype (B64 × B64 → Weights P.F)]
theorem mean_setW (g : (z : Z) → τ → PMF (V z × τ)) (p : Prog (Z ⊕ Own P) (Two V (Own.Reply P)) α) (U U' : Tab (Own.Reply P))
    (e : ∀ x, (∀ a, x ≠ wAt a) → U x = U' x) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith g (p.serve (keeps (Own.law P)) U) t) (fun r => φ (r.1.1, r.2)) = mean (unif (B64 × B64 → Weights P.F)) fun G =>
      mean (lawWith g ((p.via (setW (under U G))).serve (keeps (Own.law P)) U') t) fun r => φ (r.1.1, r.2) := by
  induction p using Prog.induction_do generalizing U U' t with
  | hp a => simp only [serve_pure, via_pure, mean_lawWith_pure, mean_const]
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, mean_lawWith_sample_seq, ih _ U U' e]
    exact mean_comm _ _ _
  | hc x k ih =>
    simp only [serve_seq, serve_call, via_bind, via_call, mean_lawWith_seq]
    rcases x with z | x
    · simp only [setW, serve_call, keeps, mean_lawWith_map, lawWith_call, ih _ U U' e]
      exact mean_comm _ _ _
    by_cases hx : ∃ a, x = wAt a
    · obtain ⟨a, rfl⟩ := hx
      have s (G : B64 × B64 → Weights P.F) : setW (V := V) G (.inr (wAt a)) = pure (G a) := rfl
      simp only [s, serve_pure, mean_lawWith_pure]
      rcases hU : U (wAt a) with _ | v
      · rw [Steps.Ops.mean_update_unif a]
        simp only [keeps, hU, mean_lawWith_map, mean_lawWith_sample]
        refine congrArg₂ mean rfl (funext fun v => ?_)
        rw [ih v (update U (wAt a) (some v)) U' fun x h => (update_of_ne (h a) _ _).trans (e x h)]
        refine congrArg _ (funext fun G => ?_)
        have : under (update U (wAt a) (some v)) G = under U (@update _ _ (fun _ _ => propDecidable _) G a v) := funext fun b => by
          by_cases h : b = a
          · subst h; simp only [under, update_self, hU]; rfl
          · simp only [under, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ h, update_of_ne fun w => h (wAt_inj w)]
        have w : under U (@update _ _ (fun _ _ => propDecidable _) G a v) a = v := by simp only [under, update_self, hU]; rfl
        rw [this]
        generalize under U (@update _ _ (fun _ _ => propDecidable _) G a v) = G' at w ⊢
        subst w
        rfl
      · simp only [keeps, hU, mean_lawWith_pure]
        rw [ih v U U' e]
        refine congrArg (mean (unif (B64 × B64 → Weights P.F))) (funext fun G => ?_)
        have w : under U G a = v := by simp only [under, hU]; rfl
        exact congrArg (fun r => mean (lawWith g (((k r).via (setW (under U G))).serve (keeps (Own.law P)) U') t) _) w.symm
    · have hx : ∀ a, x ≠ wAt a := fun a h => hx ⟨a, h⟩
      simp only [setW_other _ hx, serve_call, keeps, ← e x hx]
      rcases hU : U x with _ | v
      · simp only [mean_lawWith_map, mean_lawWith_sample]
        rw [mean_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [ih v (update U x (some v)) (update U' x (some v)) fun y h => by
          by_cases w : y = x
          · subst w; simp only [update_self]
          · simp only [update_of_ne w, e y h]]
        have : under (update U x (some v)) = under U := funext₂ fun G b => by
          simp only [under, update_of_ne (hx b).symm]
        rw [this]
      · simp only [mean_lawWith_pure, ih _ U U' e]
theorem aside_setW (p : Prog (Z ⊕ Own P) (Two V (Own.Reply P)) α) : (aside (Own.law P) p).Same
    (sample (unif (B64 × B64 → Weights P.F)) >>= fun G => aside (Own.law P) (p.via (setW G))) := fun _ g t => ext_mean fun φ => by
  rw [aside, mean_lawWith_map, mean_setW g p _ _ fun _ _ => rfl, mean_lawWith_sample_seq]
  simp only [aside, mean_lawWith_map]
  rfl
omit [Fintype (B64 × B64 → Weights P.F)]

/-- Reads by place are answered by `G`, below the other tables. -/
def lifted (G : Spot → P.F.E) : (x : (Sessions.Ask ⊕ Spot) ⊕ Own P) →
    SimProg P (Two (Two Sessions.Ask.Reply fun _ => P.F.E) (Own.Reply P) x)
  | .inl (.inl a) => call (R := Two Sessions.Ask.Reply (Own.Reply P)) (.inl a)
  | .inl (.inr y) => pure (G y)
  | .inr x => call (R := Two Sessions.Ask.Reply (Own.Reply P)) (.inr x)
theorem aside_lifted (G : Spot → P.F.E) (p : Spread P α) :
    (aside (Own.law P) p).via (fixedAt G) = aside (Own.law P) (p.via (lifted G)) := by
  simp only [aside, via_map, via_serve, serve_via]
  congr 2
  funext x T
  rcases x with (a | y) | x
  · simp only [keeps, lifted, fixedAt, via_map, via_call, serve_call]
  · simp only [keeps, lifted, fixedAt, via_map, via_call, serve_pure, map_pure]
  · simp only [lifted, serve_call, keeps]
    split <;> simp only [via_pure, via_map, via_sample]
theorem spread_lifted (G : Spot → P.F.E) (x) : (spread x).via (lifted G) = setW (curry G) x := by
  rcases x with a | x | x
  · exact via_call _ _
  · cases x
    case weights VP h =>
      refine (via_each _ _).trans (.trans (congrArg (each relCap) (funext fun j => via_call _ _)) ?_)
      exact each_pure _
    all_goals exact via_call _ _
  · exact via_call _ _

theorem rest_same (H : Bytes → Out) (J : Party) (B : Reader P) (x U) :
    ((toSessionsAt H J B).rest x U).Same ((toSessions H J B.forger).rest x U) := by
  refine (aside_same _).trans (.trans ?_ (aside_setW _).symm)
  refine .trans (.of_eq (bind_congr fun G => ?_)) (.sample_unif_equiv (Equiv.curry _ _ _) _)
  rw [aside_lifted]
  simp only [Reader.forger, via_map, via_serve, serve_via]
  congr 3
  funext y z
  rcases y with a | y
  · simp only [whole, serve_call, via_via, spread_lifted]
    rfl
  · simp only [whole, serve_map, serve_call, host, Hook.sim, oracle, readAt, via_map, via_call, lifted, setW, map_pure]
    rfl

theorem listed_same (H : Bytes → Out) (J : Party) (B : Reader P) (k) :
    (Sessions.toListed H J (toSessionsAt H J B) k).Same (Sessions.toListed H J (toSessions H J B.forger) k) :=
  .right _ fun _ => .right _ fun _ => ((rest_same H J B _ _).serve _ _).map _

section Bound
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) {B B' : Listed.Forger} (e : ∀ k, (B k).Same (B' k))
include e
theorem play_same (a s ans) : (Listed.play H expandA J N B a s ans).Same (Listed.play H expandA J N B' a s ans) :=
  ((e _).serve _ _).left _
omit e in
theorem mlwe_congr (W : World) (χ) {D D' : W.Distinguisher (Vec 6 Fq)} (d : ∀ a b, (D a b).Same (D' a b)) : W.mlwe χ D = W.mlwe χ D' := by
  unfold World.mlwe lwe
  exact congrArg₂ (· - ·) (Prog.Same.pr (.right _ fun _ => .right _ fun _ => d _ _) _)
    (Prog.Same.pr (.right _ fun _ => .right _ fun _ => d _ _) _)
theorem bound_congr (L : ℕ) : Listed.bound65 H expandA J N B L = Listed.bound65 H expandA J N B' L := by
  have s : (World.plain H expandA).suf65 true L (Listed.toStock H expandA J N B L) =
      (World.plain H expandA).suf65 true L (Listed.toStock H expandA J N B' L) :=
    Prog.Same.pr (.right _ fun _ => ((((e _).serve _ _).map _).serve _ _).left _) _
  have a (τ) := mlwe_congr (.plain H expandA) maskKey (D := Listed.lateTest H expandA J N B τ) (D' := Listed.lateTest H expandA J N B' τ)
    fun _ _ => .right _ fun _ => play_same H expandA J N e _ _ _
  have b (f τ) := mlwe_congr (.plain H expandA) maskKey (D := Listed.detachTest H expandA J N B f τ)
    (D' := Listed.detachTest H expandA J N B' f τ) fun _ _ => .right _ fun _ => play_same H expandA J N e _ _ _
  have c (τ) := mlwe_congr (.plain H expandA) maskKey (D := Listed.maskTest H expandA J N B L τ)
    (D' := Listed.maskTest H expandA J N B' L τ) fun _ _ => .right _ fun _ => play_same H expandA J N e _ _ _
  simp only [← Listed.bound_eq, Listed.bound, s, a, b, c]
end Bound

theorem byPlace_of (h₁ : Unique65) (h₂ : UniqueLabels65) (h₃ : UniqueAll65) : ByPlace := by
  intro P H expandA J N m c n L B hB hL W bound
  simp only [bound, bound_congr H expandA J _ (listed_same H J B)]
  exact ⟨h₁ P H expandA J N c n L _ hB hL, h₂ P H expandA J m c n L _ hB hL, h₃ P H expandA J c n L _ hB hL⟩
end Stateless.Held
