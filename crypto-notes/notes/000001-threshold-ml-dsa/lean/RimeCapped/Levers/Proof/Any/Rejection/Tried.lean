import RimeCapped.Levers.Proof.Any.Rejection.ToSimAct
import RimeCapped.Levers.Proof.Rejection.Tried
/-! # A search for a fit value in place of an exact draw, for teams -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row Follow
open RimeCapped.Reject (chal)
open Reject (seeking given_le_tries tries_fail)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t t' : Shared G}

/-- Two hosts on states of one type, whose steps differ by what a potential W loses. -/
theorem run_le_add {Q α σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop} (W : σ → ℝ≥0∞)
    (keep : ∀ c s, Inv s → ∀ r ∈ (h c s).support, Inv r.2)
    (step : ∀ c s, Inv s → ∀ ψ : R c × σ → ℝ≥0∞, (∀ r, ψ r ≤ 1) → mean (h c s) (fun r => ψ r + W r.2) ≤ mean (h' c s) ψ + W s)
    {φ : α × σ → ℝ≥0∞} (h1 : ∀ r, φ r ≤ 1) (B : Prog Q R α) : ∀ s, Inv s → mean (lawWith h B s) φ ≤ mean (lawWith h' B s) φ + W s := by
  induction B with
  | ret o => exact fun s _ => le_self_add
  | draw l k ih => intro s i; simp only [lawWith, mean_bind, ← mean_add_const]; exact mean_mono _ fun b _ => (ih b s i).trans (mean_add_const ..).ge
  | ask c k ih =>
    intro s i
    simp only [lawWith, mean_bind]
    exact (mean_mono _ fun r hr => ih r.1 _ (keep c s i r hr)).trans (step c _ i _ fun _ => mean_le_one _ fun _ => h1 _)
/-- The attempts that the holders may still draw. -/
def undrawn (t : Shared G) : ℕ := ∑ i ∈ univ \ G.C.1, (G.ρ.Qa - (t.books i).att)
theorem undrawn_le {c : Core.Call G} {x : Plan G c} (V : x.Valid key t) (L : x.Leads key κ g t t') : undrawn t' ≤ undrawn t := by
  refine sum_le_sum fun i _ => Nat.sub_le_sub_left ?_ _
  have up (j : Party G) (b : Books G.ρ) (e : (t.books j).att ≤ b.att) : (t.books i).att ≤ (update t.books j b i).att := by
    by_cases c : i = j
    · subst c; rwa [update_self]
    · rw [update_of_ne c]
  cases x
  case calm => obtain rfl := L; exact (V i).1.ge
  case draw => obtain ⟨_, _, rfl⟩ := L; exact up _ _ (Nat.le_succ _)
  case reveal n aim u v =>
    obtain ⟨_, _, _, rfl⟩ := L
    unfold Shared.revealed
    rcases t.log.aims n u aim with _ | z
    · exact le_rfl
    · simp only [Option.elim_some]; split_ifs <;> exact le_rfl
  case hash | refine | flag => obtain ⟨_, rfl⟩ := L; exact le_rfl
  case answer | release => obtain rfl := L; exact up _ _ le_rfl
  all_goals obtain rfl := L; exact le_rfl
theorem undrawn_drawn (W : Wf key t) {i slot join} (may : t.MayDraw i slot join) (l keys) : undrawn (t.drawn κ i slot join l keys) + 1 = undrawn t := by
  have m : i ∈ univ \ G.C.1 := mem_sdiff.2 ⟨mem_univ _, (mem_names.1 (W.next_mem may)).1⟩
  have := may.2.1.1
  rw [undrawn, undrawn, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m, sum_congr rfl fun j hj =>
    show G.ρ.Qa - ((t.drawn κ i slot join l keys).books j).att = G.ρ.Qa - (t.books j).att from congrArg (G.ρ.Qa - Books.att ·) (update_of_ne (ne_of_mem_erase hj) ..)]
  simp only [Shared.drawn, update_self, Books.drawn]
  omega
/-- Two laws of the arm that differ by δ move a step by at most δ for each attempt that it draws. -/
theorem early_le {p p' : PMF (Option Out)} {δ : ℝ≥0∞} (h : ∀ ψ : Option Out → ℝ≥0∞, (∀ v, ψ v ≤ 1) → mean p ψ ≤ mean p' ψ + δ) (W : Wf key t) (a b)
    {c : Core.Call G} (x : Plan G c) (V : x.Valid key t) (ψ : c.Reply × Whole G → ℝ≥0∞) (h1 : ∀ r, ψ r ≤ 1) :
    mean (earlyAct κ A g key p t a b x) (fun r => ψ r + undrawn r.2.1.1 * δ) ≤ mean (earlyAct κ A g key p' t a b x) ψ + undrawn t * δ := by
  have same (e : earlyAct κ A g key p t a b x = earlyAct κ A g key p' t a b x) :
      mean (earlyAct κ A g key p t a b x) (fun r => ψ r + undrawn r.2.1.1 * δ) ≤ mean (earlyAct κ A g key p' t a b x) ψ + undrawn t * δ := by
    rw [← e, ← mean_add_const]
    exact mean_mono _ fun r hr => add_le_add_right (mul_le_mul_left (Nat.cast_le.2
      (undrawn_le V ((early G g p).leads a b x r (act_eq κ A g key p t a b x ▸ hr)))) _) _
  cases x
  case draw i slot join =>
    rcases join with _ | j
    · exact same rfl
    simp only [earlyAct, Option.elim_some, arming, mean_bind, mean_map]
    rw [← mean_add_const]
    refine mean_mono _ fun k _ => ?_
    rw [← mean_add_const]
    refine mean_mono _ fun keys _ => ?_
    rw [← undrawn_drawn (κ := κ) W V (low k) keys, Nat.cast_add_one, add_mul, one_mul, add_comm _ δ, ← add_assoc]
    simp only [mean_add_const]
    refine add_le_add_left ?_ _
    rw [← mean_add_const]
    refine mean_mono _ fun f _ => ?_
    split_ifs
    exacts [h _ fun _ => h1 _, le_self_add]
  all_goals exact same rfl
theorem tried_le (K : Keeps) {N : ℕ} {δ : ℝ≥0∞} (f : (unif Out).toOuterMeasure {o | ¬ G.ρ.Fits (chal g o)} ^ N ≤ δ) (B : Core.Player G)
    {φ : Forgery → Shared G → ℝ≥0∞} (h1 : ∀ o t, φ o t ≤ 1) : (early G g ((fitLaw G.ρ (chal g)).map some)).value κ A g key φ B ≤
      (early G g (tries (seeking G.ρ g) N)).value κ A g key φ B + undrawn (Shared.start g : Shared G) * δ :=
  run_le_add (σ := Whole G) (h := (early G g ((fitLaw G.ρ (chal g)).map some)).host κ A g key) (h' := (early G g (tries (seeking G.ρ g) N)).host κ A g key)
    (Inv := fun s => Wf key s.1.1) (fun s => undrawn s.1.1 * δ) (fun c s W => (early G g _).host_wf K c s W) (fun c s W ψ h => (mean_host ..).le.trans
      ((early_le (fun _ h => (mean_map ..).le.trans ((given_le_tries _ _ h N).trans (add_le_add_right f _))) W _ _ _ (valid ..) ψ h).trans_eq
        (congrArg (· + _) (mean_host ..).symm))) (φ := fun r => φ r.1 r.2.1.1) (fun _ => h1 ..) B _ .start
attribute [local irreducible] tries Toss.value in
theorem tried_of (K : Keeps) : Tried := fun G κ ℓ F A g key hg B φ h1 => (tried_le K (tries_fail F.row.1 hg) B h1).trans_eq (by
  have : undrawn (Shared.start g : Shared G) = holders G * G.ρ.Qa := by
    simp only [undrawn, Shared.start, Books.empty, Nat.sub_zero, sum_const, card_holders F, smul_eq_mul]
  rw [this, stopTerm, div_eq_mul_one_div (holders G * G.ρ.Qa : ℝ), ENNReal.ofReal_mul (by positivity), ← Nat.cast_mul, ENNReal.ofReal_natCast])
end RimeCapped.Levers.Any.Teams
