import Common.Ladder.Statement.Loss
import Common.Ladder.Proof.Law
import Common.Tools.Hybrid
/-! # Proofs of the prices of swapping distributions -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A : Type} {R : Q → Type}

theorem events : Events := fun _ p p' X =>
  ⟨event_le_add_statDist p p' X, fun _ h => h.event_le X, fun _ ha hR => event_rpow_le_renyi ha hR X⟩

theorem chain : Chain := by
  intro Q α σ R h h' o p N s same c
  have keep : ∀ x (s : σ), True → ∀ r ∈ (h x s).support, True := fun _ _ _ _ _ => trivial
  have same' : ∀ x (s : σ), True → ¬ o x → h x s = h' x s := fun x s _ m => same x s m
  refine ⟨fun ε e hε => statDist_lawWith keep same' e (fun x s _ _ => hε x s) p N s c trivial,
    fun k hk k1 => ratioLe_lawWith keep same' k1 (fun x s _ m => hk x s m) p N s c trivial,
    fun a r ha r1 hr => renyi_lawWith keep same' ha r1 (fun x s _ m => hr x s m) p N s c trivial⟩

theorem products : Products := by
  refine ⟨fun β n p p' => ⟨statDist_each n p p', fun k hk => ratioLe_each n p p' k hk,
    fun a ha => renyi_each ha n p p'⟩, fun p1 p1' p2 p2' => ⟨statDist_indep₂ .., fun k h1 h2 => ?_,
    fun a r ha h1 h2 => ?_⟩, fun β γ p p' f => ⟨statDist_bind_left p p' f, fun k h => h.bind_left f,
    fun a ha => renyi_bind_left ha p p' f⟩⟩
  · simpa [← pow_add] using ratioLe_indep₂ h1 h2
  · simpa [← pow_add] using renyi_indep₂ ha h1 h2

/-- The distribution of a game that draws from `χ` after `pre`. -/
theorem law_under {β} (E : Env Q R) (pre : Prog Q R A) (χ : A → PMF β) (win : A → β → Prog Q R Prop) :
    E.law (do let a ← pre; win a (← sample (χ a))) = E.start.bind fun s => (lawWith E.answer pre s).bind fun r =>
      (χ r.1).bind fun b => (lawWith E.answer (win r.1 b) r.2).map Prod.fst := by
  unfold Env.law
  congr 1; funext s
  rw [lawWith_bind, PMF.map_bind]
  congr 1; funext r
  rw [lawWith_sample_bind, PMF.map_bind]
theorem under_eq {β} (E : Env Q R) (pre : Prog Q R A) (χ : A → PMF β) (win : A → β → Prog Q R Prop) :
    under E pre χ win = (E.law (do let a ← pre; win a (← sample (χ a))) True).toReal := rfl

theorem swap : Swap := by
  intro Q A β R E pre χ χ' win
  rw [under_eq, under_eq, law_under, law_under]
  refine ⟨fun ε hε e => ?_, fun k k0 hk => ?_, fun a r ha r0 hr => ?_⟩
  · exact (abs_apply_sub_le _ _ True).trans (statDist_bind_right _ fun s _ => statDist_bind_right _ fun r _ =>
      (statDist_bind_left _ _ _).trans (hε r.1))
  · refine RatioLe.apply_toReal_le k0 ?_ True
    exact RatioLe.bind_right _ fun s _ => RatioLe.bind_right _ fun r _ => (hk r.1).bind_left _
  · have hR : renyi a (E.start.bind fun s => (lawWith E.answer pre s).bind fun r =>
        (χ r.1).bind fun b => (lawWith E.answer (win r.1 b) r.2).map Prod.fst)
        (E.start.bind fun s => (lawWith E.answer pre s).bind fun r =>
        (χ' r.1).bind fun b => (lawWith E.answer (win r.1 b) r.2).map Prod.fst) ≤ .ofReal r :=
      renyi_bind_right ha _ fun s _ => renyi_bind_right ha _ fun r' _ => (renyi_bind_left ha _ _ _).trans (hr r'.1)
    exact toReal_apply_le_renyi ha r0 hR True

theorem conditioned : Conditioned := by
  refine ⟨fun β χ test => ⟨ratioLe_given χ test, statDist_given_le χ test⟩, fun W full χ test ω B π hπ hl => ?_⟩
  let win : Rho × Mat → Pair → Prog W.Q W.R Prop := fun a s =>
    B (a, shown full (image a.2 s)) >>= fun x => accepts W.hash ω (.of a (shown full (image a.2 s))) x.1 x.2
  have e (χ : PMF Pair) : W.nma full χ ω B = under W.env W.matrix (fun _ => χ) win := by
    simp only [World.nma, SigScheme.nma, World.mldsa, under, bind_assoc, pure_bind, win]
  rw [e, e, le_div_iff₀ hπ, mul_comm]
  have k := ((swap W.Q (Rho × Mat) Pair W.R W.env W.matrix (fun _ => given χ test) (fun _ => χ) win).2.1 π⁻¹
    (inv_nonneg.2 hπ.le) fun _ => (ratioLe_given_of_le hl).mono (by rw [ENNReal.ofReal_inv_of_pos hπ]))
  have := mul_le_mul_of_nonneg_left k hπ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul] at this
end Common.Ladder
