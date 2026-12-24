import KeyMoves.Proof.SignerMoved
import KeyMoves.Proof.SignerSeen
import KeyMoves.Proof.Top

/-! # False points and shifts are rare beside the signer, and the join of both wins -/
noncomputable section
namespace KeyMoves
open Finset Function Common Common.KeyOnly Classical
open MoulinCores (Costs costs_iff)
open MoulinTables (Vault)
open scoped ENNReal
variable {T : Sorts} {D : Design T} {C : Picks T} {ρ : Rule T} {e₁ e₂ e₃ : ℝ} {α τ : Type} {g q₁ q₂ q₃ : ℕ} {v : T.V}

variable (h : (x : Bytes ⊕ CrewCalls (ρ.crew D C)) → τ → PMF (Two (fun _ => Out) (CrewCalls.Reply (ρ.crew D C)) x × τ))
/-- The calls of the adversary as an environment of the real world. It runs the host `h`, and tests working keys on the acts and replies so far. -/
def beside (v : T.V) (g : ℕ) : (x : (Bytes ⊕ CrewCalls (ρ.crew D C)) ⊕ Act T) → τ × List (Act T × Reply T) →
    Environment T (Below D C ρ (fun _ : Act T => Reply T) x × τ × List (Act T × Reply T))
  | .inl (.inl x), u => (fun r => (r.1, r.2, u.2)) <$> sample (h (.inl x) u.1)
  | .inl (.inr ⟨w, x⟩), u => if ∃ z, Seen D C u.2 z ∧ w.Test D z.1 g (testOf x) then (fun r => (r.1, r.2, u.2)) <$> sample (h (.inr ⟨w, x⟩) u.1)
      else pure (x.refuse, u)
  | .inr x, u => if x.reads then pure (none, u) else (fun r => (r, u.1, (x.keyAt g v, r) :: u.2)) <$> call (x.keyAt g v)
theorem watch_calls {A : Joint D C ρ α} {o : Act T → Bool} (e : ∀ x : Act T, o (x.keyAt g v) = o x) {n : ℕ} (c : Law.Calls (Sum.elim (fun _ => false) o) A n) (u) :
    Law.Calls o (Prod.fst <$> A.serve (beside h v g) u) n := by
  refine costs_iff.1 (Costs.serve ?_ (costs_iff.2 c) _).map
  rintro ((x | ⟨w, x⟩) | x) u
  exacts [(Costs.sample _ _).map, Costs.ite (Costs.sample _ _).map trivial, Costs.ite trivial (Costs.call (by simp [e])).map]
theorem watch_sim (hH : Injective D.H) (φ : (α × Noted T) × (Pos T → Option (Val T)) → ℝ≥0∞) (A : Joint D C ρ α) (z : Noted T) (l) (e : Seen D C l z.1) (Tb u) :
    mean (lawWith (under h (keeps fun _ : Pos T => unif (Val T))) (A.serve (moves D C ρ v g) z) (Tb, u)) (fun r => φ (r.1, r.2.1)) =
      mean (lawWith (table T) ((A.serve (beside h v g) (u, l)).serve (noting (keyed (real D C))) z) Tb) fun r => φ ((r.1.1.1, r.1.2), r.2) := by
  induction A generalizing z l Tb u with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]
  | draw p f ih => simp only [Prog.serve, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b z l e Tb u
  | ask x f ih =>
    rw [Prog.serve, Prog.serve, Law.serve_bind, lawWith_bind, mean_bind]
    refine Eq.trans ?_ ((congrArg (mean · _) (lawWith_bind ..)).trans (mean_bind ..)).symm
    have pass (y) (Tb) : under h (keeps fun _ : Pos T => unif (Val T)) (.inl y) (Tb, u) = (h y u).map fun r => (r.1, Tb, r.2) := by
      simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    rcases x with (x | ⟨w, x⟩) | x
    · simp only [moves, beside, serve_map, serve_sample, mean_lawWith_map, lawWith_call, pass, mean_map, mean_lawWith_sample]
      exact mean_congr _ fun r _ => ih _ z l e Tb _
    · simp only [moves, beside, e.test hH, opens_iff]
      split
      · simp only [serve_map, serve_sample, mean_lawWith_map, lawWith_call, pass, mean_map, mean_lawWith_sample]
        exact mean_congr _ fun r _ => ih _ z l e Tb _
      · simp only [serve_pure, mean_lawWith_pure]
        exact ih _ z l e Tb u
    · cases hx : x.reads
      · simp only [moves, noting, beside, hx, Bool.false_eq_true, if_false, law_table, serve_map, serve_call, mean_map, mean_lawWith_map]
        exact mean_congr _ fun r hr => ih _ _ _ (.step e (lawWith_leaves ((leaves_iff ..).2 fun _ => id) Tb r hr)) _ _
      · simp only [moves, beside, hx, if_true, serve_pure, mean_lawWith_pure]
        exact ih _ z l e Tb u
theorem inside_broken (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Joint D C ρ α}
    (h₁ : Law.Calls (Sum.elim (fun _ => false) Act.opensCoin) A q₁) (h₂ : Law.Calls (Sum.elim (fun _ => false) Act.weighs) A q₂)
    (h₃ : Law.Calls (Sum.elim (fun _ => false) Act.tests) A q₃) (u : τ) :
    mean (lawWith h (inside D C ρ v g A) u) (fun r => ind r.1.2) ≤ .ofReal (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃) := by
  have := false_rare hD hC (watch_calls (v := v) (g := g) h (fun x => by cases x <;> rfl) h₁ (u, [])) (watch_calls h (fun x => by cases x <;> rfl) h₂ _)
    (watch_calls h (fun x => by cases x <;> rfl) h₃ _) (fun b r => (b.1, r ∨ ¬ TrueState D C b.2.1.2 (statesOf b))) (·.2) fun _ _ => id
  rw [chance_eq_mean] at this
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal this))
  rw [mean_inside, lazy_eq_lawWith, mean_map]
  refine Eq.trans ?_ (mean_lawWith_seq (h := table T) ..).symm
  rw [course, serve_map, mean_lawWith_map]
  exact watch_sim h hD.names (fun r => mean (lawWith (table T) (broken D C r.1) r.2) fun b => ind b.1.2) A _ _ .start _ u

/-- A game with a second way to win. -/
theorem pr_either {κ β γ : Type} (μ : PMF κ) {a : κ → P γ} {a' : κ → P β} (π : γ → β) (b : γ → Prop) (F : κ → β → P Prop) (W : β → Prop → Prop) {ε : ℝ}
    (pos : 0 ≤ ε) (e : ∀ key {τ : Type} (H) (u : τ), lawWith H (π <$> a key) u = lawWith H (a' key) u ∧ mean (lawWith H (a key) u) (fun r => ind (b r.1)) ≤ .ofReal ε) :
    Pr (sample μ >>= fun key => a key >>= fun r => F key (π r) >>= fun x => pure (W (π r) x ∨ b r)) ≤
      Pr (sample μ >>= fun key => a' key >>= fun r => F key r >>= fun x => pure (W r x)) + ε := by
  obtain ⟨τ, H, u, pr⟩ : ∃ (τ : Type) (H : _) (u : τ), ∀ p : P Prop, Pr p = (mean (lawWith H p u) fun r => ind r.1).toReal :=
    ⟨_, (Env.random fun _ => unif Out).answer, fun _ => none, fun p => by
      rw [Pr, law_eq_lazy, lazy_eq_lawWith, ← mean_ind_eq, mean_map]; simp only [eq_iff_iff, iff_true]⟩
  rw [pr, pr]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) pos ?_
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq, ← mean_add_const]
  refine mean_mono _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_seq, ← (e key _ _).1, mean_lawWith_map]
  refine le_trans ?_ (add_le_add_right (e key H u).2 _)
  rw [← mean_add]
  refine mean_mono _ fun r _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_seq, ← mean_add_const]
  exact mean_mono _ fun x _ => by rw [mean_lawWith_pure, mean_lawWith_pure]; exact ind_or_le ..

theorem unforgeableMoved_of (many : UnforgeableMany) : UnforgeableMoved := by
  intro T D C ρ e₁ e₂ e₃ forms g Q A h m q₁ q₂ q₃ hD hC hρ hQ c₁ c₂ h₁ h₂ h₃
  refine le_trans ?_ (add_le_add_left (many _ _ ρ.rank Q (Prod.fst <$> inside D C ρ 0 g A) h m (crew_ok hC hρ) hQ
    (inside_calls (by rintro (x | x) <;> simp) c₁) (inside_calls (by rintro (x | x) <;> simp) c₂)) _)
  obtain ⟨p₁, p₂, p₃⟩ := (hD.rings (D.home 0).1.profile).errors
  refine pr_either _ (fun r : (((Bytes × Sig) × Prop) × Books _) × _ => ((r.1.1.1, r.1.2), r.2)) (·.1.1.2)
    (fun (key : KeyOnly.Key) r => accepts call 55 key.pub.pk r.1.1.1 r.1.1.2) (fun r x => x ∧ (∃ i, (r.1.2.1 i).key ≠ none) ∧ ∀ i, r.1.1.1 ∉ (r.1.2.1 i).signed)
    (by positivity) fun key _ H u => ⟨ext_mean fun φ => ?_, ?_⟩
  · unfold aroundAll
    rw [mean_lawWith_serve, mean_lawWith_serve, ← inside_same (v := forms key.2) _ hD hC, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve,
      mean_lawWith_serve]
    congr 4
    funext x z
    rcases x with x | ⟨i, x⟩ <;> rfl
  · unfold aroundAll
    rw [mean_lawWith_serve, mean_lawWith_serve]
    exact inside_broken _ hD hC h₁ h₂ h₃ _

end KeyMoves
