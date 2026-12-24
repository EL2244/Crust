import Common.Hops.Proof.BoxBase
import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Table
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.Kit.Blend
open Classical Function Common
open scoped ENNReal
variable {X α β : Type} {Y : X → Type}

theorem le_one {L R : PMF β} {c : ℝ≥0∞} (h : ∀ y, c * R y ≤ L y) : c ≤ 1 := by
  have := ENNReal.tsum_le_tsum h
  rwa [ENNReal.tsum_mul_left, R.tsum_coe, L.tsum_coe, mul_one] at this
def patch {L R : PMF β} {c : ℝ≥0∞} (h : ∀ y, c * R y ≤ L y) : PMF (Option β) :=
  ⟨fun o => o.elim c fun y => L y - c * R y, by
    have e : ∑' y, c * R y = c := by rw [ENNReal.tsum_mul_left, R.tsum_coe, mul_one]
    refine ENNReal.summable.hasSum_iff.2 ?_
    rw [← (Equiv.optionEquivSumPUnit.{0} β).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, Option.elim, tsum_fintype,
      Finset.univ_unique, Finset.sum_singleton]
    conv_lhs => enter [2]; rw [← e]
    rw [← ENNReal.tsum_add]; simp only [tsub_add_cancel_of_le (h _), L.tsum_coe]⟩
theorem patch_none {L R : PMF β} {c : ℝ≥0∞} (h : ∀ y, c * R y ≤ L y) : patch h none = c := rfl
theorem patch_some {L R : PMF β} {c : ℝ≥0∞} (h : ∀ y, c * R y ≤ L y) (y : β) : patch h (some y) = L y - c * R y := rfl
theorem tsum_option (f : Option β → ℝ≥0∞) : ∑' o, f o = f none + ∑' y, f (some y) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} β).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable, add_comm]
  simp
theorem mix {L R : PMF β} {c : ℝ≥0∞} (h : ∀ y, c * R y ≤ L y) :
    ((patch h).bind fun o => R.map (o, ·)).map (fun v => v.1.getD v.2) = L := by
  rw [PMF.map_bind]
  ext y
  have e (o : Option β) : (R.map (o, ·)).map (fun v : Option β × β => v.1.getD v.2) = o.elim R .pure := by
    rw [PMF.map_comp]
    cases o with
    | none => exact PMF.map_id _
    | some z => exact PMF.map_const _ _
  simp only [PMF.bind_apply, e, tsum_option, Option.elim, patch_none, patch_some]
  rw [tsum_eq_single y fun z hz => by simp [PMF.pure_apply, hz.symm], PMF.pure_apply_self, mul_one,
    add_tsub_cancel_of_le (h y)]
theorem patch_some_le {L R : PMF β} {c : ℝ≥0∞} (h : ∀ y, c * R y ≤ L y) : (patch h).map Option.isSome true = 1 - c := by
  have one := (patch h).tsum_coe
  rw [tsum_option, patch_none] at one
  rw [PMF.map_apply, tsum_option]
  simp only [Option.isSome_none, Option.isSome_some, Bool.true_eq_false, if_false, if_true, zero_add]
  exact ENNReal.eq_sub_of_add_eq ((le_one h).trans_lt ENNReal.one_lt_top).ne ((add_comm ..).trans one)

abbrev Cells (Y : X → Type) : Empty ⊕ X ⊕ X → Type := Two Nothing (Two (fun x => Option (Y x)) Y)
def reading : Bool → (x : X) → Prog _ (Cells Y) (Y x)
  | true, x => .ask (.inr (.inl x)) fun o => .ask (.inr (.inr x)) fun y => .ret (o.getD y)
  | false, x => .ask (.inr (.inr x)) .ret
def hits (x : X) : Prog _ (Cells Y) Bool := .ask (.inr (.inl x)) fun o => .ret o.isSome
variable (P : (x : X) → PMF (Option (Y x))) (R : (x : X) → PMF (Y x))
def cellLaw : (z : Empty ⊕ X ⊕ X) → PMF (Cells Y z) := laws (fun e => e.elim) (laws P R)
abbrev host : Hide.Host Nothing Y (Cells Y) :=
  ⟨Unit, cellLaw P R, pure (), fun e => e.elim, fun b _ => reading b, fun _ => hits⟩
theorem host_ok : (host P R).Ok := by
  refine ⟨fun b _ p => ?_, fun _ p => fun _ => trivial, fun g _ p h => ?_⟩
  · cases b <;> simp [reading, NoDraw]
  · have e : PMF.pure (g (.inr (.inl p))).isSome = PMF.pure false := h
    have := congrArg (fun q : PMF Bool => q true) e
    show PMF.pure ((g (.inr (.inl p))).getD _) = PMF.pure _
    cases c : g (.inr (.inl p)) with
    | none => rfl
    | some y => simp [c] at this
def first : Empty ⊕ X ⊕ X → Bool | .inr (.inl _) => true | _ => false
theorem fresh {ρ : ℝ≥0∞} (rare : ∀ x, (P x).map Option.isSome true ≤ ρ) (q : Prog _ (Cells Y) (Option X))
    (h : Law.Calls first q 0) (T : Tab (Cells Y)) (e : ∀ p, T (.inr (.inl p)) = none) :
    lazy (cellLaw P R) (q >>= fun o => o.elim (pure false) hits) T true ≤ ρ := by
  have mean {γ : Type} (p : PMF γ) (f : γ → PMF Bool) (k : ∀ b ∈ p.support, f b true ≤ ρ) : p.bind f true ≤ ρ :=
    (bind_true p f).trans_le ((avg_le_avg k).trans (avg_const ..).le)
  induction q generalizing T with
  | ret o =>
    rcases o with _ | p
    · show (PMF.pure false) true ≤ _; simp
    · show lazy _ (.ask (.inr (.inl p)) fun o => .ret o.isSome) T true ≤ _
      rw [lazy_ask_none _ (e p)]; exact rare p
  | draw p k ih => exact mean p _ fun b hb => ih b (h b hb) T e
  | ask z k ih =>
    have nz : ∀ p, z ≠ .inr (.inl p) := fun p c => by subst c; exact absurd h.1 (by simp [first])
    have h' (r) : Law.Calls first (k r) 0 := Law.calls_mono (h.2 r) (Nat.sub_le ..)
    show lazy _ (.ask z fun r => k r >>= _) T true ≤ _
    cases c : T z with
    | some v => rw [lazy_ask_some _ c]; exact ih v (h' v) T e
    | none =>
      rw [lazy_ask_none _ c]
      exact mean _ _ fun v _ => ih v (h' v) _ fun p => (Moment.upd_ne (nz p).symm).trans (e p)
def answers (b : Bool) : (c : Hide.Call Empty X) → Prog _ (Cells Y) (c.Reply Nothing Y)
  | .send e => e.elim | .ask p | .look p => reading b p
theorem chance_eq (b : Bool) (D : Hide.Player Nothing Y α) (out : α → Prog _ (Cells Y) Bool) :
    Hide.chance (host P R) b D (fun a _ => out a) = (lazy (cellLaw P R) (D.via (answers b) >>= out) (fun _ => none) true).toReal := by
  have e : (host P R).answer b = fun x s => (·, s) <$> answers b x := by funext x s; rcases x with e | p | p; exacts [e.elim, rfl, rfl]
  unfold Hide.chance
  show (lazy _ (D.serve ((host P R).answer b) () >>= fun r => out r.1) _ true).toReal = _
  rw [e, Rule.serve_via, bind_map_left]
theorem host_hidden {μ : ℝ} (m : 0 ≤ μ) (rare : ∀ x, (P x).map Option.isSome true ≤ .ofReal μ) :
    Hide.Hidden (host P R) μ := fun D => by
  refine (le_of_eq (chance_eq P R false D fun o => o.elim (pure false) hits)).trans
    (ENNReal.toReal_le_of_le_ofReal m (fresh P R rare _ ?_ _ fun _ => rfl))
  induction D with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => rcases x with e | p | p; exacts [e.elim, ⟨le_rfl, fun _ => ih _⟩, ⟨le_rfl, fun _ => ih _⟩]
end Rime.Kit.Blend
