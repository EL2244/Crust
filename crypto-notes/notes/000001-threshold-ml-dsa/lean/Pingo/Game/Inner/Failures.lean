import Pingo.Game.Inner.Failures.Keep
import Pingo.Game.Inner.Ledger.Merge
import Pingo.Game.Inner.Kernel

/-! # Pingo: a failed honest proof loses (stage 7 to stage 8) -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function MeasureTheory
open Common Coin Relation JointTest JointTest.Proof Ledger
open scoped ENNReal
namespace Failures
variable {Γ : Family} {C : Finset (Party Γ)} {l : Ledger Γ} {part : Parts Γ} {s : St Γ} {key : KeyOnly.Public}

theorem stage_eq {x : Inner Γ} (h : ∀ ct k j, x ≠ .prove ct k j) : stage C key part 7 l x s = stage C key part 8 l x s := by
  cases x <;> simp only [stage, opens, scores, St.commit, St.nonce, Nat.reduceLT, if_true, if_false]
  exact (h _ _ _ rfl).elim

theorem prove_step (f : Facts Γ C part) (hA : Smooths key.1.2) (i : Inv C part key.1.2 l s) (ct k j) (t : Fips)
    {φ : (Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × St Γ) × Fips → ℝ≥0∞} (one : ∀ r, φ r ≤ 1) :
    mean (lawWith fipsRo (proves C key part 7 l ct k j s) t) φ ≤
      mean (lawWith fipsRo (proves C key part 8 l ct k j s) t) φ + 2⁻¹ ^ 159 := by
  simp only [proves, Nat.reduceLT, if_true, if_false]
  generalize e : Option.bind (l.place ct) _ = y
  rcases y with _ | ⟨pid, b, L, a, w, c, o⟩
  · exact le_self_add
  obtain ⟨p, late, tw, sc⟩ : l.place ct = some (pid, b, L) ∧ s.late pid b k j = some a ∧ l.twist pid b k j = some w ∧
      l.scored pid b k j = some (c, o) := by
    simp only [Option.bind_eq_some_iff, Option.bind_eq_bind, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨_, _, _⟩, p, _, h1, _, h2, ⟨_, _⟩, h3, rfl, rfl, rfl, rfl, rfl, h⟩ := e
    cases h; exact ⟨p, h1, h2, h3⟩
  have g := i.2.2 _ _ _ _ _ late
  obtain ⟨L₁, e₁, hj, act, y, h, m₁, -, more⟩ := g.twist w tw
  obtain ⟨sent, m₂⟩ := more c o sc
  obtain ⟨fit, w', e', void⟩ := i.2.1.scored _ _ _ _ _ _ sc
  obtain rfl : L = L₁ := Option.some.inj ((place_layout p).symm.trans e₁)
  obtain rfl : w = w' := Option.some.inj (tw.symm.trans e')
  have bound := finish_fails f.draws hA (f.active L act) fit void g.u m₁ m₂
    (sums := (Relation.masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)).sums) (known := known C (s.at C L) L pid b k j)
    (fun m => by
      have := value_without_eq f.row f.few hj fun U => ((bitsAt (s.at C L) L pid b k j m U).toNat : ℤ)
      refine Or.imp (this.trans) (this.trans) ?_
      rw [known]
      cases bitsAt (s.at C L) L pid b k j m (keptSet f.row C L j) <;> simp)
    (sent.trans (congrArg _ (by rw [← Int.cast_natCast, mask_cast]; rfl)))
  simp only [Option.elim_some, mean_lawWith_sample_seq, mean_lawWith_pure]
  rw [← mean_add_const]
  refine mean_mono _ fun salt _ => (mean_le_add_bad _ (fun _ => one _) fun p _ n => ?_).trans (add_le_add le_rfl bound)
  rw [if_neg fun h => by omega, if_neg fun h => n h.2]
end Failures

theorem failures : Failures := Step.of_at (fun _ _ => by positivity) fun Γ C key part D N g f c => by
  by_cases hA : Smooths key.1.2
  swap
  · refine le_add_right (le_of_eq_of_le ?_ zero_le)
    have v : verdict (Γ := Γ) 7 key = fun _ => 0 := funext fun r => by
      simp only [verdict, hA, ind_false, mean_const, Nat.reduceLeDiff, forall_const, false_and, and_false]
    simp only [runAt, v, mean_const]
  have e : ENNReal.ofReal (N.s / 2 ^ 159) = N.s * 2⁻¹ ^ 159 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      div_eq_mul_inv, ENNReal.inv_pow]
  rw [e, runAt, runAt]
  simp only [← mean_add_const]
  refine mean_mono _ fun T _ => mean_mono _ fun E _ => mean_mono _ fun H _ => ?_
  rw [mean_add_const]
  have := run_kernel (h := hostAt 7 C key part) (h' := hostAt 8 C key part) PMF.pure (δ := 2⁻¹ ^ 159)
    (Inv := fun w => Failures.Inv C part key.1.2 w.1.1 w.1.2.2)
    (hostAt_keeps fun l s t x i ok => (Failures.keeps i ok).law t) (fun x w i φ one => ?_)
    (φ := verdict 7 key) (φ' := verdict 8 key) (verdict_le 7 key) (fun a w _ => ?_) c.2.2.1 (t := first T E H)
    ⟨Order.Good.nil, ⟨fun _ _ _ _ _ _ h => by cases h⟩, fun _ _ _ _ _ h => by cases h⟩
  · rwa [mean_pure] at this
  · simp only [mean_pure]
    obtain ⟨⟨l, u, s⟩, t⟩ := w
    rcases x with y | x
    · rw [hostAt_hash, hostAt_hash]; exact le_self_add
    by_cases ok : l.Allows C s.tapes s.pick x
    swap
    · rw [hostAt_refused ok, hostAt_refused ok]; exact le_self_add
    rw [mean_hostAt_allowed ok, mean_hostAt_allowed ok]
    by_cases p : ∃ ct k j, x = .prove ct k j
    · obtain ⟨ct, k, j, rfl⟩ := p
      simp only [stage, Nat.reduceLT, if_false, Bool.toNat_true, Nat.cast_one, one_mul]
      exact Failures.prove_step f hA i ct k j t fun _ => one _
    · rw [Failures.stage_eq fun ct k j h => p ⟨ct, k, j, h⟩]; exact le_self_add
  · simp only [mean_pure, verdict, Nat.reduceLeDiff, le_refl]
end Pingo.Game
