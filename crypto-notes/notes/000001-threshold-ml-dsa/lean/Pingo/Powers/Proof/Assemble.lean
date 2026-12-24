import Pingo.Powers.Proof.Simulate
import Pingo.Powers.Proof.Potential
import Pingo.Powers.Proof.Masks
import Pingo.Powers.Proof.Spend
import Pingo.Powers.Proof.Ideal
import Common.Tools.StatDistBind
/-! Theorem P, from the four hops. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open Engine.Proof (mean_swap)
variable {G : Setting} {P : G.Label → G.Group → Prop}

/-- The terms that the first hop pays. -/
def first (Q N : ℕ) : ℝ≥0∞ := Q / 2 ^ 254 + N / 2 ^ 254 + Q * N ^ 2 / 2 ^ 512 + Q ^ 2 / 2 ^ 512

theorem toMiddle (ok : G.Ok) (pr : G.Printed) (hid : G.Table) {α : Type} (A : Prog G.Call (Call.Ans G) α) {Q N : ℕ}
    (hQ : A.Calls Call.hashes Q) (hN : A.Calls Call.draws N) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (unif G.Table) (fun u => val G.real.answer free g A (⟨links P hid u, none, fun _ _ => .unused⟩, fun _ => none)) ≤
      val (gen (midRules hid)) (gate Inv (Sound P hid.secrets)) g A (Mid.first G) + first Q N := by
  obtain ⟨Φ, hΦ, h0⟩ := potential ok pr hid
  let Z := {s : Mid G // Inv s ∧ Truths s hid ∧ Calm P hid s ∧ ∃ u, Matches s (tb P hid s u)}
  have step : ∀ c (z : Z) m n, (Call.hashes c).toNat ≤ m → (Call.draws c).toNat ≤ n →
      Step G.real.answer (gen (midRules hid)) free (gate Inv (Sound P hid.secrets)) (fun z : Z => behind P hid z.1)
        (fun z => .pure z.1) c z (Φ z.1 m n) fun z' => Φ z'.1 (m - (Call.hashes c).toNat) (n - (Call.draws c).toNat) := by
    rintro c ⟨s, hs, ht, ha, hm⟩ m n hm' hn' u u' hu hz
    simp only [mean_pure, free, gate_eq ha.2] at hz ⊢
    refine (simulate ok hs ht ha hm c u hu).trans ?_
    refine le_trans ?_ (add_le_add_right (hΦ (midRules hid) c s m n hm' hn' hs ha.1) _)
    rw [← add_assoc, ← mean_add]
    refine add_le_add_left (mean_mono _ fun r hr => ?_) _
    by_cases hc : Clean r.2.tab ∧ Alert r.2 hid
    · have hi := hs.step hr hc.1
      rw [if_pos hc, door, ind_pos hi, one_mul]
      by_cases so : Sound P hid.secrets r.2
      · rw [if_pos ⟨hc.1, hc.2, so⟩, if_pos so]
        exact hz r.1 ⟨r.2, hi, ht.step hs hr hc.1, ⟨hc.2, so⟩, matches_step ok hs ht hm hr hc.1 ⟨hc.2, so⟩⟩
      · rw [if_neg fun k => so k.2.2, if_neg so]; exact le_self_add
    · rw [if_neg hc, if_neg fun k => hc ⟨k.1, k.2.1⟩]; exact le_add_self
  have := link (Φ := fun z : Z => Φ z.1) small_free step hg A hQ hN
    ⟨Mid.first G, Inv.first, ⟨fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩, ⟨Alert.first ok hid, fun _ _ _ h => nomatch h⟩,
      hid, fun _ _ _ h => nomatch h⟩
  simp only [mean_pure] at this
  refine le_trans (le_of_eq ?_) (this.trans (add_le_add_right (h0 Q N) _))
  unfold behind post
  rw [on_all (t := fun u => Matches (Mid.first G) (tb P hid (Mid.first G) u)) fun _ _ _ _ h => nomatch h]
  exact (mean_map _ (realOf P hid (Mid.first G)) _).symm

/-- The values of the cells at chosen positions may be drawn again. -/
theorem mean_cells (pr : G.Printed) (K : G.Label → Prop) (φ : (G.Label → G.Group → Prop) → G.Table → ℝ≥0∞) :
    mean (unif (Cells G)) (fun ω => φ (Fine pr ω) (tableOf pr ω)) = mean (unif (Cells G)) fun ω => mean (unif G.Table) fun u =>
      φ (Fine pr ω) (redraw (fun ℓ A => K ℓ ∧ Fine pr ω ℓ A) (tableOf pr ω) u) := by
  rw [mean_swap (W := Cells G) (X := G.Table) (fun ω u q => ((ω q).1, if K q.1 then u q.1 q.2 else (ω q).2))
    (fun ω u ℓ A => if K ℓ then (ω (ℓ, A)).2 else u ℓ A)
    (fun ω u => funext fun q => by by_cases k : K q.1 <;> simp [k])
    fun ω u => funext fun ℓ => funext fun A => by by_cases k : K ℓ <;> simp [k]]
  refine mean_congr _ fun ω _ => mean_congr _ fun u _ => congrArg (φ _) (funext fun ℓ => funext fun A => ?_)
  by_cases k : K ℓ <;> by_cases f : Fine pr ω ℓ A
  all_goals have f' : Fine pr (fun q => ((ω q).1, if K q.1 then u q.1 q.2 else (ω q).2)) ℓ A ↔ Fine pr ω ℓ A := Iff.rfl
  all_goals simp [tableOf, redraw, k, f, f']

theorem secrets_links (t u : G.Table) : Table.secrets (links P t u) = t.secrets := funext fun _ => funext fun _ => if_neg fun k => k.1

theorem bound_nonneg (Q N : ℕ) : 0 ≤ bound Q N := by unfold bound; positivity

theorem total (Q N : ℕ) : first Q N + (32 * N : ℕ) * price ≤ .ofReal (bound Q N) := by
  have a : (N : ℝ≥0∞) / 2 ^ 254 + (32 * N : ℕ) * price ≤ N / 2 ^ 224 := by
    have : (1 : ℝ≥0∞) / 2 ^ 254 + 32 * price ≤ 1 / 2 ^ 224 := by
      have e : (1 : ℝ≥0∞) / 2 ^ 254 = 2 / 2 ^ 255 := by
        rw [pow_succ' 2 254, ← ENNReal.mul_div_mul_left 1 _ two_ne_zero ENNReal.ofNat_ne_top, mul_one]
      have e' : (1 : ℝ≥0∞) / 2 ^ 224 = 2 ^ 31 / 2 ^ 255 := by
        rw [show (2 : ℝ≥0∞) ^ 255 = 2 ^ 31 * 2 ^ 224 by rw [← pow_add], ← ENNReal.mul_div_mul_left 1 _ (c := 2 ^ 31)
          (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]
      have e'' : (32 : ℝ≥0∞) / 2 ^ 254 = 32 * (2 / 2 ^ 255) := by rw [← e, mul_one_div]
      rw [price, e, e', e'']
      simp only [div_eq_mul_inv]
      rw [show ∀ y : ℝ≥0∞, 2 * y + 32 * (2 ^ 21 * 19 * y + 32 * (2 * y)) = (2 + 32 * (2 ^ 21 * 19 + 64)) * y from fun y => by ring]
      gcongr
      exact_mod_cast (by norm_num : 2 + 32 * (2 ^ 21 * 19 + 64) ≤ 2 ^ 31)
    calc _ = N * (1 / 2 ^ 254 + 32 * price) := by rw [mul_add, mul_one_div]; push_cast; ring
      _ ≤ N * (1 / 2 ^ 224) := by gcongr
      _ = _ := mul_one_div ..
  have b : ENNReal.ofReal (bound Q N) = Q / 2 ^ 254 + N / 2 ^ 224 + Q * N ^ 2 / 2 ^ 512 + Q ^ 2 / 2 ^ 512 := by
    have d : ∀ (x : ℝ) (k : ℕ), ENNReal.ofReal (x / 2 ^ k) = .ofReal x / 2 ^ k := fun x k => by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
    rw [bound, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), d, d, d, d, ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [b, first]
  calc _ = Q / 2 ^ 254 + (N / 2 ^ 254 + (32 * N : ℕ) * price) + Q * N ^ 2 / 2 ^ 512 + Q ^ 2 / 2 ^ 512 := by ring
    _ ≤ _ := by gcongr

theorem hides : Hides := fun G ok pr α A Q N hQ hN => by
  rw [statDist_le_iff (bound_nonneg Q N)]
  refine excess_le_of_means fun g hg => ?_
  let γ := fun (P : G.Label → G.Group → Prop) (t : G.Table) => gate Inv (Sound P t.secrets)
  let f := fun (t : G.Table) a => g (a, t.secrets)
  calc mean (beside G.real (·.1.hid.secrets) A) g
      = mean (unif (Cells G)) fun ω => val G.real.answer free (f (tableOf pr ω)) A
          (⟨tableOf pr ω, none, fun _ _ => .unused⟩, fun _ => none) := by
        refine (mean_bind _ _ _).trans ((mean_bind _ _ _).trans ?_)
        rw [streams_eq pr, mean_map]
        exact mean_congr _ fun ω _ => (mean_map _ _ _).trans ((mean_pure _ _).trans ((mean_map _ _ _).trans (val_free G.real.answer (f (tableOf pr ω)) A _).symm))
    _ ≤ mean (unif (Cells G)) fun ω =>
          val (gen (midRules (tableOf pr ω))) (γ (Fine pr ω) (tableOf pr ω)) (f (tableOf pr ω)) A (Mid.first G) + first Q N := by
        rw [mean_cells pr IsLink fun _ t => val G.real.answer free (f t) A (⟨t, none, fun _ _ => .unused⟩, fun _ => none)]
        refine mean_mono _ fun ω _ => le_trans (le_of_eq (mean_congr _ fun u _ => ?_))
          (toMiddle ok pr (tableOf pr ω) A hQ hN fun a => hg _)
        simp only [f]
        rw [show Table.secrets (redraw _ _ u) = _ from secrets_links (tableOf pr ω) u]
        rfl
    _ ≤ mean (unif (Cells G)) (fun ω =>
          val (gen (simRules (tableOf pr ω))) (γ (Fine pr ω) (tableOf pr ω)) (f (tableOf pr ω)) A (Mid.first G)) + first Q N := by
        rw [mean_add_const, mean_cells pr IsMask fun P t => val (gen (midRules t)) (γ P t) (f t) A (Mid.first G),
          mean_cells pr IsMask fun P t => val (gen (simRules t)) (γ P t) (f t) A (Mid.first G)]
        refine add_le_add_left (mean_mono _ fun ω _ => ?_) _
        have := (defers_truths (P := Fine pr ω) ok (tableOf pr ω)).le (defers_named ok (tableOf pr ω)) A
          (g := f (tableOf pr ω)) fun a => hg _
        have e : ∀ u, Table.secrets (redraw (fun ℓ A => IsMask ℓ ∧ Fine pr ω ℓ A) (tableOf pr ω) u) = (tableOf pr ω).secrets :=
          secrets_masks _
        simp only [γ, f, e]
        exact this
    _ ≤ mean G.streams (fun t => val (gen (simRules t)) (drop Inv) (f t) A (Mid.first G)) + (32 * N : ℕ) * price + first Q N := by
        refine add_le_add_left ((mean_mono _ fun ω _ => val_gate_le ..).trans ?_) _
        rw [mean_add, streams_eq pr, mean_map]
        exact add_le_add_right (spend ok pr A hN) _
    _ ≤ _ := by
        rw [add_assoc, add_comm _ (first Q N)]
        exact add_le_add (toIdeal A hg) (total Q N)

theorem beside_fst {Q α β : Type} {R : Q → Type} (E : Env Q R) (f : E.σ → β) (A : Prog Q R α) :
    (beside E f A).map Prod.fst = E.law A := by
  simp only [beside, Env.law, PMF.map_bind, PMF.map_comp]
  rfl

theorem realizes : Realizes := fun G ok pr α A Q N hQ hN => by
  rw [← beside_fst G.real (·.1.hid.secrets), ← beside_fst G.ideal (·.2.1.hid)]
  exact (statDist_map ..).trans (hides G ok pr α A Q N hQ hN)

end Pingo.Powers.Proof
