import Graupel.Keygen.Whole.Main
import Graupel.Keygen.Whole.Witness.Claims
import Graupel.Keygen.Whole.Witness.SizesRate
/-! # Key generation: true stores occur, and a store that no secrets make true -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold Polynomial
open _root_.Graupel.Keygen.Whole.Control
open Checks (primeQ OnPoly)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
theorem split {α : Type} (H : Host α) (N : ℕ) (C : Finset Party) (A : H.Adversary) (a b : Made → H.S → Prop) :
    H.trial N C A a ≤ H.trial N C A (fun κ s => a κ s ∧ b κ s) + H.trial N C A (fun κ s => a κ s ∧ ¬ b κ s) := by
  have p (t) : 0 ≤ H.trial N C A t := Env.pr_nonneg ..
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (p _) (p _)), ENNReal.ofReal_add (p _) (p _), Trials.trial_eq, Trials.trial_eq,
    Trials.trial_eq, ← mean_add]
  refine mean_mono _ fun d _ => ?_
  simp only [mean_lawWith_seq, mean_lawWith_map]
  rw [← mean_add]
  refine mean_mono _ fun y _ => ?_
  rw [← mean_add]
  refine mean_mono _ fun r _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)
  by_cases c : b d.made r.1.2.2
  exacts [.inl ⟨h, c⟩, .inr ⟨h, c⟩]
theorem truly : Truly := fun T N C E F h1 h2 h3 h4 => by
  have a : rate T N C (·.bit = 1) ≤ (host T N C (fun _ => True) F).trial N C (ending T N F (Control.relay T N C F honestly))
      fun _ s => s.1.stored.isSome := le_of_le_of_eq (trial_ge (tests := own T N C) Drawn.coin (fun _ => rfl) _
    fun d _ f x K P g e b h gives => (sure_own ⟨h1, h2, h3, h4⟩ e h gives b).mono fun y ⟨_, st, _⟩ => st)
    (congrArg (fun a => Host.trial { host T N C (fun _ => True) F with answer := a } N C _ _) (answer_eq T N C F))
  have b := (Rate.often T N C h1 h2 h3).1
  have c := Main.stores T N C _ E F _ 6 1281 h1 h2 h3 (counted_ending T N C F)
  have d := Main.figures.1 ((6 : ℕ) + (1281 : ℕ)) (by norm_num)
  have e := split (host T N C (fun _ => True) F) N C (ending T N F (Control.relay T N C F honestly))
    (fun _ s => s.1.stored.isSome) fun κ s => TrueStore T N C F κ s.1 s.2.1
  have f : (2 : ℝ) ^ (-130.5 : ℝ) ≤ 2 ^ (-8 : ℝ) := by gcongr <;> norm_num
  have g : (2 : ℝ) ^ (-8 : ℝ) = 1 / 256 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have x := ((b.trans a).trans e).trans (add_le_add le_rfl ((c.trans d).trans (f.trans_eq g)))
  clear a b c d e f g
  exact le_of_add_le_add_right (le_trans (by norm_num) x)
variable {T N : ℕ} {C : Finset Party} {ρ : Path}
theorem Path.no_shares (fit : Fit T N C) (ok : ∀ k, ((ρ.v31 T N C).opened (.ok k) : ZQ) + (ρ.dealt T N C).1 k = ρ.d.made.ok k)
    (many : T < #(honest N C))
    {j : Party} (hj : j ∈ honest N C) {y : Point} (hy : y.1 ≠ 0) (e : ρ.e = fun i => if i = j then y else 0)
    {x : Party → RQ} (hx : ∀ i ∈ honest N C, x i = ρ.share T N C i) (κ : Made) : ¬ TrueShares T κ (honest N C) x := by
  intro all
  obtain ⟨k, hk⟩ := ne_iff.1 hy
  obtain ⟨l, hl⟩ := exists_reduce hk
  obtain ⟨f, d, o, v⟩ := Path.curve_ok fit ok l k
  obtain ⟨f', d', o', v'⟩ := all l k
  have moved (i) (m : i ∈ honest N C) : f'.eval ((i.val + 1 : ℕ) : ZMod (primeQ l)) =
      f.eval ((i.val + 1 : ℕ) : ZMod (primeQ l)) + reduce l ((ρ.e i).1 k) := by
    rw [v' _ (mem_image_of_mem _ m), v, ← Path.share_val, ← hx i m]
    exact congrArg (fun a => ((coefficients (x a) k).val : ZMod (primeQ l))) (party_eq i)
  let H := ((honest N C).erase j).image (·.val + 1)
  have small (i) (m : i ∈ H) : 0 < i ∧ i < primeQ l := by
    obtain ⟨a, -, rfl⟩ := mem_image.1 m
    have : ∀ l, 128 < primeQ l := by decide +kernel
    have := this l
    omega
  have card : T ≤ #H := by
    rw [card_image_of_injective _ fun a b u => Fin.ext (Nat.succ_injective u), card_erase_of_mem hj]
    omega
  have same : f' = f := eq_of_degree_sub_lt_of_eval_index_eq H ((Checks.nodes_inj small).mono (by simp))
    ((degree_sub_le ..).trans_lt ((max_lt d' d).trans_le (by exact_mod_cast card))) fun i m => by
      obtain ⟨a, u, rfl⟩ := mem_image.1 m
      rw [moved a (mem_of_mem_erase u), e]
      dsimp only
      rw [if_neg (ne_of_mem_erase u)]
      exact (congrArg _ (map_zero _)).trans (add_zero _)
  have := moved j hj
  rw [same, e] at this
  dsimp only at this
  rw [if_pos rfl] at this
  exact hl (left_eq_add.1 this)
theorem noSecrets : NoSecrets := fun T N C E F h1 h2 h3 h4 many j hj y ne =>
  trial_ge Drawn.coin (fun _ => rfl) _ fun d _ f x K P g e b h gives => (sure_shifted ⟨h1, h2, h3, h4⟩ e b h gives hj y).mono
    fun z ⟨st, all⟩ => ⟨st, fun κ _ t => Path.no_shares (ρ := shifted d f x K P j y) ⟨h1, h2, h3, h4⟩
      (Path.opened_ok (ρ := shifted d f x K P j y) h) many hj ne rfl (fun j m => (all j m).2) κ (by
        have e : ({i ∈ honest N C | z.2.2.1.round i = 32} : Finset Party) = honest N C := filter_true_of_mem fun j m => (all j m).1
        have := t.2.1
        rwa [e] at this)⟩
end Graupel.Keygen.Whole.Relay
