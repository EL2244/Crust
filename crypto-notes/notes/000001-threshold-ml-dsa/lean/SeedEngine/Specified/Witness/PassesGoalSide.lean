import SeedEngine.Specified.Witness.PassesGoalDealt
import SeedEngine.Specified.Proof.JoinUse
import SeedEngine.Specified.Proof.Dealer
/-! # The whole bound for the event that an honest batch fails

The batch passes in each game between the two worlds, so the terms of all solvers add up to little. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming Dealing
open SeedEngine.Setting (hiddenKeys)
open Setup (prfTerms underKeys)
open Setup.Setting (Serves idealWith hiddenSets dealt front)
open Setup.Proof.Stored (low fixed_serve fixed_via)
open Proof.Join
open Proof.Deals (underKeys_law dealt_eager masters_handles)
open scoped ENNReal
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {T : Serves E S.short P} {X : E.Profile}
  {I : Intake E} {F : P.Dg → S.short.Fn} {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} {C : Finset E.Sets}
  {M : E.Program → E.Matching} {s : Sizes} (h : Premises S X M C s) (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) (fits : p.Fits X)
  (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) {δ : ℝ} (pos : 0 ≤ δ) (small : p.calls * (p.prog.nodeChance + .ofReal s.η) ≤ .ofReal δ)
include h hC fits no hw pos small

section Step
variable {B β : Type} {RB : B → Type} {opens : B → Option (P.Id × P.H × P.Terms)} {Z : P.Simulator B RB} {known : β → S.short.Streams}
  {run : E.H → P.Id} {pre : Prog B RB β} {z : E.H → P.Dg → Y.Beside} (st : Settles T F opens Z known run pre)
include st

theorem keyed_fails (F₀) : (keyed X I C F₀ (hiddenKeys C)
    (beneath T F opens Z ((¬ Done p ·) <$> jointRun X p wrap pre known run z)) True).toReal ≤ δ := by
  rw [keyed_beneath_map, ← mean_ind_true, mean_map, keyed_beneath T F opens Z hC]
  exact ENNReal.toReal_le_of_le_ofReal pos (mean_le _ fun a _ => le_trans (step_fails h.setting
    (h.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1 fits no hw h.suffices' st fun _ _ l i hi has =>
      (if_neg fun c => not_hidden hC hi has (mem_sdiff.1 c).1).symm) small)

theorem goal_fails {N n m} (hN : Counted ((¬ Done p ·) <$> jointRun X p wrap pre known run z) N n m) :
    goal T X I F opens Z C M ((¬ Done p ·) <$> jointRun X p wrap pre known run z) ≤ δ + price Y X s N n m := by
  have a := (abs_le.1 ((abs_apply_sub_le _ _ True).trans (Proof.realizesUnkeyed E Y S X M C s h I (Classical.arbitrary _) _ _ N n m
    (keeps_beneath T F opens Z hN)))).1
  have b := keyed_fails h hC fits no hw pos small st (z := z) (Classical.arbitrary _)
  unfold goal
  linarith

theorem setTerms_le : |setTerms T X I F opens Z C ((¬ Done p ·) <$> jointRun X p wrap pre known run z)| ≤ δ := by
  generalize hA : (¬ Done p ·) <$> jointRun X p wrap pre known run z = A
  have a := Keyed.Proof.eachKey _ _ _ _ _ (fun z : P.Dg × S.short.Label => S.short.Ans z.2) Y.oracle (fun k z => F z.1 k z.2)
    (fun z => S.short.keyOf z.2) ∅ (hiddenSets C) (revealed T X I F opens Z C A) (empty_subset _)
  rw [Env.Pr, Env.Pr, ← above_mixed T X I F opens Z hC, mixed_keyed T X I F (Classical.arbitrary _)] at a
  have c : setTerms T X I F opens Z C A = _ := (sum_congr (by ext; simp) fun _ _ => rfl).trans a.symm
  subst hA
  have b := keyed_fails h hC fits no hw pos small st (z := z) (Classical.arbitrary _)
  have d : ((idealWith opens Z).law (above T X I F ((¬ Done p ·) <$> jointRun X p wrap pre known run z)) True).toReal ≤ δ := by
    rw [above_map, Env.law_map, ← mean_ind_true, mean_map]
    exact ENNReal.toReal_le_of_le_ofReal pos ((step_fails h.setting (h.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1 fits no hw
      h.suffices' st fun _ _ _ _ _ _ => rfl).trans small)
  rw [c]
  exact abs_sub_le_of_nonneg_of_le ENNReal.toReal_nonneg d ENNReal.toReal_nonneg b
end Step

variable (D : Dealing P) {τ : P.Terms} {run : P.H → P.Id} (fit : T.fits τ) (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt))
  (z : E.H → P.Dg → Y.Beside)
include fit inj

omit hC in
theorem dealtTerms_le : dealtTerms D (above T X I F ((¬ Done p ·) <$> dealtRun T X F p wrap D τ run z)) 1 ≤ 2 * δ := by
  have good := (h.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1
  generalize hA : above T X I F ((¬ Done p ·) <$> dealtRun T X F p wrap D τ run z) = A
  have b := Setup.Proof.Many.many (F := D.derive) (Y := fun _ => P.K) (n := 1) (masters D A) (masters_handles D (hA ▸ above_low T F X I _
    (.map ((dealtRun_calls T F D τ run good.shape z).1.of_le (by rintro ((_ | _) | _) h <;> exact h)))))
  rw [Setup.Proof.terms_eq] at b
  have b' : ((underKeys (Y := fun _ => P.K) D.derive).law (masters D A) True).toReal =
      (mean (lawWith (ro fun _ => unif P.K) (masters D A) fun _ => none) fun r => ind r.1).toReal +
        prfTerms (Y := fun _ => P.K) D.derive 1 (masters D A) := b
  have e := Setup.Proof.dealer P _ id D.F _ _ Post.opens (dealtSimulator D) A
  have c₁ : ((underKeys (Y := fun _ => P.K) D.derive).law (masters D A) True).toReal ≤ δ := by
    refine ENNReal.toReal_le_of_le_ofReal pos (le_trans ?_ small)
    rw [underKeys_law, masters, aside, mean_lawWith_map, mean_lawWith_serve, dealing, mean_lawWith_map, mean_lawWith_serve, ← hA, above_map,
      mean_lawWith_map]
    exact above_passes T F h.setting good fits no hw h.suffices' (dealt_stored T F D _ _ _ fit inj _)
  have c₂ : (underKeys D.F).Pr (dealt Post.opens (dealtSimulator D) id A) ≤ δ := by
    refine ENNReal.toReal_le_of_le_ofReal pos (le_trans ?_ small)
    rw [underKeys_law, dealt, mean_lawWith_sample_seq]
    refine (mean_pure ..).trans_le ?_
    rw [mean_lawWith_map]
    refine (dealt_eager D _ fun r : (Prop × (dealtSimulator D).σ) × P.Func => ind r.1.1).trans_le (mean_le _ fun t _ => ?_)
    let u : Setup.Proof.Stored.Draws P := fun z => Proof.Deals.value D z (t (Proof.Deals.nameOf z))
    have k : low Post.opens (dealtSimulator D) u =
        under (fun c f => fixed u (Setup.Setting.step c f)) (front Post.opens (dealtSimulator D)) := by
      funext c s; simp only [Setup.Proof.Stored.low, under, fixed_serve]
    rw [fixed_via t (g' := u) fun _ => rfl, fixed_serve]
    refine (mean_lawWith_serve _ _ _ _ _ fun r => ind r.1.1).trans_le ?_
    rw [← k, ← hA, above_map, mean_lawWith_map]
    exact above_passes T F h.setting good fits no hw h.suffices' fun r hr =>
      (dealt_settles T F D fit inj _ ((PMF.mem_support_pure_iff _ _).2 rfl) u r hr).stored T F _ _ (fun _ _ _ _ _ _ => rfl) u
  have := Env.pr_nonneg (idealWith Post.opens (dealtSimulator D)) A
  have := ENNReal.toReal_nonneg (a := mean (lawWith (ro fun _ => unif P.K) (masters D A) fun _ => none) fun r => ind r.1)
  rw [dealtTerms]
  linarith

/-- **The right side of the claim on the whole engine is small for a run.** Take the event that the honest batch on dealt keys fails, any function
in parts and any cipher. Then the ideal world, the terms of all solvers and the prices add up to at most four times `δ`, the price of one
deal, and twice the price and the price of counter mode. -/
theorem dealt_side (L : Form S P) {N n m k} :
    let A := (¬ Done p ·) <$> dealtRun T X L.fn p wrap D τ run z
    Counted A N n m → A.Calls (Top.mark Act.brings) k →
    goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D (above T X I L.fn A) 1 + dealtCost D 1 0 + price Y X s N n m +
      |L.terms T X I Post.opens (dealtSimulator D) C A k| + L.squares C k ≤
      4 * δ + dealtCost D 1 0 + 2 * price Y X s N n m + 2 * L.squares C k := fun hN hk => by
  have st := dealt_settles T L.fn D fit inj
  have a := goal_fails h hC fits no hw pos small st hN
  have b := setTerms_le h hC fits no hw pos small st (z := z)
  have c := dealtTerms_le (F := L.fn) h fits no hw pos small D fit inj z
  have d := Proof.byUse E Y S P T X I L _ _ Post.opens (dealtSimulator D) C _ k hk
  have e := abs_sub_abs_le_abs_sub (L.terms T X I Post.opens (dealtSimulator D) C ((¬ Done p ·) <$> dealtRun T X L.fn p wrap D τ run z) k)
    (setTerms T X I L.fn Post.opens (dealtSimulator D) C ((¬ Done p ·) <$> dealtRun T X L.fn p wrap D τ run z))
  rw [abs_sub_comm] at e
  unfold dealtRun at *
  linarith

end SeedEngine.Specified.Witness
