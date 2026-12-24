import Seed.Proof.TimelockSteps
import Seed.Proof.Keys.All
/-! # The claims on sealed messages -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Timelock
open Classical Common Finset Seed.Keys Seed.Tree
variable {C Lb : Type} (k : Kem C) [Fintype C] [Fintype Lb] (𝒜 : Adversary Lb C)
attribute [local irreducible] secret

theorem unpack_pack {s : Keys.Vec} (hs : InRange 2 s) : unpack (pack s) = s :=
  pack_inj (unpack_range _) hs (pack_unpack (packHolds.2.mapsTo hs))
theorem agree : Agree (Lb := Lb) k := fun T r y u l b _ _ hu h => by
  have e : ![unpack u, (k.keyOf r y).1.2 - app (k.Ex r) (unpack u)] = y := by
    by_contra hne
    refine h _ hne (fun t => ?_) (by simp [Kem.keyOf])
    fin_cases t
    · exact unpack_range u
    · exact hu
  rw [show unpack u = y 0 from congrFun e 0]
  rfl

/-- The real game, as a function of the squares, the secret and ω. -/
def given (s : (Fin 8224 → Zp) × Option (Fin 2 → Keys.Vec)) (ω : Fin 44 → Zp) : ℝ :=
  mean Word fun m => mean (Bool × Tables Lb C) fun y =>
    pv 𝒜 (s.1, s.2.map fun v => (ω, (k.keyOf (rho ω) v).1.2)) s.2.isSome
      (k.decaps (k.keyOf (rho ω) (s.2.getD 0)) (y.2.2.2 (pack (s.2.getD 0 0))))
      (k.encaps (k.keyOf (rho ω) (s.2.getD 0)).1 m) y.1 y.2 fun a _ => a = y.1
theorem given_unit (s ω) : 0 ≤ given k 𝒜 s ω ∧ given k 𝒜 s ω ≤ 1 :=
  mean_unit fun _ => mean_unit fun _ => pv_unit ..
theorem win_eq : win k 𝒜 = mean (Fin 44 → Zp) fun ω => mean (Fin 8224 → Zp) fun a =>
    given k 𝒜 (fun i => a i * a i, secret a) ω := by
  unfold win
  rw [chance_mean (step := Call.step), mean_inst _ (instFintypeProd _ _), mean_prod, mean_comm (Ω := Fin 44 → Zp)]
  refine mean_congr fun a => (mean_prod _).trans (mean_congr fun ω => (mean_prod _).trans
    (mean_congr fun m => mean_congr fun y => ?_))
  have e := fun t x h => answer_eq k a ω t x y.1 y.2 h ((secret a).getD 0) fun y' hy => by
    rw [Option.mem_def.1 hy, Option.getD_some]
  simp only [e]
  refine Eq.trans (b := pv 𝒜 _ _ _ _ y.1 y.2 fun b _ => b = y.1) rfl ?_
  simp only [keyOf, info]
  cases secret a with
  | none => exact pv_off 𝒜 _ (by simp) ..
  | some v => simp only [Option.map_some, Option.getD_some, Kem.keyOf]
/-- The real game on a planted rho and ideal bits. -/
def planted (key : Ek × Keys.Vec) (m : Word) : ℝ := mean Side fun s => mean (Bool × Tables Lb C) fun y =>
  pv 𝒜 (info s.1 (fit key.1.1 s.2) key.1.2) ((secret s.1).isSome) (k.decaps key (y.2.2.2 (pack key.2)))
    (k.encaps key.1 m) y.1 y.2 fun a _ => a = y.1
theorem win_planted : |win k 𝒜 - mean (Rho × Bits) fun d => mean Word (planted k 𝒜 (k.keyOf d.1 (cbd d.2)))| ≤
    1 / 2 ^ 261 := by
  have h := mean_near (fun ω : Fin 44 → Zp => ω) (fun z : Rho × Pick => fit z.1 z.2) rhoClose.2.2
    (fun ω => mean (Fin 8224 → Zp) fun a => given k 𝒜 (fun i => a i * a i, secret a) ω)
    fun _ => mean_unit fun _ => given_unit k 𝒜 _ _
  rw [win_eq]
  suffices e : (mean (Rho × Pick) fun z => mean (Fin 8224 → Zp) fun a =>
      given k 𝒜 (fun i => a i * a i, secret a) (fit z.1 z.2)) =
      mean (Rho × Bits) fun d => mean Word (planted k 𝒜 (k.keyOf d.1 (cbd d.2))) by
    rw [← e]
    exact h
  have l : ∀ ω, (mean (Fin 8224 → Zp) fun a => given k 𝒜 (fun i => a i * a i, secret a) ω) =
      mean Bits fun b => mean (Fin 8224 → Zp) fun a =>
        given k 𝒜 (fun i => a i * a i, (secret a).map fun _ => cbd b) ω := fun ω => by
    have := mean_near (δ := 0) (fun a : Fin 8224 → Zp => (fun i => a i * a i, secret a))
      (fun z : (Fin 8224 → Zp) × Bits => (fun i => z.1 i * z.1 i, (secret z.1).map fun _ => cbd z.2))
      (fun D => by rw [law fun q o => D (q, o), sub_self, abs_zero]) (given k 𝒜 · ω) (given_unit k 𝒜 · ω)
    rw [mean_prod, mean_comm (T := Bits)] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  simp only [l, mean_prod (Ω := Rho)]
  refine mean_congr fun r => ?_
  rw [mean_comm (Ω := Pick)]
  refine mean_congr fun b => ?_
  unfold planted
  rw [mean_comm (Ω := Word), mean_side, mean_comm (T := Pick)]
  refine mean_congr fun p => mean_congr fun a => mean_congr fun m => mean_congr fun y => ?_
  simp only [rhoClose.2.1, info]
  cases secret a with
  | none =>
    simp only [Option.map_none, Option.isSome_none]
    exact pv_off 𝒜 _ Bool.false_ne_true ..
  | some v => simp only [Option.map_some, Option.getD_some, Option.isSome_some, Kem.keyOf]
theorem planted_real (key : Ek × Keys.Vec) (m : Word) : |planted k 𝒜 key m - wonReal k 𝒜 key m| ≤
    if k.dec key.2 (k.encaps key.1 m).2 ≠ m then 1 else 0 := by
  unfold planted wonReal
  rw [← mean_const (T := Side) (ite _ _ _)]
  refine mean_abs_le fun s => ?_
  rw [← mean_const (T := Bool × Tables Lb C) (ite _ _ _)]
  refine mean_abs_le fun y => ?_
  split_ifs with hd
  · have h1 := pv_unit 𝒜 (info s.1 (fit key.1.1 s.2) key.1.2) ((secret s.1).isSome)
      (k.decaps key (y.2.2.2 (pack key.2))) (k.encaps key.1 m) y.1 y.2 fun a _ => a = y.1
    have h2 : 0 ≤ onZ k 𝒜 key (k.encaps key.1 m).2 (k.encaps key.1 m).1 s (y.2.2.2 (pack key.2)) y
        (fun a _ => a = y.1) ∧ onZ k 𝒜 key (k.encaps key.1 m).2 (k.encaps key.1 m).1 s (y.2.2.2 (pack key.2)) y
        (fun a _ => a = y.1) ≤ 1 := pv_unit ..
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have e : upto (k.decaps key (y.2.2.2 (pack key.2))) (k.encaps key.1 m).2 (k.encaps key.1 m).1 =
        k.decaps key (y.2.2.2 (pack key.2)) := funext fun c => by
      unfold upto
      split_ifs with hc
      · rw [hc, decaps_true k key m _ (not_not.1 hd)]
      · rfl
    rw [onZ, e, sub_self, abs_zero]

theorem hidden : Hidden (Lb := Lb) k := fun 𝒜 h N hh hN => by
  have hh : 𝒜.Calls isHash h := by
    convert hh using 2 with u
    cases u <;> rfl
  have hN : 𝒜.Calls isAsk N := by
    convert hN using 2 with u
    cases u <;> rfl
  have h1 := win_planted k 𝒜
  have h2 : |(mean (Rho × Bits) fun d => mean Word (planted k 𝒜 (k.keyOf d.1 (cbd d.2)))) -
      mean (Rho × Bits) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd d.2)))| ≤ fails k := by
    refine (mean_abs_le fun d => mean_abs_le fun m => planted_real k 𝒜 _ m).trans_eq ?_
    rw [fails, ← mean_ind]
    simp only [mean_prod]
  have h3 : advPrf k 𝒜 = |(mean (Rho × Word) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd (k.prf d.2))))) -
      mean (Rho × Bits) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd d.2)))| := by
    rw [advPrf, odds_mean, odds_mean]
    exact congrArg₂ (|· - ·|) (mean_congr fun d => onKey_eq k 𝒜 _ _ _) (mean_congr fun d => onKey_eq k 𝒜 _ _ _)
  have h4 : advG k 𝒜 = |(mean Word fun d => mean Word (wonReal k 𝒜 (stock k d))) -
      mean (Rho × Word) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd (k.prf d.2))))| := by
    rw [advG, odds_mean, odds_mean]
    exact congrArg₂ (|· - ·|) (mean_congr fun d => onKey_eq k 𝒜 _ _ _) (mean_congr fun d => onKey_eq k 𝒜 _ _ _)
  have c1 := cca_eq k _ _ (toCca_eq k 𝒜)
  have c2 := cca_eq k _ _ (toFind_eq k 𝒜)
  have h5 : |(mean Word fun d => mean Word (wonReal k 𝒜 (stock k d))) - cca k (toCca k 𝒜) true| ≤
      cca k (toFind k 𝒜) true + failsStock k := by
    rw [c1, c2, failsStock, ← mean_ind, mean_prod, ← mean_add]
    refine mean_abs_le fun d => ?_
    rw [← mean_add]
    refine mean_abs_le fun m => ?_
    simp only [if_true, mean_const]
    exact hide_z k 𝒜 (stock k d) (unpack_pack (cbd_range _ 0)) m
  have h6 : |cca k (toCca k 𝒜) false - 1 / 2| ≤ (N + h) / 2 ^ 256 := by
    rw [c1]
    exact mean_close fun d => mean_close fun m => mean_close fun z => won_close k 𝒜 hh hN _ _ z
  have h7 : cca k (toFind k 𝒜) false ≤ (N + h) / 2 ^ 256 := by
    rw [c2]
    refine (mean_mono fun d => (mean_mono fun m => (mean_mono fun z => found_le k 𝒜 hh hN _ _ z).trans_eq
      (mean_const _)).trans_eq (mean_const _)).trans_eq (mean_const _)
  rw [h3, h4, mul_div_assoc]
  generalize (N + h : ℝ) / 2 ^ 256 = γ at h6 h7 ⊢
  generalize (1 : ℝ) / 2 ^ 261 = δ at h1 ⊢
  have a1 := le_abs_self (cca k (toFind k 𝒜) true - cca k (toFind k 𝒜) false)
  rw [abs_le] at h1 h2 h5 h6 ⊢
  constructor <;> linarith [le_abs_self (cca k (toCca k 𝒜) true - cca k (toCca k 𝒜) false),
    neg_abs_le (cca k (toCca k 𝒜) true - cca k (toCca k 𝒜) false),
    le_abs_self ((mean Word fun d => mean Word (wonReal k 𝒜 (stock k d))) -
      mean (Rho × Word) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd (k.prf d.2))))),
    neg_abs_le ((mean Word fun d => mean Word (wonReal k 𝒜 (stock k d))) -
      mean (Rho × Word) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd (k.prf d.2))))),
    le_abs_self ((mean (Rho × Word) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd (k.prf d.2))))) -
      mean (Rho × Bits) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd d.2)))),
    neg_abs_le ((mean (Rho × Word) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd (k.prf d.2))))) -
      mean (Rho × Bits) fun d => mean Word (wonReal k 𝒜 (k.keyOf d.1 (cbd d.2))))]

set_option linter.constructorNameAsVariable false in
theorem opens : Opens (Lb := Lb) k := fun T l M => by
  unfold fails share
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun d hd => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  exact fun e => hd (by simp [verdict, openMsg, sealMsg, Kem.decaps, e])

theorem claim (Lb C : Type) [Fintype C] [Fintype Lb] : Claim (C := C) (Lb := Lb) :=
  fun k => ⟨hidden k, agree k, opens k⟩
end Seed.Timelock
