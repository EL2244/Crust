import Refine.Glaze.Carried
import Refine.Glaze.Witness.Controls
import Glaze.Game.Witness.Fits
/-! # The game with masks of 80 bits can be won -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Prog Two Out call fixed lazy Pair)
open Common.Threshold (Adversary Forgery)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}
set_option maxRecDepth 8000

def hashMove (x : Bytes) : Prog (Common.Threshold.Move Y.S) Common.Threshold.Move.Reply Out :=
  call (R := Common.Threshold.Move.Reply (S := Y.S)) (.oracle (.inl (.inl x)))
/-- Three hash calls and no move. It signs under the key zero. -/
def forgeZero (Y : Setup) : Adversary Y.S (Forgery (types Y.G)) := fun x => do
  let mu ← Common.digest hashMove x.1.1.pk []
  let o ← hashMove (mu ++ Common.w1Encode fun _ => Common.useHint false 0)
  pure ⟨Glaze.Game.holding (Γ := Y.G) x.1.1, [], ⟨Common.take 48 o, 0, fun _ => false⟩⟩

theorem zero_all (ρ : Row) : (⟨0, 0⟩ : Deal ρ) ∈ (deal ρ).support := by
  have w (a : ℝ) : wide a 0 ≠ 0 := by
    rw [wide, Common.Gauss.gauss₂_apply]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Glaze.Game.Witness.gauss_zero _)
      (Finset.prod_ne_zero_iff.2 fun _ _ => Glaze.Game.Witness.gauss_zero _)
  have s : (0 : PieceSet ρ → Pair) ∈ (Common.indep fun _ : PieceSet ρ => wide ρ.α).support := by
    rw [PMF.mem_support_iff, Common.indep_apply]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => w _
  refine (PMF.mem_support_bind_iff ..).2 ⟨0, s, (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  rw [PMF.mem_support_iff, Common.indep_apply]
  refine Finset.prod_ne_zero_iff.2 fun G _ => ?_
  cases ρ.noise G with
  | none => exact (PMF.mem_support_pure_iff ..).2 rfl
  | some a => exact (PMF.mem_support_map_iff ..).2 ⟨0, w _, by simp⟩

theorem zero_w (k : Common.PK) (h : k.t1 = 0) (c : Fin 256 → ℤ) : (fun i => Common.useHint false ((k.A.app (0 : Common.Vec 5 Common.Fq) -
    Common.scale c fun i => ((k.t1 i).val * 2 ^ 13 : Common.Fq)) i)) = fun _ => Common.useHint false 0 := by
  funext i
  have : (k.A.app (0 : Common.Vec 5 Common.Fq) - Common.scale c fun i => ((k.t1 i).val * 2 ^ 13 : Common.Fq)) i = 0 := by
    simp [h, Common.Mat.app, Common.scale, Common.ringMul]
  rw [this]

theorem wins_fixed (row : Y.ρ ∈ rows) (hC : Y.C = ∅) (a) (d : Deal Y.ρ) (hd : d.secret = 0) (K : KeyTable Y) (g) :
    fixed g (realGame K a d (forgeZero Y)) = fixed g (.ret True) := by
  have hT : ∀ ρ ∈ rows, 0 < ρ.T := by simp [rows]
  show PMF.pure _ = PMF.pure True
  refine congrArg PMF.pure (eq_true ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, .inl rfl, ?_⟩, ?_⟩)
  · have : Common.size (Common.centred (0 : Common.Vec 5 Common.Fq)) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
      simp [Common.centred]
    exact this ▸ by norm_num
  · have e (c : Fin 256 → ℤ) := zero_w (dealtAt a d K).1.1.pk (by
      funext i
      show Common.high (Common.image a.2 d.secret) i = 0
      have z : Common.image a.2 d.secret = 0 := by
        rw [hd]; funext i; simp [Common.image, Common.Mat.app, Common.modq, Common.ringMul]
      rw [z]; simp [Common.high_form, Common.modpm]) c
    exact congrArg (fun w => Common.take 48 (show Out from g (.inl (.inl (_ ++ Common.w1Encode w))))) (e _).symm
  · simp [Common.weight]
  · intro h r
    have hon (h : Common.Threshold.Holding (types Y.G)) (c) : Y.model.Honest (opens₇ a d K).log h c :=
      ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, k, _⟩ => by simp [Common.Threshold.Log.Corrupt, opens₇, hC] at k⟩
    induction r with
    | first =>
      have : ∀ (h : Common.Threshold.Holding (types Y.G)), 0 < h.com.T → Y.model.Fit (opens₇ a d K).log h := fun h p => by
        show _ < _ ∧ _ ≤ _
        rw [Finset.filter_false_of_mem fun c _ => not_not.2 (hon h c)]
        exact ⟨p, Nat.zero_le _⟩
      exact this _ (hT _ row)
    | next _ ag _ =>
      obtain ⟨aux, ag⟩ := ag
      have ag' := (if_neg (by decide)).mp ag
      obtain ⟨c, _, i, _, run, o, n, m⟩ := ag'
      simp [opens₇, hC] at m
  · rintro h - ⟨r, -, c, -, i, -, run, o, n, m⟩
    simp [opens₇, hC] at m

theorem wins_lazy (row : Y.ρ ∈ rows) (hC : Y.C = ∅) (a) (d : Deal Y.ρ) (hd : d.secret = 0) (K : KeyTable Y) (ν) :
    lazy ν (realGame K a d (forgeZero Y)) (fun _ => none) = PMF.pure True := by
  have : ∀ z : Y.Point, Countable (Streams.Hashes₅ Y.N z) := fun z => inferInstance
  exact lazy_of_fixed (Z := Y.Point) (V := Streams.Hashes₅ Y.N) ν (wins_fixed row hC a d hd K)

theorem wonMasked : WonMasked := fun ρ row => by
  obtain ⟨Y₀, e⟩ : ∃ Y₀ : Setup, Y₀.ρ = ρ := ⟨.written ρ (fun _ => True) id id 0 ∅ 0 0 0 0 0, rfl⟩
  subst e
  let Y : Setup := { Y₀ with Δ := { Y₀.Δ with pass := fun d => d.secret = 0 }, C := ∅ }
  refine ⟨Y, forgeZero Y, rfl, fun x => ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨show 1 ≤ 1 by decide, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩, fun ν => ?_⟩
  unfold Common.Threshold.Model.adv Common.Env.Pr
  rw [Common.Env.law_random, lazy_game]
  have ex : ∃ x ∈ {x : Deal Y.ρ | Y.Δ.pass x}, x ∈ (deal Y.ρ).support := ⟨⟨0, 0⟩, by show Deal.secret _ = 0; simp [Deal.secret], zero_all _⟩
  have step (a) : ((Common.given (deal Y.ρ) Y.Δ.pass).bind fun d => (Common.unif (KeyTable Y)).bind fun K =>
      lazy ν (realGame K a d (forgeZero Y)) fun _ => none) = PMF.pure True := by
    rw [← PMF.bind_const (Common.given (deal Y.ρ) Y.Δ.pass) (PMF.pure True)]
    refine Common.bind_congr_support _ fun d hd => ?_
    have p : d.secret = 0 := by
      rw [Common.given, dif_pos ex] at hd
      exact ((PMF.mem_support_filter_iff ex).1 hd).1
    have one (K : KeyTable Y) : lazy ν (realGame K a d (forgeZero Y)) (fun _ => none) = PMF.pure True :=
      wins_lazy (Y := Y) row rfl a d p K ν
    simp only [one, PMF.bind_const]
  simp only [step, PMF.bind_const, PMF.pure_apply_self, ENNReal.toReal_one]

end Refine.Glaze.Play
