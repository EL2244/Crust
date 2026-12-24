import Refine.Glaze.Statement.Crate
import Refine.Glaze.Witness.Masked
/-! # Witnesses for chunks and whole streams -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Prog Two Dig Out call lawWith fixed)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}
set_option maxRecDepth 8000

def hashAsk (x : Bytes) : Prog (Asked Y) (Shown₆ Y) Out := call (R := Shown₆ Y) (.inl (.inl ⟨.inl (.inl x), rfl, rfl⟩))
/-- Three calls of SHAKE256 and no move. It signs under the key zero. -/
def forgeBytes (Y : Setup) : Reader Y := fun x => do
  let mu ← Common.digest hashAsk x.1.1.pk []
  let o ← hashAsk (mu ++ Common.w1Encode fun _ => Common.useHint false 0)
  pure ([], Fips204.encodeSig ⟨Common.take 48 o, 0, fun _ => false⟩)

theorem run_one (K : Funs Y) (h g dealt) (k : Public) (e st) (hk : k.pk.t1 = 0) :
    (lawWith (hostWhole K h g dealt) (forgeBytes Y ((k, e), st)) {}).map (fun z => Wins g k z.1 z.2) = PMF.pure True := by
  let H (x : Bytes) : Out := g (.inl (.inl x))
  let s : Common.Sig := ⟨Common.take 48 (H (Common.take 64 (H (Common.take 64 (H k.pk.encode) ++ [])) ++ Common.w1Encode fun _ => Common.useHint false 0)), 0, fun _ => false⟩
  have run : lawWith (hostWhole K h g dealt) (forgeBytes Y ((k, e), st)) {} = PMF.pure (([], Fips204.encodeSig s), {}) := by
    show (PMF.pure _).bind _ = _
    rw [PMF.pure_bind]
    show (PMF.pure _).bind _ = _
    rw [PMF.pure_bind]
    show (PMF.pure _).bind _ = _
    rw [PMF.pure_bind]
    rfl
  have z : Common.size (Common.centred s.z) = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
    simp [s, Common.centred]
  have v : Fips204.Derived.Valid s := ⟨by show ((List.ofFn _).take 48).length = 48; rw [List.length_take, List.length_ofFn]; rfl, by omega,
    by simp [s, Common.weight]⟩
  rw [run, PMF.pure_map]
  refine congrArg PMF.pure (eq_true (.inr ⟨?_, nofun⟩))
  rw [Fips204.Derived.decode_encode v]
  show PMF.pure _ = PMF.pure True
  refine congrArg PMF.pure (eq_true ⟨⟨v.2.1, ?_⟩, v.2.2⟩)
  exact congrArg (fun w => Common.take 48 (H (_ ++ Common.w1Encode w))) (zero_w k.pk hk _).symm

theorem wins_one (hp : Y.Δ.pass = fun d => d.secret = 0) (K : Funs Y) (t) : winsWhole K (forgeBytes Y) t = 1 := by
  have ex : ∃ x ∈ {x : Deal Y.ρ | Y.Δ.pass x}, x ∈ (deal Y.ρ).support := ⟨⟨0, 0⟩, by rw [hp]; show Deal.secret _ = 0; simp [Deal.secret], zero_all _⟩
  unfold winsWhole
  have all : ((fixed t.2 Y.S.setup).bind fun d => (lawWith (hostWhole K t.1 t.2 fun i => (d.2.1 i).1.1.1)
      (forgeBytes Y (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z => Wins t.2 d.1.1 z.1 z.2) = PMF.pure True := by
    rw [← PMF.bind_const (fixed t.2 Y.S.setup) (PMF.pure True)]
    refine Common.bind_congr_support _ fun x hx => ?_
    rw [setup_law] at hx
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    obtain ⟨a, -, d, hd, L, -, rfl⟩ := hx
    have p : d.secret = 0 := by
      rw [Common.given, dif_pos ex] at hd
      have := ((PMF.mem_support_filter_iff ex).1 hd).1
      rw [hp] at this
      exact this
    refine run_one K _ _ _ _ _ _ ?_
    funext i
    show Common.high (Common.image a.2 d.secret) i = 0
    have z : Common.image a.2 d.secret = 0 := by
      rw [p]; funext i; simp [Common.image, Common.Mat.app, Common.modq, Common.ringMul]
    rw [z]; simp [Common.high_form, Common.modpm]
  rw [all, PMF.pure_apply_self]

theorem chance_one (hp : Y.Δ.pass = fun d => d.secret = 0) (K : Funs Y) : chanceWhole K (forgeBytes Y) = 1 := by
  have : IsProbabilityMeasure flows := by unfold flows; infer_instance
  have : IsProbabilityMeasure streams := by unfold streams; infer_instance
  unfold chanceWhole
  rw [ENNReal.toReal_eq_one_iff]
  refine le_antisymm (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le (fun t => (wins_one hp K t).le) (by simp)))) ?_
  refine le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_
  calc (1 : ENNReal) = ∫⁻ _, 1 ∂streams.prod (Measure.infinitePi fun z : Y.Point => (Streams.oracles Y.N z).toMeasure) := by simp
    _ ≤ _ := lintegral_mono fun t => (wins_one hp K t).ge.trans (hu t)
theorem wonWhole : WonWhole := fun Y hp => ⟨forgeBytes Y, fun _ => ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
  ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
  Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, chance_one hp⟩

end Refine.Glaze.Play
