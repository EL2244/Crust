import OneOracleAdaptive.StrongDef
import OneOracleAdaptive.StrongA
import OneOracleAdaptive.Count
import Adaptive.EndMT
import Oracle.Tools
/-! The strong form holds for the reductions that drop long outputs, and their counts. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Classical E2E E2E.RO E2E.AX E2E.AC E2E.AG E2E.PM E2E.PF2 E2E.Fig Quant.Cnt Adaptive
open Threshold.Orc (budget_map)
open LazyTools (via_map')

theorem short_le (l o) : (cutS (short l o).2).length ≤ l := by
  unfold short; split
  · assumption
  · simp [cutS, tab]
theorem finish_short (l E k kr o msgs) : finishN (many l) E k kr (short l o) msgs = finishN (many l) E k kr o msgs := by
  unfold short; split
  · rfl
  · next h =>
    have a : ∀ σ, ¬ Shaped l σ → finishN (many l) E k kr (o.1, σ) msgs = .ret false := fun σ s => by
      unfold finishN many; dsimp only; split
      · rw [if_neg s, ite_self]
      · rfl
    exact (a _ fun s => s.2.2.1 rfl).trans (a o.2 fun s => h s.2.2.2).symm
theorem succ3_short (l E n) (T : Adv2) : succ3 (many l) E n (T.map (short l)) = succ3 (many l) E n T := by
  unfold succ3 prog3N
  simp only [via_map']
  simp only [Prog.map, passoc, Prog.bind, finish_short]
attribute [local irreducible] funM endM xaLaw draws in
theorem readsM (H n Q l) {T : Nat → Env → Adv2} {k b : Nat} (h : ∀ j xa, RP none' False none' k fun sb => T j ⟨xa, sb⟩)
    (hb : ∀ j E, (T j E).Budget Q2.isMsg b) (M t) : RP none' True none' (k + 4096 * b + l) fun sb =>
      solveM (koAllM H n Q fun j E => (T j E).map (short l)) sb M t := by
  refine (RP.under (m := none') ?_ _ _).bind fun r => RP.const (k := 0) _
  refine .coin _ fun j _ => .coin _ fun xa _ => .coin _ fun sd _ => .coin _ fun m _ => ?_
  simp only [bodyM, via_map', Env.plant]
  simp only [Prog.map, passoc, Prog.bind]
  generalize FKey.rho ⟨fun _ => 0, sd⟩ = ρ
  generalize upd xa ρ M = xa
  exact .more ((((h j xa).last (fun _ => (hb j _).scale 4096) (fun s => pot s.2.2.1) (funM_rp xa H ρ sd m n) (none, sW0, sM0)).frame l).bind
    fun r => .more (endM_rp xa H ρ sd m (r.2.1.getD []) r.2.2.1.2.2.2.e (short l r.1) r.2.2.2).lift (Nat.add_le_add_left (short_le ..) _))
    (Nat.le_of_eq rfl)
theorem idealM (H n Q l U cap G) {A : AL.AdvA AG.Out} {qH qM c : Nat} (hA : AL.WithinI A qH qM)
    (hr : ∀ xa, RP (fun c : AL.CmdA => 2 * c.isHash) False none' c fun sb => A ⟨xa, sb⟩) (M t) :
    Quant.Cnt.W any True (c + 2 * (qH + 384 * qM) + 4096 * (8 * qM) + l) fun sb => (.ofProg (solveM (koAllM H n Q fun j E =>
      (adv2 simB U cap A (AL.forgedA G) j E).map (short l)) sb M t) : QP Target.still Bytes Y Sol) := by
  have b := fun E => AL.hopCA G U cap false E A _ _ (hA E).1 (hA E).2
  have d := fun j E => AB.hopBB AB.theX E j _ _ _ _ (b E).1 (b E).2
  have r := readsM H n Q l (T := fun j E => AW.twoS cap.run E (AB.simA AB.theX E j (AL.progA U cap false A (AL.forgedA G) E)))
    (k := c + 2 * (qH + 384 * qM)) (fun j xa => twoS_rp xa cap.run ?_) (fun j E => (AW.two _ _ E _ _ _ (d j E).1 (d j E).2).2) M t
  · have w := r.toW (R := Target.still) (j := 0) (K := fun _ a => .ofProg (.ret a)) fun a => .ret a
    simp only [← ofProg_bind, Threshold.bind_ret] at w
    exact .more w (by omega)
  have e : ∀ sb (T : Prog AL.VQA AL.VAA Bool), AB.simA AB.theX ⟨xa, sb⟩ j T = AB.simA AB.theX ⟨xa, sb0⟩ j T := fun sb T => by
    unfold AB.simA
    rw [simE_same]
  simp only [e]
  exact ((progA_rp xa U cap _ (hr xa) fun E => (b E).1).beneath _ _).bind fun _ => RP.const (k := 0) _
variable {W : Num → Com} {z : Size} {ν : Nat} {γ : Rat}
theorem cutOf_few {B : RAdvA K AG.Out} {b c : Nat} (h : WithinA B (z.q + 2 ^ 32 * z.n) b (2 * z.n) c)
    (hr : ∀ xa, RP none' False none' (z.q + 2 * 2 ^ 31 * z.n) fun sb => B ⟨xa, sb⟩) : FewA z (cutOf W z B).solve := fun M t => by
  unfold cutOf callers
  exact uses_of (.more (idealM a1025 _ _ _ _ _ _ ((hopsA K).refB codec (setupOf W) z.cap z.n z.k z.r false _ B _ _ _ _ h)
    (fun xa => AR.simP_rp xa codec (setupOf W) z.cap z.n z.k z.r false (hr xa)) M t) (by unfold Size.all; omega))
attribute [local irreducible] callers koAllM succ3 envLaw in
theorem cut_bounds {x} {B : RAdvA K AG.Out} (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hq : z.q ≤ 2 ^ 252) (hn : z.n ≤ 2 ^ 59)
    (J : z.Holds 0 B) (h : ∀ y, typed W z B (rforgedN (many (z.n + 1))) (boxLE K) ≤ y → Below x y (kemOf W z B) z 0 γ) :
    Moulin.BoundsM x (cutOf W z B) z ν γ := by
  obtain ⟨b, ε, s, t⟩ := parts_of (hopsA K) hW hn J (ends.1 (z.n + 1))
  have b' : Within2 _ _ _ := fun j E => ⟨budget_map (b j E).1 (short (z.n + 1)), budget_map (b j E).2 _⟩
  have u := stTail a1025 holds1025 _ _ _ tier62 (z.n + 1) z.cap.blk z.cap.kg _ _ (by simp only [Size.cap]; omega) (by omega) _ b' _ ε s
    fun j => by simpa only [succ3_short] using t j
  rw [show z.cap.blk / 8 = z.n by simp only [Size.cap]; omega, Rat.div_def (z.n : Rat)] at u
  refine ⟨h _ ?_, fun sb M v => (asksM a1025 _ _ _ _ _ b' sb M v).1.mono (by unfold Size.all; omega)⟩
  rw [Rat.div_def (z.n : Rat), show ((2 : Rat) ^ 209)⁻¹ = 2 * ((2 : Rat) ^ 210)⁻¹ by decide +kernel]
  exact arMany Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)) u
    (seeds3_le (by unfold Size.all; omega))
theorem three_first {x r B} (a : Moulin.BoundsM (x (More (z.n + 1))) r z ν γ) (b : Moulin.Three x B z ν γ) : Moulin.Three x (r, B.2) z ν γ :=
  ⟨a, b.2⟩

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep} (hR : Refines code room Rep)
include hR
theorem cut_strong (hB : Blind Rep) : Moulin.StrongA code (cutM code room) := fun W A z ν γ h =>
  have J := joinM hR hB h (meets_many (z.n + 1)) (by omega)
  cut_bounds h.1 h.2.2.1 h.2.2.2.1 J.2 fun _ => below_of (hopsA K).store h.2.1 h.2.2.2.1 (onlyH_forgedN _) J
theorem cut_strongT (hB : Blind Rep) : Moulin.StrongTA code (cutMT code room) := fun W C A z ν γ hC h =>
  have hS := storeT (hopsU K) (hopCalm K)
  have b := advLT_within (room := room) (C := C) hR.cost h fun o x => forgery (pack o) x.s
  have J : z.Holds 0 (clockedA C.model (advLT code room C W A fun o x => forgery (pack o) x.s)) := (hopTimed K C.model _ _ _ _ _ _ b).2
  have hn := h.2.2.2.1
  three_first (B := reduceMT code room W C A z) (cut_bounds h.1 h.2.2.1 hn J fun _ k =>
    below_gen (hopsA K).store h.2.1 J (arJ (joinMT hR hB h (meets_many (z.n + 1)) (by omega)) (Rat.add_nonneg (by decide +kernel)
        (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) (byteLoss_le (by unfold Size.all; omega) (by unfold Size.all; omega)))
      (fun δ g => hS codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false C.model _ _ _ _ _ _ δ γ _ hC b g (by dsimp only; omega) (onlyH_forgedN _)) k)
    (strongT_of hR hB hS W C A z ν γ hC h)
theorem cutM_few {A} (h : Moulin.Within some W A z ν γ) : FewA z (cutM code room W A z).solve :=
  let ⟨a, b, c, d, h0, h1, h2, h3, h4, h5⟩ := h
  have w : Moulin.Within some W (A.map pack) z ν γ :=
    ⟨a, b, c, d, budget_map h0 _, budget_map h1 _, budget_map h2 _, budget_map h3 _, budget_map h4 _, budget_map h5 _⟩
  cutOf_few (advF_within hR w) fun xa => advLate_rp xa room hR.cost_le w _
theorem cutMT_few (C) {A} (h : Moulin.Within Timed.cmd W A z ν γ) : FewA z (cutMT code room W C A z).1.solve :=
  cutOf_few (hopTimed K C.model _ _ _ _ _ _ (advLT_within hR.cost h _)).2 fun xa => clockedA_rp xa _ (advLT_rp xa room hR.cost_le C h _)
end Threshold.Moulin.OneOracle
