import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.ZkSuites
import Sylvanite.Proof.Math.Leak.PlusZk
/-! Quantum zero knowledge of the client proof system that hands out what it shows. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Nizk Privacy Quantum

theorem Nizk.Hvzk.run_codeG {St Wit Coins Msg Part Leaf X D γ : Type} [Inhabited D] [Inhabited X]
    [Inhabited Msg] [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
    [DecidableEq (Q St Msg Leaf D)] {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop}
    {Z : Type} {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞} (hv : Hvzk P Rel leak l δ p p₀)
    (out : St → P.Tape D → List Msg → Option (Proof Msg Part D) → γ) (st x₁ z L) :
    (hv.codeG (out st) st x₁ z).run roP L = hv.simulateL out st x₁ z L := by
  simp only [Hvzk.codeG, Hvzk.simulateL, askP, Comp.run_bind, Comp.run_ask, roP, Comp.run_coin,
    Comp.run_map, run_progAll, PMF.pure_map, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  rfl

/-- An independent pattern in front of what the run shows. -/
theorem Quantum.QClose.plus {Q C X π α : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {M : Reg Q} (Dp : PMF Words) (μ : PMF C) (ν : PMF X)
    {b : C → Comp Q R (Words × π)} {s : X → Comp (AP R) APR (Words × π)}
    {D : Option (Words × π) → Game R M α} {ε L ψ}
    (h : ∀ l, QClose ε (inGame (reads (Comp.coin μ >>= b)) >>= fun o => D (some (l ++ o.1, o.2)))
      (inGame (Comp.coin ν >>= s) >>= fun o => D (some (l ++ o.1, o.2))) L ψ) :
    QClose ε (inGame (reads (Comp.coin (Dp.bind fun l => μ.map (l, ·)) >>= fun r =>
        (fun o => some (r.1 ++ o.1, o.2)) <$> b r.2)) >>= D)
      (inGame (Comp.coin ν >>= fun x => Comp.coin Dp >>= fun l =>
        (fun o => some (l ++ o.1, o.2)) <$> s x) >>= D) L ψ := by
  intro g hg
  have e1 : cval (inGame (reads (Comp.coin (Dp.bind fun l => μ.map (l, ·)) >>= fun r =>
      (fun o => some (r.1 ++ o.1, o.2)) <$> b r.2)) >>= D) g L ψ = Ex Dp fun l =>
      cval (inGame (reads (Comp.coin μ >>= b)) >>= fun o => D (some (l ++ o.1, o.2))) g L ψ := by
    refine (ex_bind _ _ _).trans (ex_congr _ fun l _ => (ex_map _ _ _).trans ?_)
    refine ex_congr _ fun r _ => congrArg (cval · g L ψ) ?_
    exact (congrArg (· >>= D) ((congrArg _ (Comp.subst_map ..)).trans (Comp.subst_map ..))).trans
      (bind_map_left ..)
  have e2 : cval (inGame (Comp.coin ν >>= fun x => Comp.coin Dp >>= fun l =>
      (fun o => some (l ++ o.1, o.2)) <$> s x) >>= D) g L ψ = Ex Dp fun l =>
      cval (inGame (Comp.coin ν >>= s) >>= fun o => D (some (l ++ o.1, o.2))) g L ψ := by
    refine (Hidden.ex_comm ν Dp fun x l => cval (inGame
      ((fun o => some (l ++ o.1, o.2)) <$> s x) >>= D) g L ψ).trans
      (ex_congr _ fun l _ => ex_congr _ fun x _ => congrArg (cval · g L ψ) ?_)
    exact (congrArg (· >>= D) (Comp.subst_map ..)).trans (bind_map_left ..)
  rw [e1, e2]
  exact ⟨ex_le_add _ fun l _ => (h l g hg).1, ex_le_add _ fun l _ => (h l g hg).2⟩

namespace Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

open Classical in
variable (C k) in
/-- The simulator as a program. -/
noncomputable def codePlus (hc : c.Ok) : (C.simPlus k hc).Code := fun st key x z =>
  Comp.coin ((C.patCl c k).dist.map Prod.fst) >>= fun l => (fun o => some (l ++ o.1, o.2)) <$>
    ((hc.hvzk (H := C.hashes)).comap (·, key)).codeG
      (fun t ms π => (Iop.shownBy _ c.shown (Raw.tried c.logN c.l) st t ms, π)) st x z

open Classical in
theorem qzkPlus (hc : c.Ok) {ψ a lam zk}
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk)
    (hp : 2 ^ 2400 ≤ P.q ^ c.nr) (hn : 16 * (2 * 2 ^ c.logN + 2 * (c.μ + 3) + 2 ^ 32) ≤ 25 * 2 ^ 32) :
    (C.simPlus k hc).QZK (C.codePlus k hc) (fun _ _ _ => True) c.cp
      fun T => ((2 : ℝ≥0∞) ^ zk)⁻¹ + epsQzk T := by
  let _ : DecidableEq (Nizk.Q (ClSt C.hashes) _ _ Digest) := (c.sys C.hashes).decQ
  have hpos := (hc.wf (H := C.hashes)).pos.opens' (P := (c.tail C.hashes).iop)
  refine ⟨fun st key x z L => ?_, fun st key x z => .sample _ _ _ fun l => ?_, ?_⟩
  · refine congrArg (PMF.bind _) (funext fun l => (Comp.run_map ..).trans ?_)
    exact congrArg (PMF.map _) (((hc.hvzk (H := C.hashes)).comap (·, key)).run_codeG
      (fun st t ms π => (Iop.shownBy _ c.shown (Raw.tried c.logN c.l) st t ms, π)) st x z L)
  · exact (((hc.hvzk (H := C.hashes)).comap (·, key)).cost_codeG (hpos key) hc.l_le
      (fun t ms π => (Iop.shownBy _ c.shown (Raw.tried c.logN c.l) st t ms, π)) st x z).map _
  intro st key w y _ M T L φ hφ α D hD
  have key' (l : Words) := ((hc.hvzk (H := C.hashes)).comap (·, key)).qzkL c.shown
    (Raw.tried c.logN c.l)
    (by change 2 ≤ c.μ + 3; omega) (hpos key) (pr := (2 ^ num(digestBits))⁻¹)
    (by rw [ZMod.card]; exact h.fresh_le) (by rw [KeyCfg.card_digest]) (st := st)
    (w := c.tab w y) trivial hφ
    (fun o => D (some (l ++ o.1, o.2))) fun _ => hD _
  have h1 : c.μ * (c.e * (2 ^ 256)⁻¹ + 2 / Fintype.card K) +
      (2 * c.μ - 2 : ℕ) / (Fintype.card K : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ zk)⁻¹ :=
    le_trans (by gcongr; exact Nat.sub_le _ _) (h.zk_le c.basis)
  have h2 := mul_le_mul_left
    (add_le_add h1 (add_le_add (hidden_term hp T) (fresh_term hn (T + 1)))) (nsq φ)
  rw [← add_assoc] at h2
  have e : P.q = Fintype.card (ZMod P.q) := (ZMod.card _).symm
  conv_lhs at h2 => enter [1, 1, 2, 2, 1, 1, 1, 1]; rw [e]
  refine QClose.plus _ _ _ fun l g hg => ?_
  exact ⟨(key' l g hg).1.trans (add_le_add le_rfl h2), (key' l g hg).2.trans (add_le_add le_rfl h2)⟩

end Consts

namespace Suites
protected theorem _root_.Sylvanite.SuiteId.qzkPlus (s : SuiteId) : (s.C.simPlus s.key s.clOk).QZK
    (s.C.codePlus s.key s.clOk) (fun _ _ _ => True) s.cl.cp
    fun T => ((2 : ℝ≥0∞) ^ s.zk)⁻¹ + epsQzk T :=
  Consts.qzkPlus s.clOk s.numA (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
end Suites
end Sylvanite
