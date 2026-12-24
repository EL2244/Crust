import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.PlusZkRom
import Sylvanite.Proof.Math.Leak.Plus
import Sylvanite.Proof.Math.Protocol.Final
import Sylvanite.Proof.Math.Protocol.Instances
/-! Costs and zero knowledge of the client proof system that hands out what it shows. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Nizk Privacy

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X : Type} (P : Iop St Wit Coins Msg Part Leaf X)
  (shown : St → List Msg → List X → Words) (tried : X → Words)

section
variable {m : Type → Type*} [Monad m] [LawfulMonad m] (O : Oracle m St Msg Leaf Digest X)

theorem roundsL_snd (st w c) (r : ℕ) (h : Digest) (ms : List Msg) (xs : List X) :
    Prod.snd <$> P.roundsL shown O st w c r h ms xs = P.rounds O st w c r h ms xs := by
  induction r generalizing h ms xs with
  | zero => simp only [roundsL, rounds, map_pure]
  | succ r ih =>
    simp only [roundsL, rounds, map_bind, ← ih]
    congr 1; funext x
    split_ifs
    · simp only [map_bind, bind_pure_comp, Functor.map_map]
    · simp only [map_pure]

theorem findNonceL_snd (h : Digest) (r s : ℕ) :
    Prod.snd <$> P.findNonceL O h r s = P.findNonce O h r s := by
  induction r generalizing s with
  | zero => simp only [findNonceL, findNonce, map_pure]
  | succ r ih =>
    simp only [findNonceL, findNonce, _root_.map_bind, ← ih]
    congr 1; funext x
    split_ifs
    · simp only [map_pure]
    · simp only [bind_pure_comp, Functor.map_map]

theorem proveL_snd (st w c) :
    Prod.snd <$> P.proveL shown tried O st w c = P.prove O st w c := by
  simp only [proveL, prove, _root_.map_bind, ← P.roundsL_snd shown O, bind_map_left]
  congr 1; funext h₀; congr 1; funext ds; congr 1; funext t; congr 1; funext h₁; congr 1; funext o
  rcases o.2 with _ | ⟨h, ms, xs⟩
  · simp only [map_pure]
  · simp only [_root_.map_bind, ← P.findNonceL_snd O, bind_map_left]
    congr 1; funext y
    rcases y.2 with _ | ⟨s, x⟩
    · simp only [map_pure]
    · dsimp only; cases P.pos x <;> simp only [map_pure, Option.map_none, Option.map_some]
end

theorem qbound_proveL (st w c) :
    (P.proveL shown tried romOracle st w c).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) :=
  .of_map Prod.snd (P.proveL_snd shown tried romOracle st w c ▸ qbound_prove P st w c)

end Nizk.Iop

theorem run_plus {Q σ C π β : Type} {R : Q → Type} (Dp : PMF Words) (D : PMF C)
    {g g' : C → Comp Q R (Words × π)} (e : g = g') (Dg : Option (Words × π) → Comp Q R β)
    (h : ∀ q, σ → PMF (R q × σ)) (s : σ) :
    (((Comp.coin (Dp.bind fun l => D.map (l, ·)) >>= fun r =>
      (fun o => some (r.1 ++ o.1, o.2)) <$> g r.2) >>= Dg).run h s).map Prod.fst =
    Dp.bind fun l => (((Comp.coin D >>= g') >>= fun o => Dg (some (l ++ o.1, o.2))).run h s).map
      Prod.fst := by
  simp only [e, Comp.coin_bind, Comp.sample_bind, Comp.run_sample, PMF.bind_bind, PMF.map_bind,
    PMF.bind_map, Function.comp_def, bind_map_left]

namespace Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

open Classical in
variable (C k) in
/-- The simulator: an independent pattern, then what the simulated run shows and its proof. -/
noncomputable def simPlus (hc : c.Ok) : (C.fullPlus c k).cl.Sim where
  Chal := (hc.sim (H := C.hashes)).Chal
  Z := (hc.sim (H := C.hashes)).Z
  Dchal := (hc.sim (H := C.hashes)).Dchal
  proj := (hc.sim (H := C.hashes)).proj
  sim st key x z L :=
    letI : DecidableEq (Nizk.Q (ClSt C.hashes) _ _ Digest) := (c.sys C.hashes).decQ
    ((C.patCl c k).dist.map Prod.fst).bind fun l =>
      (((hc.hvzk (H := C.hashes)).comap (·, key)).simulateL
        (fun st t ms π => (Iop.shownBy _ c.shown (Raw.tried c.logN c.l) st t ms, π)) st x z L).map
        fun o => (some (l ++ o.1.1, o.1.2), o.2)

theorem costsPlus (hc : c.Ok) : (C.fullPlus c k).cl.Costs c.cp c.cv where
  prove st key w y := .sample _ _ _ fun r => (Iop.qbound_proveL _ _ _ st _ r.2).map _
  verify st key π := by
    rcases π with ⟨l, _ | π⟩
    exacts [.pure _ _, hc.costs.verify st key π]
  det st key π := by
    rcases π with ⟨l, _ | π⟩
    exacts [.pure _, hc.costs.det st key π]

open Classical in
theorem zkPlus' (hc : c.Ok) : (C.simPlus k hc).ZK (fun _ _ _ => True) c.cp c.epsZk := by
  let _ : DecidableEq (Nizk.Q (ClSt C.hashes) _ _ Digest) := (c.sys C.hashes).decQ
  have hp := (hc.wf (H := C.hashes)).pos
  have hpos (key : P.FullKey) : ∀ x S, ((c.tail C.hashes).iop.comap fun s => (s, key)).pos x = some S →
      ((c.tail C.hashes).iop.comap fun s : ClSt C.hashes => (s, key)).Opens c.l S := fun x S e =>
    ⟨(hp.shape x S e).2.1.imp ne_of_lt, (hp.shape x S e).1.le, (hp.shape x S e).2.2⟩
  refine ⟨fun st key x z L o ho => ?_, fun st key w y _ T L hL Dg hD => ?_⟩
  · obtain ⟨l, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    refine (Hvzk.simulateL_log _ _ (hpos key) st x z L a ha).trans ?_
    have := hc.l_le
    change L.length + (1 + 2 ^ c.logN + 2 * (c.μ + 3) + 2 ^ 32 + c.l) ≤ L.length + c.cp
    rw [ClientCfg.cp]; omega
  · have key' (l : Words) := ((hc.hvzk (H := C.hashes)).comap (·, key)).zk_romL
      (out := fun st t ms π => (Iop.shownBy _ c.shown (Raw.tried c.logN c.l) st t ms, π))
      (by change 2 ≤ c.μ + 3; omega) (hpos key)
      (Iop.runs_bodyL _ c.shown (Raw.tried c.logN c.l) st (c.tab w y)) trivial
      L hL (fun o => Dg (some (l ++ o.1, o.2))) fun _ => hD _
    refine (Close.of_eq (ε := 0) ?_).trans ((Close.bind_left
      (p := (C.patCl c k).dist.map Prod.fst) fun l _ => key' l).trans
      (Close.of_eq (ε := 0) ?_)) |>.mono ?_
    · exact run_plus _ _ (funext fun r => Iop.proveL_eq
        ((c.tail C.hashes).iop.comap (·, key)) c.shown (Raw.tried c.logN c.l) st (c.tab w y) r) Dg _ L
    · rw [PMF.bind_comm]
      congr 1; funext x
      simp only [simPlus, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rfl
    · rw [zero_add, add_zero, KeyCfg.card_digest, ZMod.card]
      exact le_rfl

theorem zkPlus (hc : c.Ok) {ψ a lam zk}
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk) :
    (C.simPlus k hc).ZK (fun _ _ _ => True) c.cp (epsZkCl zk) :=
  ⟨(zkPlus' hc).len, fun st K w y hw T L hL D hD =>
    ((zkPlus' hc).close st K w y hw T L hL D hD).mono (ClientCfg.epsZk_le h T)⟩

end Consts

namespace Suites
protected theorem _root_.Sylvanite.SuiteId.zkPlus (s : SuiteId) : (s.C.simPlus s.key s.clOk).ZK (fun _ _ _ => True) s.cl.cp
    (epsZkCl s.zk) := Consts.zkPlus s.clOk s.numA
end Suites
end Sylvanite
