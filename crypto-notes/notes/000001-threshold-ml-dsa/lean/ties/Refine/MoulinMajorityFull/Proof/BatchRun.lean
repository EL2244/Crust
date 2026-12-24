import Refine.MoulinMajorityFull.Proof.BatchNonces
import Refine.MoulinMajorityFull.Proof.BatchRunSixMeets
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32000 in
theorem circuit_run_meets {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {wordOf : S → Vals} {DyAt : S → (ℕ → Fq) → Prop} {rOf : S → Broadcast G}
    {member : Bool} (hS : ShowLaw I.openOpenerInst.prepRunningInst line p At t i member wordOf DyAt rOf)
    {S₀ : Finset (Party G)} {kr : KeyInfo} {K : ℕ} (ht : t = .batch S₀ kr K) (hK : K % 4 = 0) (hK0 : 0 < K)
    {β : Type} {R : β → Outputs Fp → Prop} {ah : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept)
    {m0 m : Prog} {live : ℕ → ℕ} {made : ℕ → Ys → ℕ → Fp} {pq : ℕ → Ys → ℕ → Fp}
    {e : PreCommit G (β × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o R ah plain kept (fun ys => stage5 t.row (pts true) (m0.sign pts) K live (made · ys) (pq · ys)) e m 5)
    {x : Self} {s : S} (hx : At 5 x s) (ho : p.own s = o)
    {circ : batch.Circuit} {c : program.Program} (hc : Is c m) (hf : m.Fine pts) (hr : m.Rooted)
    (hC : CircuitAt m circ K (m0.sign pts) made pq)
    {cls : params.Params} (hcls : ClassReads cls (G.params t.committee))
    {lw : program.Wires} {vlw : Wv} (hlw : IsW c lw vlw) (hlh : m.Has vlw (2816 * K) fun _ g => liveAt (pts true) live g)
    (hlr : ¬ m.Waits vlw)
    (hld : ∀ j < 2816 * K, vlw.get m.lists j < m.one ∧ vlw.get m.lists j ∉ m.used ∧
      ∀ b k, m.taken b ≤ k → k < m.dealt b → vlw.get m.lists j ≠ m.first b + k)
    (honce : ∀ j < 2816 * K, ∀ j' < 2816 * K, vlw.get m.lists j = vlw.get m.lists j' → j = j')
    (hwait : ∀ w, m.wait w = false) (hfol : member = true → i ∈ t.dealers → m.follows = false)
    {mw : program.Wires} {vm : Wv} (hmw : IsW c mw vm) (hmh : m.Has vm 2816 fun _ g => pts true (5632 * K + g))
    (room : RunRoom m K) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
      (batch.Circuit.run I circ x c cls lw mw) ((earlyP p e).run s) (line x)
      fun r z v => At 11 z.1 v.2 ∧ p.own v.2 = o ∧ wordOf v.2 = wordOf s ∧ (∀ dy, DyAt s dy → DyAt v.2 dy) ∧ rOf v.2 = rOf s ∧
        match v.1 with
        | .done (out, seen, n) => n = 11 ∧ ∃ shown m'' a6 c6 c10 a11 c11, r = .Ok shown ∧ Is z.2 m'' ∧ Ext c z.2 ∧
            m''.Fine pts ∧ m''.follows = m.follows ∧ m''.dealt = m.dealt ∧ m''.taken false = m.taken false + 845 * K ∧
            m''.taken true = m.taken true + 498 * K ∧ m''.landed = m''.count ∧
            m''.values.length = m''.count ∧ m''.count = m.count + 4161 * K ∧ m''.products = m.products + 6477 * K ∧
            (∀ w < m.wires, ∀ ys, m''.val ys w = m.val ys w) ∧ ∀ v', seen.map (evalShown ah) = m''.seen (m''.path v') ∧ ∃ o',
            endOf pts K live m.count a6 c6 c10 a11 c11 (m''.path v') = .done o' ∧ R out o' ∧ ShownList m'' (m''.path v') shown.val o' ∧
            (∀ s' ∈ shown.val, AttemptAt m'' (pts true) (m.dealt true) K live s' o') ∧ ∀ τ, K ≤ τ → o'.revealed τ = none
        | .last _ => False := by
  have hafresh : key.afresh = ok () := by
    obtain ⟨u, e, -⟩ := spec_imp_exists afresh_spec
    cases u; exact e
  unfold batch.Circuit.run
  have hbl : circ.blocks.val.length = K / 4 := hC.blocks
  have e4 : 11264 * circ.blocks.val.length = 2816 * K := by rw [hbl]; omega
  refine Check.meets_step (nonces_loop_spec hc hf circ.blocks (fun b => after (247808 * b) (m0.sign pts)) made
    (fun b hb => ⟨(hC.block b hb).1, (hC.block b hb).2.1, (hC.block b hb).2.2, by rintro ⟨j, -, hj⟩; simp [hwait] at hj⟩)
    (vl := vlw) (gl := fun _ g => liveAt (pts true) live g) hlw (e4 ▸ hlh) hlr (e4 ▸ hld) (e4 ▸ honce)
    (room.fits.mono (by rw [hbl]; omega)) (room.spare.mono (by rw [hbl]; omega)) _) ?_
  rintro ⟨c1, nonces⟩ ⟨m1, h1, x1, f1, g1, t1, n1, p1, l1, pl1, b1⟩
  have hcl : circ.coins.val.length = K := hC.coins
  choose B Q hBQ using hC.coin
  have hnw : ∀ v : Wv, ¬ (m.spend vlw).Waits v := fun v ⟨j, _, hj⟩ => by simp [Prog.spend, hwait] at hj
  refine Check.meets_step (round1_spec h1 f1 circ (fun i => if hi : i < circ.coins.val.length then B i hi else 0)
    (fun i => if hi : i < circ.coins.val.length then Q i hi else 0) (coinBits (m0.sign pts) K) pq
    (fun i hi => by
      simp only [dif_pos hi]
      obtain ⟨hb, hp, hs⟩ := hBQ i hi
      refine ⟨({ hb with has := hb.has.spend vlw, ready := hnw _ } : CoinBits _ _ _ _).grows g1,
        (⟨hp.parts, hp.has.spend vlw⟩ : CoinPairs _ _ _ _).grows g1, (hp.has.spend vlw).ready g1 (hnw _), hs⟩)
    (by unfold Prog.PreTake; rw [t1, g1.same.2.2.1, hcl]; have := room.plain; simp only [Prog.PreTake, Prog.spend] at this ⊢; omega)
    (Fits.after (n := 33792 * circ.blocks.val.length) (show (m.spend vlw).Fits _ from room.fits.mono (by rw [hbl, hcl]; omega)) g1)
    ⟨by rw [n1, hbl, hcl]; have := room.spare.1; omega, by rw [p1, hbl, hcl]; have := room.spare.2; omega⟩) ?_
  rintro ⟨circ1, c2⟩ ⟨m2, K2, s2, w2, tk2, bl2, cl2, hco2, mr, st2a, st2b⟩
  have hg2 : m2.landed = m.landed ∧ m2.values = m.values :=
    ⟨w2.grows.same.2.2.2.1.trans g1.same.2.2.2.1, w2.grows.same.2.2.2.2.trans g1.same.2.2.2.2⟩
  have hw2 : m2.waiting = 3168 * K := by
    have hv := hA.2.1
    simp only [Prog.waiting]
    rw [tk2.2.2.1, n1, hg2.2, hv, hbl, hcl]
    omega
  simp only [hafresh, bind_tc_ok]
  refine show_step_law (Q' := fun ys => stage6 t.row (pts true) (m0.sign pts) K live (pq · ys) (shownAt ys m.count (K / 4) 11264)
      (K2 · ys) (fun i k => s2 i k ys)) hS hp hk hx ho (by norm_num) (by norm_num) w2.is hA
    (fun ys => steps5 (by omega) (hbl ▸ b1 ys) (hcl ▸ st2a ys 4) (hcl ▸ st2b ys)) (fun ys => sends5 (by omega)) hg2
    (fun hm hi => by rw [w2.grows.same.1, g1.same.1]; exact hfol hm hi)
    (by rw [hw2, ht]; simpa using rounds_shown (G := G) S₀ kr K (j := 0) (by norm_num)) ?_ ?_
  · intro x6 c6 s6 e6 sums6 hx6 ho6 hw6 hd6 hr6 hl6 hc6 hext6 hA6
    show Meets _ _ _ (sixCode I circ1 cls nonces mw (.Ok (), x6, c6)) _ _ _
    exact six_meets hS ht hK hK0 hp hk hcls hlh hld hfol hmw hmh room hbl x1 g1 t1 n1 p1 l1 pl1 hcl w2 tk2 cl2 hco2
      hx6 ho6 hw6 hd6 hr6 hl6 hc6 hext6 hA6
  · rintro err ⟨z1, z2⟩
    exact ⟨(z1, z2), by simp [prep_branch_err, prep_residual_err], rfl⟩

end Refine.MoulinMajorityFull.Batch
