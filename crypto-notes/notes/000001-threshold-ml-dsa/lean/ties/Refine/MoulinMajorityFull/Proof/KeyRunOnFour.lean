import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.KeyMakingFour
import Refine.MoulinMajorityFull.Proof.KeyMakingRuns
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyRunOnCut
import Refine.MoulinMajorityFull.Proof.KeyRunOnFacts
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

theorem FourthAt.land {m : Prog} {x : key.Fourth} {e : ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp}
    (h : FourthAt m x e pv) (s : List Fp) : FourthAt (m.land s) x e pv :=
  ⟨h.cands, h.pairs, fun i hi =>
    let ⟨a, b, c', d⟩ := h.each i hi; ⟨a.land s, b, c'.land s, d⟩⟩

theorem SourcesAt.land {m : Prog} {x : key.Fourth} {A e : ℕ → Fp} {sq : Ys → ℕ → Fp} (h : SourcesAt m x A e sq) (s : List Fp) :
    SourcesAt (m.land s) x A e sq := ⟨h.runs, h.sources.land s, h.squares.land s, h.qm.land s⟩

theorem makingC_sends (r : Row) (kept e : ℕ → Fp) : (makingC r kept e).Flies := by
  rw [makingC_eq]
  refine (Program.Flies.bind ?_ _).1
  have fl : (mulShared 5632 (after 33 kept) (after 33 kept)).Flies := trivial
  exact Program.flies_par ((fl.bind _).1.bind _).1.live (by exact trivial) (.inl ((fl.bind _).1.bind _).1)

theorem three_fol {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts0 : dealt.Points}
    (hpts : DealtAt t i o pts0) (r : Broadcast G) (hd : i ∈ t.dealers) : (threeModel pts0 (ptsG t i o) r).follows = false := by
  subst htask
  have hp := hpts.2.2
  rw [if_pos hd] at hp
  have hne : (pts0.plain : alloc.vec.Vec field.Fp).val ≠ [] := by
    intro e; rw [e] at hp; have := hp.1.1; simp [Task.plan, Plan.count] at this
  rw [threeModel, (ts_keeps _).2.2.2.2.2.2.1]
  show (startModel pts0 _).follows = false
  unfold startModel; rw [if_neg hne]; rfl

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem four_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G}
    (hL : ShowLaws p Rel nOf t i Flight Out Shown) {o : PartyState G} {pts0 : dealt.Points} (hpts : DealtAt t i o pts0)
    (r : Broadcast G) (hcut : ∀ n, 30984 ≤ n → (r.sum n).1 = 0)
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 4) (ho : p.own s = o)
    {c : program.Program} (hc : Prog.Is c (threeModel pts0 (ptsG t i o) r)) {cls : params.Params}
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hok : ∀ x' s' c' (m' : Prog) (fourth : key.Fourth) (sq : Ys → ℕ → Fp) (pv : ℕ → Ys → ℕ → Fp)
      (e' : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)), Rel x' s' → nOf s' = 5 → p.own s' = o → Prog.Is c' m' →
      m'.Fine (ptsG t i o) → (∀ w, m'.wait w = false) →
      FourthAt m' fourth ((threeModel pts0 (ptsG t i o) r).sign (ptsG t i o)) pv →
      SourcesAt m' fourth (after 33 (ptsG t i o true)) ((threeModel pts0 (ptsG t i o) r).sign (ptsG t i o)) sq →
      m'.taken false = 36748 → m'.taken true = 5665 → m'.count = 36748 → m'.products = 36748 → m'.kept.length ≤ 30984 →
      m'.dealt = sizesDealt dealt.Sizes.KEY → m'.wires ≤ 147283 → m'.lists.length ≤ 100000 →
      (i ∈ t.dealers → m'.follows = false) →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
        (fun ys => after4 t.row (ptsG t i o true) ((threeModel pts0 (ptsG t i o) r).sign (ptsG t i o)) (sq ys)
          (fun j => pv j ys)) e' m' 5 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterFour I x' c' fourth cls)
        ((earlyP p e').run s') (line x') Rf)
    {e4 : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (fun _ => q0 t i o r) e4 ((threeModel pts0 (ptsG t i o) r).take true 5632).2 4) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterSquares I x c cls)
      ((earlyP p e4).run s) (line x) Rf := by
  subst htask
  obtain ⟨hF, hR, -, hvl, -, hco, hpr, hsi, htf, htt, hde, hwi, hli, hkl, -⟩ := three_facts rfl hpts r
  rw [afterSquares_eq]
  have tp : (threeModel pts0 (ptsG (Task.keygen (G := G) ρ) i o) r).PreTake false 5764 := by
    simp only [PreTake, htf, hde, key_dealt]; norm_num
  have tk' : (threeModel pts0 (ptsG (Task.keygen (G := G) ρ) i o) r).PreTake true 5632 := by
    simp only [PreTake, htt, hde, key_dealt]; norm_num
  have fit : (threeModel pts0 (ptsG (Task.keygen (G := G) ρ) i o) r).Fits 100000 := by
    simp only [Fits, hwi, hli]; norm_num
  refine Check.meets_step (round4_spec hc hF hR (by rw [hsi]) tp tk' fit (by rw [hco, hpr]; norm_num)) fun z hz => ?_
  obtain ⟨fourth, c5⟩ := z
  obtain ⟨m5, m4, sq, pv, hwent, h5tf, h5tt, h5c, h5p, h5k, hfx, hsx, hst⟩ := hz
  rw [htt] at hsx hst
  refine Check.meets_step afresh_spec fun _ _ => ?_
  let K : core.result.Result Unit End → Self × program.Program →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ => afterFour I L.1 L.2 fourth cls
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r3, L.1, L.2)
  show Meets _ _ _ (prep.reveal I x c5 >>= fun z => K z.1 z.2) _ _ _
  refine show_step hI hL.toShowParty (pts := ptsG _ i o) (ptsG_plain ..) (ptsG_kept ..) hx ho hn hwent.is
    (Q := fun _ => q0 _ i o r)
    (Q' := fun ys => after4 (Task.keygen (G := G) ρ).row (ptsG _ i o true)
      ((threeModel pts0 (ptsG _ i o) r).sign (ptsG _ i o)) (sq ys) (fun j => pv j ys)) hA
    (fun _ => by rw [q0_eq rfl hpts r hcut]; exact step4 _ _ _ (hst _).1 (hst _).2)
    (fun _ => by rw [q0_eq rfl hpts r hcut]; exact makingC_sends _ _ _)
    (by
      have hw5 : m5.waiting = 5764 := by
        simp only [Prog.waiting, h5c, hwent.grows.same.2.2.2.2, hvl, hco]
      rw [hw5]; simp [Task.rounds])
    (fun hd => by rw [hwent.grows.same.1]; exact three_fol rfl hpts r hd) (by norm_num)
    ⟨hwent.grows.same.2.2.2.1, hwent.grows.same.2.2.2.2⟩
    (fun y σ hyn hn' ho' => hL.quiet y σ hyn (by omega) (by omega)) ?_ ?_
  · intro x' c'' s' e' sums hR hn' ho' hsl his hext hA'
    simp only [K, prep_branch_ok, bind_tc_ok]
    have g := hwent.grows
    have pl : m5.PreLand sums := by
      simp only [PreLand, hsl, Prog.waiting]
      have := hwent.fine.shown
      omega
    exact hok x' s' c'' _ fourth sq pv e' hR hn' ho' his (hwent.fine.land pl) (fun _ => rfl) (hfx.land sums) (hsx.land sums)
      (by show m5.taken false = _; rw [h5tf, htf]) (by show m5.taken true = _; rw [h5tt, htt])
      (by show m5.claims.length = _; rw [show m5.claims.length = m5.count from rfl, h5c, hco])
      (by show (m5.claims.map _).sum = _; rw [show (m5.claims.map _).sum = m5.products from rfl, h5p, hpr])
      (by show m5.kept.length ≤ _; rw [h5k]; exact hkl)
      (by show m5.dealt = _; rw [g.same.2.2.1, hde])
      (by show m5.wires ≤ _; have := g.wires.2; omega) (by show m5.lists.length ≤ _; have := g.lists.2; rw [hli] at this; simpa using this)
      (fun hd => by show m5.follows = false; rw [g.same.1]; exact three_fol rfl hpts r hd) hA'
  · intro err L'
    simp [K]

end Refine.MoulinMajorityFull.Key
