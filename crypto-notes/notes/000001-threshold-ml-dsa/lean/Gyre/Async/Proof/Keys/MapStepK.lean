import Gyre.Async.Proof.Keys.MapStepRead
import Gyre.Async.Proof.Keys.MapStepWires
import Gyre.Async.Proof.Signing.MapStepK
import Gyre.Async.Proof.Signing.MapStepPatch
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Opening Gyre.Async.Game Classical Gyre.Async.Base.Gap
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω ω' : Ω I} {σ : State ℕ (V L)}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)} {m : Rec L}

structure ListAt (E : Env L) (ω : Ω I) (σ : State ℕ (V L)) (s : Sd L) (k : ℕ) (pub : Pub ℕ (V L)) : Prop where
  (held : HeldAt E ω σ s pub.deal) (dealt : pub.deals ≠ []) (lt : k < E.p.counts.nsteps s) (isMul : E.p.counts.isMul s k = true)
structure StepAt (E : Env L) (ω : Ω I) (σ : State ℕ (V L)) (s : Sd L) (k : ℕ) (pub : Pub ℕ (V L)) : Prop
    extends ListAt E ω σ s k pub where
  (deals : pub.deals = [pub.deal]) (pub : pubOf σ s k = some pub)
theorem stepAt (hE : E.Fit) (h : Inside E ω σ) (hn : (E.c ω).NoLuck σ) (hu : σ.Had (.used s (.pre k) 1 pub))
    (hm : (E.c ω).modeOn .none s pub (.pre k) = .mul) : StepAt E ω σ s k pub :=
  have h1 := step_at hE h hn hu hm
  ⟨⟨heldAt hE h h1.2.1, h1.1 ▸ List.cons_ne_nil _ _, h1.2.2.2.1, h1.2.2.2.2⟩, h1.1, h1.2.2.1⟩
def Env.gap (E : Env L) (ω : Ω I) (Θ : One L) (s : Sd L) (pub : Pub ℕ (V L)) (k : ℕ) :
    Sd L → Shape → List (Step × List (V L)) → ℕ → ℕ → V L := fun _ _ _ _ v =>
  (E.list ω s pub k 0).getD v 0 -
    ((E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k (E.sim ω Θ s pub.deal 0)).getD v 0
theorem wires_move (Δ : Shift L) (pub : Pub ℕ (V L)) (j : ℕ) : (E.c ω).wires .none s pub (E.moved ω Δ s j) =
    (E.c ω).wires .none s pub ((E.c ω).truePt s j) + E.p.lag s j • (E.c ω).wires .none s pub fun i H v => Δ.val s H.b i v := by
  unfold Ctx.wires
  rw [← wire_smul, ← wire_add]
  rfl
theorem mode_mul {H η} (h : E.p.counts.isMul s k = true) : (E.p.circuit E.u H).mode s η k = .mul := by
  show (E.p.whole E.u H).mode s η k = .mul
  rw [mode_eq]
  split_ifs with hk
  exacts [if_neg (of_decide_eq_true h hk), rfl]
theorem own_circ (p : Game.Setup L) (u τ τ' υ π circ) : (p.own u τ τ' υ π circ).circ = circ := rfl
theorem at_circ (Δ D) : (E.at ω ω' Δ m s D j).circ =
    m.circ E.u (E.own ω' (E.p.circuit E.u ω'.H)) s (E.new ω Δ s D) (E.p.lag s j) false := own_circ ..
theorem circ_prods (u : Public) (c : Ctx Fq (V L) ℕ) (y a b η vals) : (m.circ u c s y a b).prods s η vals k =
    if s.hd.kind ≠ .sign then c.circ.prods s η vals k else (c.circ.prods s η vals k).zipIdx.map fun z =>
      (z.1.1, z.1.2.1, ⟨z.1.2.2.lin, z.1.2.2.cst - a • (algebraMap Fq _ ((m.opened s (c.circ.nattempts s η) (.pre k)).getD z.2 0) -
        (z.1.1.ev y * z.1.2.1.ev y - z.1.2.2.ev y))⟩) := rfl
theorem shift_prods (c : Ctx Fq (V L) ℕ) (a : Fq) (δ) {η vals} (w : ℕ → V L) (y : Wire → V L)
    (h : ∀ t z, (c.circ.prods s η vals k)[t]? = some z → δ s η vals k t = w t - (z.1.ev y * z.2.1.ev y - z.2.2.ev y)) :
    ((c.circ.prods s η vals k).zipIdx.map fun z => (z.1.1, z.1.2.1, (⟨z.1.2.2.lin,
      z.1.2.2.cst - a • (w z.2 - (z.1.1.ev y * z.1.2.1.ev y - z.1.2.2.ev y))⟩ : Form Fq (V L) Wire))) =
      (shiftCtx c a δ).circ.prods s η vals k := by
  simp only [shiftCtx, shiftCirc]
  refine List.ext_getElem (by simp) fun t h1 h2 => ?_
  have ht : t < (c.circ.prods s η vals k).length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_mapIdx, zero_add, h t _ (List.getElem?_eq_getElem ht)]
theorem preVals_at (c : Ctx Fq (V L) ℕ) {η vals t z} (hm : c.circ.mode s η k = .mul) (x : Wire → V L)
    (h : (c.circ.prods s η vals k)[t]? = some z) : t < (c.preVals s η vals k x).length ∧
      (c.preVals s η vals k x).getD t 0 = z.1.ev (onFirst x) * z.2.1.ev (onFirst x) - z.2.2.ev (onFirst x) := by
  rw [Ctx.preVals, if_pos hm, List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map, h]
  exact ⟨(List.getElem?_eq_some_iff.1 h).1, rfl⟩
theorem at_mode (Δ D η) : (E.at ω ω' Δ m s D j).circ.mode s η k = (E.p.circuit E.u ω'.H).mode s η k := by
  rw [at_circ]; rfl
theorem StepAt.wires (h : StepAt E ω σ s k pub) (pt) :
    (E.c ω).wires .none s pub pt = (E.c ω).wires .none s (pub0 pub.deal) pt := by
  unfold Ctx.wires; rw [h.deals]; rfl

namespace ListAt
variable (h : ListAt E ω σ s k pub)
include h
theorem shape : (E.c ω).shapeOn .none s pub = (E.c ω).shape .none s 1 pub.deal := by
  obtain ⟨_ | ⟨D, ds⟩, ms, acks, vals⟩ := pub
  · exact absurd rfl h.dealt
  · rfl
theorem first_wires (pt) : onFirst ((E.c ω).wires .none s pub pt) = onFirst ((E.c ω).wires .none s (pub0 pub.deal) pt) := by
  obtain ⟨_ | ⟨D, ds⟩, ms, acks, vals⟩ := pub
  · exact absurd rfl h.dealt
  · simp only [Ctx.wires, Values.wire_first]
    rfl
theorem attempts_wires (η pt) : OnAttempts E s η ((E.c ω).wires .none s pub pt) (onFirst ((E.c ω).wires .none s (pub0 pub.deal) pt)) := by
  rw [← h.first_wires]; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
theorem mul (η) : (E.c ω).circ.mode s η k = .mul := mode_mul h.isMul
theorem lag_zero : E.p.lag s 0 = 1 := Hiding.lag_zero nodes (zeros_positions h.held.committee).1
omit h in
theorem moved (j : ℕ) : (E.c ω).wires .none s pub (E.moved ω (E.shift ω Θ σ) s j) =
    (E.c ω).wires .none s pub ((E.c ω).truePt s j) + E.p.lag s j • E.moves ω Θ σ s pub := wires_move ..
theorem attempts_real (j : ℕ) : OnAttempts E s ((E.c ω).shapeOn .none s pub)
    ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) (E.real ω s pub.deal j) := h.attempts_wires _ _
theorem attempts_moves : OnAttempts E s ((E.c ω).shapeOn .none s pub) (E.moves ω Θ σ s pub) (E.first ω Θ s pub.deal) := by
  have h1 := h.attempts_wires ((E.c ω).shapeOn .none s pub) fun i H v => (E.plan ω Θ σ).val E s H.b i v
  have h2 := eff_attempts (Θ := Θ) h.held
  rw [← h.shape] at h2
  exact ⟨fun u hu => (h1.1 u hu).trans (h2.1 u hu), fun k => (h1.2 k).trans (h2.2 k)⟩
theorem attempts_sim (j : ℕ) : OnAttempts E s ((E.c ω).shapeOn .none s pub)
    ((E.c ω).wires .none s pub (E.moved ω (E.shift ω Θ σ) s j)) (E.sim ω Θ s pub.deal j) := by
  rw [moved]
  refine ⟨fun u hu => ?_, fun k => ?_⟩ <;> simp only [Env.sim, Pi.add_apply, Pi.smul_apply]
  · rw [(h.attempts_real j).1 u hu, h.attempts_moves.1 u hu]
  · rw [(h.attempts_real j).2, h.attempts_moves.2]
theorem list_eq (j : ℕ) : (E.c ω).stepVals .none s pub (.pre k) ((E.c ω).truePt s j) = E.list ω s pub k j :=
  preVals_reads (h.attempts_real j)
theorem prods (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (j : ℕ) :
    (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).circ.prods s ((E.c ω).shapeOn .none s pub) pub.vals k =
      (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)).circ.prods s ((E.c ω).shapeOn .none s pub) pub.vals k := by
  rw [at_circ, circ_prods, own_circ, circuit_prods E.p E.u ω'.H ω.H, ← c_circ]
  split_ifs with hs
  · simp only [shiftCtx, shiftCirc, Env.gap, hk hs, sub_self, smul_zero, sub_zero]
    exact List.ext_getElem (by simp) fun t h1 h2 => by simp
  refine shift_prods (E.c ω) _ _ (fun t => algebraMap Fq _ ((m.opened s (E.p.counts.tau s ((E.c ω).shapeOn .none s pub))
    (.pre k)).getD t 0)) _ fun t z hz => ?_
  have ht : t < ((E.c ω).stepVals .none s pub (.pre k) ((E.c ω).truePt s 0)).length := by
    rw [h.list_eq]; exact (preVals_at _ (h.mul _) _ hz).1
  have h1 := h.attempts_wires ((E.c ω).shapeOn .none s pub) (E.moved ω (E.shift ω Θ σ) s 0)
  have h2 := h.attempts_sim (Θ := Θ) 0
  have h3 : OnAttempts E s ((E.c ω).shapeOn .none s pub) (onFirst (E.sim ω Θ s pub.deal 0)) (E.new ω (E.shift ω Θ σ) s pub.deal) :=
    ⟨fun u hu => (h2.1 u hu).symm.trans (h1.1 u hu), fun k => (h2.2 k).symm.trans (h1.2 k)⟩
  obtain ⟨r1, r2, r3⟩ := prods_reads h3 (List.mem_of_getElem? hz)
  rw [Env.gap, (preVals_at _ (h.mul _) _ hz).2, ← h.list_eq, List.getD_eq_getElem _ 0 ht, hw (.inl (not_not.1 hs)) t ht,
    Form.ev, Form.ev, Form.ev, r1, r2, r3]
  rfl
theorem at_wires (j pt) : (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).wires .none s pub pt = (E.c ω).wires .none s pub pt :=
  wire_ctx (c := E.c ω) (c' := E.at ω ω' (E.shift ω Θ σ) m s pub.deal j) rfl rfl rfl s ((E.c ω).shapes .none s pub.deals) _ pt
theorem shift_list (j : ℕ) : (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)).preVals s ((E.c ω).shapeOn .none s pub)
    pub.vals k ((E.c ω).wires .none s pub (E.moved ω (E.shift ω Θ σ) s j)) = E.list' ω Θ s pub k j := by
  rw [shift_preVals _ _ _ _ _ _ _ _ (h.mul _), preVals_reads (h.attempts_sim j)]
  rfl
theorem list'_eq (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (j : ℕ) :
    (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).stepVals .none s pub
    (.pre k) (E.moved ω (E.shift ω Θ σ) s j) = E.list' ω Θ s pub k j := by
  rw [← h.shift_list, ← h.at_wires (ω' := ω') (m := m) j]
  have e1 : (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).circ.mode s ((E.c ω).shapeOn .none s pub) k = .mul :=
    (at_mode ..).trans (mode_mul h.isMul)
  have e2 : (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)).circ.mode s ((E.c ω).shapeOn .none s pub) k = .mul := h.mul _
  show (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k _ = _
  rw [Ctx.preVals, Ctx.preVals, if_pos e1, if_pos e2, h.prods hw hk]
theorem lists : Whole.Lists Fq s.f (E.zeros s) ((E.c ω).circ.prods s ((E.c ω).shapeOn .none s pub) pub.vals k).length
    (E.list ω s pub k) (E.list' ω Θ s pub k) := by
  have hz := zeros_positions h.held.committee
  have hl : ∀ x, ((E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k x).length =
      ((E.c ω).circ.prods s ((E.c ω).shapeOn .none s pub) pub.vals k).length := fun x => by
    rw [Ctx.preVals, if_pos (h.mul _), List.length_map]
  have hr : IsPoly Fq s.f (E.real ω s pub.deal) :=
    Output.isPoly_onFirst (isPoly_pi fun w => Values.wire_isPoly _ _ _ _ (fun i H v => Opening.truePt_isPoly (E.c ω) s i H v) w)
  have hs : IsPoly Fq s.f (E.sim ω Θ s pub.deal) := hr.add (lag_isPoly nodes hz.1 hz.2.le _)
  refine ⟨fun j => hl _, fun j => (List.length_mapIdx ..).trans (hl _), preVals_poly _ (h.mul _) hr, fun t => ?_, ?_,
    fun c hc => ?_⟩
  · simp only [Env.list', getD_mapIdx, hl]
    exact isPoly_ite _ ((preVals_poly _ (h.mul _) hs t).add ((lag_isPoly nodes hz.1 hz.2.le _).mono (by omega)))
      (isPoly_zero _)
  · refine List.ext_getElem ((List.length_mapIdx ..).trans ((hl _).trans (hl _).symm)) fun t h1 h2 => ?_
    have h3 : t < ((E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k (E.sim ω Θ s pub.deal 0)).length := by
      rw [hl]; exact h2.trans_eq (hl _)
    simp only [Env.list', List.getElem_mapIdx, h.lag_zero, one_smul, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3]
    abel
  · have h0 : E.p.lag s c = 0 := lag_mem nodes hz.1 hc
    simp only [Env.list', Env.sim, h0, zero_smul, add_zero]
    exact List.ext_getElem (List.length_mapIdx ..) fun _ _ _ => List.getElem_mapIdx ..
theorem list'_scalar (j v : ℕ) : (E.list' ω Θ s pub k j).getD v 0 ∈ Set.range (algebraMap Fq (V L)) := by
  simp only [Env.list', getD_mapIdx]
  split_ifs
  · obtain ⟨a, ha⟩ := preVals_scalar E ω (vals := pub.vals) (h.mul _) (E.sim ω Θ s pub.deal j) v
    obtain ⟨b, hb⟩ := preVals_scalar E ω (vals := pub.vals) (h.mul _) (E.real ω s pub.deal 0) v
    obtain ⟨d, hd⟩ := preVals_scalar E ω (vals := pub.vals) (h.mul _) (E.sim ω Θ s pub.deal 0) v
    exact ⟨a + E.p.lag s j * (b - d), by rw [Env.list, ← ha, ← hb, ← hd, map_add, map_mul, map_sub, Algebra.smul_def]⟩
  · exact ⟨0, map_zero _⟩
theorem positions_le : s.n ≤ 128 ∧ 2 * s.f + 1 ≤ s.n := by
  obtain ⟨-, ⟨-, h2⟩, ⟨-, h3, h4⟩, -⟩ := Basic.committeeOk_spec h.held.committee
  exact ⟨h2, h3.trans h4⟩
theorem pads (p p' : Step → ℕ → ℕ → ℕ → V L) (hp : p' (.pre k) = p (.pre k) + E.pads ω Θ s pub k) (king key) :
    ∀ j ∈ groupOf s.f (Ctx.dealersOn .none s pub) king,
      (withPads (E.c ω) p').partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king j (E.list' ω Θ s pub k j) key =
        (withPads (E.c ω) p).partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king j (E.list ω s pub k j) key := by
  obtain ⟨π, h0, h1, h2⟩ := parts_flat (E.c ω) s (.pre k) (ds := Ctx.dealersOn .none s pub)
    (((positions_positions s).mono (h.positions_le.1.trans (show 128 ≤ 256 by omega))).sublist (counted_sublist ..))
    (h.held.counts.trans_eq (List.length_map _).symm) (h.lists (Θ := Θ)) E.p.toSetup.flat
    (fun j v => flat_scalar _ (preVals_scalar E ω (h.mul _) _ v)) fun j v => flat_scalar _ (h.list'_scalar j v)
  simp only [Env.pads] at hp
  split at hp
  · next hx => exact hx.choose_spec.2.2 p p' hp king key
  · next hx => exact absurd ⟨π, h0, fun v i l => by obtain ⟨y, e⟩ := h1 v i l; exact e ▸ flat_mem _ y, h2⟩ hx
theorem nus (dg : Digest ℕ (V L)) (hs : dg.sid = s) (j : ℕ) (x x' : Wire → V L) (hx : ∀ i, 1 ≤ i → i ≤ s.f →
      x' ((E.c ω).circ.nu s ((E.c ω).shapeOn .none s pub) (.pre k) i) =
        x ((E.c ω).circ.nu s ((E.c ω).shapeOn .none s pub) (.pre k) i) + E.p.lag s j • E.nus ω Θ s pub k dg i) :
    (E.c ω).chkPoint s ((E.c ω).shapeOn .none s pub) (.pre k) j dg (E.list' ω Θ s pub k j) x' =
      (E.c ω).chkPoint s ((E.c ω).shapeOn .none s pub) (.pre k) j dg (E.list ω s pub k j) x := by
  have hz := zeros_positions h.held.committee
  have he := check_shift (E.c ω) s ((E.c ω).shapeOn .none s pub) (.pre k) dg hz.1 hz.2
    (by have := h.positions_le; show _ ≤ 256; omega) (h.lists (Θ := Θ)) (inE L (degree s.committee)).toSubmodule fun j =>
      ⟨weighted_in (inE L (degree s.committee)) (digestW_in E ω (some dg) fun _ e => Option.some.inj e ▸ hs) (preVals_in E ω _ _ _ _ _),
        weighted_in (inE L (degree s.committee)) (digestW_in E ω (some dg) fun _ e => Option.some.inj e ▸ hs) fun t => scalar_inE (h.list'_scalar j t)⟩
  simp only [Env.nus] at hx
  split at hx
  · next hy => exact hy.choose_spec.2 j x x' hx
  · next hy => exact absurd he hy
end ListAt
end Gyre.Async.Coupling
