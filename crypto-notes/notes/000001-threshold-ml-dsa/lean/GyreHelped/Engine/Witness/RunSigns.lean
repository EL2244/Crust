import GyreHelped.Engine.Witness.RunRounds
import GyreHelped.Engine.Witness.RunWin
/-! # The engine's game played to a signature

With no corrupt party, there are a table and one signature that the stock verifier accepts such that, on any answers of the private
oracles whose coins are one value off the nodes, some moves run key generation and one signing batch of one group, and spend, take
and sign nothing; and then the coordinator (`coord`) has the group handed off, runs the three rounds on one lane, in which each signer's
recorded view passes the public test, and ends in that signature (`signs`). The signature is the same whatever the streams of the
hand-off, the pads and the values of `G`, so it comes through the sums of the hand-off and of the rounds and the removal of `G`. It holds at 3 of 5 holders that are their own helpers (`signs_A`) and with five
helpers apart and two lanes (`signs_B`).

Limits. No party is corrupt. The moves of key generation and of the batch deliver the true lanes, lists and dealt values as read
from the table, and no helper is asked to send a show or a list. The coordinator is given the public key and the label. The path takes a
key of any draw and the passing draw of `GyreHelped.Witness.Attempt` in every lane, but it is flat: the keys `Kᵢ`, the `σᵢ`, the
levels, tags, blinds and covers are zero, each sharing has degree below `κ`, and every holder keeps the whole of `s₁`. So a lock
holds its seed alone. The passing draw has `y = 0`, zero masks and a zero dither, so a slip in the hand-off or packing of the mask would
not show. The claim names one path for each choice of answers: its moves, the batch's outputs and the signers' seeds are chosen after
the answers, so a coordinator that never reads the locks meets it too. `GyreHelped.Engine.Witness.Relay.Signs` lifts these limits. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Gyre.Online (cOf ctOf muOf wide passOut_valid)
open GyreHelped.Layer (Share packE packMask highOfPacked lockOf)
open Parts (Low)

variable {p : Setup} {L : Layer.LockField} {κ : ℕ}

/-! ## The senders' points, read at a lane -/

theorem low_At (u : Fin κ → Fq) : Low (κ - 1) fun x => At κ x u := Low.eval (lanePoly_natDegree_le u)
theorem low_show (y : Show (Fin κ → Fq)) : Low (κ - 1 + (κ - 1)) fun x => (y.map (At κ x)).value := by
  obtain ⟨l, z⟩ := y
  refine Low.add ?_ ((low_At z).mono (by omega))
  induction l with
  | nil => exact Low.zero
  | cons a l ih => exact ((low_At a.1).mul (low_At a.2)).add ih
theorem At_lanePt (hκ : κ ≤ q) (l : Fin κ) (u : Fin κ → Fq) : At κ (lanePt l) u = u l := lanePoly_eval hκ u l
theorem show_lanePt (hκ : κ ≤ q) (l : Fin κ) (y : Show (Fin κ → Fq)) : (y.map (At κ (lanePt l))).value = y.value l := by
  obtain ⟨v, z⟩ := y
  simp only [Show.value, Show.map, At_lanePt hκ, Pi.add_apply, List.map_map]
  congr 1
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ← ih]; simp [At_lanePt hκ]

theorem lane_sum (hp : p.Ok) {J : Finset (Fin p.M)} (hJ : p.κ - 1 + (p.κ - 1) < #J) (o : Circuit.Out p.κ (Fin p.κ → Fq))
    (l : Fin p.κ) : ∑ b ∈ J, helperWeight J b (lanePt l) • pointOf L p.N (o.map (pubAt b)) =
      ((o.lane l).xi, (o.lane l).x, packE (o.lane l).e, packMask (o.lane l).m, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp.1
  have hκ : p.κ ≤ q := by unfold Geometry.D₀ at h3; norm_num [q]; omega
  have hl : Low (p.κ - 1 + (p.κ - 1)) fun x => pointOf L p.N (o.map (At p.κ x)) :=
    (Low.pi fun i => (low_At (o.xi i)).mono (by omega)).prod ((Low.pi fun i => (low_At (o.x i)).mono (by omega)).prod
      (((Low.pi fun i => (low_At (o.e i)).mono (by omega)).map Parts.packEL).prod
        (((Low.pi fun i => low_show (o.m i)).map Parts.packMaskL).prod Low.zero)))
  refine (hl.sum_weight (by norm_num [q]; omega) hJ (lanePt l)).trans ?_
  simp only [pointOf, Circuit.Out.map, Circuit.Out.lane, show_lanePt hκ, Function.comp_def, At_lanePt hκ]

theorem total_sum (O : Fix p L) (lab : Label p) (l : Fin p.κ) (v : Fin p.M → Share L p.N) :
    Deal.handoffHeld lab.req.senders (fun b => (if b ∈ lab.req.senders then
        [Deal.handoffSent lab.req.signers (v b) (streamsOut O lab b)] else []).headD 0) l + ∑ j ∈ lab.req.signers, shareIn O lab l j =
      ∑ b ∈ lab.req.senders, helperWeight lab.req.senders b (lanePt l) • v b := by
  unfold shareIn Deal.handoffHeld
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [if_pos hb, List.headD_cons, Deal.handoffSent, ← Finset.smul_sum, ← smul_add]
  rw [Finset.sum_congr rfl fun j hj => show streamsOut O lab b j = O (.stream lab 0 b j) from if_pos hj, sub_add_cancel]

/-- The draw with `y = 0`, zero masks and a zero dither. -/
def zeroDraw : Circuit.Draw := (wide 0, fun _ => 292, fun _ => 8, 0)
theorem zeroDraw_hid : zeroDraw.hid = (wide 0, (0, 0), 0) := by
  have h1 : (fun _ : Fin (5 * 256) => -292 + (((292 : Fin 576) : ℕ) : ℤ)) = 0 := funext fun _ => by simp only [Pi.zero_apply]; decide
  have h2 : (fun _ : Fin (6 * 256) => -8 + (((8 : Fin 18) : ℕ) : ℤ)) = 0 := funext fun _ => by simp only [Pi.zero_apply]; decide
  simp only [Circuit.Draw.hid, zeroDraw, h1, h2]

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)

/-- Signer `j` has answered round 3 of the attempt `x` under the key `(a, t)`: it recorded a message and the replies of rounds 2
and 3, and the public test passes on them. (A signer records the replies of round 3 before the test, and answers only if it passes.) -/
def Answered (s : State p L) (a : Rho × Mat) (t : Vec 6 Fq) (x : Name p) (j : Fin p.N) : Prop :=
  ∃ d msg e psi psi', x.pub = some (false, d) ∧ s.msg1 x j = some msg ∧ s.e2 x j = some e ∧ s.v3 x j = some (psi, psi') ∧
    Passes d t (cOf H (muOf H (.of a t) msg) (highOfPacked d e)) (highOfPacked d e, psi, psi')
/-- No group is spent, no holder has made a nonce or taken a label, and no signer has recorded a round. -/
def Unsigned (s : State p L) : Prop :=
  s.spent = [] ∧ s.nonces = [] ∧ s.takes = [] ∧ ∀ x j, s.msg1 x j = none ∧ s.e2 x j = none ∧ s.v3 x j = none

/-- **The coordinator signs.** From the pass of a batch whose lanes hold the passing draw, the coordinator can end in one
signature that the stock verifier accepts, on any answers of the private oracles. -/
theorem coord_signs (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hN : p.N ≤ p.procs) {rid : Rid p} (hi : Injective rid.nonces)
    (h0 : 0 < rid.task.val) (k : KeyDraw) {outs : Fin rid.task.val → Circuit.Out p.κ (Fin p.κ → Fq)} {rq : Request p}
    (hR : rq.Rules) (hg : rq.groups = [0]) (hn : ∀ i, (rq.nonces i).val = i.val) (l : Fin p.κ)
    (hv : (outs ⟨0, h0⟩).void l = false)
    (hl : (outs ⟨0, h0⟩).lane l = zeroDraw.lane (E k.2.2) fun c => (outs ⟨0, h0⟩).d c l) (msg : Bytes) :
    ∃ σ, accepts (LowerBounds.Exact.fixedHash H) 55 (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg σ = pure True ∧
      ∀ (ω : Table p L), (∀ i, ω.key rid.run i = 0) → ∀ O : Fix p L, O.Ok → ∀ s : State p L,
        BatchMade E sl ω rid k outs s → ∃ s',
          Does O H E sl ω (coord H (k.2.2, E k.2.2) (image (E k.2.2) k.key) (labelOf0 rid rq (outs ⟨0, h0⟩)) l msg) s σ s' ∧
          s'.keys = s.keys ∧ s'.born = [rid.run] ∧ s'.Signed rid.run msg ∧
          ∀ j ∈ rq.signers, Answered H s' (k.2.2, E k.2.2) (image (E k.2.2) k.key) (labelOf0 rid rq (outs ⟨0, h0⟩), 0, l) j := by
  set A := E k.2.2
  set o := outs ⟨0, h0⟩
  set lab := labelOf0 rid rq o
  set d : Vec 6 Fq := fun c => o.d c l
  set mu := muOf H (.of (k.2.2, A) (image A k.key)) msg
  have hs := draw_short k
  obtain ⟨x, σ, hz⟩ := GyreHelped.Witness.attempt_zero_accepted H A hs d mu
  refine ⟨σ, passOut_valid hs (forward hs ⟨by simp, by simp⟩ hz).1, fun ω hK O hO s hb => ?_⟩
  let g : Fin p.N → L.F := 1
  unfold tryOut at hz
  dsimp only at hz
  split_ifs at hz with ok
  swap; · cases hz
  have hσ := Option.some.inj (Prod.mk.inj hz).2
  clear hz
  rw [Circuit.Draw.lane, zeroDraw_hid] at hl
  dsimp only at hl
  generalize (wide 0 : Vec 5 Fq) = xi at *
  set X := scaled A xi (image A (0, 0)) 0
  set w1 := rounded d X 0
  set c := cOf H mu w1
  have hS : rq.signers.Nonempty := by rw [← Finset.card_pos, hR.2.2.1]; exact hp.2.1
  have hS' : rq.signers \ p.Cs = rq.signers := by rw [hC.2, Finset.sdiff_empty]
  -- the hand-off's total
  have hJ : p.κ - 1 + (p.κ - 1) < #rq.senders := by
    have h1 := hR.2.2.2.2.1
    have h2 := (hp.2.2.2.2.2.2.1 _ hR.2.2.2.1).1
    have h3 := hp.1.1
    unfold Geometry.D₀ at h1
    omega
  set own : Share L p.N := Deal.handoffHeld lab.req.senders (fun b => (if b ∈ rq.senders then
    [Deal.handoffSent rq.signers (pointOf L p.N (o.map (pubAt b))) (streamsOut O lab b)] else []).headD 0) l
  have tot : own + ∑ j ∈ rq.signers, shareIn O lab l j = (xi, X, packE (digits d w1), packMask (modq 0), 0) := by
    refine (total_sum O lab l _).trans ((lane_sum hp hJ o l).trans ?_)
    rw [hl]
  have t1 : own.1 + ∑ j ∈ rq.signers, (shareIn O lab l j).1 = xi := by simpa [Prod.fst_sum] using congrArg (·.1) tot
  have t2 : own.2.1 + ∑ j ∈ rq.signers, (shareIn O lab l j).2.1 = X := by
    simpa [Prod.fst_sum, Prod.snd_sum] using congrArg (·.2.1) tot
  have t3 : own.2.2.1 + ∑ j ∈ rq.signers, (shareIn O lab l j).2.2.1 = packE (digits d w1) := by
    simpa [Prod.fst_sum, Prod.snd_sum] using congrArg (·.2.2.1) tot
  have t4 : own.2.2.2.1 + ∑ j ∈ rq.signers, (shareIn O lab l j).2.2.2.1 = packMask (modq 0) := by
    simpa [Prod.fst_sum, Prod.snd_sum] using congrArg (·.2.2.2.1) tot
  have t5 : own.2.2.2.2 + ∑ j ∈ rq.signers, (shareIn O lab l j).2.2.2.2 = 0 := by
    simpa [Prod.snd_sum] using congrArg (·.2.2.2.2) tot
  have p1 (z) : ∑ j ∈ rq.signers, O (.pad1 ((lab, 0, l), z)) j = 0 :=
    hS' ▸ Layer.fill_sum (P := rq.signers \ p.Cs) (hS'.symm ▸ hS) (hO (.pad1 ((lab, 0, l), z)))
  have p2 (z) : ∑ j ∈ rq.signers, O (.pad2 ((lab, 0, l), z)) j = 0 :=
    hS' ▸ Layer.fill_sum (P := rq.signers \ p.Cs) (hS'.symm ▸ hS) (hO (.pad2 ((lab, 0, l), z)))
  have p3 (z) : ∑ j ∈ rq.signers, O (.pad3 ((lab, 0, l), z)) j = 0 :=
    hS' ▸ Layer.fill_sum (P := rq.signers \ p.Cs) (hS'.symm ▸ hS) (hO (.pad3 ((lab, 0, l), z)))
  have hw : ∑ j ∈ rq.signers, Layer.weight rq.signers j • modq k.key.1 = modq k.key.1 := by
    have := Layer.sum_weight_pow (lt_of_le_of_lt hp.2.2.2.1 (by norm_num [q])) rq.signers (e := 0) hS.card_pos
    simp only [pow_zero, mul_one] at this
    rw [← Finset.sum_smul, this, one_smul]
  have hpub : Name.pub (lab, 0, l) = some (false, Bare.lowD d) := by simp [Name.pub, lab, labelOf0, hg, hv, d]
  have hhigh : highOfPacked (Bare.lowD d) (packE (digits d w1)) = w1 := by
    rw [← (Bare.readsLow d).2.2.2.2.2.1, Layer.highOfPacked_packE]
  -- the phases
  obtain ⟨s₁, d₁, e₁, a₁⟩ := handoff_phase (O := O) (H := H) hC hR hg h0 hi hb
  obtain ⟨s₂, d₂, e₂, a₂⟩ := nonce_phase (O := O) (H := H) (E := E) (sl := sl) (ω := ω) hC.2 hN (s := s₁) (by rw [e₁, hb.rest]; rfl)
  obtain ⟨s₃, d₃, e₃, -, a₃⟩ := take_phase (O := O) (H := H) (E := E) (sl := sl) (ω := ω) hC.2 (lab := lab) hR hn (s := s₂)
    (by rw [e₂, e₁, hb.rest]; rfl) a₂ (fun b h => by rw [e₂]; exact a₁ b h) (by rw [e₂, e₁, hb.rest]; simp [lab, labelOf0])
    fun i => by
      have : holderKey E sl ω s₂ i lab.rid.run = some ((modq k.key.1, 0), k.2.2, image A k.key) := by
        rw [e₂, e₁]; exact hb.holder i
      rw [this]; rfl
  have k₃ : Taken E sl ω (lab, 0, l) (Bare.lowD d) (modq k.key.1, 0) k.2.2 (image A k.key) s₃ :=
    ⟨a₃ 0 l, hpub, fun i => by rw [e₃, e₂, e₁]; exact hb.holder i⟩
  obtain ⟨s₄, d₄, e₄, a₄⟩ := round1_phase (O := O) (H := H) hC k₃ (msg := msg) fun j => by rw [e₃, e₂, e₁, hb.rest]; rfl
  have k₄ : Taken E sl ω (lab, 0, l) (Bare.lowD d) (modq k.key.1, 0) k.2.2 (image A k.key) s₄ :=
    ⟨fun j h => by rw [e₄]; exact k₃.took j h, hpub, fun i => by rw [e₄]; exact k₃.key i⟩
  obtain ⟨s₅, d₅, e₅, a₅⟩ := round2_phase (O := O) (H := H) hC k₄ a₄ (fun j => by rw [e₄, e₃, e₂, e₁, hb.rest]; rfl)
    (packE (digits d w1))
  have k₅ : Taken E sl ω (lab, 0, l) (Bare.lowD d) (modq k.key.1, 0) k.2.2 (image A k.key) s₅ :=
    ⟨fun j h => by rw [e₅]; exact k₄.took j h, hpub, fun i => by rw [e₅]; exact k₄.key i⟩
  obtain ⟨s₆, d₆, e₆, a₆⟩ := round3_phase (O := O) (H := H) hC k₅ (msg := msg) (fun j h => by rw [e₅]; exact a₄ j h) a₅
    (fun j => by rw [e₅, e₄, e₃, e₂, e₁, hb.rest]; rfl) (psi := xi + 8 • scale c (modq k.key.1))
    (psi' := X - 16 • scale c (modq k.key.2)) (by rw [hhigh, ← (Bare.readsLow d).2.2.2.2.2.2]; exact ok) g
  rw [hhigh] at d₅ d₆
  refine ⟨s₆, ?_, by rw [e₆, e₅, e₄, e₃, e₂, e₁], by rw [e₆, e₅, e₄, e₃, e₂, e₁, hb.rest],
    ⟨(lab, 0, l), rfl, hS'.symm ▸ hS, fun j h => by rw [e₆, e₅]; exact a₄ j (hS' ▸ h :)⟩,
    fun j h => ⟨_, msg, _, _, _, hpub, by rw [e₆, e₅]; exact a₄ j h, by rw [e₆]; exact a₅ j h, a₆ j h,
      by rw [hhigh, ← (Bare.readsLow d).2.2.2.2.2.2]; exact ok⟩⟩
  unfold coord
  simp only [hpub, Option.map_some, Option.getD_some]
  refine d₁.bind (d₂.bind (d₃.bind (d₄.bind ?_)))
  have r1 : own.2.2.1 + ∑ j ∈ rq.signers, (if j ∈ lab.req.signers then
      some ((shareIn O lab l j).2.2.1 + O (.pad1 ((lab, 0, l), msg)) j) else none).getD 0 = packE (digits d w1) := by
    rw [Finset.sum_congr rfl fun j hj => show _ = (shareIn O lab l j).2.2.1 + O (.pad1 ((lab, 0, l), msg)) j by
      rw [if_pos (show j ∈ lab.req.signers from hj)]; rfl, Finset.sum_add_distrib, p1, add_zero, t3]
  erw [r1]
  rw [hhigh]
  refine d₅.bind ?_
  have r2 : (own.1, own.2.1) + ∑ j ∈ rq.signers, (if j ∈ lab.req.signers then
      some (((shareIn O lab l j).1 + 8 • scale c (Layer.weight lab.req.signers j • modq k.key.1),
        (shareIn O lab l j).2.1 + 16 • A.app (scale c (Layer.weight lab.req.signers j • modq k.key.1))) +
        O (.pad2 ((lab, 0, l), msg, packE (digits d w1))) j) else none).getD 0 =
      (xi + 8 • scale c (modq k.key.1), X + 16 • A.app (scale c (modq k.key.1))) := by
    rw [Finset.sum_congr rfl fun j hj => show _ = ((shareIn O lab l j).1, (shareIn O lab l j).2.1) +
        (8 • scale c (Layer.weight rq.signers j • modq k.key.1), 16 • A.app (scale c (Layer.weight rq.signers j • modq k.key.1))) +
        O (.pad2 ((lab, 0, l), msg, packE (digits d w1))) j by rw [if_pos (show j ∈ lab.req.signers from hj)]; rfl,
      Finset.sum_add_distrib, p2, add_zero, Finset.sum_add_distrib, Layer.sum_keyAt, hw, ← add_assoc, ← t1, ← t2]
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  erw [r2]
  rw [← Layer.round2_eq, add_sub_cancel_right]
  refine d₆.bind ?_
  set d3 : Bare.D3 (Name p) := ((lab, 0, l), msg, packE (digits d w1), xi + 8 • scale c (modq k.key.1),
    X - 16 • scale c (modq k.key.2))
  set r3 : Fin p.N → Layer.Third L p.N := fun j => ((shareIn O lab l j).2.2.2.1 + O (.g (d3, j, g j)),
    lockOf L rq.signers j (shareIn O lab l j) (modq k.key.1, 0) (ω.key rid.run j) (g j) c (image A k.key)
      (L.pack d3.2.2)) + O (.pad3 d3) j
  have e3 (j) (hj : j ∈ rq.signers) : (if j ∈ lab.req.signers then some (r3 j) else none).getD 0 = r3 j := by
    rw [if_pos (show j ∈ lab.req.signers from hj)]; rfl
  have locks (i) (hi : i ∈ rq.signers) :
      (own.2.2.2.2 + ∑ j ∈ rq.signers, ((if j ∈ lab.req.signers then some (r3 j) else none).getD 0).2) i = g i := by
    rw [Finset.sum_congr rfl fun j hj => by rw [e3 j hj]]
    have h1 := congrFun t5 i
    have h2 := congrFun (congrArg Prod.snd (show ∑ j ∈ rq.signers, O (.pad3 d3) j = 0 from p3 d3.2)) i
    simp only [Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, Prod.snd_zero] at h1 h2
    simp only [r3, lockOf, hi, if_true, hK, Prod.snd_add, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, smul_zero,
      Finset.sum_const_zero, add_zero, Layer.dot, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, h2]
    rw [← add_assoc, h1, zero_add]
  refine (mask_phase d3 _ s₆).bind ⟨?_, rfl⟩
  rw [← hσ, ← GyreHelped.Witness.signatureOf_modq _ _ _ _ _ _ (by simp)]
  congr 1
  have fin : ∑ j ∈ rq.signers, (((if j ∈ lab.req.signers then some (r3 j) else none).getD 0).1 -
      (if j ∈ lab.req.signers then O (.g (d3, j, (own.2.2.2.2 +
        ∑ j ∈ rq.signers, ((if j ∈ lab.req.signers then some (r3 j) else none).getD 0).2) j)) else 0)) =
      ∑ j ∈ rq.signers, ((shareIn O lab l j).2.2.2.1 + (O (.pad3 d3) j).1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [e3 j hj, if_pos (show j ∈ lab.req.signers from hj), locks j hj]
    simp only [r3, Prod.fst_add]
    abel
  refine (congrArg (own.2.2.2.1 + ·) fin).trans ?_
  rw [Finset.sum_add_distrib, ← Prod.fst_sum (f := fun j => O (.pad3 d3) j),
    show ∑ j ∈ rq.signers, O (.pad3 d3) j = 0 from p3 d3.2, ← t4]
  simp

/-- What the witness says, for the draw `k` of a key and a seed, the request, the lane and the message: there are a table, a label for the
request and a signature that the stock verifier accepts under the draw's key, such that on any answers of the private oracles with
coins at one value off the nodes, some moves lead to a state in which nothing is spent, taken or signed, from which the coordinator
ends in that signature, in a state where the run counts, its key is the draw's, the message is signed and every signer has answered
round 3. -/
def SignsOnPath (r : Run p) (k : KeyDraw) (rq : Request p) (l : Fin p.κ) (msg : Bytes) : Prop :=
  ∃ (ω : Table p L) (lab : Label p) (σ : Sig), lab.rid.run = r ∧ lab.req = rq ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg σ = pure True ∧
    ∀ O : Fix p L, O.Ok → (∀ z, O (.coin z) = offNode) → ∃ s₀ s, Leads O H E sl ω State.empty s₀ ∧ Unsigned s₀ ∧
      Does O H E sl ω (coord H (k.2.2, E k.2.2) (image (E k.2.2) k.key) lab l msg) s₀ σ s ∧
      s.born = [r] ∧ keyOf E ω s r = ((k.2.2, E k.2.2), image (E k.2.2) k.key) ∧ s.Signed r msg ∧
      ∀ j ∈ rq.signers, Answered H s (k.2.2, E k.2.2) (image (E k.2.2) k.key) (lab, 0, l) j

/-- **The engine's game can be played to a signature.** This holds with no corrupt party, for each draw of a key and a seed, request on
group 0 that meets the rules with the holders' first nonces, lane and message. -/
theorem signs (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (hG : 1 ≤ p.groups)
    (r : Run p) (k : KeyDraw) {rq : Request p} (hR : rq.Rules) (hg : rq.groups = [0]) (hn : ∀ i, (rq.nonces i).val = i.val)
    (l : Fin p.κ) (msg : Bytes) : SignsOnPath H E sl r k rq l msg := by
  let t : TaskNo p := ⟨1, by omega⟩
  obtain ⟨ω, outs, hK, ho, hb⟩ := batch_made (H := H) (E := E) (sl := sl) hp hC hM hd r t rfl k zeroDraw
  obtain ⟨σ, hσ, h⟩ := coord_signs H E sl hp hC (le_of_add_le_right hM) (rid := firstRid (le_of_add_le_left hM) r t)
    (fun a b h => Fin.ext (congrArg (fun n : Nonce p => n.val) h)) Nat.one_pos k (outs := outs) hR hg hn l (ho _ l).1 (ho _ l).2 msg
  refine ⟨ω, labelOf0 (firstRid (le_of_add_le_left hM) r t) rq (outs ⟨0, Nat.one_pos⟩), σ, rfl, rfl, hσ, fun O hO hc => ?_⟩
  obtain ⟨s₀, hl, hs₀⟩ := hb O hc
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h ω hK O hO s₀ hs₀
  refine ⟨s₀, s, hl, by rw [hs₀.rest]; exact ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, h1, h3, ?_, h4, h5⟩
  have hM' : 0 < p.M := by have := hp.1.2.2.1; omega
  have hk : helperKey E sl ω s ⟨0, hM'⟩ r = some ((keptLane sl p.N E k).map (pubAt ⟨0, hM'⟩)) := by
    have := hs₀.helper ⟨0, hM'⟩
    unfold helperKey State.keyProc at this ⊢
    rw [h2]; exact this
  exact (OneKey.helperKey_eq_keyOf hp ((reaches p L sl H E ω hp).2 s (hl.reached.trans h1.later)) hk).symm

/-! ## Two setups -/

/-- At 3 of 5: holders 0, 1 and 2 sign, and all five helpers send. -/
def requestA : Request setupA := ⟨[0], ({0, 1, 2} : Finset (Fin 5)), fun i => ⟨i.val, i.2.trans (by decide)⟩, 1, Finset.univ⟩
/-- With helpers apart: holders 0 and 1 sign at the level of two lanes, and all five helpers send. -/
def requestB : Request setupB := ⟨[0], ({0, 1} : Finset (Fin 3)), fun i => ⟨i.val, i.2.trans (by decide)⟩, 2, Finset.univ⟩
theorem requestA_rules : requestA.Rules := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem requestB_rules : requestB.Rules := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **The path at 3 of 5**, with the design's lock field. -/
theorem signs_A (k : KeyDraw) (msg : Bytes) : SignsOnPath H E Key.designSlots (0 : Fin 1) k requestA (0 : Fin 1) msg :=
  signs H E Key.designSlots setupA_ok ⟨rfl, rfl⟩ (by decide) (by decide) le_rfl _ k requestA_rules rfl (fun _ => rfl) _ msg
/-- **The path with helpers apart**, on either lane, with the design's lock field. -/
theorem signs_B (k : KeyDraw) (l : Fin 2) (msg : Bytes) : SignsOnPath H E Key.designSlots (0 : Fin 1) k requestB l msg :=
  signs H E Key.designSlots setupB_ok ⟨rfl, rfl⟩ (by decide) (by decide) le_rfl _ k requestB_rules rfl (fun _ => rfl) l msg
end GyreHelped.Engine.Witness
