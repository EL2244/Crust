import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedCheckFirstSpec
import Refine.MoulinMajorityFull.Proof.PackedCheckSmall
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

structure ListsIs {G : Setup} (lists : packed.check.Lists) (t : MoulinMajority.Task G) (length : ℕ) (q : Run) (ρ σ : Check.Kp) (pt : ℕ) (μ : Check.Kp)
    (w : Moulin.Fp) (keeps : Bool) (W : (ℕ → Check.Kp) × (ℕ → Moulin.Fp) × Check.Kp) : Prop where
  x : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from lists.first.x).val length (q.x' (polysPerUnit t))
  y : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from lists.first.y).val length q.y'
  place : lists.first.at.val = q.y.length + 1
  tail : Check.Tab Check.Is4 lists.first.tail.val (polysPerUnit t) (fun i => mixWeight t ρ σ i pt)
  z : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from lists.first.z).val 1 (fun _ => q.z)
  top : Check.Is4 lists.first.top (ρ ^ q.claims)
  mu : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from lists.mu).val 1 (fun _ => μ)
  weight : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from lists.weight).val 1 (fun _ => w)
  kept : keeps = true → Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from lists.xk).val length (fun n => ρ ^ q.claims * W.1 n) ∧
    Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from lists.yk).val length W.2.1 ∧
    Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from lists.z).val 1 (fun _ => q.z + ρ ^ q.claims * W.2.2)
  plain : keeps = false → (show alloc.vec.Vec field.Kp from lists.xk).val = [] ∧
    (show alloc.vec.Vec field.Fp from lists.yk).val = [] ∧ (show alloc.vec.Vec field.Kp from lists.z).val = []
theorem hcast_u8 (i : U8) : (UScalar.hcast .I64 i).val = i.val := by
  have := i.hBounds
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]
  exact Int.bmod_eq_of_le (by simp at this; omega) (by simp at this; omega)

theorem weighed_loop_spec (first : packed.claims.FirstPart) {τ : Check.Kp} (htop : Check.Is4 first.top τ)
    {xk : secret.Secret (alloc.vec.Vec field.Kp)} {n : ℕ} {X : ℕ → Check.Kp}
    (hx : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from xk).val n X) {e : Usize} (he : e.val = n) :
    packed.check.weighed_loop ⟨0#usize, e⟩ first xk ⦃ r => r.1 = first ∧
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from r.2).val n fun j => τ * X j ⦄ := by
  unfold packed.check.weighed_loop
  refine Check.span_loop _ (fun i (v : secret.Secret (alloc.vec.Vec field.Kp)) =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from v).val n fun j => if j < i then τ * X j else X j) _ _ _ _
    (Nat.zero_le _) (hx.congr fun j _ => by simp) ?_ ?_
  · rintro i it it' v - hlt e1 hv
    have hi : i.val < n := by omega
    simp only [packed.check.weighed_loop.body, e1, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref,
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with tab_vec_usize v i hv hi as ⟨f, hf⟩
    step with kp_mul_spec first.top f htop.1 hf.1 as ⟨f1, hf1, ef1⟩
    step as ⟨old, back, eold, eback⟩
    refine ⟨back f1, rfl, ?_⟩
    rw [eback, alloc.vec.Vec.set_val_eq]
    refine hv.set ⟨hf1, ?_⟩ fun j _ hj => ?_
    · rw [ef1, htop.2, hf.2, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
    · by_cases h : j < i.val
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
  · rintro it it' v e1 hv
    simp only [packed.check.weighed_loop.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hv.congr fun j hj => by rw [if_pos (by omega)]⟩

def slotWL (pts slots : List Moulin.Fp) (a : Moulin.Fp) (s : ℕ) : Moulin.Fp := if a ∈ pts then wtL pts a (slots.getD s 0) else 0

theorem slotW_eq (points slots : List U64) (a : U64) (s : ℕ) :
    slotW points slots a s = slotWL (points.map fpOf) (slots.map fpOf) (fpOf a) s := rfl

def TakesWeigh (packed1 : packed.program.Packed) (r : field.Kp) (length : Usize) (W : (ℕ → Check.Kp) × (ℕ → Moulin.Fp) × Check.Kp)
    (packed2 : packed.program.Packed) : Prop :=
  ∃ prog, packed1.take_summed = ok (prog, packed2) ∧ prog.weigh r length ⦃ z =>
    Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from z.1).val length.val W.1 ∧
    Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from z.2.1).val length.val W.2.1 ∧
    Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from z.2.2).val 1 (fun _ => W.2.2) ⦄

theorem weighed_spec {G : Setup} (t : MoulinMajority.Task G) (hk0 : 0 < t.slots) (hk : t.slots ≤ 256) {kU : Usize} (hkU : kU.val = t.slots)
    {packed1 : packed.program.Packed} {V : View} (hS : ShowsLaw packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals packed1 V)
    (hsq : ∀ sh < V.shows, V.kind sh = .square → 0 < V.pairs sh)
    {coins : Array field.Kp 2#usize} {ρ σ : Check.Kp} (hc : Check.Tab Check.Is4 coins.val 2 fun j => if j = 0 then ρ else σ)
    {link1 : link.Link} {c : quorum.Quorum} (hcrew : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum = ok c)
    {pt : ℕ} (hpt : quorum.Quorum.point c link1.place ⦃ a => a.val = pt ⦄)
    {olds deals : List ℕ} (hold : quorum.Quorum.points c .Old ⦃ v => v.val.map (·.val) = olds ⦄)
    (hdeal : quorum.Quorum.points c .Dealers ⦃ v => v.val.map (·.val) = deals ⦄)
    {keeps : Bool} (hhas : quorum.Quorum.has c .Signers link1.place ⦃ b => b = keeps ⦄)
    (length : Usize) (hlen : (Run.of t.slots (polysPerUnit t) ρ σ V).x.length + 1 + polysPerUnit t ≤ length.val)
    (hbig : length.val < 2 ^ 31) (hbc : (Run.of t.slots (polysPerUnit t) ρ σ V).claims < 2 ^ 31)
    (hkb : t.slots * (Run.of t.slots (polysPerUnit t) ρ σ V).claims < 2 ^ 31)
    {W : (ℕ → Check.Kp) × (ℕ → Moulin.Fp) × Check.Kp} {packed2 : packed.program.Packed}
    (hW : keeps = true → ∀ r : field.Kp, Check.Is4 r ρ → TakesWeigh packed1 r length W packed2) :
    packed.check.weighed packed1 link1 coins kU length ⦃ r =>
      ListsIs r.1 t length.val (Run.of t.slots (polysPerUnit t) ρ σ V) ρ σ pt
        (∑ s ∈ range t.slots, slotWL (olds.map Nat.cast) ((List.range t.slots).map fun s => (slotAt s : Moulin.Fp)) (pt : Moulin.Fp) s • σ ^ (s + 1))
        (if (pt : Moulin.Fp) ∈ deals.map Nat.cast then wtL (deals.map Nat.cast) (pt : Moulin.Fp) 0 else 0) keeps W ∧
      r.2 = if keeps then packed2 else packed1 ⦄ := by
  have hcl := hc.len
  obtain ⟨hr0, hr0v⟩ := hc.get 0 (by simp [hcl])
  obtain ⟨hs1, hs1v⟩ := hc.get 1 (by simp [hcl])
  simp only [show (1 : ℕ) ≠ 0 by decide, if_false] at hr0v hs1v
  unfold packed.check.weighed
  step as ⟨r, er⟩
  step as ⟨f, ef⟩
  have hr : Check.Is4 r ρ := by rw [er]; exact ⟨hr0, hr0v⟩
  have hf : Check.Is4 f σ := by rw [ef]; exact ⟨hs1, hs1v⟩
  step with slot_factors_spec f hf.1 kU as ⟨fac, hfac⟩
  step with check_slot_points_spec kU (by omega) (by omega) as ⟨sl, hsl⟩
  have hfac' : Check.Tab Check.Is4 (alloc.vec.Vec.deref fac).val t.slots fun s => σ ^ (s + 1) := by
    rw [← hkU]; exact (Check.Tab.deref hfac).congr fun s _ => by rw [hf.2]
  have hsl1 : ∀ y ∈ (alloc.vec.Vec.deref sl).val, FpOk y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ((Check.Tab.deref hsl).get j hj).1
  have hl : sl.val.length = t.slots := by rw [hsl.len, hkU]
  have hsl2 : (alloc.vec.Vec.deref sl).val.map fpOf = slotPts t.slots := by
    apply List.ext_getElem (by simp [slotPts]; exact hl)
    intro j h1 h2
    simp only [List.getElem_map, slotPts, List.getElem_range]
    exact ((Check.Tab.deref hsl).get j (by simpa using h1)).2
  simp only [hcrew, bind_tc_ok]
  step with hpt as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have hcast := hcast_u8 i
  step with fpLaws.small (UScalar.hcast IScalarTy.I64 i) as ⟨a, ha1, ha2⟩
  have ha : FpOk a := ha1
  have hax : fpOf a = (pt : Moulin.Fp) := by
    show fpLaws.val a = _; rw [ha2, hcast, hi]; push_cast; rfl
  obtain ⟨first, efirst, hx, hy, hpl, htl, hz, htop⟩ := spec_imp_exists (first_part_spec t hk0 hk hS hsq hr hfac' hsl1 hsl2
    ha hax length hlen hbig hbc hkb)
  simp only [efirst, bind_tc_ok]
  step with hold as ⟨vo, hvo⟩
  step with points_numbers_spec fpLaws (alloc.vec.Vec.deref vo) as ⟨no, hno1, hno2⟩
  have hnoOk : ∀ y ∈ (alloc.vec.Vec.deref no).val, FpOk y := fun y hy => hno1 y (by simpa using hy)
  have hslL : t.slots ≤ (alloc.vec.Vec.deref sl).val.length := by simp; omega
  step with mu_spec hnoOk ha hsl1 hfac' hslL as ⟨mu, hmu⟩
  step with hdeal as ⟨vd, hvd⟩
  step with points_numbers_spec fpLaws (alloc.vec.Vec.deref vd) as ⟨nd, hnd1, hnd2⟩
  have hndOk : ∀ y ∈ (alloc.vec.Vec.deref nd).val, FpOk y := fun y hy => hnd1 y (by simpa using hy)
  step with at_zero_spec hndOk ha as ⟨wt, hwt⟩
  step with hhas as ⟨b, hb⟩
  subst hb
  have hmu' : Check.Is4 mu (∑ s ∈ range t.slots, slotWL (olds.map Nat.cast) ((List.range t.slots).map fun s => (slotAt s : Moulin.Fp))
      (pt : Moulin.Fp) s • σ ^ (s + 1)) := by
    refine ⟨hmu.1, ?_⟩
    rw [hmu.2]
    refine sum_congr rfl fun s _ => ?_
    rw [slotW_eq, hax, show (alloc.vec.Vec.deref sl).val.map fpOf = slotPts t.slots from hsl2]
    congr 2
    have e2 : (alloc.vec.Vec.deref no).val.map fpOf = olds.map Nat.cast := by
      rw [Check.deref_val, show (no.val.map fpOf) = no.val.map fpLaws.val from rfl, hno2, Check.deref_val, ← hvo]; simp [numL, List.map_map]
    rw [e2]
  have hwt' : Check.IsP wt (if (pt : Moulin.Fp) ∈ deals.map Nat.cast then wtL (deals.map Nat.cast) (pt : Moulin.Fp) 0 else 0) := by
    refine ⟨hwt.1, ?_⟩
    rw [hwt.2, hax]
    have e : (alloc.vec.Vec.deref nd).val.map fpOf = deals.map Nat.cast := by
      rw [Check.deref_val, show (nd.val.map fpOf) = nd.val.map fpLaws.val from rfl, hnd2, Check.deref_val, ← hvd]; simp [numL, List.map_map]
    rw [e]
  have hone : ∀ x : field.Kp, (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [x] (by simp)))).val = [x] :=
    fun _ => rfl
  have honeP : ∀ x : U64, (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [x] (by simp)))).val = [x] :=
    fun _ => rfl
  have tab1 : ∀ {α β : Type} {R : α → β → Prop} {x : α} {v : β}, R x v → Check.Tab R [x] 1 (fun _ => v) :=
    fun h => ⟨rfl, fun j hj => by have : j = 0 := by simpa using hj
                                  subst this; exact h⟩
  cases b
  · simp only [Bool.false_eq_true, if_false, secret.Secret.new, bind_tc_ok]
    refine (spec_ok _).2 ⟨⟨hx, hy, hpl, htl, hz, htop, ?_, ?_, fun h => absurd h (by simp), fun _ => ⟨rfl, rfl, rfl⟩⟩, by simp⟩
    · show Check.Tab Check.Is4 (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [mu] (by simp)))).val 1 _
      rw [hone]; exact tab1 hmu'
    · show Check.Tab Check.IsP (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [wt] (by simp)))).val 1 _
      rw [honeP]; exact tab1 hwt'
  · obtain ⟨prog, etake, hweigh⟩ := hW rfl r hr
    simp only [if_true]
    have hts : packed1.take_summed ⦃ x => x.1 = prog ∧ x.2 = packed2 ⦄ := by rw [etake]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    step with hts as ⟨p, pk, ep, epk⟩
    subst ep epk
    step with hweigh as ⟨xk, yk, z, hxk, hyk, hzk⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    have hxkl : (show alloc.vec.Vec field.Kp from xk).val.length = length.val := hxk.len
    step with weighed_loop_spec first htop hxk (e := alloc.vec.Vec.len xk) (by simp [hxkl]) as ⟨f1, xk1, ef1, hxk1⟩
    subst ef1
    step with tab_vec_usize f1.z 0#usize hz (by decide) as ⟨g1, hg1⟩
    step with tab_vec_usize z 0#usize hzk (by decide) as ⟨g2, hg2⟩
    step with kp_mul_spec f1.top g2 htop.1 hg2.1 as ⟨g3, hg3, eg3⟩
    step with kp_add_spec g1 g3 hg1.1 hg3 as ⟨g4, hg4, eg4⟩
    step as ⟨old, back, eold, eback⟩
    simp only [secret.Secret.new, bind_tc_ok]
    refine (spec_ok _).2 ⟨⟨hx, hy, hpl, htl, hz, htop, ?_, ?_, fun _ => ⟨?_, hyk, ?_⟩, fun h => absurd h (by simp)⟩, by simp⟩
    · show Check.Tab Check.Is4 (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [mu] (by simp)))).val 1 _
      rw [hone]; exact tab1 hmu'
    · show Check.Tab Check.IsP (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [wt] (by simp)))).val 1 _
      rw [honeP]; exact tab1 hwt'
    · exact hxk1
    · show Check.Tab Check.Is4 (back g4).val 1 _
      rw [eback, alloc.vec.Vec.set_val_eq]
      have hzl : (show alloc.vec.Vec field.Kp from z).val.length = 1 := hzk.len
      refine ⟨by simp [hzl], fun j hj => ?_⟩
      have : j = 0 := by simpa [hzl] using hj
      subst this
      have e0 : ((show alloc.vec.Vec field.Kp from z).val.set (0#usize).val g4)[0]'(by simp [hzl]) = g4 := by simp
      rw [e0]
      exact ⟨hg4, by rw [eg4, eg3, hg1.2, hg2.2, htop.2]⟩
end Refine.MoulinMajorityFull.Packed
