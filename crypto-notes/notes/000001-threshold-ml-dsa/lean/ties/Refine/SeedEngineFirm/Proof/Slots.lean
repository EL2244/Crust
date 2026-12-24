import Refine.SeedEngineFirm.Proof.Slots.Split
import Refine.SeedEngineFirm.Proof.Slots.Rings
import Refine.SeedEngineFirm.Proof.Slots.Lam
/-! # The calls of check/slots.rs -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan}

/-- draw takes one element from a stream. -/
def Draws (C : Field R T) (draw : mldsa.keccak.Stream → Result (T × mldsa.keccak.Stream)) : Prop := ∀ st τ i z j, Gives st τ i →
  C.draw τ 1 i = some (z, j) → draw st ⦃ a st' => Is C.good C.el a (z.getD 0 0) ∧ Gives st' τ j ⦄
theorem drawsK : Draws fieldK k.K.draw := fun st τ i z j g e => by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact spec_mono (drawK_spec st g) fun ⟨_, _⟩ h => ⟨⟨trivial, h.1.trans (by simp)⟩, h.2⟩
theorem drawsF : Draws fieldF fq.F.draw := fun st τ i z j g e => by
  obtain ⟨⟨a, j'⟩, e0, e1⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨la, ha, -⟩ := manyBelowQ_facts e0
  refine spec_mono (drawF_spec st g e0) fun ⟨r, _⟩ h => ⟨⟨fun y m => ha _ (h.1 ▸ List.mem_map_of_mem m), ?_⟩, h.2⟩
  show elF r = fOf (List.take 11 (List.drop (11 * 0) a))
  rw [List.drop_zero, List.take_of_length_le la.le, ← h.1]; rfl
theorem drawsP : Draws fieldP fp.P.draw := fun st τ i z j g e => by
  obtain ⟨⟨a, j'⟩, e0, e1⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨la, ha, -⟩ := manyBelowP_facts e0
  refine spec_mono (fp.P.draw_spec st g e0) fun ⟨r, _⟩ h => ⟨⟨fun y m => ha _ (h.1 ▸ List.mem_map_of_mem m), ?_⟩, h.2⟩
  show elP r = pOf (List.take 26 (List.drop (26 * 0) a))
  rw [List.drop_zero, List.take_of_length_le la.le, ← h.1]; rfl
theorem drawsL (W : Words64) (m n : ℕ) : Draws (fieldL m n) (lam.Lam.draw · 22#usize) := fun st τ i z j g e => by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  refine spec_mono (draw22 W _ rfl g) ?_
  rintro ⟨r, st'⟩ ⟨h1, h2⟩
  refine ⟨⟨trivial, (h1 n).trans ?_⟩, by rw [mul_one]; exact h2⟩
  simp only [drawn, List.range_one, List.map_singleton, List.getD_cons_zero, mul_zero, add_zero]

/-- The calls in one ring, from their forms in this ring. -/
theorem calls_on (W : Words64) {I : check.slots.Weighed T} (L : Weighs C P I) (mk : alloc.vec.Vec (check.Side T) → check.slots.Sides) {draw}
    (hd : Draws C draw) (inverse : Usize → Result T) (hi : ∀ me : Usize, Valid P.terms → P.parties.wide.val < 2 ^ P.terms.n.val →
      me.val < P.terms.n.val → inverse me ⦃ a => Is C.good C.el a (Ring.inverse (C.weight P.terms P.parties.wide.val me.val 0)) ⦄)
    (e1 : ∀ (t : Test) s st w, t.ring = C.whole → check.slots.Spread.new P t s st w = do
      let (v, c) ← check.slots.split I.BigInst P t s st w false
      ok (mk v, c))
    (e2 : ∀ v (t : Test) s l me, check.slots.Spread.values (mk v) P t s l me = do
      let b ← Batch.Proof.cell t.blocks l
      let a ← inverse me
      let r ← check.slots.values I v.deref P s b me a
      I.BigInst.WholeInst.wrap r)
    (e3 : ∀ v (t : Test) s l st, check.slots.Spread.fold (mk v) P t s l st = do
      let p ← Batch.Proof.cell t.levels l
      let u ← Batch.Proof.cell P.steps p
      match u.out with
      | none => ok (false, mk v, st)
      | some kept =>
        let wait ← if t.split then ok (decide (l = 0#usize)) else ok false
        let d ← store.Store.point s kept
        let y ← I.BigInst.WholeInst.of d
        let (z, st') ← draw st
        let (b, c) ← check.slots.fold I.BigInst v.slice P s wait y z
        ok (b, mk ⟨c⟩, st'))
    (e4 : ∀ v a, check.slots.Spread.left (mk v) a = do
      let c ← Batch.Proof.cell v a
      let y ← Batch.Proof.cell c.x 0#usize
      I.BigInst.WholeInst.wrap (alloc.slice.Slice.into_vec (Array.make 1#usize [y]).to_slice))
    (e5 : ∀ v t s me gap, check.slots.Spread.terms (mk v) P t s me gap = do
      let r ← check.slots.terms I v.deref P t s me gap
      I.BigInst.WholeInst.wrap r)
    (e6 : ∀ me a w, check.slots.sum P me a (C.data w) = do
      let y ← I.BigInst.WholeInst.of a
      check.slots.total I P me y (C.data w)) : CallsOn C P mk := by
  intro t ht s x hs
  refine ⟨fun st τ i without σ j hr g e => ?_, fun l v σ hl hc hg => ⟨fun me hm => ?_, fun st τ i r j hk g e => ?_⟩,
    fun v σ hc => ⟨fun a ha => ?_, fun me gap y hm hb hg => ?_⟩, fun me a y word w hm ha hw => ?_⟩
  · rw [e1 _ _ _ _ ht.ring]
    exact spec_bind (split_spec W L.toLaws ht hs hr g false e without) fun ⟨u, _⟩ h => (spec_ok _).2 ⟨⟨u, rfl, h.1⟩, h.2.1⟩
  · rw [e2]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ l hl) fun b eb => spec_bind (hi me ht.plan.1 ht.plan.2.2.1 hm) fun a ha => ?_
    refine spec_bind (values_spec W L ht hs (c := v.deref) (by simpa using hc) hl hg b me ?_ hm ha) fun r hr => wrap_holds L.toLevels hr
    rw [eb, blocks, getElem!_pos _ _ (by simpa using hl)]; simp [nats]
  · obtain ⟨pl, o, eo, wo⟩ := ht.levels.2 _ hl
    have hl' : l.val < t.levels.val.length := ht.levels.1 ▸ hl
    have ep : (nats t.levels.val)[l.val]! = (t.levels.val[l.val]).val := by rw [getElem!_pos _ _ (by simpa using hl')]; simp [nats]
    obtain ⟨⟨z, j'⟩, ez, er⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj er
    rw [e3]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ l hl') fun p e' => spec_bind (step_at p (by rw [e', ← ep]; exact pl)) fun u eu => ?_
    rw [e', ← ep] at eu
    have ek : keptAt P x (nats t.levels.val)[l.val]! = x.points o.val := by rw [keptAt, Option.mem_def.1 eo]; rfl
    simp only [eu, Option.mem_def.1 eo]
    refine spec_bind (Pₘ := fun b => b = (t.split && l.val == 0)) (by
      cases t.split
      · exact (spec_ok _).2 rfl
      · exact (spec_ok _).2 (by rw [Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, UScalar.eq_equiv]; rfl)) fun wait ew => ?_
    refine spec_bind (whole_of L.toLevels hs wo (ek ▸ hk)) fun d h => spec_bind h fun y hy => spec_bind (hd st τ i z j' g ez) ?_
    rintro ⟨a, st'⟩ ⟨ha, g'⟩
    refine spec_bind (fold_spec W L.toLaws ht hs (c := v.slice) hc hl hg wait (.inl ew) hy.1 hy.2 ha) ?_
    rintro ⟨b, c⟩ k
    refine (spec_ok _).2 ⟨g', ?_⟩
    split at k
    · next m => simp only [if_pos m]; exact ⟨k.1, by rw [k.2]⟩
    · next m => simp only [if_neg m]; exact ⟨k.1, _, rfl, ek ▸ k.2.1⟩
  · obtain ⟨d, ed, h0, hx⟩ := hc.left (x := x) ht ha
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ed
    rw [e4]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ _ hk) fun c ec => ?_
    subst ec
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ 0#usize h0) fun y ey => wrap_holds L.toLevels ?_
    simpa [alloc.slice.Slice.into_vec, ey] using are_nil.push hx
  · rw [e5]
    exact spec_bind (terms_spec W L ht hs (c := v.deref) (by simpa using hc) hb me hm hg) fun r hr => wrap_holds L.toLevels hr
  · obtain ⟨u, rfl, hu⟩ := hw
    rw [e6]
    exact spec_bind (holds_of L.toLevels ha) fun q hq => total_spec L ht.plan.1 ht.plan.2.1 me hm hq ⟨u, rfl, hu⟩

theorem _root_.Refine.SeedEngineFirm.Proof.spreads_holds : Spreads := fun W P => by
  refine ⟨calls_on W (weighsK W P) .K drawsK (fun me => k.K.Insts.Seed_engineCheckSlotsWeighed.weight P.terms P.parties.wide me 0#usize >>= k.K.inverse)
      (fun me hP hU hm => ?_) ?_ ?_ ?_ ?_ ?_ ?_,
    calls_on W (weighsF W P) .F drawsF (fun me => fq.lagrange P.parties.wide me >>= fun a => fq.inverse a >>= fq.F.embed)
      (fun me hP hU hm => ?_) ?_ ?_ ?_ ?_ ?_ ?_,
    calls_on W (weighsP W P) .P drawsP (fun me => fp.lagrange_at P.parties.wide me 0#usize >>= fun a => fp.inverse a >>= fp.P.embed)
      (fun me hP hU hm => ?_) ?_ ?_ ?_ ?_ ?_ ?_,
    fun n h1 hn => calls_on W (weighsL W P h1 hn) .L (drawsL W _ n) (fun me => do
      let e ← keys.Terms.small P.terms
      let y ← gr.lagrange e P.parties.wide me 0#u8
      let a ← gr.inverse e y
      let z ← lam.Lam.basis e
      lam.Lam.embed z.deref a 32#usize) (fun me hP hU hm => ?_) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine spec_bind ((weighsK W P).weight _ me 0#usize hP hU hm hP.2.2.2.2.1) fun a ha => ?_
    exact spec_mono (inK a a default default 0#usize).2.2.2.2.2.2.2.1 fun r hr => ⟨trivial, hr.trans (congrArg _ ha.2)⟩
  rotate_left 6
  · have : me.val < 32 := by have := hP.2.2.1; omega
    refine spec_bind (inQ_holds.2.2 _ me 0#usize this (by simp)).2.2 fun a ha => spec_bind (inQ_holds.2.1 a a ha.1).2 fun b hb => ?_
    refine spec_mono (inF_holds.2 _ _ b 0#usize inF_holds.1.1 inF_holds.1.1 hb.1).2.2.2.2.1 fun r hr => ⟨hr.1, hr.2.trans ?_⟩
    rw [hb.2, ha.2, Ring.inverse_eq_inv', Residue.inF_inv]; simp [fieldF, weightQ]
  rotate_left 6
  · have : me.val < 32 := by have := hP.2.2.1; omega
    refine spec_bind (inS_holds.2.2.2 _ me 0#usize this (by simp)).2 fun a ha => spec_bind (inS_holds.2.2.1 a a ha.1 ha.1).2.2.2 fun b hb => ?_
    refine spec_mono (inP26_holds.2 _ _ b 0#usize inP26_holds.1.1 inP26_holds.1.1 hb.1).2.2.2.2.1 fun r hr => ⟨hr.1, hr.2.trans ?_⟩
    rw [hb.2, ha.2, Ring.inverse_eq_inv', Short26.inP_inv]; rfl
  rotate_left 6
  · refine spec_bind ((onTerms_holds W P.terms).2.1 hP).1 fun e he => ?_
    have h := fun z hz => over_spec W h1 hn hP P.parties.wide me hU hm he (z := z) hz
    obtain ⟨z, ez, hz⟩ := spec_imp_exists (basis_spec he)
    rw [← bind_assoc]
    refine spec_bind (h z.deref (by rw [deref_val]; exact hz)) fun a ha => ?_
    rw [ez, bind_tc_ok]
    exact spec_mono ha fun r hr => ⟨trivial, hr⟩
  all_goals intros
  all_goals first
    | (rename_i e; unfold check.slots.Spread.new; rw [e]; rfl)
    | rfl
    | (simp only [check.slots.Spread.values, check.slots.Spread.fold, check.slots.Spread.left, bind_assoc, lift, bind_tc_ok, alloc.vec.Vec.deref_mut,
        uncurry_apply_pair, alloc.vec.Vec.index_slice_index] <;> rfl)

end Refine.SeedEngineFirm.Slots
