import Refine.SeedEngineFirm.Statement.Replay
import Refine.SeedEngineFirm.Proof.Slots
import Refine.SeedEngineFirm.Proof.Coins
import Refine.SeedEngineFirm.Proof.Loops
/-! # The check of a dead batch once more -/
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
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test}

theorem stream_spec (t : Test) (step : Usize) (views : Slice (Array U8 64#usize)) (without : U64) (h : t.weighed.val + step.val < views.val.length) :
    check.trace.stream t step views without ⦃ st => Gives st (coins t views 0 step.val) 0 ⦄ := by
  have := views.property
  unfold check.trace.stream
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun i _ => spec_bind (off_spec _ _) fun b eb => ?_
  subst eb
  simp only [lift, bind_tc_ok]
  have z : (UScalar.cast_fromBool .Usize false).val = 0 := by simp
  refine spec_bind (Usize.add_spec (by omega)) fun i1 e1 => spec_bind (Usize.sub_spec (by omega)) fun i2 e2 => ?_
  have e2 : i2.val = t.weighed.val + step.val := by omega
  refine spec_bind (Slice.index_usize_spec views i2 (by simp; omega)) fun a e => spec_mono (coins_spec a _ _) fun st g => ?_
  rwa [coins, view, ← e2, getElem!_pos _ _ (by simp; omega), List.getElem_map, ← e]
theorem public_spec (W : Words64) {B : check.Big T} (L : Laws C P B) (ht : TestOk C P t) (views : Slice (Array U8 64#usize)) (without : U64)
    (h : t.weighed.val < views.val.length) {w j} (e : weights C P t (coins t views 0 0) 0 = some (w, j)) :
    check.trace.public B P t views without ⦃ a b => C.Are a.val w ∧ nats b.val = (List.range (order t).length).map (before C P t) ⦄ := by
  unfold check.trace.public
  refine spec_bind (stream_spec t 0#usize views without (by simpa using h)) fun st g => spec_bind (weights_spec W L ht g e without) ?_
  rintro ⟨⟨a, b⟩, _⟩ ⟨h1, h2, -⟩
  exact (spec_ok _).2 ⟨h1, h2⟩

variable {B : check.Big T} {x : Mem}
theorem RowsThere.groups (h : RowsThere P t x) (l : ℕ) : GroupsThere P t x l := fun _ w ⟨i, hi, p, hp, e⟩ => by
  refine (h.2 i (List.mem_append_left _ hi)).1 w (List.mem_append_left _ ?_)
  simp only [reads, formWires, List.mem_append, List.mem_flatMap]
  exact .inl (.inl ⟨p, hp, by simpa using e⟩)

/-- Z, or the first entry of X or of Y. -/
def endOf (which : ℕ) (p : Parts R) : R := if which = 0 then p.z else if which = 1 then p.xw.getD 0 0 else p.yw.getD 0 0
theorem end_spec (L : Levels C B) {l c p} (h : Side C P t l c p) (which : Usize) :
    check.trace.end B c which ⦃ r => Is C.good C.el r (endOf which.val (p x.points)) ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  obtain ⟨a, b, e, -⟩ := h.main x.points
  obtain ⟨gz, gx, gy, -⟩ := h.goods
  have l1 := h.lengths.1
  unfold check.trace.end endOf
  split
  · next k => rw [if_pos k]; exact (spec_ok _).2 ⟨gz, e.symm⟩
  next k =>
  rw [if_neg k, a, b]
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun f ef => ?_
  split
  · next k1 =>
    have e1 : c.x.val = [] := by simpa [ef] using k1
    have e2 : c.y.val = [] := List.eq_nil_of_length_eq_zero (by simpa [e1] using l1.symm)
    rw [hz]; exact (spec_ok _).2 (by simpa [e1, e2] using zero)
  next k1 =>
  have p0 : 0 < c.x.val.length := List.length_pos_iff.2 (by simpa [ef] using k1)
  split
  · next k2 => rw [if_pos k2]; exact vec_at (are_self gx) 0#usize p0
  · next k2 => rw [if_neg k2]; exact vec_at (are_self gy) 0#usize (l1 ▸ p0)
theorem ends_spec (W : Words64) (L : Levels C B) (ht : TestOk C P t) {l σ} {c : Slice (check.Side T)} (h : Sides C P t l c.val σ) (which : Usize) :
    check.trace.ends B c which ⦃ d => C.Holds d ((List.range P.terms.slots.val).map fun s => σ[s]?.elim 0 fun p => endOf which.val (p x.points)) ⦄ := by
  have um := umax W
  have s16 : P.terms.slots.val ≤ 31 := by obtain ⟨_, _, _, _, _, _, _⟩ := ht.plan.1; omega
  have cl := h.1
  unfold check.trace.ends check.trace.ends_loop
  refine spec_bind (SeedEngineFirm.Proof.list_loop _ C.el (fun s => σ[s]?.elim 0 fun p => endOf which.val (p x.points)) C.good _ _ rfl ?_ ?_)
    fun v hv => wrap_holds L ⟨hv.2, by simpa [cl] using hv.1⟩
  · intro k it it' u hk e lu
    have hk : k.val < c.val.length := by simpa using hk
    obtain ⟨p, ep, hp⟩ := h.at hk
    simp only [check.trace.ends_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec c k hk) fun d ed => spec_bind (end_spec (x := x) L (ed ▸ hp) which) fun a ha => ?_
    exact spec_bind (alloc.vec.Vec.push_spec u a (by omega)) fun u' eu => (spec_ok _).2 ⟨u', a, rfl, eu, by simpa [ep] using ha.2, ha.1⟩
  · intro it it' u e
    simp [check.trace.ends_loop.body, e]

/-- The parts of the sum of the rows, as replay reads them. -/
def rowsOf (P : Plan) (t : Test) (s : store.Store) : check.slots.Sides → Result store.Data
  | .K c => do let (_, v) ← check.slots.tested k.K.Insts.Seed_engineCheckBig c.deref P t s; k.K.Insts.Seed_engineCheckWhole.wrap v
  | .F c => do let (_, v) ← check.slots.tested fq.F.Insts.Seed_engineCheckBig c.deref P t s; fq.F.Insts.Seed_engineCheckWhole.wrap v
  | .P c => do let (_, v) ← check.slots.tested fp.P.Insts.Seed_engineCheckBig c.deref P t s; fp.P.Insts.Seed_engineCheckWhole.wrap v
  | .L c => do let (_, v) ← check.slots.tested lam.Lam.Insts.Seed_engineCheckBig c.deref P t s; ok (.L v)

theorem replays_on (W : Words64) (L : Laws C P B) {mk : alloc.vec.Vec (check.Side T) → check.slots.Sides} (H : CallsOn C P mk)
    (e1 : ∀ v n, check.trace.read (mk v) n = check.trace.ends B v.deref n)
    (e2 : ∀ t s v, rowsOf P t s (mk v) = do let (_, u) ← check.slots.tested B v.deref P t s; B.WholeInst.wrap u) : ReplaysOn C P B := by
  intro t ht views without hv
  refine ⟨fun step h => stream_spec t step views without (by omega), fun w j e => public_spec W L ht views without (by omega) e, ?_⟩
  intro s x σ me gap y hs hr hk hb pass aft hm hg
  obtain ⟨H1, H2, H3, -⟩ := H t ht s x hs
  have um := umax W
  have eb := ht.levels.1
  have n64 := ht.counts.1
  obtain ⟨⟨σ0, j0⟩, e0, rfl⟩ : ∃ a, first C P t x false (coins t views 0 0) 0 = some a ∧ a.1 = σ 0 := Option.map_eq_some_iff.1 (aft 0 (by omega))
  unfold check.trace.replay
  refine spec_bind (stream_spec t 0#usize views without (by simp; omega)) fun st g => spec_bind (H1 st _ _ without _ _ hr g e0) ?_
  rintro ⟨_, _⟩ ⟨⟨v, rfl, h0⟩, -⟩
  refine spec_bind (e1 v _ ▸ ends_spec (x := x) W L.toLevels ht (c := v.deref) (by simpa using h0) 0#usize) fun d0 hd0 => ?_
  refine spec_bind (Pₘ := fun r => List.Forall₂ C.Holds r.1.val ((List.range t.levels.val.length).map fun l => values C P t (σ l) x l me.val) ∧
    ∃ v, r.2 = mk v ∧ Sides C P t t.levels.val.length v.val (σ t.levels.val.length)) ?_ ?_
  · unfold check.trace.levels check.trace.levels_loop
    refine index_loop _ (fun l (r : check.slots.Spread × alloc.vec.Vec store.Data) =>
      List.Forall₂ C.Holds r.2.val ((List.range l).map fun l => values C P t (σ l) x l me.val) ∧ ∃ v, r.1 = mk v ∧ Sides C P t l v.val (σ l))
      _ _ _ _ (by simp) ⟨.nil, v, rfl, h0⟩ ?_ ?_
    · rintro l it it' ⟨_, out⟩ hl e ⟨a1, v, rfl, h1⟩
      have hl : l.val < t.levels.val.length := by simpa using hl
      obtain ⟨G1, G2⟩ := H2 l v _ (by omega) h1 (hr.groups _)
      have lo : out.val.length = l.val := by simpa using a1.length_eq
      have e3 := aft (l.val + 1) hl
      rw [after, aft _ hl.le, Option.bind_some] at e3
      obtain ⟨⟨r, j⟩, e4, e5⟩ := Option.map_eq_some_iff.1 e3
      obtain ⟨a, e6, e7⟩ := Option.map_eq_some_iff.1 e4
      rw [if_neg (pass _ hl a e6)] at e7
      obtain ⟨rfl, -⟩ := Prod.mk.inj e7
      simp only [check.trace.levels_loop.body, e, bind_tc_ok]
      refine spec_bind (G1 me hm) fun d hd => spec_bind (alloc.vec.Vec.push_spec out d (by omega)) fun o1 eo => ?_
      refine spec_bind (add_ok W l 1#usize (by simp; omega)) fun i ei => ?_
      have ei : i.val = l.val + 1 := by simpa using ei
      refine spec_bind (stream_spec t i views without (by omega)) fun st1 g1 => spec_bind (G2 st1 _ _ _ _ (hk _ hl) (ei ▸ g1) e4) ?_
      rintro ⟨_, _, _⟩ ⟨-, -, v', rfl, h2⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, v', rfl, e5 ▸ h2⟩
      dsimp only
      rw [eo, List.range_succ, List.map_append]
      exact List.rel_append a1 (.cons hd .nil)
    · rintro it it' ⟨c, out⟩ e h
      simp only [check.trace.levels_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro ⟨lv, _⟩ ⟨a1, v, rfl, h1⟩
  have h2 : Sides C P t t.blocks.val.length v.deref.val (σ t.levels.val.length) := by simpa [← eb] using h1
  refine spec_bind (Pₘ := fun d => C.Holds d ((List.range P.terms.slots.val).map (rowsAt C P t (σ t.levels.val.length) x)))
    (show rowsOf P t s (mk v) ⦃ _ ⦄ from ?_) fun d1 hd1 => ?_
  · rw [e2]
    refine spec_bind (tested_spec L ht hs h2 fun a m => (hb.1 a m).1) ?_
    rintro ⟨_, u⟩ ⟨-, hu⟩
    exact wrap_holds L.toLevels hu
  refine spec_bind ((H3 v _ (by simpa using h2)).2 me gap y hm hb hg) fun d2 hd2 => ?_
  refine spec_bind (e1 v _ ▸ ends_spec (x := x) W L.toLevels ht h2 1#usize) fun d3 hd3 => ?_
  refine spec_bind (e1 v _ ▸ ends_spec (x := x) W L.toLevels ht h2 2#usize) fun d4 hd4 => ?_
  exact (spec_ok _).2 ⟨hd0, hd3, hd4, a1, hd1, hd2⟩

theorem _root_.Refine.SeedEngineFirm.Proof.replays_holds : Replays := fun W P => by
  obtain ⟨h1, h2, h3, h4⟩ := SeedEngineFirm.Proof.spreads_holds W P
  exact ⟨replays_on W (weighsK W P).toLaws h1 (fun _ _ => rfl) fun _ _ _ => rfl, replays_on W (weighsF W P).toLaws h2 (fun _ _ => rfl) fun _ _ _ => rfl,
    replays_on W (weighsP W P).toLaws h3 (fun _ _ => rfl) fun _ _ _ => rfl,
    fun n a b => replays_on W (weighsL W P a b).toLaws (h4 n a b) (fun _ _ => rfl) fun _ _ _ => rfl⟩

end Refine.SeedEngineFirm.Slots
