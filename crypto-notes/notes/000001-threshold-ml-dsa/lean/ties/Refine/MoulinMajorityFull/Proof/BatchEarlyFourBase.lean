import Refine.MoulinMajorityFull.Proof.AuditField
import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.BatchEarlySplit
import Refine.MoulinMajorityFull.Proof.BatchFirst
import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.QuorumWeight
open Moulin
open Rust moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open Refine.MoulinMajorityFull.Audit (Tab IsQ DrawnIs)
variable [X : MoulinMajority.Rust.Ext] {Self : Type} {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

def round4 (I : prep.Running Self) («class» : params.Params) (tries : Usize) (key1 : Option fips.PublicKey) (a2 : Std.Array U8 64#usize)
    (cx : program.Wires) (points1 : dealt.Points) (val1 : link.received.Received) (party2 : Self) (program5 : program.Program) :
    Result (audit.Drawn × alloc.vec.Vec field.Fq × program.Wires × batch.Circuit × program.Program × alloc.vec.Vec wire.Field ×
      alloc.vec.Vec (alloc.vec.Vec U8)) := do
  let s2 ← link.received.Received.common val1 3#usize
  let drawn ← audit.Drawn.new a2 s2 tries
  let held ← link.received.Received.impl.held val1 2#usize
  let dy ← batch.early_loop0 { start := 0#usize, «end» := Slice.len held } held (alloc.vec.Vec.new field.Fq)
  core.mem.drop val1
  let live1 ← batch.early_loop1 { start := 0#usize, «end» := alloc.vec.Vec.len drawn.live } cx drawn.live
    (alloc.vec.Vec.with_capacity program.Wires (alloc.vec.Vec.len drawn.live))
  let (live2, program6) ← program.Program.concat program5 (alloc.vec.Vec.deref live1)
  let (circuit1, program7) ← batch.Circuit.new program6 tries
  let fields6 ← audit.Drawn.fields drawn
  let i7 ← fips.LEN_K
  let i8 ← i7 * tries
  let v8 ← wire.Vector.values_q i8
  let f4 ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v8 ])
  let fields7 ← alloc.vec.Vec.push fields6 f4
  let images ← imagesCode key1 dy drawn
  let o2 ← I.link party2
  let data7 ← batch.entries_of o2 drawn «class» points1
  let v9 ← wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar (alloc.vec.Vec.deref images)
  let data8 ← alloc.vec.Vec.push data7 v9
  ok (drawn, dy, live2, circuit1, program7, fields7, data8)

theorem earlyAfterThree_ok (I : batch.Preparing Self) (cls f0 tries hub key a2 a3 cx mw points ld x c4 c5)
    (sq : program.Program.test_squares c4 = ok (.Ok (), c5)) :
    earlyAfterThree I cls f0 tries hub key a2 a3 cx mw points (.Ok ld) x c4 = (do
      let z ← round4 I.openOpenerInst.prepRunningInst cls tries key a2 cx points ld x c5
      let y ← prep.reveal_beside I.openOpenerInst.prepRunningInst x z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
      earlyAfterFour I cls f0 tries hub z.1 a2 a3 z.2.1 z.2.2.1 z.2.2.2.1 mw points y.1 y.2.1 y.2.2) := by
  unfold earlyAfterThree round4 imagesCode
  simp only [core.result.Result.Insts.CoreOpsTry.branch, sq, bind_tc_ok, uncurry_apply_pair, LawfulMonad.bind_assoc]
  iterate 6 refine bind_congr fun _ => ?_
  refine bind_congr ?_
  rintro ⟨_, _⟩
  simp only [uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine bind_congr ?_
  rintro ⟨_, _⟩
  simp only [uncurry_apply_pair, bind_tc_ok, LawfulMonad.bind_assoc]
  iterate 6 refine bind_congr fun _ => ?_
  cases key <;> rfl

omit X in
theorem first_count (r : Row) (kept e : ℕ → Fp) {K : ℕ} (hK : K % 4 = 0) (h0 : 0 < K) (live : ℕ → ℕ) :
    (batchingC r kept e K live).first.length = 3136 * K := by
  have a (e cx : ℕ → Fp) : (nonceBlock e cx : Program Fp (ℕ → Fp)).first.length = 11264 := by
    have (n : ℕ) (x y : ℕ → Fp) : (mulShared n x y).Flies ∧ (mulShared n x y).first.length = n :=
      ⟨by unfold mulShared maskedOpen openRelations; exact trivial, List.length_map _ |>.trans List.length_range⟩
    unfold nonceBlock
    exact (congrArg List.length ((this _ _ _).1.bind _).2.1).trans (this _ _ _).2
  have b (x : ℕ → Fp) : (MoulinMajority.paired 320 x : Program Fp (ℕ → Fp)).first.length = 320 := List.length_map _ |>.trans List.length_range
  rw [(batching_first r kept e (by omega) live).2]
  simp only [List.length_append, List.length_flatMap, List.map_map, Function.comp_def, a, b, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]
  omega
omit X in
theorem live_wires {cx : program.Wires} {K} (hc : Is c m) (hx : Circ.Holds m cx (5632 * K) fun _ => pts true) (v : alloc.vec.Vec Usize)
    (hv : ∀ y ∈ v.val, y.val < 2 * K) (few : K ≤ 32) :
    batch.early_loop1 ⟨0#usize, v.len⟩ cx v (alloc.vec.Vec.with_capacity program.Wires v.len) ⦃ r =>
      List.Forall₂ (IsW c) r.val ((nats v.val).map fun y => (wv cx).slice (2816 * y) (2816 * (y + 1))) ⦄ := by
  have co := Audit.coordinates
  have big := Code.usize_big
  unfold batch.early_loop1
  refine Plan.span_loop _ (fun k (r : alloc.vec.Vec program.Wires) => List.Forall₂ (IsW c) r.val
    ((nats (v.val.take k)).map fun y => (wv cx).slice (2816 * y) (2816 * (y + 1)))) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro k it it' r _ hk nx hr
    have hk : k.val < v.val.length := by simpa using hk
    have := v.property
    have rl : r.val.length = k.val := by simpa [hk.le] using hr.length_eq
    simp only [batch.early_loop1.body, nx, bind_tc_ok]
    step as ⟨y, ey⟩
    have hy : y.val < 2 * K := hv y (ey ▸ List.getElem_mem hk)
    have e1 : COORDINATES.val * y.val = 2816 * y.val := by rw [co]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e3 : COORDINATES.val * i2.val = 2816 * (y.val + 1) := by rw [co, h2]
    step as ⟨i3, h3⟩
    have made := (hx.has.val (2816 * y.val) (by omega)).1.trans hc.room.1.1
    refine spec_bind (Wires.slice_spec (hx.isW c) ⟨i1, i3⟩ (by dsimp only; omega) (by rw [hx.has.len]; dsimp only; omega)
      (by rw [Wv.get, if_pos hx.plain] at made; rw [if_neg (not_not.2 hx.plain), show i1.val = 2816 * y.val by omega]; omega)) fun w hw => ?_
    step as ⟨r', er⟩
    rw [er, List.take_succ_eq_append_getElem hk, nats_append, List.map_append, ← ey]
    exact List.rel_append hr (.cons (by rwa [show i1.val = 2816 * y.val by omega, show i3.val = 2816 * (y.val + 1) by omega] at hw) .nil)
  · intro it r nx hr
    simp only [batch.early_loop1.body, nx, bind_tc_ok, spec_ok]
    simpa using hr
omit X in
theorem concat_slices_get {v : Wv} (hv : v.listed = 0) (l : List ℕ) :
    let L := l.map fun y => v.slice (2816 * y) (2816 * (y + 1))
    (L.flatMap (·.all m.lists)).length = 2816 * l.length ∧
      ∀ g < 2816 * l.length, (L.flatMap (·.all m.lists)).getD g 0 = v.get m.lists (2816 * l.getD (g / 2816) 0 + g % 2816) := by
  intro L
  have all : ∀ l : List ℕ, ((l.map fun y => v.slice (2816 * y) (2816 * (y + 1))).flatMap (·.all m.lists)).length = 2816 * l.length ∧
      ∀ g < 2816 * l.length, ((l.map fun y => v.slice (2816 * y) (2816 * (y + 1))).flatMap (·.all m.lists)).getD g 0 =
        (v.slice (2816 * l.getD (g / 2816) 0) (2816 * (l.getD (g / 2816) 0 + 1))).get m.lists (g % 2816) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      have ln : ((v.slice (2816 * y) (2816 * (y + 1))).all m.lists).length = 2816 := by simp [Wv.all, Wv.slice]; omega
      refine ⟨by rw [List.map_cons, List.flatMap_cons, List.length_append, ln, ih.1, List.length_cons]; omega, fun g hg => ?_⟩
      rw [List.map_cons, List.flatMap_cons]
      by_cases u : g < 2816
      · rw [List.getD_append _ _ _ _ (by omega), Nat.div_eq_of_lt u, Nat.mod_eq_of_lt u, List.getD_eq_getElem _ _ (by omega)]
        simp [Wv.all]
      · rw [List.getD_append_right _ _ _ _ (by omega), ln, ih.2 _ (by rw [List.length_cons] at hg; omega),
          show g / 2816 = (g - 2816) / 2816 + 1 by omega, show g % 2816 = (g - 2816) % 2816 by omega, List.getD_cons_succ]
  refine ⟨(all l).1, fun g hg => ?_⟩
  rw [(all l).2 g hg]
  simp [Wv.get, Wv.slice, hv]
  ring
omit X in
theorem concat_slices {v : Wv} {K} {f : ℕ → Fp} (hx : m.Has v (5632 * K) fun _ => f) (l : List ℕ) (hl : ∀ y ∈ l, y < 2 * K) :
    let L := l.map fun y => v.slice (2816 * y) (2816 * (y + 1))
    (m.concat L).2.Has (m.concat L).1 (2816 * l.length) fun _ g => f (2816 * l.getD (g / 2816) 0 + g % 2816) := by
  have all : ∀ l : List ℕ, ((l.map fun y => v.slice (2816 * y) (2816 * (y + 1))).flatMap (·.all m.lists)).length = 2816 * l.length ∧
      ∀ g < 2816 * l.length, ((l.map fun y => v.slice (2816 * y) (2816 * (y + 1))).flatMap (·.all m.lists)).getD g 0 =
        (v.slice (2816 * l.getD (g / 2816) 0) (2816 * (l.getD (g / 2816) 0 + 1))).get m.lists (g % 2816) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      have ln : ((v.slice (2816 * y) (2816 * (y + 1))).all m.lists).length = 2816 := by simp [Wv.all, Wv.slice]; omega
      refine ⟨by rw [List.map_cons, List.flatMap_cons, List.length_append, ln, ih.1, List.length_cons]; omega, fun g hg => ?_⟩
      rw [List.map_cons, List.flatMap_cons]
      by_cases u : g < 2816
      · rw [List.getD_append _ _ _ _ (by omega), Nat.div_eq_of_lt u, Nat.mod_eq_of_lt u, List.getD_eq_getElem _ _ (by omega)]
        simp [Wv.all]
      · rw [List.getD_append_right _ _ _ _ (by omega), ln, ih.2 _ (by rw [List.length_cons] at hg; omega),
          show g / 2816 = (g - 2816) / 2816 + 1 by omega, show g % 2816 = (g - 2816) % 2816 by omega, List.getD_cons_succ]
  refine list_has (all l).1 fun g hg => ?_
  have q : g / 2816 < l.length := by omega
  have := hl _ (List.getD_eq_getElem l 0 q ▸ List.getElem_mem q)
  rw [(all l).2 g hg]
  exact (hx.slice (by omega) (by omega)).val _ (by omega)
omit X in
theorem fields_thin {d : audit.Drawn} {T K A rows} (hd : Audit.DrawnOf d T K A rows) : d.fields ⦃ fs => ThinFields fs ∧ fs.val.length = 2 ⦄ := by
  have l : d.audited.val.length = K := by simpa [hd.card] using congrArg List.length hd.audited
  have := hd.most
  unfold audit.Drawn.fields link.RUN_KEY audit.ROWS
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨s, hs⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun y hy => ?_
  step as ⟨c, h1, h2, h3, h4, h5, h6, h7⟩
  step as ⟨c', hc⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ c' (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun f1 e1 => ?_
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  step as ⟨s', hs'⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s' fun _ _ => rfl) fun y' hy' => ?_
  step as ⟨e, g1, g2, g3, g4, g5, g6, g7⟩
  have a : y.val = [v] := by show y.slice.val = _; rw [← hy, hs]; rfl
  have b : y'.val = [v2, v3] := by show y'.slice.val = _; rw [← hy', hs']; rfl
  split
  · step as ⟨e', he'⟩
    refine spec_mono (alloc.vec.Vec.push_spec _ e' (by simp [e1, alloc.vec.Vec.with_capacity]; scalar_tac)) fun f2 e2 => ?_
    simp [ThinFields, e2, e1, hc, h5, he', g5, a, b, alloc.vec.Vec.with_capacity]
  · refine spec_mono (alloc.vec.Vec.push_spec _ e (by simp [e1, alloc.vec.Vec.with_capacity]; scalar_tac)) fun f2 e2 => ?_
    simp [ThinFields, e2, e1, hc, h5, g5, a, b, alloc.vec.Vec.with_capacity]
end Refine.MoulinMajorityFull.Batch
