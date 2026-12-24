import Refine.MoulinMajorityFull.Proof.PackedDealBlocks
import Refine.MoulinMajorityFull.Proof.PackedRunBlockCovers
import Refine.MoulinMajorityFull.Proof.PackedRunLand
import Refine.MoulinMajorityFull.Proof.PackedRunOpenBase
import Refine.MoulinMajorityFull.Proof.PackedRunStages
open Refine.MoulinMajorityFull.Packed MoulinMajority.Packed
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.dist moulin_majority_full.ntt moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

def opening {P : Type} (I : prep.Running P) (x : P) (c2 : quorum.Quorum) (points1 : packed.deal.PackedPoints) (tries : Usize)
    (on : audit.Rounding) (own : alloc.vec.Vec U8) : Result (core.result.Result packed.prepare.Flow End × P) := do
  let shape ← packed.shape.Shape.of c2
  let o2 ← I.link x
  let b1 := core.option.Option.is_none o2
  let tables ←
    if b1
    then
      do
      let g ← packed.given.Gives.new shape
      let a2 ← alloc.sync.Arc.new g
      ok (some a2)
    else ok none
  let o3 ← I.link x
  let b2 ← packed.prepare.helps shape o3
  let (kept, kept_q) ←
    if b2
    then
      do
      let kept1 ← secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp) (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes)
      let kept_q1 ← secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq) (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes)
      ok (kept1, kept_q1)
    else ok (points1.kept, points1.kept_q)
  let i4 ← 2#usize * points1.layout.signs
  let packed1 ← packed.program.Packed.new points1.layout points1.plain kept kept_q
      points1.covers i4
  let c3 ← core.num.Usize.div_ceil N points1.layout.k
  let count ← audit.candidates task.Kind.Packed tries
  let v3 ← packed.prepare.upto count
  let s1 := alloc.vec.Vec.deref v3
  let cx ← packed.prepare.cx_covers points1.layout c3 s1
  let s2 := alloc.vec.Vec.deref cx
  let (cx1, packed2) ← packed.program.Packed.hidden packed1 s2
  let (cx2, p) ← packed.blocks.by_coefficient packed2.summed cx1 points1.layout.k c3
  let cx3 ← program.Program.points_at p cx2
  let v4 ← secret.Secret.Insts.CoreOpsDerefDeref.deref (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
  let q := alloc.vec.Vec.len v4
  let v5 ←
    if q < packed.prepare.CHECK_Q
    then ok (alloc.vec.Vec.new field.Fq)
    else
      do
      let v6 ← secret.Secret.Insts.CoreOpsDerefDeref.deref (Moulin_majority_fullSecretWipe field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
      let i5 ← q - packed.prepare.CHECK_Q
      let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          field.Fq) v6 { «end» := i5 }
      alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s3
  let mq ← secret.Secret.new (Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
  let (m, p1) ← program.Program.take p program.Dealt.Kept COORDINATES
  ok (core.result.Result.Ok
    {
      packed := { packed2 with summed := p1 },
      ground := { shape, own, tables },
      on,
      attempts := tries,
      cx := cx3,
      mq,
      m,
      dy := (alloc.vec.Vec.new field.Fq)
    }, x)

theorem opening_spec (hC : C.Ok) {x : Self} {s : S} (γ : ℕ → Broadcast G) (hx : C.At 3 x s) {c2 : quorum.Quorum} (hc : QuorumIs c2 C.t)
    {pts : packed.deal.PackedPoints} (hL : LayoutIs pts.layout C.t)
    (hH : Packed.Holds C.t C.party C.party (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s))
      pts.plain pts.kept pts.kept_q pts.covers) {tries : Usize} (ht : tries.val = C.t.attempts) {on} (ho : RoundsOn C.t C.R C.cls s on)
    {own : alloc.vec.Vec U8} (hown : C.party = false → Rust.bytes own.val = C.R.told s) :
    opening C.run x c2 pts tries on own ⦃ z => ∃ fl, z = (.Ok fl, x) ∧ Dealt2 C fl x γ s ⦄ := by
  have ok' := hC.task
  obtain ⟨⟨-, k2, k63, -⟩, ⟨u1, u2, -, u4, -, -, u7⟩, ⟨-, n1, n2, -, n5, -⟩, -⟩ := Packed.sizes G C.t ok'
  obtain ⟨wd0, wd, -, -, -, -, -, c128, -, -, t32, -⟩ := bounds ok'
  obtain ⟨o, eo, hm, hp⟩ := hC.laws.linked x s (.inl ⟨3, hx⟩)
  have big := wide_max hC.wide
  unfold opening
  refine spec_bind (shape_of_spec hc ok'.packed) fun shape hsh => ?_
  simp only [show C.run.link x = ok o from eo, bind_tc_ok]
  refine spec_bind (Pₘ := fun tb => GroundIs C.party C.t (C.R.told s) ⟨shape, own, tb⟩) ?_ fun tb hg => ?_
  · cases o with
    | none =>
      obtain ⟨g, eg, -⟩ := spec_imp_exists (gives_new_spec ok' hsh)
      simp only [core.option.Option.is_none, Option.isNone, if_true, eg, bind_tc_ok, alloc.sync.Arc.new]
      exact (spec_ok _).2 ⟨hsh, fun e => absurd (hm.trans e) (by simp), fun e => ⟨hown e, _, rfl, eg⟩⟩
    | some L => exact (spec_ok _).2 ⟨hsh, fun _ => rfl, fun e => absurd (hm.trans e) (by simp)⟩
  refine spec_bind (helps_spec hsh hm hp) fun b2 hb2 => ?_
  refine spec_bind (Pₘ := fun z => Packed.Holds C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s))
    pts.plain z.1 z.2 pts.covers) ?_ ?_
  · cases hme : C.party
    · have : C.keeps = C.party := by rw [Setting.keeps, hme]; rfl
      simp only [hb2, hme, Bool.false_and, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 (hme ▸ this ▸ hH)
    · cases hk : C.keeps
      · simp only [hb2, hme, hk, Bool.not_false, Bool.and_self, if_true,
          secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
        rw [hme] at hH
        exact (spec_ok _).2 ⟨nofun, hH.plainIs, rfl, rfl, hH.coversIs, hH.ok.1, nofun, nofun, hH.ok.2.2.2⟩
      · simp only [hb2, hme, hk, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 (hme ▸ hH)
  rintro ⟨kept, kq⟩ hK
  have rt : Packed.roots C.t ≤ 2 ^ 22 := by have := (shown_le ok' le_rfl (by omega : 3 ≤ 11)).1; rwa [shown_3] at this
  simp only [Std.uncurry]
  have sg := hL.signs
  step as ⟨room, hroom⟩
  refine spec_bind (new_spec hC.wide γ _ _ _ _ _ room hL hK ok' (by omega) V_zero.1 V_zero.2) fun c ⟨I, B, nm, _, rd⟩ => ?_
  refine spec_bind (pk_div_ceil_spec _ _ (by rw [hL.k]; omega)) fun c3 h3 => ?_
  have h3 : c3.val = polysPerUnit C.t := by rw [h3, hL.k, show N.val = 256 by unfold N; rfl]; rfl
  refine spec_bind (candidates_packed_spec tries (by omega)) fun count hcount => ?_
  have hcount : count.val = C.t.candidates := by rw [hcount, ht, ← audits_packed ok']; rfl
  refine spec_bind (upto_spec count) fun v3 hv3 => ?_
  have l3 : v3.val.length = C.t.candidates := by simpa [hcount] using congrArg List.length hv3
  have mx := mixing_le ok'
  refine spec_bind (cx_covers_spec _ c3 _ (a := Packed.width C.t * mixing C.t) (by rw [hL.width, hL.mixing])
    (by have := Nat.mul_le_mul wd mx; omega) (by omega) (by rw [Audit.deref_val]; omega) (fun y m => by
      have := List.mem_map_of_mem (f := (·.val)) m
      rw [Audit.deref_val, show List.map _ v3.val = _ from hv3] at this; have := List.mem_range.1 this; omega)) fun cx hcx => ?_
  rw [Audit.deref_val, hv3, h3, hcount] at hcx
  have c0 := c_pos ok'
  have ecx : cx.val.map (·.val) = (List.range (11 * polysPerUnit C.t * C.t.candidates)).map (Packed.width C.t * mixing C.t + ·) := by
    refine hcx.trans ?_
    rw [coversOf, List.length_range]
    refine List.map_congr_left fun j hj => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.div_lt_of_lt_mul (List.mem_range.1 hj)), List.getElem_range, Nat.add_assoc,
      Nat.div_add_mod]
  have lcx : cx.val.length = 11 * polysPerUnit C.t * C.t.candidates := by simpa using congrArg List.length ecx
  have at_cx (j : ℕ) (hj : j < 11 * polysPerUnit C.t * C.t.candidates) : (cx.val[j]'(lcx ▸ hj)).val = Packed.width C.t * mixing C.t + j := by
    have := List.getElem_of_eq ecx (i := j) (by rw [List.length_map, lcx]; exact hj)
    rwa [List.getElem_map, List.getElem_map, List.getElem_range] at this
  have kc : C.t.slots * (11 * polysPerUnit C.t * C.t.candidates) ≤ 2 ^ 20 := by
    rw [show C.t.slots * (11 * polysPerUnit C.t * C.t.candidates) = 11 * (polysPerUnit C.t * C.t.slots * C.t.candidates) by ring]
    have := Nat.mul_le_mul u2.le u7; have := Nat.mul_le_mul (show 256 + C.t.slots ≤ 319 by omega) (le_refl 40); omega
  have tied : 11 * polysPerUnit C.t * C.t.candidates ≤ Packed.width C.t * Packed.tied C.t :=
    (Nat.le_add_right _ _).trans (Check.le_per_mul _ _ wd0)
  refine spec_bind (hidden_spec I _ (fun y m => by
      have := List.mem_map_of_mem (f := (·.val)) m
      rw [Audit.deref_val, ecx] at this
      obtain ⟨j, hj, e⟩ := List.mem_map.1 this
      have := List.mem_range.1 hj; rw [Nat.mul_add]; omega)
    (by simp only [Prog.PreList, hiddenWires, List.length_map, List.length_range, Audit.deref_val, lcx, Prog.start, List.length_nil]; omega)) ?_
  rintro ⟨cx1, c1⟩ ⟨e1, I1, W1, -, g1, H1⟩
  dsimp only at e1 I1 W1 g1 H1
  rw [Audit.deref_val] at I1 W1 g1 H1
  rw [lcx] at g1 H1
  have lh : (hiddenWires C.t (cx.val.map (·.val))).length = C.t.slots * (11 * polysPerUnit C.t * C.t.candidates) := by
    rw [hiddenWires, List.length_map, List.length_range, List.length_map, lcx]
  refine spec_bind (by_coefficient_spec I1.summed.1 I1.summed.2.1 W1 (u := 11 * C.t.candidates) (k := C.t.slots) (n := polysPerUnit C.t)
    (by rw [show 11 * C.t.candidates * C.t.slots * polysPerUnit C.t = C.t.slots * (11 * polysPerUnit C.t * C.t.candidates) by ring]; exact H1) _ _ hL.k h3 u1
    (by omega) ⟨by show 0 + (Packed.count C.t true).1 + 1 + _ < _; omega, by show ([] ++ hiddenWires _ _).length + _ < _; rw [List.nil_append, lh]; omega⟩) ?_
  rintro ⟨cx2, p⟩ ⟨l, I2, W2, -, ll, hl⟩
  dsimp only at I2 W2
  have A2 := Prog.list_adds I1.summed.2.1 l
  have H2 := Prog.list_has (f := fun _ g => (nonceMask C.t C.i (C.p.own s) g).1 * if C.keeps then 1 else 0) ll fun g hg => by
    have a : g % 256 / polysPerUnit C.t < C.t.slots := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt g (show 0 < 256 by omega); omega)
    have b : polysPerUnit C.t * (g / 256) + g % 256 % polysPerUnit C.t < 11 * polysPerUnit C.t * C.t.candidates := by
      have := Nat.mod_lt (g % 256) c0
      have := Nat.mul_le_mul_left (polysPerUnit C.t) (show g / 256 + 1 ≤ 11 * C.t.candidates by omega)
      rw [show 11 * polysPerUnit C.t * C.t.candidates = polysPerUnit C.t * (11 * C.t.candidates) by ring]; rw [Nat.mul_add] at this; omega
    rw [hl g hg]
    refine (H1.val _ (by have := Nat.mul_le_mul_left C.t.slots b; rw [Nat.mul_succ] at this; omega)).congr fun _ => ?_
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt a, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.add_zero,
      List.getD_eq_getElem _ _ (lcx ▸ b), at_cx _ b, Nat.add_sub_cancel_left]
    cases hk : C.keeps
    · rw [V_zero.2 hk]; simp
    · have hm : C.party = true := I.indexed hk
      rw [Setting.V, valsOf, if_pos hm, if_pos rfl, mul_one]; rfl
  refine spec_bind (Prog.points_at_spec I2 W2 H2.made) fun cx3 ⟨p1, p2⟩ => ?_
  have T3 : Tab IsP (show alloc.vec.Vec field.Fp from cx3).val (if C.keeps then 2816 * C.t.candidates else 0)
      fun j => (nonceMask C.t C.i (C.p.own s) j).1 := tab_words.2 ⟨by
    rw [p1 0, Prog.pointsAt, A2.grows.same.1, I1.summed.2.2]
    by_cases hk : C.keeps = true
    swap
    · rw [if_pos (by simpa using hk), if_neg hk]; rfl
    · rw [if_neg (by simp [hk]), if_pos hk, Wv.all, List.map_map, H2.len, show 2816 * C.t.candidates = 256 * (11 * C.t.candidates) by ring]
      refine List.map_congr_left fun j hj => ?_
      have := (H2.val j (List.mem_range.1 hj)).2
      rw [if_pos hk, mul_one] at this
      exact this _, p2⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new, bind_tc_ok]
  refine spec_bind (mq_spec (k := C.keeps) (n := 2816 * C.t.candidates) c1.kept_q I1.keptQ) fun mq hmq => ?_
  have ct : (Packed.count C.t true).1 = rest C.t true + 2856 + 256 * C.t.attempts + 16 * (plan C.t).k1 + 16 * (plan C.t).k2 := rfl
  have co : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  have pre : 0 + 2816 ≤ (Packed.count C.t true).1 := by omega
  refine spec_bind (Prog.take_spec I2 .Kept _ (by rw [co]; exact pre)) ?_
  rintro ⟨m, p3⟩ ⟨I3, W3, -⟩
  rw [co] at I3 W3
  have F3 := take_fine A2.fine rfl pre
  have D := F3.has_dealt true (a := 0) (n := 2816) pre
  refine (spec_ok _).2 ⟨_, rfl, _, _, ⟨hx, I1.withSummed I3 ((Keeps.of_grows A2.grows).trans ⟨rfl, rfl, le_rfl, fun _ _ _ => rfl, List.prefix_rfl⟩) F3,
    ⟨nofun, by rw [e1, rd]; nofun, ?_, ⟨?_, rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, Nat.zero_le _, fun _ => rfl, Nat.zero_le _⟩,
      rfl, rfl, rfl, rfl, rfl⟩, nofun, nofun, hg, ho, ht, T3, hmq, ⟨by rw [← W3.1]; rfl, ?_, by rw [← W3.1]; exact D.2⟩,
    by rw [if_pos (.inr rfl)]; exact .nil _⟩, ?_, ?_, ?_, ?_⟩
  · simp [Prog.count, Prog.start, placesTo, Packed.roots]
  · exact (start_4 _).symm
  · show (Packed.count C.t false).1 + 0 + 1 + _ < _; omega
  · show 0 + _ < _; omega
  · show 0 + (Packed.count C.t true).1 + 1 + _ < _; omega
  · show ([] ++ hiddenWires _ _ ++ l).length + _ < _; rw [List.length_append, List.nil_append, lh]; omega
  · simp [Prog.products, Prog.start, Function.comp_def]; omega
  · rw [← W3.1]
    refine D.1.congr fun _ g hg => ?_
    show (if true then C.V s true (lastFirst _ _ (0 + g)) else 0) = _
    rw [if_pos rfl, lastFirst, if_pos (by omega), Nat.zero_add]; rfl
  · rw [e1]; exact ⟨B.claims, B.count, B.named, B.all⟩
  · rw [e1]; exact (one_record I B).1
  · rw [e1]; exact (one_record I B).2
  · intro e he
    rw [e1] at he
    have := List.mem_map_of_mem (f := fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.map (·.val))) he
    rw [nm] at this
    exact congrArg (·.2.1) (List.mem_singleton.1 this)
end Refine.MoulinMajorityFull.PackedRun
