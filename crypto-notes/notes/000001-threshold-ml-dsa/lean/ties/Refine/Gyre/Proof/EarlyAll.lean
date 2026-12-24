import Refine.Gyre.Proof.EarlyBegin
import Refine.Gyre.Proof.Late
/-! # The test of a member, the answers to its objections, and how a member begins -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre Classical
variable [X : Ext] {O : Party.Oracles}

omit X in
theorem ok_or_some {T U : Type} (a : T) (e : U) : core.option.Option.ok_or (some a) e = .ok (.Ok a) := rfl
omit X in
theorem ok_or_none {T U : Type} (e : U) : core.option.Option.ok_or (none : Option T) e = .ok (.Err e) := rfl
omit X in
theorem test_eq {y : Party.Member} {header b : Bytes} {D : List ℕ} {q : Party.Request} (h : y.wellFormed O header b = some (D, q))
    {got : List Bytes} (hn : got.length ≠ D.length) (id : Party.Identity) (own : List Fq) :
    y.test O H E Ends (some id) header own got b =
      let K := keysOf O y D b; let missing := (K.filter (Lacks y ·)).map (·.1)
      if missing = [] then pure (y.begin O H E Ends (some id) own (K.map (·.2.getD (Party.zeros 32))) (∃ a ∈ K, Fails y a) D b q)
      else pure (11 :: missing.flatMap fun i => Party.byte y.me :: Party.byte i ::
          id.sign O "gyre/objection" (Party.objectionText O y.task.who y.me i),
        { y with phase := .objected own (K.map (·.2.getD (Party.zeros 32))) missing (∃ a ∈ K, Fails y a) b }) := by
  have e : (keysOf O y D b).map (·.2.getD (Party.zeros 32)) = (D.mapIdx (keyAt O y D b)).map (·.getD (Party.zeros 32)) := by
    show List.map ((fun o : Option Bytes => o.getD (Party.zeros 32)) ∘ Prod.snd) _ = _
    rw [← List.map_map, keysOf, List.map_snd_zip (by simp)]
  simp only [Party.Member.test, h, if_neg hn, e, pure_bind]
  unfold keysOf Lacks Fails keyAt
  congr!
theorem test_spec : TestSpec O := by
  intro hw hA keyed x y me b header own got hi hp hkeyed hb
  obtain ⟨hB, hP⟩ := id hi
  simp only [Phase, hp] at hP
  obtain ⟨hst, hJ, hS, hd, hg, hgl, hm, hf, hbl⟩ := hP
  have h := sees_of hB hJ
  have lg : got.length = x.received.val.length := by rw [← hg]; simp [seeds]
  unfold member.Member.test
  refine spec_bind (well_formed_spec hw hA hB hJ hd b) fun o ho => ?_
  generalize hwf : y.wellFormed O header (bytes b.val) = u at ho
  cases ho with
  | none =>
    simp only [ok_or_none, tb_branch_err, bind_tc_ok, tb_residual_err, spec_ok, Party.Member.test, hwf]
    exact ⟨rfl, rfl, rfl, hi⟩
  | @some a c hc =>
  obtain ⟨D, q⟩ := a
  obtain ⟨D', req⟩ := c
  obtain ⟨rfl, hq⟩ : nats D.val = D' ∧ RequestIs q req := hc
  obtain ⟨hF, hok⟩ := formed_of hwf
  have hF' : Formed O y (bytes b.val) (nats D.deref.val) := by rwa [deref_val]
  have lD : (nats D.val).length = D.val.length := by simp
  simp only [ok_or_some, tb_branch_ok, bind_tc_ok]
  show (if x.received.len = D.len then _ else _ : Result _) ⦃ _ ⦄
  split <;> rename_i c1
  · have e : got.length = (nats D.val).length := by scalar_tac
    refine spec_bind (test_points_spec hw hA hB hJ hS hbl hd D.deref b hb hF' (by simp; omega) q req hq (by rwa [deref_val])
      (me.map (caller x))) fun ⟨o, x'⟩ hs => ?_
    rw [hg, hf, deref_val] at hs
    simp only [Party.Member.test, hwf, if_pos e]
    exact (spec_ok _).2 hs
  have e : got.length ≠ (nats D.val).length := fun e => c1 (by scalar_tac)
  cases me with
  | none =>
    simp only [ok_or_none, tb_branch_err, bind_tc_ok, tb_residual_err, spec_ok, Party.Member.test, hwf, if_neg e]
    exact ⟨rfl, rfl, rfl, hi⟩
  | some id =>
  simp only [ok_or_some, tb_branch_ok, bind_tc_ok, Option.map_some, test_eq hwf e]
  refine spec_bind (take_keys_spec hw hA h hS.2 (hB.link (hbl.2.2.2.2 (hB.key (by cases keyed; cases hkeyed rfl; rfl)).1)) hm hf D.deref b hF') ?_
  rintro _ ⟨g, m, f, rfl, h1, h2, h3⟩
  rw [deref_val] at h1 h2 h3
  have lK : (keysOf O y (nats D.val) (bytes b.val)).length = D.val.length := by simp [keysOf]
  have lg' : g.val.length = D.val.length := by simpa [seeds, lK] using congrArg List.length h1
  have ef : decide (∃ a ∈ keysOf O y (nats D.val) (bytes b.val), Fails y a) = f := by rw [Bool.eq_iff_iff, h3]; simp
  rw [← h1, ← h2, ef]
  step as ⟨c, ec⟩
  split <;> rename_i c2
  · refine spec_bind (test_points_spec hw hA (x := { x with received := g, missing := m, failed := f }) { hB with } { hJ with } hS hbl hd
      D.deref b hb hF' (by simp; omega) q req hq (by rwa [deref_val]) (some (caller x id))) fun ⟨o, x'⟩ hs => ?_
    rw [deref_val] at hs
    rw [if_pos (by simpa [ec, nats] using c2)]
    exact (spec_ok _).2 hs
  have hmD : ∀ i ∈ nats m.val, i ∈ nats D.val ∧ i ≠ y.me := fun i hi => by
    rw [h2] at hi
    obtain ⟨⟨j, k⟩, ha, rfl⟩ := List.mem_map.1 hi
    obtain ⟨ha, hl⟩ := List.mem_filter.1 ha
    refine ⟨(List.of_mem_zip ha).1, fun c => ?_⟩
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 ha
    simp only [keysOf, List.getElem_zip, List.getElem_mapIdx, Prod.mk.injEq] at e
    have := (of_decide_eq_true hl).1
    simp only [← e.2, e.1, keyAt, show j = y.me from c, if_true] at this
    cases this
  have lm : m.val.length ≤ 128 := by
    have := congrArg List.length h2
    have := List.length_filter_le (Lacks y ·) (keysOf O y (nats D.val) (bytes b.val))
    have := hF.few h.sane
    simp only [nats_length, List.length_map] at *; omega
  step as ⟨s0, es0⟩
  refine spec_bind (test_loop_spec hw hA x.task h.keyed x.hedge m lm x.links (h.me ▸ h.entry _ h.mine)
    (fun i hi => h.entry _ (hF.listed _ (hmD i hi).1)) id _ (by simp [es0, alloc.slice.Slice.into_vec, Array.make])) ?_
  rintro ⟨_, _, out⟩ ⟨rfl, rfl, eo⟩
  step as ⟨w, ew⟩
  rw [if_neg (by simpa [ec, nats] using c2)]
  refine ⟨rfl, rfl, ?_, { hB with }, rfl, { hJ with }, hS, rfl, rfl, rfl, by rw [ew], by simpa using hb, hbl, header, _, req, hd, hwf,
    by simp [seeds, lg'], hmD⟩
  rw [eo, h.me, h.who]
  simp [es0, alloc.slice.Slice.into_vec, Array.make, message.OBJECT, caller]
  rfl

omit X in
theorem mapIdx_step (got : List Bytes) {D L : List ℕ} (hD : D.Nodup) {i : ℕ} (hi : i ∈ D) (h0 : i ≠ 0) (hn : i ∉ L) (key : ℕ → Option Bytes) :
    got.mapIdx (fun k old => if D.getD k 0 ∈ L ++ [i] then (key (D.getD k 0)).getD old else old) =
      let g := got.mapIdx fun k old => if D.getD k 0 ∈ L then (key (D.getD k 0)).getD old else old
      (key i).elim g (g.set (D.idxOf i)) := by
  have at' : D.getD (D.idxOf i) 0 = i := by simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf hi]
  have off (k : ℕ) (hk : k ≠ D.idxOf i) : D.getD k 0 ≠ i := fun e => by
    by_cases c : k < D.length
    · rw [List.getD_eq_getElem _ _ c] at e; exact hk (by rw [← e, hD.idxOf_getElem])
    · rw [List.getD_eq_default _ _ (by omega)] at e; exact h0 e.symm
  refine List.ext_getElem? fun k => ?_
  by_cases c : k = D.idxOf i
  · subst c
    cases e : key i <;> simp only [Option.elim, List.getElem?_mapIdx, at', e, List.getElem?_set_self', List.mem_append, List.mem_singleton,
      or_true, if_true, if_neg hn] <;> cases got[D.idxOf i]? <;> rfl
  · cases e : key i <;> simp only [Option.elim, List.getElem?_mapIdx, List.getElem?_set_ne (Ne.symm c), List.mem_append,
      List.mem_singleton, off k c, or_false]
/-- The key in the answer of dealer `i`, if it unseals. -/
def answerKey (O : Party.Oracles) (y : Party.Member) (l D : List ℕ) (test b : Bytes) (i : ℕ) : Option Bytes :=
  y.batch.unseal O true i y.me y.spareSeed (Party.cut b (1 + l.length + l.idxOf i * Party.sealBytes) Party.sealBytes)
    (Party.cut (y.parcel D test (D.idxOf i)) Party.sealBytes 64)
theorem answered_loop_spec (hw : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y)
    (hs : bytes x.spare_seed.val = y.spareSeed) (body : Slice U8) (l D : alloc.vec.Vec U32) (test : alloc.vec.Vec U8)
    (hF : Formed O y (bytes test.val) (nats D.val)) (hg : D.val.length ≤ x.received.val.length) (hl : (nats l.val).Pairwise (· < ·))
    (hin : ∀ i ∈ nats l.val, i ∈ nats D.val ∧ i ≠ y.me) (hb : 1 + l.val.length * 1601 ≤ body.val.length)
    (st : alloc.vec.Vec Usize) (hst : Starts y (nats D.val) st) :
    member.Member.answered_loop ⟨0#usize, l.len⟩ x.spare_seed x.shape.session x.shape.listed x.shape.spare x.shape.objections x.shape.f
      x.shape.len x.received x.links x.failed body l D test st ⦃ r =>
      let key := answerKey O y (nats l.val) (nats D.val) (bytes test.val) (bytes body.val)
      seeds r.1 = (seeds x.received).mapIdx (fun k old => if (nats D.val).getD k 0 ∈ nats l.val then
        (key ((nats D.val).getD k 0)).getD old else old) ∧ r.2.1 = x.links ∧
      (r.2.2 = true ↔ x.failed = true ∨ ∃ i ∈ nats l.val, key i = none) ⦄ := by
  unfold member.Member.answered_loop
  have hmax := links_max hw
  have hb' := body.property; have ht' := test.property
  have nD : (nats D.val).Nodup := (parties_some hF.parse).2.1.imp Nat.ne_of_lt
  have nl : (nats l.val).Nodup := hl.imp Nat.ne_of_lt
  have lD : (nats D.val).length = D.val.length := by simp
  have ll : (nats l.val).length = l.val.length := by simp
  let key := answerKey O y (nats l.val) (nats D.val) (bytes test.val) (bytes body.val)
  refine index_loop _ (fun n (s : alloc.vec.Vec (Array U8 32#usize) × Bool) =>
    seeds s.1 = (seeds x.received).mapIdx (fun k old => if (nats D.val).getD k 0 ∈ (nats l.val).take n then
      (key ((nats D.val).getD k 0)).getD old else old) ∧ (s.2 = true ↔ x.failed = true ∨ ∃ i ∈ (nats l.val).take n, key i = none))
    _ _ _ _ (by simp) ⟨List.ext_getElem? fun k => by simp [List.getElem?_mapIdx], by simp⟩ ?_ ?_
  · rintro j it it' ⟨g, f⟩ hj e ⟨h1, h2⟩
    have hj : j.val < l.val.length := by simpa using hj
    dsimp only at h1 h2
    simp only [member.Member.answered_loop.body, e, bind_tc_ok]
    have lg : g.val.length = x.received.val.length := by simpa [seeds] using congrArg List.length h1
    step as ⟨i, ei⟩
    have ej : (nats l.val)[j.val] = i.val := by rw [ei, ← nats_getD hj, List.getD_eq_getElem]
    obtain ⟨iD, ime⟩ := hin i.val (ej ▸ List.getElem_mem _)
    refine spec_bind (place_spec D.deref i (by rwa [deref_val])) fun k ek => ?_
    rw [deref_val] at ek
    have hk : k.val < (nats D.val).length := ek ▸ List.idxOf_lt_length_iff.2 iD
    have ed : (nats D.val).getD k.val 0 = i.val := by simp [ek, List.getD_eq_getElem?_getD, List.getElem?_idxOf iD]
    obtain ⟨r1, r2⟩ := hF.room hk (ed ▸ ime)
    rw [bytes_length] at r2
    have l1 := hst.1
    step as ⟨i4, e4⟩
    refine spec_bind (seal_bytes_spec hA) fun n1 en1 => ?_
    have b1 : j.val * n1.val = j.val * 1600 := by rw [en1]
    step as ⟨i6, e6⟩; step as ⟨z, ez⟩; step as ⟨a, ea⟩
    have ea' : a.val = y.parcelAt (nats D.val) k.val := by rw [ea]; exact hst.2 _ _
    refine spec_bind (seal_bytes_spec hA) fun n2 en2 => ?_
    step as ⟨i9, e9⟩
    refine spec_bind (digest_at_spec test.deref i9 (by rw [deref_val]; omega)) fun nm enm => ?_
    refine spec_bind (seal_bytes_spec hA) fun n3 en3 => ?_
    have e4' : i4.val = 1 + l.val.length := by simpa using e4
    step as ⟨i11, e11⟩; step as ⟨sl, esl, lsl⟩; step as ⟨i', ei'⟩
    obtain rfl : i' = i := by rw [ei', ei]
    refine spec_bind (unseal_spec _ y.batch { h.shape with } i' x.links.me x.spare_seed sl nm
      (by simp only [Slice.length] at lsl; omega) hA) fun o eo => ?_
    have eo : o.map (bytes ·.val) = key i'.val := by
      rw [eo, h.me, hs, esl, e11, cut_slice, enm, deref_val, e9, ea', en2, en3, ez, e6, e4', en1]
      simp only [key, answerKey, Party.Member.parcel, ← ek, ll]
      rw [cut_of_cut _ _ _ _ _ (by show 1600 + 64 ≤ _; omega), ← ej, nl.idxOf_getElem]
    have et : (nats l.val).take (j.val + 1) = (nats l.val).take j.val ++ [i'.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ej]; rfl
    have hn : i'.val ∉ (nats l.val).take j.val := by
      have := (nl.sublist (List.take_sublist (j.val + 1) _)); rw [et] at this
      exact fun c => (List.nodup_append.1 this).2.2 _ c _ (List.mem_singleton_self _) rfl
    have step' := mapIdx_step (seeds x.received) nD iD ((parties_some hF.parse).2.2 _ iD).1.ne' hn key
    rw [et, step', ← h1, ← eo, ← ek]
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, rfl, fun _ => .inr ⟨i'.val, by simp, eo.symm⟩, fun _ => rfl⟩
    | some key' =>
      step as ⟨old, back, e1, e2⟩
      refine ⟨_, rfl, by simp [seeds, e2, List.map_set], ?_⟩
      simp [h2, ← eo]
  · rintro it it' ⟨g, f⟩ e ⟨h1, h2⟩
    simp only [member.Member.answered_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, rfl, h2⟩
theorem stage_eq (a b : member.Stage) : member.Stage.Insts.CoreCmpPartialEqStage.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp [member.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, member.Stage.read_discriminant]
theorem stage_ne (a b : member.Stage) :
    core.cmp.PartialEq.ne.trait_default member.Stage.Insts.CoreCmpPartialEqStage a b ⦃ r => r = true ↔ a ≠ b ⦄ := by
  obtain ⟨c, e, h⟩ := spec_imp_exists (stage_eq a b)
  rw [ne_of_eq _ e, spec_ok, ne_eq, ← h]; simp
theorem parties_few {b : Bytes} {i : ℕ} {w l : List ℕ} (h : Party.parties b i w = some l) : l.length < 256 :=
  parties_count h ▸ Fin.is_lt _
theorem vec_ne32 (a b : alloc.vec.Vec U32) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 a b ⦃ r => r = true ↔ nats a.val ≠ nats b.val ⦄ := by
  have key : ∀ u v : List U32, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact (key _ _ ‹_›) ▸ (spec_ok _).2 (decide_eq_true_iff.trans
      (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff.not.symm)
  · exact (spec_ok _).2 ⟨fun _ h => ‹¬ _› (by simpa using congrArg List.length h), fun _ => rfl⟩
theorem answered_objected (hw : Words64) (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} (hi : Inv O keyed x y)
    {own : List Fq} {got : List Bytes} {missing : List ℕ} {failed : Bool} {test : Bytes}
    (hp : y.phase = .objected own got missing failed test) (me : Option Party.Identity) (b : Slice U8) :
    member.Member.answered x b ⦃ r x' => Gives O keyed x y (y.answered O H E Ends me own got missing failed test (bytes b.val)) r x' ⦄ := by
  obtain ⟨hB, hP⟩ := id hi
  simp only [Phase, hp] at hP
  obtain ⟨hst, hJ, hS, rfl, rfl, rfl, rfl, htl, hbl, header, D', q', hd, hwf, hgl, hmD⟩ := hP
  have h := sees_of hB hJ
  have hmax := links_max hw
  obtain ⟨hF, -⟩ := formed_of hwf
  have bad : Gives O keyed x y (.error .malformed) (.Err .Malformed) x := ⟨rfl, rfl, rfl, hi⟩
  unfold member.Member.answered
  refine spec_bind (parties_at_spec b 0#usize _) fun o eo => ?_
  rw [deref_val, h.shape.listed, show (0#usize : Usize).val = 0 from rfl] at eo
  cases o with
  | none =>
    simp only [ok_or_none, tb_branch_err, bind_tc_ok, tb_residual_err, spec_ok, Party.Member.answered, ← eo]
    exact bad
  | some l =>
  have hl : Party.parties (bytes b.val) 0 y.batch.listed = some (nats l.val) := eo.symm
  have few : l.val.length < 256 := by simpa using parties_few hl
  simp only [ok_or_some, tb_branch_ok, bind_tc_ok]
  refine spec_bind (seal_bytes_spec hA) fun n en => ?_
  step as ⟨i2, e2⟩
  have b1 := Nat.mul_le_mul few.le (show i2.val ≤ 1601 by omega)
  step as ⟨i3, e3⟩; step as ⟨z, ez⟩
  have ez' : z.val = 1 + (nats l.val).length * (1 + Party.sealBytes) := by rw [ez, e3, e2, en]; simp [Party.sealBytes]
  refine spec_bind (stage_eq _ _) fun c ec => ?_
  rw [if_neg (by rw [ec, hst]; nofun)]
  refine spec_bind (stage_eq _ _) fun c ec => ?_
  rw [if_neg (by rw [ec, hst]; nofun)]
  refine spec_bind (stage_eq _ _) fun c ec => ?_
  rw [if_neg (by rw [ec, hst]; nofun)]
  refine spec_bind (stage_ne _ _) fun c ec => ?_
  rw [if_neg (by rw [ec, hst]; simp)]
  refine spec_bind (parties_at_spec x.waiting.deref 0#usize _) fun o eo => ?_
  rw [deref_val, deref_val, h.shape.listed, show (0#usize : Usize).val = 0 from rfl, hF.parse] at eo
  obtain ⟨D, rfl, rfl⟩ := Option.map_eq_some_iff.1 eo
  have fD := hF.few h.sane
  rw [nats_length] at fD hgl
  simp only [ok_or_some, tb_branch_ok, bind_tc_ok]
  refine spec_bind (request_read_spec b z D.deref x.shape.f (by simp; omega)
    (by have := h.shape.f; have := h.sane.many; have := h.sane.few; omega)) fun q hq => ?_
  rw [deref_val, ez', h.shape.f] at hq
  generalize hr : Party.request (bytes b.val) (1 + (nats l.val).length * (1 + Party.sealBytes)) (nats D.val) y.batch.f = rq at hq
  cases hq with
  | none =>
    simp only [ok_or_none, tb_branch_err, bind_tc_ok, tb_residual_err, spec_ok, Party.Member.answered, hl, hF.parse, hr]
    exact bad
  | @some q req hq =>
  simp only [ok_or_some, tb_branch_ok, bind_tc_ok, Party.Member.answered, hl, hF.parse, hr]
  refine spec_bind (vec_ne32 l x.missing) fun c ec => ?_
  split <;> rename_i c1
  · rw [if_pos (ec.1 c1)]; exact (spec_ok _).2 bad
  have em : nats l.val = nats x.missing.val := not_not.1 fun e => c1 (ec.2 e)
  rw [if_neg (not_not.2 em)]
  refine spec_bind (core.mem.take_spec _ _ (alloc.vec.Vec.new U8) rfl) ?_
  rintro _ rfl
  generalize alloc.vec.Vec.new U8 = v
  show (member.Member.parcels { x with waiting := v } D.deref >>= _) ⦃ _ ⦄
  refine spec_bind (parcels_spec hw hA (y := y) { h with } D.deref (by rw [deref_val]; exact hF.listed) (by simpa using fD)) fun st hst' => ?_
  rw [deref_val] at hst'
  have lg : D.val.length ≤ x.received.val.length := by simpa [seeds] using hgl
  refine spec_bind (answered_loop_spec hw hA h hS.2 b l D x.waiting hF lg (parties_some hl).2.1 (em ▸ hmD)
    (by have := request_at hr; simp [Party.sealBytes] at this; omega) st hst') ?_
  rintro ⟨g, _, f⟩ ⟨h1, rfl, h2⟩
  dsimp only at h1 h2
  refine spec_bind (test_points_spec hw hA (x := { x with received := g, waiting := v, failed := f }) { hB with } { hJ with } hS hbl hd
    D.deref x.waiting.deref (by simpa using htl) (by simpa using hF)
    (by have := congrArg List.length h1; simp [seeds] at this ⊢; omega) q req hq (by rw [deref_val]; exact request_ok hr) me)
    fun ⟨o, x'⟩ hs => (spec_ok _).2 ?_
  rw [deref_val, deref_val] at hs
  have ef : f = decide (x.failed = true ∨ ∃ i ∈ nats l.val,
    answerKey O y (nats l.val) (nats D.val) (bytes x.waiting.val) (bytes b.val) i = none) := by rw [Bool.eq_iff_iff, h2]; simp
  change Says O keyed x (y.begin O H E Ends me own (seeds g) f _ _ _) o x' at hs
  rw [h1, ef] at hs
  unfold answerKey at hs
  show Says O keyed x _ o x'
  convert hs
omit X in
theorem run_answered (y : Party.Member) (r : Party.Run) (me : Option Party.Identity) (b : Bytes) (hl : r.locked = false) :
    y.run O E Ends me r 12 b = (Party.parties b 0 y.batch.listed).elim (.error .malformed) fun l => match r.plan with
      | .sum v _ => (Party.request b (1 + l.length * (1 + Party.sealBytes)) r.members y.batch.f).elim (.error .malformed)
          fun q => .ok (y.answerParts O r v q, y)
      | .echo _ => .ok (y.echo O r 1)
      | .show .. => .error .outOfTurn
      | _ => .ok ([3], y) := by
  unfold Party.Member.run
  simp only [hl, Bool.false_eq_true, false_and, ↓reduceIte]
  cases Party.parties b 0 y.batch.listed with
  | none => rfl
  | some l =>
    cases r.plan <;> try rfl
    dsimp only [Option.elim]
    cases Party.request b (1 + l.length * (1 + Party.sealBytes)) r.members y.batch.f <;> rfl
theorem answered_running (hw : Words64) (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} (hi : Inv O keyed x y)
    {r : Party.Run} (he : Early y r) (me : Option Party.Identity) (b : Slice U8) :
    member.Member.answered x b ⦃ o x' => Gives O keyed x y (y.run O E Ends me r 12 (bytes b.val)) o x' ⦄ := by
  obtain ⟨hB, hJ, hT, hS, hbf, hv⟩ := early_facts hi he
  obtain ⟨p, hlk⟩ := before_links hbf
  have ht : Talks O x y r p := talks_of hi he.1 hlk hv
  have hmax := links_max hw
  rw [run_answered y r me _ he.2.2]
  unfold member.Member.answered
  refine spec_bind (parties_at_spec b 0#usize _) fun o eo => ?_
  rw [deref_val, hJ.shape.listed, show (0#usize : Usize).val = 0 from rfl] at eo
  cases o with
  | none =>
    simp only [ok_or_none, tb_branch_err, bind_tc_ok, tb_residual_err, spec_ok, ← eo]
    exact ⟨rfl, rfl, rfl, hi⟩
  | some l =>
  have few : l.val.length < 256 := by simpa using parties_few eo.symm
  simp only [ok_or_some, tb_branch_ok, bind_tc_ok, ← eo, Option.map_some, Option.elim_some]
  refine spec_bind (seal_bytes_spec hA) fun n en => ?_
  step as ⟨i2, e2⟩
  have b1 := Nat.mul_le_mul few.le (show i2.val ≤ 1601 by omega)
  step as ⟨i3, e3⟩; step as ⟨z, ez⟩
  have ez' : z.val = 1 + (nats l.val).length * (1 + Party.sealBytes) := by rw [ez, e3, e2, en]; simp [Party.sealBytes]
  have hbf' := hbf.2
  refine spec_bind (stage_eq _ _) fun c ec => ?_
  split <;> rename_i c1
  · rw [ec.1 c1] at hbf'
    refine spec_bind (complain_spec x) fun ⟨o, x'⟩ ⟨e1, e2⟩ => (spec_ok _).2 ?_
    obtain rfl : x' = x := by rw [e2, ← ec.1 c1]
    rw [hbf'.2]
    exact ⟨rfl, rfl, e1, hi⟩
  have s1 := mt ec.2 c1
  refine spec_bind (stage_eq _ _) fun c ec => ?_
  split <;> rename_i c2
  · have hs := ec.1 c2
    rw [hs] at hbf'
    obtain ⟨k, hk⟩ : ∃ k, r.plan = .echo k := hbf'.2.elim (fun ⟨_, _, _, e⟩ => ⟨_, e⟩) fun ⟨_, _, e, _⟩ => ⟨_, e⟩
    refine spec_bind (echo_spec hA ht message.ON_VIEW) fun ⟨o, x'⟩ ⟨st, h1, h2, h3⟩ => (spec_ok _).2 ?_
    have e1 : message.ON_VIEW.val = 1 := by unfold message.ON_VIEW; rfl
    rw [e1] at h1 h2
    subst h3
    rw [hk]
    refine ⟨rfl, rfl, h2, { hB with stated := congrArg some h1, earlier := hB.stated }, { hJ with }, hT, ?_⟩
    simp only [he.2.1, he.2.2, Bool.false_eq_true, if_false]
    refine ⟨hS, ⟨hbf.1, ?_⟩, hv⟩
    simp only [hs]
    exact ⟨{ hbf'.1 with }, hbf'.2⟩
  have s2 := mt ec.2 c2
  refine spec_bind (stage_eq _ _) fun c ec => ?_
  split <;> rename_i c3
  · rw [ec.1 c3] at hbf'
    obtain ⟨-, u, g, e, -⟩ := hbf'
    rw [e]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, hi⟩
  have s3 := mt ec.2 c3
  have hm : Multiplying x.stage := by
    revert hbf' s1 s2 s3
    cases x.stage <;> simp [Multiplying]
  obtain ⟨hl, v, k, hp, hloc, hlen⟩ := multiplying_sum hbf hm
  have ht : Talks O x y r true := talks_of hi he.1 hl hv
  refine spec_bind (stage_ne _ _) fun c ec => ?_
  rw [if_pos (ec.2 (by rcases hm with e | e | e <;> rw [e] <;> nofun)), hp]
  refine spec_bind (requested_spec ht b z) fun res hres => ?_
  rw [ez'] at hres
  cases res with
  | Ok q =>
    obtain ⟨m, hm, hq, hok⟩ := hres
    simp only [tb_branch_ok, bind_tc_ok, hm, Option.elim_some]
    exact spec_bind (parts_spec hw hA ht hB.last v hloc hlen q m hq hok) fun o ho => (spec_ok _).2 ⟨rfl, rfl, ho, hi⟩
  | Err e =>
    obtain ⟨rfl, hm⟩ := hres
    simp only [tb_branch_err, bind_tc_ok, tb_residual_err, hm, Option.elim_none, spec_ok]
    exact ⟨rfl, rfl, rfl, hi⟩
theorem answered_spec : AnsweredSpec O := fun hw hA _ _ _ me b hi _ _ =>
  ⟨fun _ _ _ _ _ hp => answered_objected hw hA hi hp me b, fun _ he => answered_running hw hA hi he me b⟩
end Refine.Gyre
