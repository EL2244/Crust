import Refine.PingoHelped.Proof.Dealt.Steps.AnswerCheck
/-! # Answer on dealt masks: tests and points -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open AdjoinRoot (of)
open dealt.session.block
namespace An
open Refine.Pingo.An hiding input_length

/-- check after the proof is read. -/
def rest (S : Signer) (O : Outside) (x : Pool) (tr : Bytes) (b : ℕ) (y : Proved) (q sent : ℕ) (part : Bytes) (r : Parsed) : P (K × ℕ × Drafts) := do
  let nm := input x.pid [b, q]
  let top := sure (Common.fixed (fun _ => ()) (climb (nodeOf nm) (2 ^ S.depth + y.k) (fix 64 (leafOf nm y.k r.1 (r.2.2.2.2.masked.take 259))) (r.2.1.map (fix 64))))
  need (blockRoot nm (List.ofFn top) r.2.2.1 = (x.common[q]!.drop (64 * b)).take 64) .Test
  let w ← if q = S.j then pure (y.twist, y.made.own, y.made.small) else do
    let w ← ends (O.twist tr b y.k q)
    need (O.void w = false) .Test
    pure (w, ← S.pointsIn O (S.blockDeal x.pid b q) r.2.2.1 part)
  let v ← ends (pointOf S.numbers (Signer.publicOf O x b y.ct y.k q y.pick w.1 sent r.2.2.2.1) r.2.2.2.2 (w.2.1.take 462) (x.pooled[q]!.take 128)
    ((x.pooled[q]!.drop (128 + 13 * b)).take 13))
  pure (v, r.2.2.2.1, w.2)
theorem check_eq (S : Signer) (O x tr b y q sent proof part) :
    S.check O x tr b y q sent proof part = within proof (parse S) >>= rest S O x tr b y q sent part := rfl
theorem state_pure {β δ : Type} (a : β) (f : β → P δ) : ((StateT.pure a : P β) >>= f) = f a := pure_bind (m := P) a f
theorem bang_nats {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa [nats] using h)]; simp [nats]
theorem bang_owned (l : List (alloc.vec.Vec U8)) (i : ℕ) (h : i < l.length) : (owned l)[i]! = bytes l[i].val := by
  rw [getElem!_pos _ _ (by simpa [owned] using h)]; simp [owned]

/-- What the step holds while it checks the proofs on block b. -/
structure Scene (S : Signer) (O : Outside) (pool : dealt.session.Rooted) (ready : dealt.session.Ready) (mine : session.block.Proved) (x : Pool) (tr : Bytes)
    (b : ℕ) (y : Proved) : Prop where
  (pid : bytes pool.pid.val = x.pid) (htr : bytes ready.tr.val = tr) (hb : b < S.blocks) (hk : y.k < S.size)
  (common : owned pool.common.val = x.common ∧ x.common.length = 25 ∧ ∀ c ∈ x.common, c.length = 64 * S.blocks)
  (pooled : List.Forall₂ (fun v w => AreFp v.val w) pool.pooled.val x.pooled ∧ x.pooled.length = 25 ∧ ∀ v ∈ x.pooled, v.length = S.pooled)
  (passed : IsPassed (S.blocks, S.size) pool.passed x.passed) (own : BlockIs S O x.pid tr b (.Proved mine) (.proved y))
structure CallIs (call : Call) (b : ℕ) (o : List ℕ) (m : List (Bytes × Bytes)) : Prop where
  (hb : call.b.val = b) (scores : nats call.scores.val = o) (len : o.length = 25)
  (proofs : owned call.proofs.val = m.map (·.1)) (parts : owned call.parts.val = m.map (·.2)) (count : m.length = 25)

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
  {pool ready mine x tr b y} (hs : Scene S O pool ready mine x tr b y)
include c
omit [Dealing] c in
theorem public_is (pick : glaze.steer.Pick) (hc : ∀ v ∈ pick.c.val, |v.val| ≤ 1) (nm : Slice U8) (rot : Slice I32) (w) (hr : IsMatrix O rot.val w) (sent chi : U16)
    {x : Pool} {b ct k q} (hn : bytes nm.val = statement (input x.pid [b, q]) ct k (hashOf pick)) (hl : Short nm) :
    IsPublic (Signer.publicOf O x b ct k q pick w sent.val chi.val) ⟨nm, pick.c, rot, w.shifts, sent, chi⟩ := by
  have cl : pick.c.val.length = 256 := by simp
  have sl : w.shifts.val.length = 2 := by simp
  refine ⟨hn, hl, List.ext_getElem (by rw [List.length_ofFn, ints, List.length_map, cl]) fun i h1 h2 => ?_, fun i => ?_, hr.1, hr.2.1,
    List.ext_getElem (by rw [List.length_ofFn, nats, List.length_map, sl]) fun i h1 h2 => ?_, fun t => ?_, rfl, rfl⟩
  · rw [List.length_ofFn] at h2
    rw [List.getElem_ofFn]
    simp only [ints, List.getElem_map, Signer.publicOf, challengeOf, getElem!_pos pick.c.val i (by omega)]
  · show |(pick.c.val[i.val]!).val| ≤ 1
    rw [getElem!_pos _ _ (by omega)]; exact hc _ (List.getElem_mem _)
  · rw [List.length_ofFn] at h2
    rw [List.getElem_ofFn]
    simp only [nats, List.getElem_map, Signer.publicOf, shiftsOf, getElem!_pos w.shifts.val i (by omega)]
  · show (w.shifts.val[t.val]!).val < _
    rw [getElem!_pos _ _ (by omega)]; exact hr.2.2 _ (List.getElem_mem _)
/-- Drafts that were formed ahead are those of the next place. -/
theorem drafted_runs {d pid b} (q : ℕ) (hq : q < 25) (ne : q ≠ S.j) (hd : IsDeal d (S.blockDeal pid b q)) (v : alloc.vec.Vec deal.Drafts) (ha : AheadAt S O pid b q v.val) :
    AheadAt S O pid b (q + 1) v.val.dropLast ∧ Runs (drafted key d v.val.getLast?) (O.drafts (S.blockDeal pid b q)) (IsDrafts S.j) := by
  rcases ha with e | h
  · rw [e]
    exact ⟨.inl rfl, c.isKey.place.1 ▸ c.meets.drafts d _ hd c.isKey.group.plan.2.1.symm (c.isKey.place.1 ▸ ne)⟩
  · rw [Signer.others, others_from _ c.isKey.place.2.1 q hq, if_neg ne, List.singleton_append] at h
    rw [← List.head?_reverse]
    refine ⟨.inr ?_, ?_⟩
    · rw [← List.tail_reverse]
      generalize v.val.reverse = l at h
      cases h; assumption
    · generalize v.val.reverse = l at h
      rcases h with _ | ⟨⟨y, hy, h⟩, -⟩
      rw [show O.drafts _ = some y from hy]
      exact Runs.ok h

include hs
theorem check_runs {call o m bl} (hc : CallIs call b o m) (hbl : AreKL call.blinds.val.val bl) (bll : bl.length ≤ 25) (q : Usize) (hq : q.val < 25)
    (ha : AheadAt S O x.pid b q.val call.ahead.val) (pr r) (hpr : ProofIs S pr r) (s : Bytes) :
    Runs (check key (pool, ready) mine call q pr) (rest S O x tr b y q.val o[q.val]! m[q.val]!.2 r s).run fun a z => match a.1, z with
      | .Ok e, .ok v => IsK e v.1.1 ∧ v.2 = s ∧ v.1.2.1 = pr.chi.val ∧ Moved S O x.pid q.val call a.2 bl v.1.2.2
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  have big := c.words.max
  have := depth_le c
  obtain ⟨l1, l2, l3, l4, -, l6⟩ := c.layout
  have nms := names' c.words _ ℓ _ c.isKey.group c.layout
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hs.own
  obtain ⟨salt, path, root, chi, body⟩ := r
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hpr
  dsimp only at y1 y2 y3 y4 y5 y6
  have ml : pr.body.masked.val.length = 405 := y6.2.1.length_eq.trans (body_out y6.2.2.2.2).2
  have lp : x.pid.length = 64 := by rw [← hs.pid]; simp
  have hb := hs.hb
  have hk := hs.hk
  have eb := hc.hb
  have lf : relation.LEAF.val = 259 := by simp [relation.LEAF]
  have h48 : pingo.names.HASH.val = 48 := by simp [pingo.names.HASH]
  have k128 : pingo.params.KAPPA.val = 128 := by simp [pingo.params.KAPPA]
  have s13 := SCORE_BITS_val
  unfold check rest
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, relation.Body.leaf, point]
  refine rs (input_spec c.words pool.pid (Array.make 2#usize [call.b, q]).to_slice (by simp)) fun blk hblk => ?_
  replace hblk : bytes blk.val = input x.pid [b, q.val] := by rw [hblk, hs.pid]; simp [nats, eb]
  have bl' : blk.val.length = 68 := by rw [← bytes_length, hblk, input_length, lp]; rfl
  have sh : Short (alloc.vec.Vec.deref blk) := by simp [Short, bl']
  refine Runs.step ?_; step as ⟨lv, hlv, _⟩
  have hs' := hashes' c.words
  refine rs ((hs' pr.root pr.root _ _ mine.k (Slice.new _) sh sh (by simp)).1 pr.salt lv (body.masked.take 259)
    (by rw [hlv, lf]; exact List.forall₂_take 259 y6.2.1) (by scalar_tac)) fun leaf hleaf => ?_
  have pl : pr.path.val.length = S.depth := by rw [← y3, ← y2]; simp
  refine rs (Refine.Pingo.root_spec (laws c.words) c.words _ sh leaf mine.k (alloc.vec.Vec.deref pr.path) (by simp [pl]; omega) (by omega)) fun rt hrt => ?_
  refine rs (hs' rt pr.root _ _ mine.k (Slice.new _) sh sh (by simp)).2.1 fun top htop => ?_
  have cl : pool.common.val.length = 25 := by rw [← hs.common.2.1, ← hs.common.1]; simp [owned]
  refine rs (vat pool.common q (by omega)) fun cm hcm => ?_
  have ecm : x.common[q.val]! = bytes cm.val := by rw [← hs.common.1, bang_owned _ _ (by omega), hcm]
  have cml : cm.val.length = 64 * S.blocks := by
    rw [← bytes_length, ← ecm, getElem!_pos _ _ (by rw [hs.common.2.1]; exact hq)]; exact hs.common.2.2 _ (List.getElem_mem _)
  refine rs (Usize.mul_spec (x := 64#usize) (y := call.b) (by simp; omega)) fun i hi => ?_
  replace hi : i.val = 64 * b := by simpa [eb] using hi
  refine rs (digest_at_spec (alloc.vec.Vec.deref cm) i (by simp [cml]; omega)) fun a1 ha1 => rs (array_eq top a1) fun same hsame => ?_
  have test : same = true ↔ blockRoot (input x.pid [b, q.val]) (List.ofFn (sure (Common.fixed (fun _ => ()) (climb (nodeOf (input x.pid [b, q.val]))
      (2 ^ S.depth + y.k) (fix 64 (leafOf (input x.pid [b, q.val]) y.k salt (body.masked.take 259))) (path.map (fix 64)))))) root =
      (x.common[q.val]!.drop (64 * b)).take 64 := by
    have e1 : Pingo.dig leaf = fix 64 (leafOf (input x.pid [b, q.val]) y.k salt (body.masked.take 259)) := by
      rw [Pingo.dig, fixed, hleaf, deref_val, hblk, p2, y1]
    have e2 : pr.path.val.map Pingo.dig = path.map (fix 64) := by rw [← y2, List.map_map]; rfl
    rw [deref_val, deref_val, hblk, e1, e2, p2, Slice.length, deref_val, pl] at hrt
    rw [Pv.sure_fixed hrt, Nm.ofFn_dig, ← hblk, ← y4, ← deref_val blk, ← htop, ecm, ← hi, ← deref_val cm, ← ha1, hsame]
    exact ⟨fun h => h ▸ rfl, fun h => Std.Array.ext _ _ (bytes_injective h)⟩
  rw [run_bind, run_need]
  by_cases t : same = true
  swap
  · rw [if_neg t, if_neg (mt test.2 t)]; exact Runs.ok rfl
  rw [if_pos t, if_pos (test.1 t), Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step as ⟨h8, hh, hh'⟩
  replace hh' : h8.val.length = 48 := hh'.trans h48
  have eh : bytes h8.val = hashOf y.pick := by rw [hh, hashOf, ← p3, h48]; simp [bytes, List.slice, List.map_take]
  refine rs (Refine.Pingo.statement_spec c.words _ mine.ct mine.k h8 sh (by simp [Short, hh'])) fun nm hnm => ?_
  rw [deref_val, hblk, p1, p2, eh] at hnm
  have nl : Short (alloc.vec.Vec.deref nm) := by
    have e1 : y.ct.length = 64 := by rw [← p1]; simp
    have e2 : (hashOf y.pick).length = 48 := by rw [← eh]; simp [hh']
    have := congrArg List.length hnm
    simp [statement, input_length, e1, e2, lp, Nm.two_length] at this
    simp [Short, this]
  have sl : call.scores.val.length = 25 := by rw [← hc.len, ← hc.scores]; simp
  refine rs (vat call.scores q (by omega)) fun sent hsent => ?_
  rw [show o[q.val]! = sent.val by rw [← hc.scores, bang_nats _ _ (by omega), hsent], ← y5]
  refine rs nms.2.2.2.2.2.2.1 fun num hnum => ?_
  refine rs (Usize.mul_spec (x := pingo.params.SCORE_BITS) (y := call.b) (by rw [s13]; omega)) fun i1 h1 => ?_
  rw [s13] at h1
  refine rs (Usize.add_spec (x := pingo.params.KAPPA) (y := i1) (by omega)) fun fr hfr => ?_
  have ol : pool.pooled.val.length = 25 := hs.pooled.1.length_eq.trans hs.pooled.2.1
  have xl := hs.pooled.2.1
  obtain ⟨pv, epv, hpv⟩ := spec_imp_exists (vat pool.pooled q (by omega))
  have apv : AreFp pv.val x.pooled[q.val]! := by rw [hpv, getElem!_pos _ _ (by omega)]; exact hs.pooled.1.get (by omega) _
  have pvl : x.pooled[q.val]!.length = 288 + 13 * S.blocks := by rw [getElem!_pos _ _ (by omega)]; exact hs.pooled.2.2 _ (List.getElem_mem _)
  have := apv.length_eq
  simp only [epv, bind_tc_ok]
  refine Runs.step ?_; step as ⟨kap, hkap, _⟩
  refine rs (Usize.add_spec (x := fr) (y := pingo.params.SCORE_BITS) (by omega)) fun i2 h2 => ?_
  refine Runs.step ?_; step as ⟨tw, htw, _⟩
  have akap : AreFp kap.val (x.pooled[q.val]!.take 128) := by rw [hkap, k128]; exact List.forall₂_take 128 apv
  have atw : AreFp tw.val ((x.pooled[q.val]!.drop (128 + 13 * b)).take 13) := by
    rw [htw, List.slice, show i2.val - fr.val = 13 by omega, show fr.val = 128 + 13 * b by rw [hfr, h1, k128, eb]]
    exact List.forall₂_take 13 (List.forall₂_drop _ apv)
  have tail (call1 : Call) (w : attempt.Twist) (rot : alloc.vec.Vec I32) (hr : IsMatrix O rot.val w) (res : alloc.vec.Vec fp.Fp) (u : Drafts) (hu : AreFp res.val u.1)
      (ul : 462 ≤ u.1.length) (hm : Moved S O x.pid q.val call call1 bl u) : Runs (do
        let i4 ← relation.MASKS
        let s14 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice fp.Fp) res { «end» := i4 }
        let e ← relation.point num ⟨nm.deref, mine.pick.c, rot.deref, w.shifts, sent, pr.chi⟩ pr.body s14 kap tw
        ok (core.result.Result.Ok e, call1))
      ((do
        let v ← ends (pointOf S.numbers (Signer.publicOf O x b y.ct y.k q.val y.pick w sent.val pr.chi.val) body (u.1.take 462) (x.pooled[q.val]!.take 128)
          ((x.pooled[q.val]!.drop (128 + 13 * b)).take 13))
        pure (v, pr.chi.val, u) : P (K × ℕ × Drafts)) s).run fun (a : core.result.Result fp.Ext Abort × Call) z => match a.1, z with
      | .Ok e, .ok v => IsK e v.1.1 ∧ v.2 = s ∧ v.1.2.1 = pr.chi.val ∧ Moved S O x.pid q.val call a.2 bl v.1.2.2
      | .Err e, .error e' => e = e'
      | _, _ => False := by
    have := hu.length_eq
    refine rs masks_is fun i4 h4 => ?_
    refine Runs.step ?_; step as ⟨mk, hmk, _⟩
    rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
    refine Runs.bind (((points c.words mk kap tw _ _ _ (by rw [hmk, h4]; exact List.forall₂_take 462 hu) akap atw (by rw [List.length_take]; omega)).1 _ _ _ _ _ _ hnum
      (p3 ▸ public_is mine.pick (p3 ▸ p4) nm.deref rot.deref w (by rw [deref_val]; exact hr) sent pr.chi (by rw [deref_val, hnm, p3]) nl) y6 (by rw [List.length_take]; omega)
      (by rw [List.length_take, List.length_drop]; omega))) fun e v _ he => ?_
    exact Runs.ok ⟨he, rfl, rfl, hm⟩
  refine rs (party_spec c) fun me hme => ?_
  by_cases own : q.val = S.j
  · rw [if_pos (UScalar.eq_of_val_eq (own.trans hme.symm)), if_pos own, state_pure]
    obtain ⟨-, -, -, m4, m5, -, -, m8, m9⟩ := p10
    rw [← own] at m8 m9
    refine rs (keep_spec c.words call bl hbl bll q.val mine.made.own.deref mine.made.own_small.deref (y.made.own, y.made.small) (by rw [deref_val]; exact m4)
      (by rw [deref_val]; exact m5) m8 m9) ?_
    rintro call1 ⟨e1, e2⟩
    rw [p8]
    refine tail call1 y.twist mine.matrix p9 mine.made.own (y.made.own, y.made.small) m4 (by rw [m8, Group.blockDeal]; dsimp only; split <;> omega)
      ⟨by rw [e1], ?_, e2⟩
    rw [e1, eb]
    refine ha.imp id fun h => ?_
    rwa [Signer.others, others_from _ c.isKey.place.2.1 _ hq, if_pos own, List.nil_append] at h
  rw [if_neg (fun e => own ((congrArg UScalar.val e).trans hme)), if_neg own]
  have tw' := c.meets.twist ready.tr call.b mine.k q
  rw [hs.htr, eb, p2] at tw'
  rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind tw' ?_
  rintro w _ - ⟨rfl, hvoid, hmat⟩
  simp only [hvoid, bind_tc_ok, Function.comp, Option.bind_some]
  rw [run_bind, run_need]
  by_cases vo : O.void w = true
  · rw [if_pos vo, if_neg (by simp [vo])]; exact Runs.ok rfl
  rw [if_neg vo, if_pos (by simpa using vo)]
  refine rs (nms.2.2.2.2.2.2.2.1 pool.pid call.b q hq).2.2 fun d hd => ?_
  rw [hs.pid, eb] at hd
  obtain ⟨nx, dr⟩ := drafted_runs c q.val hq own hd call.ahead ha
  refine rs (alloc.vec.Vec.pop_spec Global call.ahead) ?_
  rintro ⟨_, v3⟩ ⟨rfl, hv3⟩
  dsimp only at hv3
  rw [← hv3] at nx
  simp only [uncurry_apply_pair, Option.bind_eq_bind, Option.bind_some]
  rw [Signer.pointsIn, bind_assoc, run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind dr fun df u _ hdf => ?_
  have tl : call.parts.val.length = 25 := by rw [← hc.count]; simpa [owned] using congrArg List.length hc.parts
  refine rs (vat call.parts q (by omega)) fun pt hpt => ?_
  have ept : m[q.val]!.2 = bytes pt.deref.val := by
    have := hc.count
    rw [deref_val, hpt, ← bang_owned _ _ (by omega), hc.parts, getElem!_pos m _ (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_map]
  simp only [Function.comp, Option.bind_some]
  rw [ept, ← y4, run_bind]
  refine Runs.bind (points_on c hd own hdf pr.root pt.deref s) ?_
  rintro (val | e) (e' | ⟨z, s'⟩) - hz <;> simp only [Res] at hz
  · obtain ⟨⟨z1, z2⟩, rfl, z3, z4⟩ := hz
    simp only [branch_ok, bind_tc_ok]
    refine rs (keep_spec c.words { call with ahead := v3 } bl hbl bll q.val val.residues.deref val.small.deref z (by rw [deref_val]; exact z1)
      (by rw [deref_val]; exact z2) z3 z4) ?_
    rintro call1 ⟨e1, e2⟩
    refine rs (hmat (by simpa using vo)) fun mat hm => ?_
    rw [state_pure]
    exact tail call1 w mat hm val.residues z z1 (by rw [z3, Group.blockDeal]; dsimp only; split <;> omega) ⟨by rw [e1], by rw [e1, eb]; exact nx, e2⟩
  · subst hz
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl

end An

end Refine.PingoHelped.Dealt
