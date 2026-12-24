import Refine.PingoHelped.Proof.Dealt.Steps.AnswerSums
import Refine.PingoHelped.Proof.Dealt.Steps.AnswerRespond
/-! # Answer on dealt masks -/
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

/-- What a reading took is the form of its value as bytes. -/
def Spells {β : Type} (p : P β) (f : β → Bytes) : Prop := ∀ s v s', (p s).run = some (.ok (v, s')) → s = f v ++ s'
theorem spells_num (g : ℕ → Prop) (e) : Spells (do let k ← num; need (g k) e; pure k) two := by
  intro s v s' h
  obtain ⟨k, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  rw [run_num] at h1; rw [run_need] at h2
  split at h1 <;> cases h1
  split at h2 <;> cases h2
  cases h
  have := le_number (s.take 2)
  rw [List.length_take, min_eq_left ‹_›] at this
  rw [two, this, List.take_append_drop]
theorem spells_many {β : Type} {p : P β} {f} (h : Spells p f) (n : ℕ) : Spells (many n p) (·.flatMap f) := by
  unfold many
  induction List.range n with
  | nil => intro s v s' e; cases e; rfl
  | cons a l ih =>
    intro s v s' e
    rw [List.mapM_cons] at e
    obtain ⟨x, s1, h1, e⟩ := bind_ok e
    obtain ⟨y, s2, h2, e⟩ := bind_ok e
    cases e
    rw [h _ _ _ h1, ih _ _ _ h2]; simp

theorem first_eq (f : Flow) (v : K × L) : (do pure ((← drawK f) * v.1, (← drawL f) * v.2) : Dr (K × L)) 64 =
    (drawK f 64).map fun a => ((a.1 * v.1, ofL (number (read f a.2 32)) * v.2), a.2 + 32) := by
  show (drawK f 64 >>= _) = _
  rcases drawK f 64 with _ | ⟨a, j⟩ <;> rfl

/-- The step after the tests on the call. -/
def tail (S : Signer) (O : Outside) (x : Pool) (tr : Bytes) (values : K × L) (b : ℕ) (y : Proved) (k : ℕ) (hash : Bytes) (o : List ℕ)
    (m : List (Bytes × Bytes)) : P (Bytes × Block) := do
  let f := viewOf y.ct (two k ++ hash ++ o.flatMap two) (m.map (·.1))
  let g ← ends ((do pure ((← drawK f) * values.1, (← drawL f) * values.2) : Dr (K × L)) 64)
  let r ← m.zipIdx.foldlM (turn S O x tr b y k o f) (g.1, [], g.2)
  let parts ← ends (S.toward (read f 0 64) r.2.1 r.1)
  let z ← ends (S.respond y (read f 0 64))
  pure (parts.flatMap (fun v => putK v.1 ++ putL v.2) ++ putBits (.replicate 1280 23) (List.ofFn fun i => (z i).val), .used)
theorem answer_eq (S : Signer) (O x tr v b y) : S.answer O x tr v b (.proved y) = (do
    let k ← S.attempt
    let hash ← take 48
    let o ← many 25 score'
    need (k = y.k ∧ hash = hashOf y.pick ∧ o[S.j]! = y.sent) .Refused
    let m ← (List.range 25).mapM fun q => if q = S.j then pure (y.proof, []) else S.dealt (S.blockDeal x.pid b q) S.proofLength
    done
    need (S.Passes x.passed.coins[b * S.size + k]! o) .Refused
    tail S O x tr v b y k hash o m) := rfl
end An
open An Refine.Pingo.An

set_option maxHeartbeats 800000 in
theorem answers : Answers := by
  intro _ hw key S O live p s req hk hm h
  have c : Ctx key S O live p.layout := ⟨hw, hk, hm, h.2.1⟩
  unfold Pool.answer
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, h.1]
  rcases hp : p.stage with _ | _ | _ | _ | _ | ⟨pool, ready⟩ | _ <;> dsimp only <;> try exact unready h (by simp [hp]) _ _
  obtain ⟨x, tr, linked, v, rfl, hs⟩ := h.ready hp
  refine block_frame h.1 h.2.1 hs req _ _ (fun e q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r hb hr h2 hn hl hu hq ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rcases u with _ | _ | _ | _ | mine | _ <;> rcases ey : x.blocks[b.val]! with _ | _ | _ | _ | y | _ <;> rw [ey] at hu <;>
    first | exact hu.elim | exact Runs.ok (Leaves.err hq) | skip
  replace ha := ha (by rw [ey]; nofun)
  have big := hw.max
  have rt := row_t c
  have nms := names' hw _ _ _ hk.group c.layout
  obtain ⟨l1, l2, l3, l4, -, l6⟩ := c.layout
  have h48 : pingo.names.HASH.val = 48 := by simp [pingo.names.HASH]
  have pj := hk.place.2.1
  rw [answer_eq, run_bind]
  refine (attempt_reads c hl).bind (fun k r4 _ s4 _ ⟨ek, hk4⟩ l4' e4 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst ek
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind]
  refine (array_reads l4' 48#usize).bind (fun hs6 r6 hash s6 _ q6 l6' e6 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind]
  have rd := scores_reads l6' key.group.val.d.row.t
  rw [rt.1] at rd
  refine rd.bind (fun sc r8 o s8 _ q8 l8 e8 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_slice_index]
  have al : b.val < q.ahead.val.length := by have := hq.2.2.2.2.2.2.2.2.2.2.1; scalar_tac
  refine rs (alloc.vec.Vec.index_mut_usize_spec q.ahead b al) ?_
  rintro ⟨ah, back⟩ ⟨hah, hback⟩
  simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut]
  generalize hz : back (alloc.vec.Vec.new _) = v7
  have xl : x.blocks.length = S.blocks := by simpa using hq.2.2.2.2.2.2.2.2.2.1
  have used : (x.spent b.val).blocks[b.val]! = .used := set_self (by omega) _
  have keep : ReadyIs S O tr { q with ahead := v7 } (x.spent b.val) := hq.clear used (alloc.vec.Vec.new _) v7 (by rw [← hz, hback]; simp)
  refine rs (Usize.add_spec (x := key.group.val.d.row.f) (y := 1#usize) (by simp; omega)) fun n13 _ => ?_
  have hu' := hu
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hu'
  have sl : sc.val.length = 25 := by rw [← q8.2.1, ← q8.1]; simp
  rw [run_bind, run_need]
  by_cases t1 : k = mine.k
  swap
  · rw [if_pos (by simpa using t1), if_neg fun t => t1 (UScalar.eq_of_val_eq (t.1.trans p2.symm))]; exact Runs.ok (Leaves.err keep)
  rw [if_neg (by simp [t1]), Nm.full_index, bind_tc_ok]
  refine Runs.step ?_; step as ⟨s3, hs3, _⟩
  have e3 : bytes s3.val = hashOf y.pick := by rw [hs3, hashOf, ← p3, h48]; simp [bytes, List.slice, List.map_take]
  have e2 : bytes hs6.to_slice.val = hash := by rw [to_slice_val, q6]
  generalize hs6.to_slice = s2 at e2 ⊢
  rw [show core.cmp.PartialEq.ne.trait_default _ s2 s3 = _ from
    ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq s2 s3), bind_tc_ok]
  by_cases t2 : hash = hashOf y.pick
  swap
  · rw [if_pos (by simpa using fun e : s2.val = s3.val => t2 (by rw [← e2, ← e3, e])), if_neg fun t => t2 t.2.1]; exact Runs.ok (Leaves.err keep)
  rw [if_neg (by simpa using bytes_injective (e2.trans (t2.trans e3.symm)))]
  refine rs (party_spec c) fun me hme => rs (vat sc me (by omega)) fun own hown => ?_
  have eo : o[S.j]! = own.val := by rw [← q8.1, ← hme, bang_nats _ _ (by omega), hown]
  by_cases t3 : own = mine.sent
  swap
  · rw [if_pos (by simpa using t3), if_neg fun t => t3 (UScalar.eq_of_val_eq (eo.symm.trans (t.2.2.trans p5.symm)))]; exact Runs.ok (Leaves.err keep)
  have ek : k.val = y.k := t1 ▸ p2
  rw [if_neg (by simp [t3]), if_pos ⟨ek, t2, by rw [eo, t3, p5]⟩, Option.bind_eq_bind, Option.bind_some]
  have sc' (r : dealt.session.Rooted) (hr : ReadyIs S O tr r (x.spent b.val)) : Scene S O r ready mine x tr b.val y :=
    ⟨hr.1, hs.2.1, hb, ek ▸ hk4, ⟨hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩, ⟨hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1⟩, hr.2.1, hu⟩
  dsimp only
  rw [run_bind]
  refine Runs.bind (read_proofs_runs c (sc' q hq) _ rfl rfl rfl l8) ?_
  rintro ⟨_ | e, call, r10⟩ (e' | ⟨m, s10⟩) - g <;> dsimp only at g
  swap
  · subst g
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err keep)
  obtain ⟨l10, g1, g2, g3, g4, g5⟩ := g
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine rs (done_spec l10) ?_
  rintro _ rfl
  rw [run_bind, run_done]
  by_cases emp : s10 = []
  swap
  · simp only [if_neg emp, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err keep)
  simp only [if_pos emp, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  have at1 : b.val * S.size + k.val < S.blocks * S.size := (Nat.add_lt_add_left hk4 _).trans_le (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hb)
  refine rs (Usize.mul_spec (x := b) (y := p.layout.attempts) (by rw [l2]; omega)) fun i3 h3 => ?_
  rw [l2] at h3
  refine rs (Usize.add_spec (x := i3) (y := k) (by omega)) fun i4 h4 => ?_
  obtain ⟨c1, -, -, -, c5, -⟩ := hq.2.1
  have cl : q.passed.coins.masked.val.length = S.blocks * S.size := by rw [← c5, ← c1]; simp
  refine rs (vat q.passed.coins.masked i4 (by omega)) fun coin hcoin => ?_
  have cs : call.scores = sc := by rw [g1]
  refine rs (nms.2.2.2.2.2.2.2.2.2.2 coin call.scores.deref (by simp [cs, sl])) fun win hwin => ?_
  rw [deref_val, cs, q8.1, show coin.val = x.passed.coins[b.val * S.size + k.val]! by
    rw [show x.passed.coins = _ from c1.symm, ← h3, ← h4, bang_nats _ _ (by omega), hcoin]] at hwin
  rw [run_bind, run_need]
  by_cases w : win = true
  swap
  · rw [if_neg w, if_neg (mt hwin.2 w)]; exact Runs.ok (Leaves.err keep)
  rw [if_pos w, if_pos (hwin.1 w), Option.bind_eq_bind, Option.bind_some]
  refine rs (Usize.add_spec (x := 4#usize) (y := pingo.names.HASH) (by simp; omega)) fun i6 h6 => ?_
  refine rs (Usize.mul_spec (x := 2#usize) (y := key.group.val.d.row.t) (by simp; omega)) fun i7 h7 => ?_
  have v8 : i6.val = 52 ∧ i7.val = 50 := ⟨by rw [h6, h48]; rfl, by rw [h7, rt.1]; rfl⟩
  refine rs (Usize.add_spec (x := i6) (y := i7) (by omega)) fun i8 h8 => ?_
  have sp : (bytes req.val).drop 2 = two k.val ++ hash ++ o.flatMap two ++ s8 := by
    rw [spells_num _ _ _ _ _ e4, ← List.take_append_drop (48#usize).val s4, ← (take_length e6).2.1, ← (take_length e6).2.2.1,
      spells_many (spells_num _ _) _ _ _ _ e8]; simp
  have hl' : (two k.val ++ hash ++ o.flatMap two).length = 100 := by
    rw [List.length_append, List.length_append, Nm.two_length, (take_length e6).1, Nm.flat_length _ 2 Nm.two_length, q8.2.1]; rfl
  have rl : 102 ≤ req.val.length := by have := congrArg List.length sp; rw [List.length_append, hl'] at this; simp at this; omega
  refine Runs.step ?_; step as ⟨s5, hs5, ls5⟩
  have e5 : bytes s5.val = two k.val ++ hash ++ o.flatMap two := by
    rw [hs5, List.slice, show i8.val - 2 = 100 by omega, bytes, List.map_take, List.map_drop, ← bytes, sp, List.take_left' hl']
  have sh5 : Short s5 := by show s5.val.length < _; rw [← bytes_length, e5, hl']; norm_num
  refine rs (hashes' hw mine.ct mine.ct s5 s5 k call.proofs.deref sh5 sh5 fun z hz => by
    rw [deref_val] at hz
    obtain ⟨u, hu, e⟩ := List.mem_map.1 (show bytes z.val ∈ m.map (·.1) by rw [← g2]; exact List.mem_map_of_mem hz)
    have := g5 u hu
    rw [e, bytes_length] at this
    exact this.trans (by norm_num)).2.2.2.2.2.1 ?_
  rintro ⟨vw, w0⟩ ⟨hvw, hw0⟩
  rw [deref_val, p1, e5, g2] at hvw hw0
  unfold tail
  generalize viewOf _ _ _ = f at hvw hw0 ⊢
  rcases ev : ready.values.val with ⟨d1, d2⟩
  obtain ⟨-, -, -, v1, v2⟩ := hs
  rw [ev] at v1 v2
  simp only [uncurry_apply_pair]
  rw [run_bind, run_ends, first_eq, Option.map_map, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (kdraw hw hw0) ?_
  rintro ⟨g0, w1⟩ ⟨γ, j⟩ - ⟨a1, a2⟩
  simp only [uncurry_apply_pair, Function.comp, Option.bind_some]
  refine rs (kmul hw a1 v1) fun first hf => rs (ldraw hw a2) ?_
  rintro ⟨b3, w2⟩ ⟨a3, a4⟩
  refine rs (ltimes hw a3 v2) fun b5 hb5 => ?_
  rw [run_bind, ek]
  refine Runs.bind (add_proofs_runs c (sc' _ keep) (call := { call with delta := ⟨(first, b5)⟩ }) (o := o) (m := m) (f := f)
    (a := ((γ * v.1, ofL (number (read f j 32)) * v.2), [], j + 32))
    ⟨by rw [g1]; exact ⟨rfl, q8.1, q8.2.1, g2, g3, g4⟩, ?_, ⟨hf, hb5⟩, by rw [g1]; exact .nil, le_rfl, a4⟩ s10) ?_
  · rw [g1]
    have := ha ah (by rw [hah]; simp)
    show AheadAt S O x.pid b.val 0 (core.slice.Slice.reverse ah.slice).val
    rw [show (core.slice.Slice.reverse ah.slice).val = ah.val.reverse by simp [core.slice.Slice.reverse]; rfl]
    split at this
    · exact .inr (by simpa using this)
    · exact .inl (by simpa using this)
  rintro ⟨_ | e, call1, _⟩ (e' | ⟨a, s11⟩) - g <;> dsimp only at g
  swap
  · subst g
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err keep)
  obtain ⟨rfl, -, -, f3, f4, f5, -⟩ := g
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc, ← hvw]
  refine Runs.bind (toward_runs c vw call1 _ _ f4 f3 f5) fun parts pv _ ⟨b1, b2⟩ => ?_
  have pl : parts.val.len.val = pv.length := by simpa using b1.length_eq
  have tw : dealt.session.TOWARD ⦃ r => r.val = 62 ⦄ := by
    have : fp.EXT_BYTES.val = 30 := by simp [fp.EXT_BYTES]
    have : gf.BYTES.val = 32 := by simp [gf.BYTES]
    unfold dealt.session.TOWARD; step as ⟨r, hr⟩; omega
  refine rs tw fun i10 h10 => rs (Usize.mul_spec (x := i10) (y := parts.val.len) (by rw [h10]; omega)) fun i11 h11 => ?_
  rw [h10] at h11
  have rsp : pingo.names.RESPONSE ⦃ r => r.val = 3680 ⦄ := by unfold pingo.names.RESPONSE; step*
  refine rs rsp fun i12 h12 => rs (Usize.add_spec (x := i11) (y := i12) (by omega)) fun i13 _ => ?_
  refine rs (encode_loop hw _ parts pv b1 pl (by omega) _ rfl) fun out1 ⟨o1, o2⟩ => ?_
  simp only [Function.comp, Option.bind_some]
  rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (respond_runs c mine y p3 p11 vw out1 (by omega)) fun out2 z _ o3 => ?_
  refine rs (forget_spec c keep b hb used) fun q2 hq2 => Runs.ok ⟨out2, q2, rfl, by rw [o3, o1], ?_⟩
  dsimp only
  rw [if_pos rfl]
  exact hq2

end Refine.PingoHelped.Dealt
