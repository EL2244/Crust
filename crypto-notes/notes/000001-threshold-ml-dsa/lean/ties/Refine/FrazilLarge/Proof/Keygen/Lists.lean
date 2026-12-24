import Refine.FrazilLarge.Proof.Keygen.Tests
/-! # The lists 2 to 4, and the share -/
noncomputable section
namespace Refine.FrazilLarge.Generation.Small
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open Script (branch_ok branch_err residual_err Shows)
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open frazil_large.keygen (Keygen Host First Stage)
open large_engine.base (Ring Data Planes)
open large_engine.points (Terms)
open large_engine.program (Program Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used matrixOf read Gives AllRed)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.FrazilLarge.Calls
open Refine.LargeEngine.Build (idx sidx umax)
open Refine.LargeEngine.Proof.Gauss (vget vput)
open Refine.FrazilLarge.Proof.Dealer (holds_digest)

theorem sizes_late {p : Profile} {y : Kept} (h : Sizes p True y) : sizes y.stored = (8, if p.absent then 704 else 2816) ∧ sizes y.gamma = (8, 128) ∧
    sizes y.seed = (8, 32) ∧ sizes y.key = (1, 2816) ∧ sizes y.turns = (1, 1280) := by
  simp only [Sizes, List.map_cons, List.map_nil, List.cons.injEq, if_true] at h
  exact ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1⟩
theorem shaped_of {Self ty ρ} {x : Planes Self (UScalar ty)} {a n : ℕ} (h : Holds ρ x (seen ρ x)) (e : sizes (seen ρ x) = (a, n)) : Shaped ρ x a n :=
  ⟨h, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

/-- A loop that sets one item after the other. -/
theorem fill_loop_vec {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (b : Usize) (x : alloc.vec.Vec T) (hb : b.val ≤ x.val.length)
    (hs : ∀ (i : Usize) it it' (y : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → y.val.length = x.val.length →
      body (it, y) ⦃ r => ∃ v, r = .cont (it', y.set i v) ∧ P i.val v ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) :
    loop body (⟨0#usize, b⟩, x) ⦃ r => r.val.length = x.val.length ∧ ∀ j < b.val, P j r.val[j]! ⦄ := by
  refine index_loop _ (fun k y => y.val.length = x.val.length ∧ ∀ j < k, P j y.val[j]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' y hi e h1) ?_
    rintro _ ⟨v, rfl, hv⟩
    refine ⟨_, rfl, by simpa using h1, fun j hj => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, Gauss.bang_set v (by omega)]
    split <;> rename_i c
    · exact c ▸ hv
    · exact h2 j (by omega)
  · rintro it it' y e h
    rw [hd it it' y e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable [W : Fact Words64]
theorem taken_eq (K : Keygen) (k : Keys) (i : Usize) (b : Slice U8) (hp : Listed K.profile) (hk : LargeEngine.Fit k)
    (ho : Owns K.profile i.val K.own.val) : ∃ v r, keygen.parts K.profile i = ok v ∧ v.val = partsOf K.profile i.val ∧
      large_engine.list.take k K.view (v.deref, K.own.deref) b 0#u64 = ok r ∧
      Matches (fun a b => AreData a.val b) r (listTaken k (bytes K.view.val) (partsOf K.profile i.val) (ownOf K) (bytes b.val)) := by
  obtain ⟨own, light⟩ := own_facts hp ho
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (parts_spec _ hp i)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (list.take_spec k K.view v.deref K.own.deref _ (by simpa using own) b 0#u64 hk light
    (by simpa [hv] using partsOk hp i.val))
  exact ⟨v, r, ev, hv, er, by simpa [hv] using hr⟩

theorem listed_step (K : Keygen) (k : Keys) (b : Slice U8) (hK : FitHolder K) (on : On K k) (y : keygen.Kept) (hy : K.kept = some y) (fresh : Digest)
    (i : Usize) (st : K.stage = .Listed i) (lt : i.val < 4) : let (p, ν) := (K.profile, bytes K.view.val); let call := Keygen.step K k b fresh
    After call K (listTaken k ν (partsOf p i.val) (ownOf K) (bytes b.val)) fun shown =>
    let ρ := if i.val = 2 then bytes K.rho.val else seedOf (partNo shown 0)
    let own := if i.val = 2 then [some (.Bit, (kept y).seed)] else publicPoints p k.me.val (kept y) ρ
    After call K (test (if i.val = 2 then Judged (nats K.shown.val) shown else (expandA ml65 real used ρ).isSome) .Test) fun _ =>
    Sends call (listSent k (named ν (i.val + 1) shown) own) fun K' =>
      K' = { K with stage := .Listed (word (i.val + 1)), view := K'.view, own := K'.own, rho := K'.rho } ∧
      bytes K'.view.val = named ν (i.val + 1) shown ∧ AreData K'.own.val own ∧ bytes K'.rho.val = ρ := by
  obtain ⟨⟨hp, caps⟩, stage⟩ := hK
  rw [st] at stage
  obtain ⟨lo, -, has, owns⟩ := stage
  have sz := hp.sizes
  have big := umax
  obtain ⟨x, hx, fit, late⟩ := has
  obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
  obtain ⟨-, -, s3, s4, -⟩ := sizes_late late
  obtain ⟨v, r, ev, -, er, hr⟩ := taken_eq K k i b hp on.1 owns
  obtain ⟨s, e1, e2, -⟩ := half_eq fresh (Array.repeat 32#usize 0#u8)
  have start : Keygen.next { K with stage := .Ended } k K.stage b fresh = Keygen.next { K with stage := .Ended } k (.Listed i) b fresh := by rw [st]
  conv at start => rhs; simp only [Keygen.next, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
    Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair, e1, e2, if_pos (show i < 4#usize from lt), ev, er]
  dsimp only
  generalize ex : listTaken _ _ _ _ _ = z at hr
  rcases r with slots | e <;> rcases z with e' | shown <;> try exact hr.elim
  swap
  · obtain rfl : e = e' := hr
    exact fails_of on (by simp only [start, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  have shape := on.2.2 ▸ taken_shape ex
  have hs : AreData slots.deref.val shown := deref_val slots ▸ hr
  have next : i + 1#usize = ok (word (i.val + 1)) := Build.add_eq i 1#usize (by simp; omega)
  have wv : (word (i.val + 1)).val = i.val + 1 := word_val (by omega)
  have last (K' : Keygen) (own) (e : K' = { K with stage := .Ended, own := K'.own, rho := K'.rho }) (ho : AreData K'.own.val own)
      (so : Shape 1 own (partsOf K.profile (i.val + 1))) {c : Keygen → Prop}
      (hc : ∀ a : Digest, bytes a.val = named (bytes K.view.val) (i.val + 1) shown → c { K' with stage := .Listed (word (i.val + 1)), view := a }) :
      Sends (do let a ← keygen.after K'.view (word (i.val + 1)) slots.deref
                let v ← large_engine.list.send k a K'.own.deref 0#u64
                ok (.Ok v, { K' with stage := .Listed (word (i.val + 1)), view := a })) (listSent k (named (bytes K.view.val) (i.val + 1) shown) own) c := by
    refine spec_bind (after_spec _ _ _ hs (shape.light hp (by omega))) fun a ha => ?_
    rw [wv, show K'.view = K.view by rw [e]] at ha
    refine spec_bind (list.send_spec k a _ own (by simpa using ho) _ on.1 (so.light hp (by omega))) fun v hv =>
      (spec_ok _).2 ⟨⟨v, rfl, ha ▸ hv⟩, ⟨?_, ?_⟩, hc a ha⟩ <;> rw [e]
    · exact ⟨hp, caps⟩
    · exact ⟨by omega, by omega, ⟨x, hx, fit, late⟩, wv.symm ▸ owns_iff.2 ⟨own, ho, so⟩⟩
  simp only [branch_ok, bind_tc_ok] at start
  simp only [After]
  by_cases two : i.val = 2
  · obtain rfl : i = 2#usize := UScalar.eq_of_val_eq two
    obtain ⟨o, eo, ej⟩ := judge_spec { K with stage := .Ended } slots.deref hp caps hx hs shape
    simp only [if_pos two, if_true, ej, bind_tc_ok, uncurry_apply_pair] at start ⊢
    by_cases good : Judged (nats K.shown.val) shown
    · rw [test_pos good]
      refine sends_of on ?_
      simp only [start, if_pos good, branch_ok, next, bind_tc_ok]
      have ho : AreData o.val [some (.Bit, (kept x).seed)] := eo ▸ .cons fit.2.2.2.2.2.2.1 .nil
      exact last { K with stage := .Ended, own := o } _ rfl ho (shape_three.2 ⟨_, rfl, s3⟩) fun a ha => ⟨rfl, ha, ho, rfl⟩
    · rw [test_neg good]
      exact fails_of on (by simp only [start, if_neg good, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  · obtain rfl : i = 3#usize := UScalar.eq_of_val_eq (by simp; omega)
    obtain ⟨⟨r, K'⟩, ej, h1, h2⟩ := spec_imp_exists (public_key_spec { K with stage := .Ended } k.me slots.deref hp (on.2.2 ▸ on.1.me) hx
      (shaped_of fit.2.2.2.2.2.2.2.1 s4) hs shape)
    simp only [if_neg two, if_neg (show ¬ 3#usize = 2#usize by decide), Keys.impl.me, ej, bind_tc_ok, uncurry_apply_pair] at start ⊢
    split at h2 <;> rename_i good
    · obtain ⟨rfl, e, ho⟩ := h2
      rw [test_pos good]
      refine sends_of on ?_
      simp only [start, branch_ok, next, bind_tc_ok]
      have := long_le hp
      exact last K' _ e ho (.cons ⟨_, rfl, Prod.ext rfl (word_val (n := upTo 1536 K.profile.terms.slots.val) (by omega)).symm⟩ .nil) fun a ha => ⟨by rw [e], ha, ho, h1⟩
    · obtain ⟨rfl, e⟩ := h2
      rw [test_neg good]
      exact fails_of on (by simp only [start, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, e⟩)

omit W in
theorem ring_spec (x : Planes large_engine.base.Wide U64) (ring : Planes large_engine.base.Small U32) {n : ℕ} (hx : Shaped .Wide x 8 n)
    (hr : Holds .Small ring (.zero 8 n)) : keygen.Keygen.finish_loop ⟨0#usize, ring.data.len⟩ x.data ring.count ring.data ⦃ v =>
      (∀ z ∈ v.val, z.val < 2 ^ 17) ∧ Holds .Small ({ ring with data := v } : Planes large_engine.base.Small U32)
        { seen .Wide x with val := fun c i => low .Small 17 ((seen .Wide x).val c i - if c = 0 then 4 else 0) } ⦄ := by
  obtain ⟨r1, r2, r3⟩ := zero_length (by simp) hr
  have lx := hx.length_of_ne (by simp)
  unfold keygen.Keygen.finish_loop
  refine spec_mono (fill_loop_vec _ (fun j (v : U32) => v.val = low .Small 17 ((x.data.val[j]!).val - if j < n then 4 else 0)) _ ring.data
    (by simp) ?_ ?_) fun v ⟨lv, hv⟩ => ?_
  · intro j it it' v hj n' lv
    have hj : j.val < 8 * n := by simpa [r3] using hj
    simp only [keygen.Keygen.finish_loop.body, n', bind_tc_ok, uncurry_apply_pair, lift, vget x.data j (by omega), vput v j (by omega)]
    refine spec_bind (U32.mul_spec (by have := UScalar.cast_fromBool_bound_eq .U32 (j < ring.count); scalar_tac)) fun a ea => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have lt : x.data.val[j.val]!.val < 2 ^ 64 := UScalar.hBounds _
    have ea : a.val = if j.val < n then 4 else 0 := by
      rw [ea, ← r2]; by_cases c : j.val < ring.count.val <;> simp [c]
    rw [UScalar.val_and, show (131071#u32).val = 2 ^ 17 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size32, UScalar.cast_val_eq, low, LargeEngine.size, ea,
      UScalarTy.numBits]
    split <;> omega
  · intro it it' v n'
    simp only [keygen.Keygen.finish_loop.body, n', bind_tc_ok, uncurry_apply_pair]
  rw [alloc.vec.Vec.len_val, show ring.data.length = 8 * n from r3] at hv
  have small (j : ℕ) (hj : j < 8 * n) : v.val[j]!.val < 2 ^ 17 := hv j hj ▸ Nat.mod_lt _ (by omega)
  refine ⟨fun z hz => ?_, holds_words (by simp) (r1.trans hx.planes.symm) (r2.trans hx.count.symm) hx.holds.caps
    (by rw [lv, r3, ← hx.planes, ← hx.count]; rfl) (fun j hj => UScalar.hBounds _) fun c hc i hi => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    exact bang hj ▸ small j (by omega)
  · simp only [seen_planes, seen_count, hx.planes, hx.count] at hc hi ⊢
    rw [hv _ (index_lt hc hi), hx.word (by simp) c hi, Int.cast_natCast]
    congr 3
    rcases Nat.eq_zero_or_pos c with rfl | k
    · simp [hi]
    · rw [if_neg (by nlinarith), if_neg (by omega)]

omit W in
theorem lists : Lists := by
  intro W K k b hK on y hy
  have := Fact.mk W
  refine ⟨fun fresh i st lt => listed_step K k b hK on y hy fresh i st lt, fun stored fresh st serves => ?_⟩
  obtain ⟨⟨hp, caps⟩, stage⟩ := hK
  rw [st] at stage
  obtain ⟨-, -, ⟨x, hx, fit, late⟩, owns⟩ := stage
  obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
  obtain ⟨s1, s2, -, -, s5⟩ := sizes_late late
  obtain ⟨v, r, ev, -, er, hr⟩ := taken_eq K k 4#usize b hp on.1 owns
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (stored_spec k on.1)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (same_spec z.val.deref K.keys.val.deref)
  obtain rfl : c = true := hc.2 (by simpa using bytes_injective (hz.trans on.2.1))
  unfold Keygen.finish
  simp only [show K.kept = some x from hx, core.option.Option.take, bind_tc_ok, uncurry_apply_pair, if_true, ez, ec, ev, er,
    show Keygen.waits_for_end { K with kept := none } = ok true by simp [Keygen.waits_for_end, st],
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Keys.impl.name]
  rw [show (4#usize).val = 4 from rfl] at hr
  generalize ex : listTaken _ _ _ _ _ = w at hr ⊢
  rcases r with slots | e <;> rcases w with e' | shown <;> try exact hr.elim
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 hr
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (group_spec _ hp k.«name» K.view K.rho slots.deref (deref_val slots ▸ hr) (on.2.2 ▸ taken_shape ex)) fun r1 h1 => ?_
  change _ ⦃ r => Matches _ r (groupOf _ _ _ _ shown >>= _) ⦄
  generalize groupOf _ _ _ _ _ = w at h1
  rcases r1 with g | e <;> rcases w with e' | g' <;> try exact h1.elim
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 h1
  obtain ⟨rfl, good, g1, g2⟩ := h1
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (holds_digest stored g.tr) fun c hc => ?_
  have hc : c = true ↔ g.tr ∈ stored.val := hc.trans (List.mem_map_of_injective (f := fun a : Digest => bytes a.val) fun _ _ => Pairs.array_inj)
  change _ ⦃ r => Matches _ r (test _ _ >>= _) ⦄
  split <;> rename_i used
  · rw [test_neg (not_not.2 (hc.1 used))]
    exact (spec_ok _).2 rfl
  rw [test_pos (mt hc.2 used)]
  have st := shaped_of fit.2.1 s1
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ 8#usize x.stored.count (by simp) (st.count ▸ st.caps.2)) fun ring hr => ?_
  refine spec_bind (ring_spec x.stored ring st (st.count ▸ hr)) fun u ⟨u1, u2⟩ => ?_
  simp only [LargeEngine.Calls.Planes.clone_eq _ _ core.clone.CloneU64 fun _ => rfl, LargeEngine.Calls.Planes.clone_eq _ _ core.clone.CloneU32 fun _ => rfl,
    bind_tc_ok]
  have vec : FitVectors g.profile ⟨{ ring with data := u }, x.gamma, x.turns⟩ :=
    ⟨⟨g1 ▸ shaped_of_eq u2 st.planes st.count, u1⟩, shaped_of fit.2.2.1 s2, shaped_of fit.2.2.2.2.2.2.2.2 s5⟩
  refine spec_bind (Share.new_spec g k _ fresh good on.1 vec) fun sh hs => (spec_ok _).2 ?_
  obtain ⟨n1, n2, n3, n4, n5⟩ := hs
  refine ⟨⟨n1, n2, rfl, n4, n3 ▸ n5⟩, n3 ▸ ⟨u2, fit.2.2.1, fit.2.2.2.2.2.2.2.2⟩, ⟨n1 ▸ good, ?_, n1 ▸ n3 ▸ vec⟩, ?_, by rw [n1, g2], n2.symm, n4⟩
  · rw [n1, n2, g1, ← on.2.2]; exact on.1.me
  · rw [n1, g1]; exact serves

end Refine.FrazilLarge.Generation.Small
