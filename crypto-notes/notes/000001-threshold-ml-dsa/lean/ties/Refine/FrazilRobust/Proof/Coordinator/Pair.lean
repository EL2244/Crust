import Refine.FrazilRobust.Proof.Coordinator.Feud
import Refine.FrazilRobust.Proof.Coordinator.Lanes
import Refine.SeedEngine.Proof.Plan.Decode
/-! # The ends of a pair whose sketches differ -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open Refine.SeedEngineFirm (Signs entryIn openedBy IsOpened)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

theorem claim_spec (h : St g t B R a β C O E) (j : Usize) (on : Digest) (v : Slice U8) (hv : v.val.length < 2 ^ 60) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8)))
    (hj : j.val < got.val.length) : coordinator.after.Coordinator.claim C j on v got ⦃ o =>
      (o.isSome ↔ ∃ σ ∈ (gotIn got.val)[j.val]?.join, Signs B .Sketch j.val (bytes on.val) (bytes v.val) σ) ∧
      ∀ s ∈ o, entryIn s = ⟨j.val, bytes v.val, (gotIn got.val).at j.val⟩ ∧ s.signature.val.length = 4627 ⦄ := by
  unfold coordinator.after.Coordinator.claim Got.at
  step as ⟨o, ho⟩
  rw [gotIn_at _ _ hj, ← ho]
  rcases o with _ | x
  · simp
  step with ((SeedEngineFirm.Proof.rosters_holds h.ground.words).2.2 _ _ h.board).2.2 .Sketch j on v x.deref hv as ⟨b, hb⟩
  rw [deref_val] at hb
  split
  · have k := hb.1 ‹_›
    step as ⟨u, hu⟩
    rw [vec_clone, bind_tc_ok, spec_ok]
    exact ⟨by simpa using k, by simpa [entryIn, hu] using SeedEngineFirm.Proof.signs_length k⟩
  · simpa using mt hb.2 ‹_›
omit X in
theorem ask_spec (W : Words64) (x : story.Quarrel) (j l ring n : Usize) : coordinator.after.request x (j, l) ring n ⦃ v =>
    bytes v.val = le 1 j.val ++ le 1 l.val ++ le 1 ring.val ++ (feud x).input ++ le 2 n.val ⦄ := by
  unfold coordinator.after.request
  have M := usize_max W
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
  generalize hv : alloc.slice.Slice.into_vec _ = v
  replace hv : v.val = [UScalar.cast .U8 j, UScalar.cast .U8 l, UScalar.cast .U8 ring] := by simp [← hv, alloc.slice.Slice.into_vec]
  have l0 : v.val.length = 3 := by rw [hv]; rfl
  step as ⟨v1, h1⟩
  have l1 : v1.val.length = 67 := by simp [h1, l0]
  step as ⟨v2, h2⟩
  have l2 : v2.val.length = 68 := by simp [h2, l1]
  step as ⟨v3, h3⟩
  have l3 : v3.val.length = 132 := by simp [h3, l2]
  step as ⟨v4, h4⟩
  simp only [h4, h3, h2, h1, hv, bytes_append, to_slice_val, u16_to_le, SeedEngineFirm.Proof.low_two, Feud.input, feud, ← low_byte]
  simp
theorem signs_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (hr : IsCourse r c) (x : story.Quarrel) (j l ring : Usize)
    (s : Array (alloc.vec.Vec U8) 2#usize) {u v} (e : owned s.val = [u, v]) (fit : FitWork g t O.asked False (.signs c (feud x) j.val l.val ring.val u v))
    (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    coordinator.after.Coordinator.signed C r (x, (j, l), ring) s got ⦃
      Gave g t B R (O.signedBy g B c (feud x) j.val l.val ring.val u v (gotIn got.val)) ⦄ := by
  obtain rfl := h.group
  obtain ⟨hc, hx, jl, ln, r2, lu, lv, -⟩ := fit
  have G := h.ground; have S := G.sizes; have W := G.words
  have lg : got.val.length = C.group.profile.n.val := by simpa using hg.1
  unfold coordinator.after.Coordinator.signed Office.signedBy
  simp only [uncurry_apply_pair]
  refine on_bind G hr hc x hx j l ring r2 fun n on hon n12 => ?_
  rw [← hon]
  obtain ⟨s0, s1, es⟩ := List.length_eq_two.1 s.property
  obtain ⟨rfl, rfl⟩ : bytes s0.val = u ∧ bytes s1.val = v := by simpa [es, owned] using e
  rw [bytes_length] at lu lv
  step as ⟨y0, e0⟩
  obtain rfl : s0 = y0 := by simp [e0, es]
  step with claim_spec h j on s0.deref (by rw [deref_val]; omega) got (by omega) as ⟨o0, a0, b0⟩
  step as ⟨y1, e1⟩
  obtain rfl : s1 = y1 := by simp [e1, es]
  step with claim_spec h l on s1.deref (by rw [deref_val]; omega) got (by omega) as ⟨o1, a1, b1⟩
  rw [deref_val] at a0 b0 a1 b1
  simp only [Std.lift, bind_tc_ok]
  step with flag_spec _ j (by omega) as ⟨f0, g0⟩
  step with flag_spec _ l (by omega) as ⟨f1, g1⟩
  have out (k : ¬ (o0.isSome ∧ o1.isSome)) := dismiss_spec h (by omega) hr.ends hc.1.cut_lt ⟨0#u32, f0 ||| f1⟩ rfl (any_lt.2 ⟨Nat.two_pow_pos _, by
    have := Nat.pow_lt_pow_right (a := 2) one_lt_two ln; have := Nat.pow_lt_pow_right (a := 2) one_lt_two (jl.trans ln)
    have := Nat.two_pow_pos C.group.profile.n.val
    exact (UScalar.val_or f0 f1).trans_lt (or_lt_iff.2 ⟨by rw [g0]; split <;> omega, by rw [g1]; split <;> omega⟩)⟩)
  simp only [← a0, ← a1, List.filter_cons, List.filter_nil]
  rcases o0 with _ | p0
  · convert out (by simp) using 2
    cases o1 <;> simp [blamed, g0, g1, setOf]
  rcases o1 with _ | p1
  · convert out (by simp) using 2
    simp [blamed, g0, g1, setOf]
  obtain ⟨c0, d0⟩ := b0 _ rfl
  obtain ⟨c1, d1⟩ := b1 _ rfl
  have v0 : p0.values.val.length ≤ 37 := by rwa [← bytes_length, show bytes p0.values.val = _ from congrArg (·.values) c0, bytes_length]
  have v1 : p1.values.val.length ≤ 37 := by rwa [← bytes_length, show bytes p1.values.val = _ from congrArg (·.values) c1, bytes_length]
  have put (p : seed_engine.firm.spot.Signed) (out : alloc.vec.Vec U8) (k : p.values.val.length ≤ 37) (k' : p.signature.val.length = 4627) (ko : out.val.length < 2 ^ 58) :=
    ((SeedEngineFirm.Proof.signedLists_holds W).1 out (Array.make 1#usize [p]).to_slice ko (by simp [SeedEngineFirm.Brief]; omega)).1 p (by simp)
  rw [if_pos (by simp)]
  dsimp only
  step with ask_spec W as ⟨q0, k0⟩
  have l0 : q0.val.length = 134 := by rw [← bytes_length, k0]; simp [Feud.input, feud]
  step with put p0 q0 v0 d0 (by omega) as ⟨q1, k1⟩
  have l1 : q1.val.length = 134 + (entryIn p0).bytes.length := by rw [← bytes_length, k1, List.length_append, bytes_length, l0]
  have n0 : (entryIn p0).bytes.length ≤ 4665 := by simp [entryIn, SeedEngineFirm.Entry.bytes]; omega
  have n1 : (entryIn p1).bytes.length ≤ 4665 := by simp [entryIn, SeedEngineFirm.Entry.bytes]; omega
  step with put p1 q1 v1 d1 (by omega) as ⟨q2, k2⟩
  have l2 : (bytes q2.val).length < 2 ^ 16 := by rw [k2, List.length_append, bytes_length]; omega
  refine spec_bind G.all_spec fun all hall => ?_
  rw [vec_clone, bind_tc_ok]
  have eu := unnamed_val h hall
  have k := send_spec (w := .pair c (feud x) ring.val [entryIn p0, entryIn p1] (bytes q2.val)) h (by omega)
    (.After r (.Pair x ring (alloc.slice.Slice.into_vec (Array.make 2#usize [p0, p1]).to_slice) q2)) (all &&& ~~~C.named) letter.PAIR
    (Array.make 1#usize [q2]).to_slice ⟨hr, by simp [alloc.slice.Slice.into_vec]⟩
    ⟨hc, hx, r2, l2, nofun, _, _, rfl, by rw [c0, c1]; exact jl, by rw [c1]; exact ln, by omega⟩ (eu ▸ unnamed_lt ..)
    (by rw [lanes_kind.2.2.2.2]; simp [Answered]) ⟨.inl (by simp [owned]), by simp [owned] at l2 ⊢; omega⟩
  rw [lanes_kind.2.2.2.2, eu, show owned (Array.make 1#usize [q2]).to_slice.val = [bytes q2.val] by simp [owned], k2, k1, k0, c0, c1] at k
  simpa using k
theorem pointed_spec (W : Words64) (o : Option (alloc.vec.Vec U8)) (ring : ℕ) : coordinator.after.pointed o (sketchRing ring) ⦃ b =>
    (b = true ↔ ∃ a ∈ o.map (bytes ·.val), 32 ≤ a.length ∧ (Batch.decode (sketchRing ring) 1 (a.drop 32)).isSome) ⦄ := by
  unfold coordinator.after.pointed
  rcases o with _ | x
  · simp
  dsimp only
  split
  swap
  · simp; scalar_tac
  step as ⟨s, hs, _⟩
  step with SeedEngine.Batch.Proof.decode_spec W 2 (sketchRing ring) 1#usize s (by
    unfold sketchRing; split <;> simp [Batch.RingOk, Batch.PlainRing, Batch.WideRing]) (by simp) as ⟨y, hy⟩
  rw [hs, bytes_drop] at hy
  have : 32 ≤ x.val.length := by scalar_tac
  rcases SeedEngine.Proof.Take.cases hy with ⟨rfl, e⟩ | ⟨s, _, rfl, e, _⟩ <;> simp_all [core.result.Result.is_ok]
theorem pointing_spec (W : Words64) {n U} (hU : U < 2 ^ n) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (lg : got.val.length = n) (all : Slice Usize) (hall : nats all.val = rising U)
    (ring : ℕ) (F : ℕ → Prop) [DecidablePred F]
    (hF : ∀ j, F j ↔ ∃ a ∈ (gotIn got.val)[j]?.join, 32 ≤ a.length ∧ (Batch.decode (sketchRing ring) 1 (a.drop 32)).isSome) :
    coordinator.after.gather got all (sketchRing ring) ⦃ l V b => owned l.val = ((rising U).filter (F ·)).map (gotIn got.val).at ∧
      V.val = those (rising U) F ∧ blamed b = (gotIn got.val).blame (rising U) (¬ F ·) ⦄ := by
  unfold coordinator.after.gather coordinator.after.gather_loop
  have M := usize_max W; have l32 := rising_le U
  step with default_spec as ⟨b, hb⟩
  refine over_loop (rising U) _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × U32 × Blame) => owned x.1.val = (k.filter (F ·)).map (gotIn got.val).at ∧
    x.2.1.val = those k F ∧ blamed x.2.2 = (gotIn got.val).blame k (¬ F ·)) _ _ _ (by simp [← hall]) ⟨rfl, rfl, hb⟩ ?_ ?_
  · rintro i it it' ⟨l, V, b⟩ hi e ⟨k1, k2, k3⟩
    dsimp only at k1 k2 k3
    have li : i.val < all.val.length := by rwa [← hall, nats_length] at hi
    have ll : l.val.length ≤ 32 := by
      rw [show l.val.length = _ by simpa [owned] using congrArg List.length k1]
      exact (List.length_filter_le ..).trans ((List.length_take_le' ..).trans l32)
    obtain ⟨_, e1, jn, j32, m⟩ := member_at hall hU i.val li
    simp only [coordinator.after.gather_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    rw [← hj] at e1 jn j32 m
    rw [← e1]
    step as ⟨o, ho⟩
    step with pointed_spec W as ⟨y, hy⟩
    rw [ho, ← gotIn_at _ _ (by omega), ← hF] at hy
    split
    · have k := hy.1 ‹_›
      step as ⟨j2, hj2⟩
      obtain rfl : j2 = j := hj2.trans hj.symm
      step with bit_spec _ j32 as ⟨f, hf⟩
      simp only [Std.lift, bind_tc_ok]
      step as ⟨j3, hj3⟩
      obtain rfl : j3 = j2 := hj3.trans hj.symm
      step with bytes_spec got.deref j3 (by rw [deref_val]; omega) as ⟨s, hs⟩
      step as ⟨v, hv⟩
      step as ⟨l1, hl1⟩
      exact ⟨_, rfl, by simp [hl1, owned, List.filter_append, k, hv, hs, deref_val, ← k1], by simp [those_concat, k, k2, hf], by
        rw [blame_concat', if_neg (not_not.2 k), k3]⟩
    · have k := mt hy.2 ‹_›
      step as ⟨j2, hj2⟩
      step as ⟨j3, hj3⟩
      obtain ⟨rfl, rfl⟩ : j2 = j ∧ j3 = j := ⟨hj2.trans hj.symm, hj3.trans hj.symm⟩
      step as ⟨o3, ho3⟩
      step with fault_spec _ _ _ j32 as ⟨b2, hb2⟩
      exact ⟨_, rfl, by simp [List.filter_append, k, k1], by simp [those_concat, k, k2], by
        rw [hb2, blame_concat', if_pos k, k3, ho3, ← is_some_got]; rfl⟩
  · rintro it it' ⟨l, V, b⟩ e k
    simp only [coordinator.after.gather_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
omit X in
/-- The call for a certificate on a false sketch. -/
def filing (g : Group) (c : Course) (x : Feud) (j l ring : ℕ) (request : Bytes) (e : SeedEngineFirm.Entry) : Exhibit :=
  exhibitOf (le 1 2 ++ request) (le 1 2 ++ joinUp [prefaceOf c.tale c.picks c.mu c.coin c.digests x ring,
    [2] ++ le 4 (2 ^ j ||| 2 ^ l) ++ (Office.signedOn g c x j l ring).1 ++ e.bytes]) .Point (Office.signedOn g c x j l ring).1 [.K, sketchRing ring]
theorem filing_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel) (hx : FitFeud c (feud x))
    (j l ring : Usize) (hj : j.val < 32) (hl : l.val < 32) (r2 : ring.val < 2) (p : seed_engine.firm.spot.Signed) (hp : (entryIn p).bytes.length < 2 ^ 16) (b : Slice U8)
    (hb : b.val.length < 2 ^ 16) : coordinator.after.Coordinator.exhibit C (r, x) ((j, l), ring) p b ⦃ C' =>
      St g t B R (a + 1) β C' { O with docket := O.docket ++ [filing g c (feud x) j.val l.val ring.val (bytes b.val) (entryIn p)] } E ⦄ := by
  obtain rfl := h.group
  have G := h.ground; have S := G.sizes; have W := G.words; have M := G.max
  unfold coordinator.after.Coordinator.exhibit filing
  simp only [uncurry_apply_pair]
  refine on_bind G hr hc x hx j l ring r2 fun n on hon n12 => ?_
  rw [← hon]
  step with bit_spec j hj as ⟨f0, g0⟩
  step with bit_spec l hl as ⟨f1, g1⟩
  simp only [Std.lift, bind_tc_ok]
  step with (SeedEngineFirm.Proof.sketches_holds W t .K G.terms.1 (by omega) (.inl (by simp [Batch.PlainRing])) nofun).2.1 (f0 ||| f1) on p
    (Std.Array.empty _).to_slice (by rw [empty_val]; simp [SeedEngineFirm.Brief, entryIn, SeedEngineFirm.Entry.bytes] at hp ⊢; omega) as ⟨tail, ht⟩
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice _) r.digests () = ok r.digests.slice from rfl, bind_tc_ok]
  step with preface_spec G hr hc x ring as ⟨pre, hpre⟩
  have lp := preface_le hr hc _ hx ring.val
  replace ht : bytes tail.val = [2] ++ le 4 (2 ^ j.val ||| 2 ^ l.val) ++ bytes on.val ++ (entryIn p).bytes := by
    rw [ht, UScalar.val_or, g0, g1, empty_val, List.flatMap_nil, List.append_nil]; rfl
  have lt : tail.val.length < 2 ^ 17 := by rw [← bytes_length, ht]; simp; omega
  rw [← ht, ← hpre]
  rw [← hpre] at lp
  have eo : owned (Array.make 2#usize [pre, tail]).to_slice.val = [bytes pre.val, bytes tail.val] := by simp [owned]
  have lj : (joinUp [bytes pre.val, bytes tail.val]).length < 2 ^ 18 := by simp [joinUp] at lp ⊢; omega
  step with (letters_holds W).2.2.2 _ (by rw [eo]; omega) as ⟨v, hv⟩
  rw [eo] at hv
  rw [← hv, bytes_length] at lj
  step with led_spec W 2#u8 v.deref (by rw [deref_val]; omega) as ⟨head, h1, l1⟩
  step with led_spec W 2#u8 b (by omega) as ⟨body, h2, l2⟩
  step with rings_spec ring r2 as ⟨y, hy⟩
  have ld : C.docket.val.length < 2 ^ 61 := by rw [h.fields.docket]; have := h.inv.docket.1; omega
  step as ⟨d, hd⟩
  rw [deref_val] at h1 l1
  have ey : (alloc.slice.Slice.into_vec (Array.make 2#usize [.K, y]).to_slice).val = [.K, sketchRing ring.val] := by simp [alloc.slice.Slice.into_vec, hy]
  have ex : exhibitOf (le 1 2 ++ bytes b.val) (le 1 2 ++ bytes v.val) .Point (bytes on.val) [.K, sketchRing ring.val] =
      ⟨body, head, .Point, on, alloc.slice.Slice.into_vec (Array.make 2#usize [.K, y]).to_slice⟩ := by
    unfold exhibitOf
    rw [bytesOf_of (b := le 1 2 ++ _) h1, bytesOf_of (b := le 1 2 ++ _) h2, digestOf_bytes, ← ey, toVec_self]
  rw [← hv, ex]
  refine h.file d (by rw [hd, h.fields.docket]) fun z m => ?_
  rw [List.mem_singleton.1 m]
  refine ⟨⟨fun c => by simp [c] at l1, by dsimp only; omega, by simp [ey], ?_⟩, by dsimp only; omega⟩
  rw [ey, sketchRing]; split <;> simp [SeedEngineFirm.accountRings]
theorem compare_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel) (hx : FitFeud c (feud x))
    (j l ring : Usize) (hj : j.val < 32) (hl : l.val < 32) (r2 : ring.val < 2) (p : seed_engine.firm.spot.Signed) (hp : (entryIn p).bytes.length < 2 ^ 16) (h32 : p.by.val < 32)
    (v b : Slice U8) (hb : b.val.length < 2 ^ 16) : coordinator.after.Coordinator.compare C (r, x) ((j, l), ring) (p, v) b ⦃ U C' =>
      let wrong := [entryIn p].filter (·.values ≠ bytes v.val)
      U.val = setOf (wrong.map (·.by')) ∧ St g t B R (a + 1) β C' { O with
        docket := O.docket ++ if O.choice.certify then wrong.map (filing g c (feud x) j.val l.val ring.val (bytes b.val)) else [] } E ⦄ := by
  unfold coordinator.after.Coordinator.compare
  simp only [uncurry_apply_pair]
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) p.values () = ok p.values.slice from rfl, bind_tc_ok, slice_eq, bind_tc_ok]
  by_cases k : p.values.val = v.val
  · rw [if_pos (by exact decide_eq_true k), spec_ok, List.filter_singleton, decide_eq_false (by simp [entryIn, k])]
    exact ⟨rfl, by simpa using h.mono (Nat.le_succ a)⟩
  rw [if_neg (by exact mt of_decide_eq_true k), List.filter_singleton, decide_eq_true (by simpa [entryIn] using k), h.fields.choice]
  refine spec_bind (Pₘ := fun C' => St g t B R (a + 1) β C' _ E) ?_ fun C' h' => spec_bind (bit_spec _ h32) fun f hf =>
    (spec_ok _).2 ⟨by simp [hf, setOf, entryIn], h'⟩
  split
  · exact filing_spec h ha hr hc x hx j l ring hj hl r2 p hp b hb
  · simpa using h.mono (Nat.le_succ a)
omit X in
theorem ite_append {α : Type} (b : Bool) (x y : List α) : ((if b then x else []) ++ if b then y else []) = if b then x ++ y else [] := by cases b <;> rfl
omit X in
theorem opened_facts {ring H l z} (h : openedBy t (sketchRing ring) H l = some z) : z.1 ≤ H ∧ z.2.2.There := by
  simp only [openedBy, Option.ite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨-, o, -, S, -, rfl⟩ := h
  refine ⟨Nat.sub_le .., ?_⟩
  unfold sketchRing
  split <;> nofun
theorem paired_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (hr : IsCourse r c) (x : story.Quarrel) (ring : Usize)
    (s : Slice seed_engine.firm.spot.Signed) (b : alloc.vec.Vec U8)
    (fit : FitWork g t O.asked False (.pair c (feud x) ring.val (s.val.map SeedEngineFirm.entryIn) (bytes b.val)))
    (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (coordinator.after.Coordinator.paired C r (x, ring) (s, b) got)
      (O.paired g t c (feud x) ring.val (s.val.map SeedEngineFirm.entryIn) (bytes b.val) (gotIn got.val)) := by
  obtain rfl := h.group
  obtain rfl := h.terms
  obtain ⟨hc, hx, r2, lb, -, e0, e1, es, jl, ln, le⟩ := fit
  obtain ⟨p0, p1, ep, rfl, rfl⟩ : ∃ p0 p1, s.val = [p0, p1] ∧ entryIn p0 = e0 ∧ entryIn p1 = e1 := by
    obtain ⟨p0, p1, ep⟩ := List.length_eq_two.1 (show s.val.length = 2 by simpa using congrArg List.length es)
    exact ⟨p0, p1, ep, by simpa [ep] using es⟩
  have G := h.ground; have S := G.sizes; have W := G.words; have An := h.inv.asked; have w := hc.1.sizes
  have lg : got.val.length = C.group.profile.n.val := by simpa using hg.1
  replace jl : p0.by.val < p1.by.val := jl
  replace ln : p1.by.val < C.group.profile.n.val := ln
  rw [bytes_length] at lb
  unfold Turns' coordinator.after.Coordinator.paired Office.paired
  simp only [uncurry_apply_pair]
  refine .step (members_spec _) fun all hall => .step (rings_spec ring r2) fun y hy => ?_
  rw [h.fields.asked] at hall
  subst hy
  refine .step (pointing_spec W An got lg all.deref (by rwa [deref_val]) ring.val _ fun _ => Iff.rfl) fun ⟨l, U, b0⟩ ⟨k1, k2, k3⟩ => ?_
  simp only [uncurry_apply_pair]
  refine .step (rings_spec ring r2) fun y hy => ?_
  subst hy
  have Un : U.val < 2 ^ C.group.profile.n.val := k2 ▸ those_lt fun j => rising_lt An
  have bn : (blamed b0).any < 2 ^ C.group.profile.n.val := k3 ▸ blame_lt _ _ fun j => rising_lt An
  refine .step ((SeedEngineFirm.Proof.sketches_holds W C.terms (sketchRing ring.val) G.terms.1 (by omega) (by
    unfold sketchRing; split <;> simp [Batch.RingOk, Batch.PlainRing, Batch.WideRing]) (by unfold sketchRing; split <;> nofun)).1 U l.deref
      (S.2.2.2.2.1 ▸ Un)) fun o ho => ?_
  rw [deref_val] at ho
  rw [← k1, ← k2, ← k3]
  change Option.Rel _ _ (openedBy _ _ _ (owned l.val)) at ho
  generalize ez : openedBy _ _ _ (owned l.val) = z at ho ⊢
  cases ho with
  | none => exact Turns'.pure (by simpa using dismiss_spec h (by omega) hr.ends hc.1.cut_lt b0 rfl bn)
  | @some o z ho =>
  refine Tracks.rich fun value hv => Turns'.pure ?_
  obtain ⟨z1, z2⟩ := opened_facts ez
  simp only [es, List.map_cons, List.map_nil, List.getElem!_cons_zero, List.getElem!_cons_succ] at hv ⊢
  unfold coordinator.after.Coordinator.opened
  simp only [uncurry_apply_pair, bind_assoc]
  have i0 : Slice.index_usize s 0#usize ⦃ p => p = p0 ⦄ := by step as ⟨p, hp⟩; simp [hp, ep]
  have i1 : Slice.index_usize s 1#usize ⦃ p => p = p1 ⦄ := by step as ⟨p, hp⟩; simp [hp, ep]
  refine spec_bind i0 fun _ e => spec_bind i1 fun _ e' => ?_
  rw [e, e']
  step with (prefaces_holds W r.story x (by rw [hr.reads.tale]; omega)).1 C.group C.terms p0.by p1.by ring o z value G.robust (by omega) (by omega) r2 ho z2
    (hr.reads.tale ▸ hv) as ⟨v, ev⟩
  refine spec_bind i0 fun _ e => ?_
  rw [e]
  refine spec_bind (compare_spec h (by omega) hr hc x hx p0.by p1.by ring (by omega) (by omega) r2 p0 (by omega) (by omega) v.deref b.deref
    (by rwa [deref_val])) fun ⟨f0, C1⟩ ⟨g0, h1⟩ => ?_
  simp only [Std.lift, bind_tc_ok, uncurry_apply_pair, bind_assoc]
  refine spec_bind i1 fun _ e => ?_
  rw [e]
  refine spec_bind (compare_spec h1 (by omega) hr hc x hx p0.by p1.by ring (by omega) (by omega) r2 p1 (by omega) (by omega) v.deref b.deref
    (by rwa [deref_val])) fun ⟨f1, C2⟩ ⟨g1, h2⟩ => ?_
  simp only [Std.lift, bind_tc_ok, uncurry_apply_pair]
  rw [deref_val, ev] at g0 g1
  rw [deref_val, deref_val, ev] at h2
  dsimp only at h2
  rw [List.append_assoc, ite_append, ← List.map_append, ← List.filter_append] at h2
  have ef : f0.val ||| f1.val = setOf (([entryIn p0, entryIn p1].filter (·.values ≠ value)).map (·.by')) := by
    rw [g0, g1, ← setOf_append, ← List.map_append, ← List.filter_append]; rfl
  have k := dismiss_spec h2 (by omega) hr.ends hc.1.cut_lt { b0 with named := b0.named ||| (o.off ||| f0 ||| f1) }
    (y := (blamed b0).join ⟨z.1 ||| setOf (([entryIn p0, entryIn p1].filter (·.values ≠ value)).map (·.by')), 0⟩)
    (by rw [← ef, ← ho.1]; simp [blamed, Blamed.join, Nat.lor_assoc]) (join_lt.2 ⟨bn, any_lt.2 ⟨or_lt_iff.2 ⟨z1.trans_lt Un, setOf_lt fun j m => by
      obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
      rcases List.mem_pair.1 (List.mem_of_mem_filter m') with rfl | rfl <;> simp only [entryIn] <;> omega⟩, Nat.two_pow_pos _⟩⟩)
  exact k

end Refine.FrazilRobust.Proof.Bureau
