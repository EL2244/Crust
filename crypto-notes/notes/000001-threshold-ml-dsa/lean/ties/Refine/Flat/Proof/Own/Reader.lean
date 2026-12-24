import Refine.Flat.Proof.One
import Refine.Flat.Proof.Own.Nonce
import Refine.Aggregate.Proof.Field.Two
import Refine.Flat.Proof.Agrees
import Refine.Flat.Proof.Same.E
import Refine.Flat.Proof.Same.Fq
import Refine.Flat.Proof.Same.Fp
import Rust.FlatVerify.Funs.Link
import Rust.FlatVerify.Funs.Primes
/-! # The reader of the proof -/
noncomputable section
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat aggregate_flat_verify

abbrev Reader : Type := transcript.subfield.Reader
abbrev Map : Type := transcript.subfield.Map
variable [X : Ext]
/-- What stays fixed in a run: the hash, its tie to the code's chain, and the bits of the nonces. -/
structure Ctx where
  g : Cell Aggregate.Reader.Srt → Aggregate.Reader.Val
  I : Implements X.outer g
  bits : ℕ
abbrev St (_ : Ctx) : Type := Aggregate.Reader.Tx
def tape (c : Ctx) : Tape (St c) L := tapeOne c.g
/-- The words that a run may draw after new words or a nonce, and the words of a coin and of a map. -/
abbrev cap : ℕ := 101
@[inherit_doc cap]
abbrev wE : ℕ := 2
@[inherit_doc cap]
abbrev wMap : ℕ := 2
/-- The grinding values that the reader takes, and the words left to draw after them. -/
abbrev GrindOk (b : ℕ) : Prop := 1 ≤ b ∧ b ≤ 56
@[inherit_doc GrindOk]
abbrev SubOk (b : ℕ) : Prop := 1 ≤ b ∧ b ≤ 56
@[inherit_doc GrindOk]
abbrev afterGrind (_ _ : ℕ) : ℕ := 101
@[inherit_doc GrindOk]
abbrev afterSub (_ : ℕ) : ℕ := 101
/-- The reader stands for s, k more words can be drawn, and m says whether an owed nonce failed. This build absorbs no
word of its own after the start. -/
structure Rep (c : Ctx) (a k : ℕ) (tr : Reader) (s : St c) (m : Prop) : Prop where
  outer : Rounds.Rep c.I c.bits tr.outer s
  fresh : tr.fresh = true ↔ s.link.fresh
  missed : tr.missed = true ↔ m
  left : (s.link.fresh ∧ k ≤ 101) ∨ (¬ s.link.fresh ∧ s.link.read + k ≤ 110)
/-- The map of the code stands for f. -/
def IsMap (mp : Map) (f : L → L) : Prop := ∀ x, transcript.subfield.Map.of mp x ⦃ r => toL r = f (toL x) ⦄
/-- The slice holds the words l, which are n. -/
abbrev AreWords (n : ℕ) (w : Slice U64) (l : List Word) : Prop := wds w.val = l ∧ w.length = n

variable {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

theorem Rep.mono {a' k' : ℕ} (h : Rep c a k tr s m) (_ : a' ≤ a) (hk : k' ≤ k) : Rep c a' k' tr s m := 
  ⟨h.outer, h.fresh, h.missed, h.left.imp (fun x => ⟨x.1, hk.trans x.2⟩) fun x => ⟨x.1, by have := x.2; omega⟩⟩

omit X in
theorem lifted_some {A : Type} {g} {x : Aggregate.Reader.Act A} {t t' : Aggregate.Reader.Tx} {y : A}
    (e : x.on g t = some (y, t')) : lifted g x t = some (y, t', False) := by rw [lifted, e]; rfl
omit X in
theorem lifted_none {A : Type} {g} {x : Aggregate.Reader.Act A} {t : Aggregate.Reader.Tx} (e : x.on g t = none) :
    lifted g x t = none := by rw [lifted, e]; rfl
theorem Rep.within (h : Rep c a k tr s m) : Left k s :=
  h.left.imp (fun x => ⟨x.1, by have := x.2; omega⟩) id
theorem hint_cases (h : Rep c a k tr s m) (n : Usize) : tr.hints n ⦃ r tr' => if n.val ≤ s.rest.length then
    ∃ w, r = .Ok w ∧ AreWords n.val w (s.rest.take n.val) ∧ Rep c a k tr' { s with rest := s.rest.drop n.val } m
    else ∃ e, r = .Err e ⦄ := by
  unfold transcript.subfield.Reader.hints aggregate_verify.outer.shared.Transcript.hint
  obtain ⟨⟨r, o⟩, e, hr⟩ := WP.spec_imp_exists (Rounds.hint_cases h.outer n)
  simp only [WP.uncurry'] at hr
  rw [e]
  split_ifs at hr with hn
  · obtain ⟨w, rfl, h1, h2, h3⟩ := hr
    simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, WP.spec_ok, WP.uncurry', if_pos hn]
    exact ⟨w, rfl, ⟨h1, h2⟩, h3, h.fresh, h.missed, h.left⟩
  · obtain ⟨x, rfl⟩ := hr
    cases x <;> simp [hn, branch_err, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      aggregate_verify.outer.shared.Failed.Insts.CoreConvertFromError.from]
theorem hints_spec (h : Rep c a k tr s m) (n : Usize) :
    tr.hints n ⦃ r tr' => Agrees (Rep c a k) m (AreWords n.val) r tr' ((tape c).hint n.val s) ⦄ := by
  refine WP.spec_mono (hint_cases h n) ?_
  rintro ⟨r, tr'⟩ hr
  simp only [WP.uncurry'] at hr ⊢
  split_ifs at hr with hn
  · obtain ⟨w, rfl, h1, h2⟩ := hr
    exact Agrees.ok.2 ⟨_, _, _, lifted_some (by rw [on_hint, if_pos hn]), h1, by rwa [or_false]⟩
  · obtain ⟨x, rfl⟩ := hr
    exact Agrees.err.2 (lifted_none (by rw [on_hint, if_neg hn]))
theorem words_spec (h : Rep c a k tr s m) (n : Usize) (hn : 1 ≤ n.val) :
    tr.words n ⦃ r tr' => Agrees (Rep c a cap) m (AreWords n.val) r tr' ((tape c).words n.val s) ⦄ := by
  unfold transcript.subfield.Reader.words
  obtain ⟨⟨r, tr1⟩, e, hr⟩ := WP.spec_imp_exists (hint_cases h n)
  simp only [WP.uncurry'] at hr
  rw [e, bind_tc_ok, uncurry_apply_pair]
  split_ifs at hr with hl
  · obtain ⟨w, rfl, ⟨h1, h2⟩, h3⟩ := hr
    simp only [branch_ok, bind_tc_ok, transcript.subfield.Reader.absorb, aggregate_verify.outer.shared.Transcript.absorb,
      aggregate_verify.outer.rounds.Rounds.absorb, bind_assoc]
    step with c.I.absorb_words w h3.outer.link
      (by show s.link.msg.length + w.length ≤ Aggregate.Reader.Nw; have := h.outer.fits.msg; omega) as ⟨ch, hc⟩
    have hf := fresh_took hn hl
    refine Agrees.ok.2 ⟨_, s.took n.val, _, lifted_some (by rw [on_words, if_pos hl]), ⟨h1, h2⟩, ⟨by rw [h1] at hc; exact hc,
      h3.outer.block, h3.outer.bits, h3.outer.taken, h3.outer.rest, h.outer.fits.took hl, h.outer.size⟩,
      iff_of_true rfl hf, by rw [or_false]; exact h3.missed, .inl ⟨hf, le_rfl⟩⟩
  · obtain ⟨x, rfl⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact Agrees.err.2 (lifted_none (by rw [on_words, if_neg hl]))
theorem array_spec (h : Rep c a k tr s m) (N : Usize) (hn : 1 ≤ N.val) : transcript.subfield.Reader.array N tr ⦃ r tr' =>
    Agrees (Rep c a cap) m (fun x l => wds x.val = l) r tr' ((tape c).words N.val s) ⦄ := by
  unfold transcript.subfield.Reader.array
  step with words_spec h N hn as ⟨r, tr1, hr⟩
  cases r with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact Agrees.err.2 (Agrees.err.1 hr)
  | Ok w =>
    obtain ⟨l, s1, m1, e, ⟨h1, h2⟩, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step as ⟨u, back, hu, hb⟩
    step as ⟨u1, hu1⟩
    refine Agrees.ok.2 ⟨l, s1, m1, e, ?_, h3⟩
    rw [← h1, hb, hu1]
    simp [Array.from_slice, h2]
omit X in
theorem getD_wds (l : List U64) (i : ℕ) : (wds l).getD i 0 = wd l[i]! := by
  by_cases h : i < l.length
  · simp [wds, h]
  · simp [wds, List.getD_eq_getElem?_getD, Nat.le_of_not_lt h]; rfl
omit X in
theorem embed_spec (z : Array U64 2#usize) : aggregate_verify.outer.shared.embed z ⦃ r =>
    toL r = algebraMap Fields.E2 Fields.E4 (Aggregate.Reader.e2 (wd z.val[0]!, wd z.val[1]!)) ⦄ := by
  unfold aggregate_verify.outer.shared.embed
  refine WP.spec_mono (Field.two_iota_spec z) fun r hr => ?_
  rw [toL_toE4, hr, Fields.iota_eq]
  rfl
theorem read_e_spec (h : Rep c a k tr s m) :
    tr.read_e ⦃ r tr' => Agrees (Rep c a cap) m IsL r tr' ((tape c).readE s) ⦄ := by
  unfold transcript.subfield.Reader.read_e
  step with array_spec h 2#usize (by decide) as ⟨r, tr1, hr⟩
  cases r with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact hr.stop
  | Ok w =>
    obtain ⟨l, s1, m1, e, h1, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step with embed_spec w as ⟨y, hy⟩
    refine .after e (.pure ?_ h3)
    simpa only [← h1, tape, tapeOne, wordsAt, getD_wds] using hy
theorem in_turn_spec (N : Usize) (w : Slice U64) (hw : w.length = 2 * N.val) : transcript.subfield.in_turn N w ⦃ r =>
    Pt IsL r.val N.val fun i => if i < N.val then (tape c).el (wordsAt (wds w.val) (2 * i)) else 0 ⦄ := by
  unfold transcript.subfield.in_turn transcript.subfield.in_turn_loop
  refine Rounds.range_loop _ N (fun j (x : Array e.E N) => ∀ i < j, toL x.val[i]! = (tape c).el (wordsAt (wds w.val) (2 * i)))
    _ ?_ ?_ _ _ (by simp) (by simp)
  · intro i it it' x hi hx e
    simp only [transcript.subfield.in_turn_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨x0, h0⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨x1, h5⟩
    step with embed_spec as ⟨y, hy⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases q : j = i.val
    · subst q
      rw [hx', Array.set_val_eq, getElem!_pos _ _ (by simp; scalar_tac), List.getElem_set_self, hy]
      simp only [tape, tapeOne, wordsAt, getD_wds, Array.make_val, h0, h5, h1, h4, h3]
      simp_lists
    · rw [← hx j (by omega), hx', Array.set_val_eq]
      congr 1
      simp_lists
  · intro it it' x hx e
    simp only [transcript.subfield.in_turn_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simp, fun i hi => (hx i hi).trans (if_pos hi).symm⟩
theorem whole_in_turn_spec (N : Usize) (w : Slice U64) (hw : w.length = 4 * N.val) :
    transcript.subfield.whole_in_turn N w ⦃ r =>
      Pt IsL r.val N.val fun i => if i < N.val then (tape c).big (wordsAt (wds w.val) (4 * i)) else 0 ⦄ := by
  unfold transcript.subfield.whole_in_turn transcript.subfield.whole_in_turn_loop
  refine Rounds.range_loop _ N (fun j (x : Array e.E N) => ∀ i < j, toL x.val[i]! = (tape c).big (wordsAt (wds w.val) (4 * i)))
    _ ?_ ?_ _ _ (by simp) (by simp)
  · intro i it it' x hi hx e
    simp only [transcript.subfield.whole_in_turn_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun j hj => ?_⟩
    by_cases q : j = i.val
    · subst q
      rw [a_post, Array.set_val_eq, getElem!_pos _ _ (by simp; scalar_tac), List.getElem_set_self, toL_toE4]
      simp only [tape, tapeOne, wordsAt, getD_wds, Aggregate.Reader.e4_apply, toE4, Array.make_val, *]
      simp_lists
      rfl
    · rw [← hx j (by omega), a_post, Array.set_val_eq]
      congr 1
      simp_lists
  · intro it it' x hx e
    simp only [transcript.subfield.whole_in_turn_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simp, fun i hi => (hx i hi).trans (if_pos hi).symm⟩
theorem by_limbs_spec (w : Slice U64) (n : Usize) (hw : w.length = 2 * n.val) : transcript.subfield.by_limbs w n ⦃ r =>
    Pt IsL r.val n.val fun i => if i < n.val then (tape c).el fun l => (wds w.val).getD (l * n.val + i) 0 else 0 ⦄ := by
  unfold transcript.subfield.by_limbs transcript.subfield.by_limbs_loop
  refine Rounds.range_loop _ n (fun j (x : alloc.vec.Vec e.E) =>
    Pt IsL x.val j fun i => (tape c).el fun l => (wds w.val).getD (l * n.val + i) 0) _ ?_ ?_ _ _ (by simp) Pt.nil
  · intro i it it' x hi hx e
    simp only [transcript.subfield.by_limbs_loop.body, e, bind_tc_ok]
    have := hx.1
    step as ⟨x0, h0⟩
    step as ⟨i2, h2⟩
    step as ⟨x1, h1⟩
    step with embed_spec as ⟨y, hy⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, hx' ▸ (hx.push hy).congr fun j hj => ?_⟩
    rw [Function.update_apply]
    split
    · subst j
      simp only [tape, tapeOne, getD_wds, Array.make_val, h0, h1, h2, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      simp_lists
    · rfl
  · intro it it' x hx e
    simp only [transcript.subfield.by_limbs_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx.congr fun i hi => by rw [if_pos hi]⟩
theorem read_es_spec (h : Rep c a k tr s m) (N : Usize) (h1 : 1 ≤ N.val) (hN : N.val ≤ 64) :
    transcript.subfield.Reader.read_es N tr ⦃ r tr' =>
      Agrees (Rep c a cap) m (fun x y => Pt IsL x.val N.val y) r tr' ((tape c).readEs N.val s) ⦄ := by
  unfold transcript.subfield.Reader.read_es
  step as ⟨i, hi⟩
  step with words_spec h i (by omega) as ⟨r, tr1, hr⟩
  rw [hi] at hr
  cases r with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact hr.stop
  | Ok w =>
    obtain ⟨l, s1, m1, e, h1, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step with in_turn_spec (c := c) N w h1.2 as ⟨y, hy⟩
    refine .after e (.pure ?_ h3)
    exact h1.1 ▸ hy
theorem read_whole_spec (h : Rep c a k tr s m) (N : Usize) (h1 : 1 ≤ N.val) (hN : N.val ≤ 64) :
    transcript.subfield.Reader.read_whole N tr ⦃ r tr' =>
      Agrees (Rep c a cap) m (fun x y => Pt IsL x.val N.val y) r tr' ((tape c).readWholes N.val s) ⦄ := by
  unfold transcript.subfield.Reader.read_whole
  step as ⟨i, hi⟩
  step with words_spec h i (by omega) as ⟨r, tr1, hr⟩
  rw [hi] at hr
  cases r with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact hr.stop
  | Ok w =>
    obtain ⟨l, s1, m1, e, h1, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step with whole_in_turn_spec (c := c) N w h1.2 as ⟨y, hy⟩
    refine .after e (.pure ?_ h3)
    exact h1.1 ▸ hy
theorem read_list_spec (h : Rep c a k tr s m) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val ≤ 2 ^ 20) :
    tr.read_list n ⦃ r tr' => Agrees (Rep c a cap) m (fun x y => Pt IsL x.val n.val y) r tr' ((tape c).readList n.val s) ⦄ := by
  unfold transcript.subfield.Reader.read_list
  step as ⟨i, hi⟩
  step with words_spec h i (by omega) as ⟨r, tr1, hr⟩
  rw [hi] at hr
  cases r with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact hr.stop
  | Ok w =>
    obtain ⟨l, s1, m1, e, h1, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step with by_limbs_spec (c := c) w n h1.2 as ⟨y, hy⟩
    refine .after e (.pure ?_ h3)
    exact h1.1 ▸ hy
theorem read_f_spec (h : Rep c a k tr s m) :
    tr.read_f ⦃ r tr' => Agrees (Rep c a cap) m IsF r tr' ((tape c).readOf A s) ⦄ := by
  unfold transcript.subfield.Reader.read_f
  step with array_spec h 3#usize (by decide) as ⟨r, tr1, hr⟩
  cases r with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact hr.stop
  | Ok w =>
    obtain ⟨l, s1, m1, e, h1, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step with fq_from_words_spec w as ⟨y, hy⟩
    refine .after e (.pure ?_ h3)
    simpa only [← h1, getD_wds] using hy
theorem read_fp_spec (h : Rep c a k tr s m) :
    tr.read_fp ⦃ r tr' => Agrees (Rep c a cap) m IsG r tr' ((tape c).readOf B s) ⦄ := by
  unfold transcript.subfield.Reader.read_fp
  step with array_spec h 4#usize (by decide) as ⟨r, tr1, hr⟩
  cases r with
  | Err x =>
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok, WP.uncurry']
    exact hr.stop
  | Ok w =>
    obtain ⟨l, s1, m1, e, h1, h3⟩ := Agrees.ok.1 hr
    simp only [branch_ok, bind_tc_ok]
    step with fp_from_words_spec w as ⟨y, hy⟩
    refine .after e (.pure ?_ h3)
    simpa only [← h1, getD_wds] using hy

omit X in
theorem nonce_check_ok (b : U32) (first : Bool) : ∃ x, transcript.subfield.nonce_check b first = ok x := by
  unfold transcript.subfield.nonce_check
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩
omit X in
theorem word_closes {g} {t t' : Aggregate.Reader.Tx} {x : Word} (e : Aggregate.Reader.Ref.word.on g t = some (x, t')) :
    ¬ t'.link.fresh := by
  by_cases hf : t.link.fresh
  · rw [on_word_fresh hf] at e
    cases e
    exact not_fresh_drew _ _ _
  · by_cases hr : t.link.read < 110
    · rw [on_word_open hf hr] at e
      cases e
      exact hf
    · simp [Aggregate.Reader.Act.on, Aggregate.Reader.Ref.word, hf, hr, Aggregate.Reader.Calls.on] at e
/-- Draws need no tie of the reader's flag to the state, and they restore it. -/
theorem draws_spec (N : Usize) (hN : 1 ≤ N.val) (ho : Rounds.Rep c.I c.bits tr.outer s) (hm : tr.missed = true ↔ m)
    (hl : Left (N.val + k) s) : transcript.subfield.Reader.draws N tr ⦃ x tr' =>
      Returns (Rep c a k) m (fun x l => wds x.val = l) x tr' ((tape c).bare N.val s) ⦄ := by
  unfold transcript.subfield.Reader.draws transcript.subfield.Reader.draws_loop
  have key := last_loop (fun (self1, out1, iter1) => transcript.subfield.Reader.draws_loop.body self1 out1 iter1) N
    (fun i (u : Reader) (x : Array U64 N) => ∃ t, (times Aggregate.Reader.Ref.word i).on c.g s = some (wds (x.val.take i), t) ∧
      Rounds.Rep c.I c.bits u.outer t ∧ (u.missed = true ↔ m) ∧ Left (N.val - i + k) t ∧
      (1 ≤ i → u.fresh = false ∧ ¬ t.link.fresh))
    (fun y => ∃ (u : Reader) (x : Array U64 N), y = (u.outer.chain, u.outer.block, u.outer.block_bits, u.outer.taken,
      u.outer.rest, u.fresh, u.missed, u.first, x) ∧
      Returns (Rep c a k) m (fun x l => wds x.val = l) x u ((tape c).bare N.val s)) ?_ ?_ tr (Array.repeat N 0#u64)
    ⟨s, rfl, ho, hm, hl, fun x => absurd x (by decide)⟩
  · obtain ⟨_, e, u, x, rfl, hx⟩ := WP.spec_imp_exists key
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 hx
  · rintro i it it' u x hi ⟨t, e1, h1, h2, h3, -⟩ e
    simp only [transcript.subfield.Reader.draws_loop.body, e, bind_tc_ok, transcript.subfield.Reader.draw,
      aggregate_verify.outer.shared.Transcript.word, bind_assoc]
    obtain ⟨⟨w, o⟩, e0, hw⟩ := WP.spec_imp_exists (Rounds.word_spec h1 (h3.mono (by omega)))
    obtain ⟨y, t2, e2, rfl, h4⟩ := Rounds.Gives.some hw
    simp only [e0, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x', hx'⟩
    refine ⟨_, _, rfl, t2, ?_, h4, h2, left_word e2 (h3.mono (by omega)), fun _ => ⟨rfl, word_closes e2⟩⟩
    have hl : i.val < x.val.length := by simpa using hi
    simp only [times, Aggregate.Reader.Act.on_bind, e1, e2, Option.bind_some, Aggregate.Reader.Act.on_pure, hx',
      Array.set_val_eq, wds]
    rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self hl]
    simp
  · rintro it u x ⟨t, e1, h1, h2, h3, h4⟩ e
    simp only [transcript.subfield.Reader.draws_loop.body, e, bind_tc_ok]
    obtain ⟨h5, h6⟩ := h4 hN
    rw [List.take_of_length_le (by simp)] at e1
    refine (WP.spec_ok _).2 ⟨_, rfl, u, x, rfl, _, t, _, lifted_some e1, rfl, h1, iff_of_false (by simp [h5]) h6,
      by rwa [or_false], .inr ⟨h6, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact absurd h3.1 h6
    · have := h3.2; omega
theorem coin_spec (N : Usize) (hN : 1 ≤ N.val) (h : Rep c a (k + N.val) tr s m) : transcript.subfield.Reader.coin N tr ⦃ x tr' =>
    Returns (Rep c a k) m (fun x l => wds x.val = l) x tr' ((tape c).coin N.val s) ⦄ := by
  unfold transcript.subfield.Reader.coin
  show _ ⦃ x tr' => Returns _ _ _ x tr' (coined c.g N.val s) ⦄
  unfold coined
  split
  · rename_i hf
    have hs := h.fresh.1 hf
    have hk : k + N.val ≤ 101 := h.left.elim (·.2) fun x => absurd hs x.1
    have hg : pins.level1.GRIND_EACH.val = 16 := by simp [pins.level1.GRIND_EACH]
    obtain ⟨ch, ec⟩ := nonce_check_ok pins.level1.GRIND_EACH tr.first
    obtain ⟨⟨r, o⟩, e, hr⟩ := WP.spec_imp_exists (shared_nonce_spec h.outer pins.level1.GRIND_EACH (by omega))
    simp only [WP.uncurry'] at hr
    rw [hg] at hr
    simp only [if_pos hs, transcript.subfield.Reader.grind, ec, e, bind_tc_ok, uncurry_apply_pair, need_eq]
    split_ifs at hr with hsh
    · obtain ⟨h1, rfl⟩ := hr
      cases r with
      | Ok u => exact absurd rfl h1
      | Err x =>
        simp only [core.result.Result.is_ok, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false,
          uncurry_apply_pair]
        refine WP.spec_mono (draws_spec (a := a) (k := k) (m := m ∨ True) (s := s) N hN h.outer (by simp)
          (.inl ⟨hs, by omega⟩)) ?_
        rintro ⟨x, u⟩ hx
        exact .after (if_pos hsh) hx
    · obtain ⟨h1, h2⟩ := hr
      cases r with
      | Ok u =>
        simp only [core.result.Result.is_ok, core.result.Result.is_err, bind_tc_ok, if_true, uncurry_apply_pair]
        refine WP.spec_mono (draws_spec (a := a) (k := k) (m := m ∨ ¬ passes 16 (valAt (c.g (s.nonced 16).link.next.last) 8))
          N hN h2 (by simp [h.missed, h1.1 rfl]) (left_drew _ _ (by omega))) ?_
        rintro ⟨x, u⟩ hx
        exact .after (if_neg hsh) hx
      | Err x =>
        have hp : ¬ passes 16 (valAt (c.g (s.nonced 16).link.next.last) 8) := fun p => nomatch h1.2 p
        simp only [core.result.Result.is_ok, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false,
          uncurry_apply_pair]
        refine WP.spec_mono (draws_spec (a := a) (k := k) (m := m ∨ ¬ passes 16 (valAt (c.g (s.nonced 16).link.next.last) 8))
          N hN h2 (by simp [hp]) (left_drew _ _ (by omega))) ?_
        rintro ⟨x, u⟩ hx
        exact .after (if_neg hsh) hx
  · rename_i hf
    simp only [if_neg fun x => hf (h.fresh.2 x)]
    exact draws_spec N hN h.outer h.missed (h.within.mono (by omega))
theorem draw_e_spec (h : Rep c a (k + wE) tr s m) :
    tr.draw_e ⦃ x tr' => Returns (Rep c a k) m IsL x tr' ((tape c).drawE s) ⦄ := by
  unfold transcript.subfield.Reader.draw_e
  step with coin_spec 2#usize (by decide) h as ⟨w, tr1, hw⟩
  obtain ⟨l, s1, m1, e, h1, h3⟩ := hw
  step with embed_spec w as ⟨y, hy⟩
  refine .after e (.pure ?_ h3)
  simpa only [← h1, tape, tapeOne, wordsAt, getD_wds] using hy
theorem draw_es_spec (n : Usize) (h : Rep c a (k + wE * n.val) tr s m) :
    tr.draw_es n ⦃ x tr' => Returns (Rep c a k) m (fun x y => Pt IsL x.val n.val y) x tr' (many (tape c).drawE n.val s) ⦄ := by
  unfold transcript.subfield.Reader.draw_es transcript.subfield.Reader.draw_es_loop
  have key := last_loop (fun (self1, out1, iter1) => transcript.subfield.Reader.draw_es_loop.body self1 out1 iter1) n
    (fun i (u : Reader) (x : alloc.vec.Vec e.E) =>
      Returns (Rep c a (k + wE * (n.val - i))) m (fun x y => Pt IsL x.val i y) x u (many (tape c).drawE i s))
    (fun y => ∃ (u : Reader) (x : alloc.vec.Vec e.E), y = (u.outer.chain, u.outer.block, u.outer.block_bits, u.outer.taken,
      u.outer.rest, u.fresh, u.missed, u.first, x) ∧
      Returns (Rep c a k) m (fun x y => Pt IsL x.val n.val y) x u (many (tape c).drawE n.val s)) ?_ ?_ tr
    (alloc.vec.Vec.with_capacity e.E n) (.pure Pt.nil h)
  · obtain ⟨_, e, u, x, rfl, hx⟩ := WP.spec_imp_exists key
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 hx
  · rintro i it it' u x hi ⟨p, s1, m1, e1, h1, h2⟩ e
    simp only [transcript.subfield.Reader.draw_es_loop.body, e, bind_tc_ok]
    have := h1.1
    step with draw_e_spec (k := k + wE * (n.val - (i.val + 1))) (h2.mono le_rfl (by simp only [wE]; omega))
      as ⟨z, u1, hz⟩
    obtain ⟨y, s2, m2, e2, h3, h4⟩ := hz
    step as ⟨x', hx'⟩
    exact ⟨_, _, rfl, .after e1 (.after e2 (.pure (hx' ▸ h1.push h3) h4))⟩
  · rintro it u x hx e
    simp only [transcript.subfield.Reader.draw_es_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, u, x, rfl, by simpa using hx⟩
theorem draw_whole_spec (h : Rep c a (k + nw) tr s m) :
    tr.draw_whole ⦃ x tr' => Returns (Rep c a k) m IsL x tr' ((tape c).drawWhole s) ⦄ := by
  unfold transcript.subfield.Reader.draw_whole
  step with coin_spec 4#usize (by decide) h as ⟨w, tr1, hw⟩
  obtain ⟨l, s1, m1, e, h1, h3⟩ := hw
  refine .after e (.pure ?_ h3)
  simp only [← h1, IsL, toL_toE4, tape, tapeOne, wordsAt, getD_wds, Aggregate.Reader.e4_apply]
  rfl
theorem draw_map_spec (h : Rep c a (k + wMap) tr s m) :
    tr.draw_map ⦃ x tr' => Returns (Rep c a k) m IsMap x tr' ((tape c).drawMap s) ⦄ := by
  unfold transcript.subfield.Reader.draw_map aggregate_verify.outer.shared.Projection.new
  step with coin_spec 2#usize (by decide) h as ⟨w, tr1, hw⟩
  obtain ⟨l, s1, m1, e, h1, h3⟩ := hw
  step with Field.Lam_new_spec w as ⟨p, hp⟩
  refine .after e (.pure (fun x => ?_) h3)
  unfold transcript.subfield.Map.of aggregate_verify.outer.shared.Projection.of
  step with Field.Lam_of_spec p x as ⟨z, hz⟩
  step with embed_spec z as ⟨y, hy⟩
  rw [hy, ← toE2_eq, hz _ hp, toE2_eq, ← h1, getD_wds, getD_wds, toL_toE4]
theorem draw_f_spec (h : Rep c a (k + dq) tr s m) :
    tr.draw_f ⦃ x tr' => Returns (Rep c a k) m IsF x tr' ((tape c).drawOf A s) ⦄ := by
  unfold transcript.subfield.Reader.draw_f
  step with draws_spec (a := a) (k := k) 6#usize (by decide) h.outer h.missed
    (h.within.mono (Nat.add_comm _ _).le) as ⟨w, tr1, hw⟩
  obtain ⟨l, s1, m1, e, h1, h3⟩ := hw
  step with from_draw_spec w as ⟨y, hy⟩
  refine .after e (.pure ?_ h3)
  simpa only [← h1, getD_wds] using hy
theorem draw_fp_spec (h : Rep c a (k + dp) tr s m) :
    tr.draw_fp ⦃ x tr' => Returns (Rep c a k) m IsG x tr' ((tape c).drawOf B s) ⦄ := by
  unfold transcript.subfield.Reader.draw_fp
  step with draws_spec (a := a) (k := k) 4#usize (by decide) h.outer h.missed
    (h.within.mono (Nat.add_comm _ _).le) as ⟨w, tr1, hw⟩
  obtain ⟨l, s1, m1, e, h1, h3⟩ := hw
  step with fp_from_words_spec w as ⟨y, _, hy, _⟩
  refine .after e (.pure ?_ h3)
  simpa only [← h1, getD_wds] using hy
theorem draw_fs_spec (n : Usize) (h : Rep c a (k + dq * n.val) tr s m) : primes.draw_fs tr n ⦃ x tr' =>
    Returns (Rep c a k) m (fun x y => Pt IsF x.val n.val y) x tr' (many ((tape c).drawOf A) n.val s) ⦄ := by
  unfold primes.draw_fs primes.draw_fs_loop
  have key := last_loop (fun (self1, out1, iter1) => primes.draw_fs_loop.body self1 out1 iter1) n
    (fun i (u : Reader) (x : alloc.vec.Vec fq.F) =>
      Returns (Rep c a (k + dq * (n.val - i))) m (fun x y => Pt IsF x.val i y) x u (many ((tape c).drawOf A) i s))
    (fun y => ∃ (u : Reader) (x : alloc.vec.Vec fq.F), y = (u.outer.chain, u.outer.block, u.outer.block_bits, u.outer.taken,
      u.outer.rest, u.fresh, u.missed, u.first, x) ∧
      Returns (Rep c a k) m (fun x y => Pt IsF x.val n.val y) x u (many ((tape c).drawOf A) n.val s)) ?_ ?_ tr
    (alloc.vec.Vec.with_capacity fq.F n) (.pure Pt.nil h)
  · obtain ⟨_, e, u, x, rfl, hx⟩ := WP.spec_imp_exists key
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 hx
  · rintro i it it' u x hi ⟨p, s1, m1, e1, h1, h2⟩ e
    simp only [primes.draw_fs_loop.body, e, bind_tc_ok]
    have := h1.1
    step with draw_f_spec (k := k + dq * (n.val - (i.val + 1))) (h2.mono le_rfl (by simp only [dq]; omega))
      as ⟨z, u1, hz⟩
    obtain ⟨y, s2, m2, e2, h3, h4⟩ := hz
    step as ⟨x', hx'⟩
    exact ⟨_, _, rfl, .after e1 (.after e2 (.pure (hx' ▸ h1.push h3) h4))⟩
  · rintro it u x hx e
    simp only [primes.draw_fs_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, u, x, rfl, by simpa using hx⟩
theorem draw_generators_spec (n : Usize) (hn : n.val ≤ dq + dp) (h : Rep c a (k + nw * n.val) tr s m) :
    link.draw_generators tr n ⦃ x tr' => Returns (Rep c a k) m (fun x y => ∀ t < n.val, toL x.val[t]! = y t) x tr'
      (many (tape c).drawWhole n.val s) ⦄ := by
  unfold link.draw_generators link.draw_generators_loop
  step as ⟨one, _⟩
  have key := last_loop (fun (self1, out1, iter1) => link.draw_generators_loop.body self1 out1 iter1) n
    (fun i (u : Reader) (x : Array e.E 10#usize) =>
      Returns (Rep c a (k + nw * (n.val - i))) m (fun x y => ∀ t < i, toL x.val[t]! = y t) x u (many (tape c).drawWhole i s))
    (fun y => ∃ (u : Reader) (x : Array e.E 10#usize), y = (u.outer.chain, u.outer.block, u.outer.block_bits, u.outer.taken,
      u.outer.rest, u.fresh, u.missed, u.first, x) ∧
      Returns (Rep c a k) m (fun x y => ∀ t < n.val, toL x.val[t]! = y t) x u (many (tape c).drawWhole n.val s)) ?_ ?_ tr
    (Array.repeat 10#usize one) (.pure (fun _ x => absurd x (Nat.not_lt_zero _)) h)
  · obtain ⟨_, e, u, x, rfl, hx⟩ := WP.spec_imp_exists key
    simp only [e, bind_tc_ok]
    exact (WP.spec_ok _).2 hx
  · rintro i it it' u x hi ⟨p, s1, m1, e1, h1, h2⟩ e
    simp only [link.draw_generators_loop.body, e, bind_tc_ok]
    have hi' : i.val < x.val.length := by simp only [dq, dp] at hn; simp; omega
    step with draw_whole_spec (k := k + nw * (n.val - (i.val + 1))) (h2.mono le_rfl (by simp only [nw]; omega))
      as ⟨z, u1, hz⟩
    obtain ⟨y, s2, m2, e2, h3, h4⟩ := hz
    step as ⟨x', hx'⟩
    refine ⟨_, _, rfl, .after e1 (.after e2 (.pure (fun t ht => ?_) h4))⟩
    rw [hx', Array.set_val_eq, Function.update_apply]
    split
    · subst t
      rw [getElem!_pos _ _ (by simpa using hi'), List.getElem_set_self, h3]
    · rw [← h1 t (by omega)]
      congr 1
      simp_lists
  · rintro it u x hx e
    simp only [link.draw_generators_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, u, x, rfl, by simpa using hx⟩

theorem grind_spec (h : Rep c a k tr s m) (b : U32) (hb : GrindOk b.val) :
    tr.grind b ⦃ r tr' => Agrees (Rep c a (afterGrind b.val k)) m (fun _ _ => True) r tr' ((tape c).grind b.val s) ⦄ := by
  have h0 : b.val ≠ 0 := by have := hb.1; omega
  obtain ⟨ch, ec⟩ := nonce_check_ok b tr.first
  obtain ⟨⟨r, o⟩, e, hr⟩ := WP.spec_imp_exists (shared_nonce_spec h.outer b hb)
  simp only [WP.uncurry'] at hr
  simp only [transcript.subfield.Reader.grind, ec, e, bind_tc_ok, uncurry_apply_pair, need_eq]
  cases r with
  | Ok u =>
    split_ifs at hr with hs
    · exact absurd rfl hr.1
    · simp only [core.result.Result.is_ok, bind_tc_ok, if_true, WP.spec_ok, WP.uncurry']
      exact Agrees.ok.2 ⟨_, _, _, lifted_some (by rw [on_grind h0, if_pos ⟨hs, hr.1.1 rfl⟩]), trivial, hr.2,
        iff_of_false (by simp) (not_fresh_drew _ _ _), by rw [or_false]; exact h.missed, .inr ⟨not_fresh_drew _ _ _, le_rfl⟩⟩
  | Err x =>
    simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false, WP.spec_ok, WP.uncurry']
    refine Agrees.err.2 (lifted_none ((on_grind h0 _ _).trans (if_neg fun y => ?_)))
    rw [if_neg y.1] at hr
    exact nomatch hr.1.2 y.2
theorem grind_subfield_spec (h : Rep c a k tr s m) (b : U32) (hb : SubOk b.val) :
    tr.grind_subfield b ⦃ r tr' => Agrees (Rep c a (afterSub k)) m (fun _ _ => True) r tr' ((tape c).grindSub b.val s) ⦄ := 
  grind_spec h b hb

end Refine.Flat.Code
