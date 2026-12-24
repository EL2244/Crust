import Refine.PingoHelped.Proof.Dealt.Steps.Base
import Refine.Pingo.Proof.Steps.Answer.Tests
/-! # Answer on dealt masks: the values toward the keepers -/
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

def IsKL (x : fp.Ext × gf.Big) (y : K × L) : Prop := IsK x.1 y.1 ∧ IsL x.2 y.2
abbrev AreKL (l : List (fp.Ext × gf.Big)) (v : List (K × L)) : Prop := List.Forall₂ IsKL l v
abbrev KL := zeroize.Zeroizing (alloc.vec.Vec (fp.Ext × gf.Big))

theorem zero_kl : IsKL (fp.Ext.ZERO, gf.Big.ZERO) 0 := by
  refine ⟨⟨[0, 0, 0], ?_, by simp [kAt, ofK]⟩, ?_⟩
  · have z : IsFp fp.Fp.ZERO 0 := by unfold fp.Fp.ZERO; exact ⟨by decide, by simp [fpOf]⟩
    unfold fp.Ext.ZERO
    exact .cons z (.cons z (.cons z .nil))
  · unfold gf.Big.ZERO
    refine ⟨by decide, ?_⟩
    have : Nat.ofDigits (2 ^ 51) (nats (Array.repeat 5#usize 0#u64).val) = 0 := by decide
    show ofL (Nat.ofDigits (2 ^ 51) (nats (Array.repeat 5#usize 0#u64).val)) = 0
    rw [this]; simp [ofL]
theorem named (l : String) (h : l ∈ ["pingo/dealt-key-prime", "pingo/dealt-key-binary", "pingo/dealt-pad-prime", "pingo/dealt-pad-binary", "pingo/mask"]) :
    Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem kl_get {l v} (h : AreKL l v) (i : ℕ) (hi : i < l.length) : IsKL l[i] v[i]! := by
  rw [getElem!_pos v i (h.length_eq ▸ hi)]; exact h.get hi _
theorem kl_at {z : alloc.vec.Vec (fp.Ext × gf.Big)} {v} (h : AreKL z.val v) (i : Usize) (hi : i.val < v.length) :
    z.index_usize i ⦃ x => IsKL x v[i.val]! ⦄ := by
  have := h.length_eq
  step as ⟨x, hx⟩
  exact hx ▸ kl_get h _ _
theorem rs {α β γ : Type} {x : Result α} {f : α → Result γ} {s : Option β} {R : γ → β → Prop} {Q : α → Prop} (h : x ⦃ Q ⦄)
    (k : ∀ a, Q a → Runs (f a) s R) : Runs (x >>= f) s R := Runs.step (spec_mono h k)
theorem vat {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i ⦃ x => x = v.val[i.val] ⦄ :=
  alloc.vec.Vec.index_usize_spec v i h
theorem kl_set {l v} (h : AreKL l v) (i : ℕ) {x y} (hx : IsKL x y) : AreKL (l.set i x) (v.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a _ ih => cases i; exacts [.cons hx ‹_›, .cons a (ih _)]
theorem mapM_fold {α β : Type} (f : α → Option β) (l : List α) (t : List β) :
    l.foldlM (fun t x => (f x).map (t ++ [·])) t = (l.mapM f).map (t ++ ·) := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp [h, ih]; cases l.mapM f <;> simp
/-- A list of steps by index. -/
theorem mapM_range {α β : Type} [Inhabited α] (f : α × ℕ → Option β) (l : List α) :
    l.zipIdx.mapM f = (List.range' 0 (l.length - 0)).foldlM (fun t i => (f (l[i]!, i)).map (t ++ [·])) [] := by
  have e : l.zipIdx = (List.range' 0 (l.length - 0)).map fun i => (l[i]!, i) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp at h1
    simp [h1]
  have := mapM_fold f l.zipIdx []
  rw [e, List.foldlM_map] at this
  rw [this, ← e]; cases l.zipIdx.mapM f <;> simp
theorem mapM_draws {α β : Type} (d : Dr β) (l : List α) (i : ℕ) : l.mapM (fun _ => d) i = Glaze.draws d l.length i := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.mapM_append, List.length_append, List.length_singleton, Glaze.draws, ← ih]
    show (l.mapM (fun _ => d) i >>= _) = _
    rcases l.mapM (fun _ => d) i with _ | ⟨xs, j⟩
    · rfl
    · simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some]
      show (d j >>= _) >>= _ = _
      rcases d j with _ | ⟨x, k⟩ <;> rfl
theorem mapIdx_step {G β : Type} [Add G] [Inhabited β] (v : List G) (F : ℕ → β → G) (xs : List β) (w : β) (h : xs.length < v.length) :
    (v.mapIdx fun i u => if i < (xs ++ [w]).length then u + F i (xs ++ [w])[i]! else u) =
      (v.mapIdx fun i u => if i < xs.length then u + F i xs[i]! else u).set xs.length (v[xs.length] + F xs.length w) := by
  refine List.ext_getElem (by simp) fun i i1 i2 => ?_
  rw [List.getElem_mapIdx, List.getElem_set, List.getElem_mapIdx]
  have : (xs ++ [w]).length = xs.length + 1 := by simp
  by_cases ik : xs.length = i
  · subst ik
    rw [if_pos rfl, if_pos (by omega)]; simp
  · rw [if_neg ik]
    by_cases lt : i < xs.length
    · rw [if_pos lt, if_pos (by omega), getElem!_pos (xs ++ _) _ (by simp; omega), List.getElem_append_left lt, getElem!_pos xs _ lt]
    · rw [if_neg lt, if_neg (by omega)]
theorem draws_l (f : Flow) (n : ℕ) : Glaze.draws (drawL f) n 0 = some ((List.range n).map fun m => ofL (number (read f (32 * m) 32)), 32 * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Glaze.draws, ih, List.range_succ, List.map_append]; rfl

variable (hw : Words64)
include hw
theorem kadd {a b x y} (h : IsK a x) (h' : IsK b y) : fp.Ext.Insts.CoreOpsArithAddExtExt.add a b ⦃ (IsK · (x + y)) ⦄ := ((elements hw).1 a b x y h h').1
theorem ksub {a b x y} (h : IsK a x) (h' : IsK b y) : fp.Ext.Insts.CoreOpsArithSubExtExt.sub a b ⦃ (IsK · (x - y)) ⦄ := ((elements hw).1 a b x y h h').2.1
theorem kmul {a b x y} (h : IsK a x) (h' : IsK b y) : fp.Ext.Insts.CoreOpsArithMulExtExt.mul a b ⦃ (IsK · (x * y)) ⦄ := ((elements hw).1 a b x y h h').2.2.1
theorem kdraw {s f i} (h : Gives s f i) : Runs (fp.Ext.draw s) (drawK f i) (Drew IsK f) := (elements hw).2.2.2.2 s f i h
theorem lplus {a b x y} (h : IsL a x) (h' : IsL b y) : gf.Big.plus a b ⦃ (IsL · (x + y)) ⦄ := ((binary hw).2.2.1 a b x y h h').1
theorem ltimes {a b x y} (h : IsL a x) (h' : IsL b y) : gf.Big.times a b ⦃ (IsL · (x * y)) ⦄ := ((binary hw).2.2.1 a b x y h h').2.1
theorem ldraw {s f i} (h : Gives s f i) : gf.Big.draw s ⦃ a t => IsL a (ofL (number (read f i 32))) ∧ Gives t f (i + 32) ⦄ :=
  spec_mono ((binary hw).2.2.2.2.2 s f i h) fun _ h => h

/-- The pads of one pair. -/
theorem pad_loop (me other n : Usize) (z : KL) (v) (h : AreKL z.val.val v) (hn : n.val = v.length) (s t f g) (hs : Gives s f 0) (ht : Gives t g 0) :
    Runs (toward_loop1_loop0 ⟨0#usize, n⟩ me z other s t) (Glaze.draws (drawK f) n.val 0) fun r y => AreKL r.val.val
      (v.mapIdx fun i u => u + (if me.val < other.val then y.1[i]! else -y.1[i]!, ofL (number (read g (32 * i) 32)))) := by
  unfold toward_loop1_loop0
  refine Runs.draws_loop _ _ (fun xs j (x : KL × mldsa.keccak.Stream × mldsa.keccak.Stream) => Gives x.2.1 f j ∧ Gives x.2.2 g (32 * xs.length) ∧
    AreKL x.1.val.val (v.mapIdx fun i u => if i < xs.length then u + (if me.val < other.val then xs[i]! else -xs[i]!, ofL (number (read g (32 * i) 32))) else u))
    _ n _ 0 ⟨hs, ht, by
      have : (v.mapIdx fun _ u => u) = v := List.ext_getElem (by simp) (by simp)
      simpa [this] using h⟩ ?_ ?_
  · rintro k it it' ⟨⟨o⟩, s1, t1⟩ xs j hk e hl ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have ol : o.val.length = n.val := by simpa [hn] using h3.length_eq
    have hg := kl_get h3 k.val (by omega)
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_mapIdx, if_neg (by omega)] at hg
    simp only [toward_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    rw [← Option.map_id' (x := drawK f j)]
    refine (kdraw hw h1).map ?_
    rintro ⟨pad, s2⟩ ⟨w, j'⟩ - ⟨p1, p2⟩
    have mv : (if other > me then (do let (e, _) ← o.index_usize k; fp.Ext.Insts.CoreOpsArithAddExtExt.add e pad)
        else (do let (e, _) ← o.index_usize k; fp.Ext.Insts.CoreOpsArithSubExtExt.sub e pad)) ⦃ r =>
        IsK r ((v[k.val]'(by omega)).1 + if me.val < other.val then w else -w) ⦄ := by
      split
      · rename_i up
        step as ⟨a, b, ha⟩
        rw [if_pos (show me.val < other.val from up)]
        exact kadd hw (by have := hg.1; rwa [← ha] at this) p1
      · rename_i up
        step as ⟨a, b, ha⟩
        rw [if_neg (show ¬ me.val < other.val from up), ← sub_eq_add_neg]
        exact ksub hw (by have := hg.1; rwa [← ha] at this) p1
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, uncurry_apply_pair]
    step with mv as ⟨m, hm⟩
    step as ⟨a, b, ha⟩
    step with ldraw hw h2 as ⟨b1, t2, q1, q2⟩
    step with lplus hw (show IsL b _ by have := hg.2; rwa [← ha] at this) q1 as ⟨b2, hb2⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, p2, by simpa [Nat.mul_add] using q2, ?_⟩
    have := kl_set h3 k.val (x := (m, b2)) (y := (_, _)) ⟨hm, hb2⟩
    show AreKL (back (m, b2)).val _
    rw [hb, alloc.vec.Vec.set_val_eq]
    rw [mapIdx_step v (fun i x => (if me.val < other.val then x else -x, ofL (number (read g (32 * i) 32)))) xs w (by omega)]
    simp only [← hl] at this ⊢
    exact this
  · rintro it it' ⟨o, s1, t1⟩ xs j e hl ⟨-, -, h3⟩
    simp only [toward_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    convert h3 using 1
    refine List.ext_getElem (by simp) fun i i1 i2 => ?_
    rw [List.getElem_mapIdx, List.getElem_mapIdx, if_pos (show i < xs.length by simp at i1; omega)]

theorem encode_loop (n : Usize) (z : KL) (v) (h : AreKL z.val.val v) (hn : n.val = v.length) (hv : v.length ≤ 25) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    Pool.answer_loop ⟨0#usize, n⟩ z out ⦃ r => bytes r.val = v.flatMap (fun v => putK v.1 ++ putL v.2) ∧ r.length ≤ 62 * 25 ⦄ := by
  unfold Pool.answer_loop
  have zl := h.length_eq
  refine index_loop _ (fun k (w : alloc.vec.Vec U8) => bytes w.val = (v.take k).flatMap (fun v => putK v.1 ++ putL v.2) ∧ w.val.length = 62 * k) _ _ _ _ (by simp)
    (by simp [ho]) ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hg := kl_get h i.val (by omega)
    rw [getElem!_pos _ _ (by omega)] at hg
    simp only [Pool.answer_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_slice_index]
    step as ⟨a, b, ha⟩
    have ka : IsK a v[i.val].1 := by have := hg.1; rwa [← ha] at this
    step with ((elements hw).1 a a _ _ ka ka).2.2.2.2.2 w (by scalar_tac) as ⟨w1, e1⟩
    have l1 : w1.val.length = 62 * i.val + 30 := by simpa [putK, putFp, h2] using congrArg List.length e1
    step as ⟨a', b', ha'⟩
    have lb : IsL b' v[i.val].2 := by have := hg.2; rwa [← ha'] at this
    step with ((binary hw).2.2.1 b' b' _ _ lb lb).2.2.2 w1 (by scalar_tac) as ⟨w2, e2⟩
    have l2 : w2.val.length = 62 * i.val + 30 + 32 := by simpa [putL, l1] using congrArg List.length e2
    refine ⟨_, rfl, ?_, by omega⟩
    rw [e2, e1, h1, List.take_succ_eq_append_getElem (by omega), List.flatMap_append]; simp
  · rintro it it' w e ⟨h1, h2⟩
    simp only [Pool.answer_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h1, hn, List.take_length], by simp [h2]; omega⟩
omit hw

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
include c
theorem row_t : key.group.val.d.row.t.val = 25 ∧ key.group.val.d.row.f.val = 12 := by
  obtain ⟨h, -, -, -, l, hl, e, -⟩ := c.isKey.group.row
  have : ∀ l ∈ dealtLines, l.base.T = 25 ∧ l.base.f = 12 := by decide
  have := this l hl
  rw [e] at this
  exact ⟨h.T.trans this.1, h.f.trans this.2⟩
omit [Dealing] c in
theorem stream_spec (l : String) (h : l ∈ ["pingo/dealt-key-prime", "pingo/dealt-key-binary", "pingo/dealt-pad-prime", "pingo/dealt-pad-binary", "pingo/mask"])
    {q : ℕ} {seed pair} (h1 : bytes seed.val = S.pair q) (h2 : pair.val = 2 ^ S.j ||| 2 ^ q) (x : Slice U8) :
    pingo.stream.one (Rust.toStr l) seed pair x ⦃ s => Gives s (S.ofPair l (bytes x.val) q) 0 ⦄ := by
  have := one_spec (named l h) seed pair x
  rwa [h1, h2] at this
theorem shared_runs (vw : Digest) (a b q : Usize) (hq : q.val < 25) :
    Runs (shared key vw a b q) (S.shared (bytes vw.val) a.val b.val q.val) IsKL := by
  unfold shared Signer.shared
  refine rs (pair_spec c q hq) ?_
  rintro ⟨seed, pair⟩ ⟨h1, h2⟩
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step ?_; step with input_spec c.words vw (Array.make 2#usize [a, b]).to_slice (by simp) as ⟨x, hx⟩
  replace hx : bytes (alloc.vec.Vec.deref x).val = input (bytes vw.val) [a.val, b.val] := by rw [deref_val, hx]; simp [nats]
  refine Runs.step ?_; step with stream_spec "pingo/dealt-key-prime" (by simp) h1 h2 (alloc.vec.Vec.deref x) as ⟨s, hs⟩
  rw [hx] at hs
  refine Runs.bind (kdraw c.words hs) ?_
  rintro ⟨u, _⟩ ⟨w, _⟩ - ⟨p1, -⟩
  refine Runs.step ?_; step with stream_spec "pingo/dealt-key-binary" (by simp) h1 h2 (alloc.vec.Vec.deref x) as ⟨t, ht⟩
  rw [hx] at ht
  refine rs (ldraw c.words ht) ?_
  rintro ⟨b1, _⟩ ⟨q1, -⟩
  exact Runs.ok ⟨p1, q1⟩

theorem toward_runs (vw : Digest) (call : Call) (bl Δ) (hb : AreKL call.blinds.val.val bl) (hd : IsKL call.delta.val Δ) (hl : bl.length ≤ 25) :
    Runs (toward key vw call) (S.toward (bytes vw.val) bl Δ) fun r v => AreKL r.val.val v ∧ v.length = bl.length := by
  have rt := row_t c
  have pj := c.isKey.place.2.1
  have bll := hb.length_eq
  unfold toward Signer.toward
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, bind_tc_ok]
  refine Runs.step ?_; step with party_spec c as ⟨me, hme⟩
  rcases e0 : call.delta.val with ⟨d1, d2⟩
  rw [e0] at hd
  simp only [uncurry_apply_pair]
  refine Runs.step ?_; step with (residue_calls c.words).2.2.2.2.2 key.group.val.d.row.t me (by omega) (by omega) as ⟨f, hf⟩
  refine Runs.step ?_; step with ((elements c.words).1 d1 d1 _ _ hd.1 hd.1).2.2.2.2.1 f _ hf as ⟨prime, hp⟩
  refine Runs.step ?_; step with (binary c.words).2.1 key.group.val.d.row.t me (by omega) (by omega) as ⟨i, hi⟩
  refine Runs.step ?_; step with (((binary c.words).2.2.1 d2 d2 _ _ hd.2 hd.2).2.2.1 i _ hi).1 as ⟨bin, hbin⟩
  rw [rt.1, hme] at hp hbin
  generalize Δ.1 * of _ (lagrangeP 25 S.j) = u at hp ⊢
  generalize Δ.2 * of _ (lagrangeB 25 S.j) = w at hbin ⊢
  rw [mapM_range, show bl.length - 0 = call.blinds.val.len.val - 0 by simp [bll]]
  refine Runs.bind (Q := fun (r : KL) v => AreKL r.val.val v ∧ v.length = bl.length) ?_ ?_
  · unfold toward_loop0
    refine Runs.index_loop _ _ (fun n (z : KL) t => AreKL z.val.val t ∧ t.length = n) _ 0#usize _ _ _ (by simp) ⟨.nil, rfl⟩ ?_ ?_
    · rintro m it it' ⟨z⟩ t - hm e ⟨h1, h2⟩
      have hm : m.val < call.blinds.val.val.length := by simpa using hm
      have zl : z.val.length = m.val := h1.length_eq.trans h2
      simp only [toward_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      refine rs (kl_at hb m (by omega)) ?_
      rintro ⟨a, _⟩ ⟨ha, -⟩
      refine rs (kmul c.words ha hp) fun a1 ha1 => rs (kl_at hb m (by omega)) ?_
      rintro ⟨_, b⟩ ⟨-, hb'⟩
      refine rs (ltimes c.words hb' hbin) fun b1 hb1 => ?_
      refine rs (alloc.vec.Vec.push_spec z (a1, b1) (by have := @usize_big; omega)) fun v3 hv3 => ?_
      split
      · rename_i ne
        have ne : m.val ≠ S.j := fun q => by simp [UScalar.eq_of_val_eq (q.trans hme.symm)] at ne
        rw [if_neg ne, ← hme]
        have := shared_runs c vw m me m (by omega)
        simp only [Option.bind_eq_bind, Option.map_bind, Function.comp_def, Option.map_some]
        refine Runs.bind this ?_
        rintro ⟨e3, b2⟩ y - ⟨y1, y2⟩
        have l3 : m.val < v3.val.length := by simp [hv3]; omega
        have at' : v3.index_usize m = ok (a1, b1) := by
          obtain ⟨x, e, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v3 m l3)
          rw [e, hx]; simp [hv3, ← zl]
        simp only [at', bind_tc_ok, uncurry_apply_pair]
        refine rs (kadd c.words ha1 y1) fun e4 he4 => rs (lplus c.words hb1 y2) fun b4 hb4 => rs (alloc.vec.Vec.index_mut_usize_spec v3 m l3) ?_
        rintro ⟨_, back⟩ ⟨-, hk⟩
        refine Runs.ok ⟨_, rfl, ?_, by simp [h2]⟩
        have : (back (e4, b4)).val = z.val ++ [(e4, b4)] := by rw [hk]; simp [hv3, ← zl]
        rw [this]
        exact List.rel_append h1 (.cons ⟨he4, hb4⟩ .nil)
      · rename_i eq
        rw [if_pos (by rw [← hme]; simpa using eq)]
        refine Runs.ok ⟨_, rfl, ?_, by simp [h2]⟩
        show AreKL v3.val _
        rw [hv3]
        exact List.rel_append h1 (.cons ⟨by simpa using ha1, by simpa using hb1⟩ .nil)
    · rintro it it' z t e ⟨h1, h2⟩
      simp only [toward_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h1, by simpa [bll] using h2⟩
  rintro z v - ⟨h1, h2⟩
  rw [Signer.others, List.foldlM_filter, List.range_eq_range', show (25 : ℕ) = key.group.val.d.row.t.val - (0#usize).val by simp [rt.1]]
  unfold toward_loop1
  refine Runs.index_loop _ _ (fun _ (z : KL) t => AreKL z.val.val t ∧ t.length = bl.length) _ 0#usize _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_
  · rintro q it it' z t - hq e ⟨h1, h2⟩
    simp only [toward_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
    split
    · rename_i ne
      have ne : q.val ≠ S.j := fun e => by simp [UScalar.eq_of_val_eq (e.trans hme.symm)] at ne
      rw [if_pos (by simpa using ne)]
      refine rs (pair_spec c q (by omega)) ?_
      rintro ⟨seed, pair⟩ ⟨p1, p2⟩
      simp only [uncurry_apply_pair]
      refine Runs.step ?_; step with stream_spec "pingo/dealt-pad-prime" (by simp) p1 p2 vw.to_slice as ⟨s, hs⟩
      refine Runs.step ?_; step with stream_spec "pingo/dealt-pad-binary" (by simp) p1 p2 vw.to_slice as ⟨s', hs'⟩
      rw [to_slice_val] at hs hs'
      have tl : z.val.len.val = t.length := by simpa using h1.length_eq
      rw [mapM_draws, mapM_draws, draws_l, ← tl]
      refine Runs.bind (pad_loop c.words me q z.val.len z t h1 tl s s' _ _ hs hs') ?_
      rintro r y - hr
      refine Runs.ok ⟨_, rfl, ?_, by simpa using h2⟩
      rw [hme] at hr
      convert hr using 1
      refine List.ext_getElem (by simp) fun i i1 i2 => ?_
      rw [List.getElem_mapIdx, List.getElem_mapIdx, Refine.Pingo.An.range_bang _ (by simp at i1; omega)]
    · rename_i eq
      rw [if_neg (by rw [← hme]; simpa using eq)]
      exact Runs.ok ⟨_, rfl, h1, h2⟩
  · rintro it it' z t e h
    simp only [toward_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

end An

end Refine.PingoHelped.Dealt
