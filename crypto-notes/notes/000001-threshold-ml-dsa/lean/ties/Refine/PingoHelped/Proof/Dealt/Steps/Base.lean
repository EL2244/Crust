import Refine.PingoHelped.Statement.DealtCalls
import Refine.PingoHelped.Proof.Dealt.Names
import Refine.PingoHelped.Proof.Own
import Refine.Pingo.Proof.Steps.Frame
import Refine.Pingo.Proof.Steps.Commit.Loops
import Refine.Pingo.Proof.Rules
/-! # The small calls of a pool on dealt masks -/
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
open dealt.engine (Engine)

/-- The key, the calls outside and the layout. -/
structure Ctx [Dealing] (key : key.dealt.Key) (S : Signer) (O : Outside) (live : Engine → ℕ × ℕ → Prop) (ℓ : pingo.engine.Layout) : Prop where
  (words : Words64) (isKey : IsKey key S) (meets : Meets key O live) (layout : IsLayout ℓ S.toGroup)

/-- p reads nothing and leaves the bytes as they are. -/
def Still {β : Type} (p : P β) : Prop := ∀ s, (p s).run = (p []).run.map (Except.map fun v => (v.1, s))
theorem Still.pure {β : Type} (a : β) : Still (pure a : P β) := fun _ => rfl
theorem Still.need (c : Prop) (e) : Still (need c e) := fun s => by rw [run_need, run_need]; split <;> rfl
theorem Still.within {β : Type} (b) (p : P β) : Still (within b p) := fun s => by
  rw [run_within, run_within]
  rcases (p b).run with _ | _ | v
  · rfl
  · rfl
  · simp only [Option.map_some]; split <;> rfl
theorem Still.bind {β δ : Type} {p : P β} {f : β → P δ} (hp : Still p) (hf : ∀ a, Still (f a)) : Still (p >>= f) := fun s => by
  have h0 := hp []
  rw [run_bind, run_bind, hp s]
  rcases e : (p []).run with _ | _ | ⟨a, t⟩
  · rfl
  · rfl
  · rw [e] at h0
    obtain rfl : t = [] := by cases h0; rfl
    exact hf a s
theorem points_still (D : Deal) (q y root part) : Still (D.points q y root part) := by
  unfold Deal.points
  refine (Still.need _ _).bind fun _ => (Still.need _ _).bind fun _ => ?_
  split
  · exact (Still.within _ _).bind fun _ => (Still.need _ _).bind fun _ => .pure _
  · exact .pure _
theorem foldl_modify_length {α β : Type} (l : List β) (x : List α) (i : β → ℕ) (g : β → α → α) :
    (l.foldl (fun x r => x.modify (i r) (g r)) x).length = x.length := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem points_length (D : Deal) (q y root part) : Yields (D.points q y root part) fun z => z.1.length = D.residues ∧ z.2.length = D.small := by
  unfold Deal.points
  refine Yields.then (R := fun _ => y.1.length = D.residues ∧ y.2.length = D.small) (fun s r e => ?_) fun _ h => .bind fun _ => ?_
  · rw [run_need] at e; split at e <;> first | assumption | cases e
  split
  · exact .bind fun _ => .bind fun _ => .pure ⟨(foldl_modify_length ..).trans h.1, (foldl_modify_length ..).trans h.2⟩
  · exact .pure h
theorem each_ok {Z : Type} (f : Z → Result Z) (d : Z) (h : ∀ x, f x = ok d) (l : List Z) :
    zeroize.each f l = ok ⟨.replicate l.length d, by simp⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [zeroize.each, h, ih, List.replicate_succ]
/-- The places from a to b of v take the value d. -/
def Blank {T : Type} (d : T) (a b : ℕ) (v : List T) : List T := v.mapIdx fun k x => if a ≤ k ∧ k < b then d else x
/-- A range of a vector is borrowed, and takes the default at each place. -/
theorem wipe_range {T : Type} (i : zeroize.DefaultIsZeroes T) (d : T) (hd : i.coredefaultDefaultInst.default = ok d) (v : alloc.vec.Vec T)
    (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ v.val.length) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩
      ⦃ r back => Slice.Insts.ZeroizeZeroize.zeroize i r ⦃ z => (back z).val = Blank d a.val b.val v.val ⦄ ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice h.1 h.2) ?_
  rintro ⟨r, back⟩ ⟨-, e, e'⟩
  refine (spec_ok _).2 ?_
  simp only [Slice.Insts.ZeroizeZeroize.zeroize, each_ok (zeroize.Zeroize.Blanket.zeroize i) d (fun _ => hd), bind_tc_ok, spec_ok]
  have e : r.val.length = b.val - a.val := e
  show (back _).val = _
  rw [e']
  simp only [Slice.setSlice!, Slice.from_val, e]
  show v.val.setSlice! a.val _ = _
  refine List.ext_getElem (by simp [Blank]) fun k h1 h2 => ?_
  have hk : k < v.val.length := by simpa [Blank] using h2
  simp only [Blank, List.getElem_mapIdx, List.setSlice!, List.length_replicate, show min (b.val - a.val) (v.val.length - a.val) = b.val - a.val by omega]
  split
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]; simp
  · by_cases c : k < a.val
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp; congr 1; omega
theorem nats_blank (a n : ℕ) (v : List U8) : nats (Blank 0#u8 a (a + n) v) = wiped a n (nats v) := by
  refine List.ext_getElem (by simp [Blank, wiped, nats]) fun k h1 h2 => ?_
  simp only [Blank, wiped, nats, List.getElem_map, List.getElem_mapIdx]
  split <;> rfl
theorem areFp_blank (a n : ℕ) {v w} (h : AreFp v w) : AreFp (Blank (show fp.Fp from 0#u128) a (a + n) v) (wiped a n w) := by
  have l := h.length_eq
  refine List.forall₂_of_length_eq_of_get (by simp [Blank, wiped, l]) fun k h1 h2 => ?_
  simp only [Blank, wiped, List.get_eq_getElem, List.getElem_mapIdx]
  split
  · exact ⟨by simp [p], by simp [fpOf]⟩
  · exact List.Forall₂.get h (by simpa [Blank] using h1) (by simpa [wiped] using h2)
@[simp] theorem wiped_length {R : Type} [Zero R] (i n : ℕ) (l : List R) : (wiped i n l).length = l.length := by simp [wiped]
@[simp] theorem blank_length {T : Type} (d : T) (a b : ℕ) (l : List T) : (Blank d a b l).length = l.length := by simp [Blank]
theorem wiped_bits {i n : ℕ} {l : List ℕ} (h : ∀ b ∈ l, b ≤ 1) : ∀ b ∈ wiped i n l, b ≤ 1 := fun b hb => by
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hb
  split
  exacts [Nat.zero_le _, h _ (List.getElem_mem _)]
theorem IsGroup.sizes {g G} (h : IsGroup g G) : g.d.row.t.val = 25 ∧ g.d.row.n.val = 25 ∧ g.d.row.f.val = 12 ∧ (G.cell = 10 ∨ G.cell = 11) := by
  obtain ⟨r, -, -, -, l, hl, e1, e2⟩ := h.row
  rw [r.T, r.N, r.f, ← e1, ← e2]
  simp only [dealtLines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp
/-- The search finds a group that the rising list holds. -/
theorem seed_spec (hw : Words64) (g : groups.Groups) (x : U32) (hs : (nats g.groups.val).Pairwise (· < ·)) (i : ℕ) (σ : Bytes)
    (h1 : (nats g.groups.val)[i]? = some x.val) (h2 : (g.seeds.val.map (bytes ·.val))[i]? = some σ) :
    groups.Groups.seed g x ⦃ r => bytes r.val = σ ⦄ := by
  have mx := hw.max
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 h1
  have li' : i < g.groups.val.length := by simpa [nats] using li
  have ei' : (g.groups.val[i]).val = x.val := by simpa [nats] using ei
  have mono (a b : ℕ) (ha : a < b) (hb : b < g.groups.val.length) : (g.groups.val[a]).val < (g.groups.val[b]).val := by
    simpa [nats] using List.pairwise_iff_getElem.1 hs a b (by simp [nats]; omega) (by simpa [nats] using hb) ha
  have len : g.groups.val.length ≤ 2 ^ 32 := by
    have : ∀ k (h : k < g.groups.val.length), k ≤ (g.groups.val[k]).val := fun k => by
      induction k with
      | zero => simp
      | succ k ih => exact fun h => (ih (by omega)).trans_lt (mono k (k + 1) (by omega) h)
    by_contra c
    have := (this (2 ^ 32) (by omega)).trans_lt (g.groups.val[2 ^ 32]'(by omega)).hBounds
    simp at this
  unfold groups.Groups.seed
  refine spec_bind (Pₘ := fun low => low.val = i) ?_ fun low hl => ?_
  · unfold groups.Groups.seed_loop
    refine loop.spec_decr_nat (fun z : Usize × Usize => z.2.val - z.1.val)
      (fun z => z.1.val ≤ i ∧ i < z.2.val ∧ z.2.val ≤ g.groups.val.length) _ _ _ ?_ ⟨by simp, by simpa using li', by simp⟩
    rintro ⟨low, high⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    simp only [groups.Groups.seed_loop.body]
    step as ⟨d, hd⟩
    split
    · have : 1 < d.val := by scalar_tac
      step as ⟨s, hs⟩
      step as ⟨m, hm⟩
      have lm : m.val < g.groups.val.length := by omega
      step as ⟨y, hy⟩
      split
      · refine (spec_ok _).2 ⟨(?_ : m.val ≤ i), a2, a3, show high.val - m.val < high.val - low.val by omega⟩
        by_contra k
        have := mono i m.val (by omega) lm
        scalar_tac
      · refine (spec_ok _).2 ⟨a1, (?_ : i < m.val), lm.le, show m.val - low.val < high.val - low.val by omega⟩
        by_contra k
        rcases (not_lt.1 k).eq_or_lt with e | e
        · simp only [e] at hy; scalar_tac
        · have := mono m.val i e li'
          scalar_tac
    · exact (spec_ok _).2 (by scalar_tac)
  obtain ⟨ls, es⟩ := List.getElem?_eq_some_iff.1 h2
  have ls' : low.val < g.seeds.val.length := by simpa [hl] using ls
  step as ⟨y, hy⟩
  obtain rfl : x = y := UScalar.eq_of_val_eq (by simp only [hy, hl, ei'])
  step
  step as ⟨r, hr⟩
  simpa [hr, hl] using es
theorem parties_spec (g : groups.Groups) (x : U32) (hs : nats g.set.val = List.range 25) (hx : x.val < 2 ^ 25) :
    groups.Groups.parties g x ⦃ r => r.val = x.val ⦄ := by
  have l : g.set.val.length = 25 := by simpa [nats] using congrArg List.length hs
  unfold groups.Groups.parties groups.Groups.parties_loop
  refine index_loop _ (fun k (w : U64) => w.val = x.val % 2 ^ k) _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · intro k it it' w hk e hv
    have hk : k.val < 25 := by simpa [l] using hk
    simp only [groups.Groups.parties_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha, _⟩
    step as ⟨q, hq⟩
    have eq : q.val = k.val := by simpa [nats, hq] using List.getElem_of_eq hs (i := k.val) (by simp [nats]; omega)
    step as ⟨b, hb, _⟩
    refine ⟨_, rfl, ?_⟩
    have bit : (UScalar.cast .U64 (a &&& 1#u32)).val = x.val / 2 ^ k.val % 2 := by
      rw [U32.cast_U64_val_eq, UScalar.val_and, ha, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
    have sm : x.val / 2 ^ k.val % 2 * 2 ^ k.val < U64.size := by
      have : 2 ^ k.val < 2 ^ 25 := Nat.pow_lt_pow_right (by norm_num) hk
      have : x.val / 2 ^ k.val % 2 ≤ 1 := by omega
      rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]; nlinarith
    rw [UScalar.val_or, hb, hv, bit, eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt sm, Nat.mod_pow_succ, Nat.or_comm, Nat.mul_comm, Nat.add_comm,
      Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity))]
  · intro it it' w e hv
    simp only [groups.Groups.parties_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hv, show (alloc.vec.Vec.len g.set).val = 25 by simpa using l, Nat.mod_eq_of_lt hx]⟩

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
include c

theorem party_spec : glaze_helped.key.dealt.Key.party key ⦃ y => y.val = S.j ⦄ := (spec_ok _).2 c.isKey.place.1
theorem pair_spec (q : Usize) (hq : q.val < 25) : groups.Groups.pair key.groups q ⦃ s w => bytes s.val = S.pair q.val ∧ w.val = 2 ^ S.j ||| 2 ^ q.val ⦄ := by
  obtain ⟨p1, p2, p3⟩ := c.isKey.place
  obtain ⟨i, h1, h2⟩ := c.isKey.pairs.2 q.val hq
  have one (y : Usize) (hy : y.val < 25) : (1#u32 <<< y : Result U32) ⦃ r => r.val = 2 ^ y.val ⦄ := by
    step as ⟨r, hr, _⟩
    rw [hr, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (show y.val < 32 by omega)).trans_eq (by simp [U32.size, U32.numBits]))
  unfold groups.Groups.pair
  step with one _ (p1 ▸ p2) as ⟨a, ha⟩
  step with one q hq as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  have e : (a ||| b).val = 2 ^ S.j ||| 2 ^ q.val := by rw [UScalar.val_or, ha, hb, p1]
  step with seed_spec c.words _ (a ||| b) c.isKey.pairs.1 i _ (e ▸ h1) h2 as ⟨s, hs⟩
  step with parties_spec _ (a ||| b) p3 (e ▸ Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) p2) (Nat.pow_lt_pow_right (by norm_num) hq))
    as ⟨w, hw⟩
  exact ⟨hs, hw.trans e⟩
theorem draws_spec (pid : Digest) (b : Usize) (step : U8) (x) :
    dealt.session.draws key pid b step x ⦃ d => Gives d (S.draws (bytes pid.val) b.val (byte step) (bytes x.val)) 0 ⦄ := by
  unfold dealt.session.draws
  step with party_spec c as ⟨i, h0⟩
  step with pair_spec c i (h0 ▸ c.isKey.place.2.1) as ⟨own, _, h1, _⟩
  step with party_spec c as ⟨party, h2⟩
  simp only [lift, bind_tc_ok]
  step as ⟨a, h3⟩
  step as ⟨a1, h4⟩
  have n := named' "pingo/draw" (by simp)
  refine spec_mono (Glaze.draw_new_spec ⟨n.1, n.2.1, n.2.2.trans (by norm_num)⟩ _ (by simp)) fun d hd => ?_
  simpa [parts, h0, h1, h2, h3, h4, Signer.draws] using hd
theorem pool_draws_spec (pid : Digest) (step : U8) (x) :
    dealt.session.pool_draws key pid step x ⦃ d => Gives d (S.draws' (bytes pid.val) (byte step) (bytes x.val)) 0 ⦄ := by
  unfold dealt.session.pool_draws
  step with party_spec c as ⟨i, h0⟩
  step with pair_spec c i (h0 ▸ c.isKey.place.2.1) as ⟨own, _, h1, _⟩
  step with party_spec c as ⟨party, h2⟩
  simp only [lift, bind_tc_ok]
  step as ⟨a, h3⟩
  have n := named' "pingo/draw" (by simp)
  refine spec_mono (Glaze.draw_new_spec ⟨n.1, n.2.1, n.2.2.trans (by norm_num)⟩ _ (by simp)) fun d hd => ?_
  simpa [parts, h0, h1, h2, h3, Signer.draws'] using hd
theorem fix_runs (pid : Digest) (b : Usize) (seed) (n : Usize) (hn : n.val = S.size) :
    Runs (dealt.session.fix key pid b seed n) (S.fixes O (bytes pid.val) b.val (bytes seed.val)) fun r y =>
      r.1.val = y.map (·.1) ∧ r.2.val.val.map (bytes ·.val) = y.map (·.2) ∧ y.length = S.size ∧
      ∀ z ∈ y, FixedIn z.1 ∧ ∃ f i j, O.fix f i = some (z.1, j) := by
  unfold dealt.session.fix dealt.session.fix_loop Signer.fixes
  refine Runs.step ?_
  step with draws_spec c as ⟨d, hd⟩
  refine Runs.step ?_
  step as ⟨z, hz⟩
  rw [← hn, ← bind_pure (loop _ _)]
  refine Runs.map (Q := fun r y => r.1.val = y.1.map (·.1) ∧ r.2.val.val.map (bytes ·.val) = y.1.map (·.2) ∧ y.1.length = n.val ∧
    ∀ z ∈ y.1, FixedIn z.1 ∧ ∃ f i j, O.fix f i = some (z.1, j)) ?_ fun a y _ h => (spec_ok _).2 h
  refine Runs.draws_loop _ _ (fun xs j (x : glaze.draw.Draw × alloc.vec.Vec attempt.Fixed × zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) =>
    Gives x.1 (S.draws (bytes pid.val) b.val 4 (bytes seed.val)) j ∧ x.2.1.val = xs.map (·.1) ∧ x.2.2.val.val.map (bytes ·.val) = xs.map (·.2) ∧
    ∀ z ∈ xs, FixedIn z.1 ∧ ∃ f i j, O.fix f i = some (z.1, j)) _ n _ 0 ⟨hd, rfl, by rw [hz]; rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r1, v, w⟩ xs j hk e hl ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3
    have l1 : v.val.length = k.val := by rw [h2]; simpa using hl
    have l2 : w.val.val.length = k.val := by simpa [hl] using congrArg List.length h3
    simp only [dealt.session.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.map (c.meets.fix r1 _ j h1) ?_
    rintro ⟨f, r2⟩ ⟨f', j'⟩ hf ⟨rfl, g1, g2⟩
    simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨v1, hv⟩
    step with Glaze.key_spec r2 g1 as ⟨a, r3, ha, g3⟩
    step as ⟨w1, hw⟩
    refine ⟨_, rfl, g3, by simp [hv, h2], by simp [hw, h3, ha], fun z hz => ?_⟩
    rcases List.mem_append.1 hz with m | m
    exacts [h4 z m, List.mem_singleton.1 m ▸ ⟨g2, _, _, _, hf⟩]
  · rintro it it' ⟨r1, v, w⟩ xs j e hl ⟨h1, h2, h3, h4⟩
    simp only [dealt.session.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2, h3, hl, h4⟩
theorem first_twin_spec : dealt.session.first_twin ℓ ⦃ y => y.val = S.first ⦄ := by
  obtain ⟨l1, l2, -, -, -, l6⟩ := c.layout
  have mx := c.words.max
  unfold dealt.session.first_twin pingo.engine.Layout.count
  have : ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16 := by rw [l1, l2]; exact l6
  step as ⟨i, hi⟩
  simp only [pingo.params.SCORE_BITS]
  step as ⟨y, hy⟩
  rw [hy, hi, l1, l2]; rfl
theorem read_dealt_reads {d D r s} (hd : IsDeal d D) (h : Left r s) (len me : Usize) (hm : me.val = S.j) :
    Reading (fun a y => bytes a.1.val = y.1 ∧ bytes a.2.val = y.2 ∧ y.1.length = len.val ∧ y.2.length < 2 ^ 40)
      (dealt.session.read_dealt d len me r) r (S.dealt D len.val) s := by
  unfold dealt.session.read_dealt Signer.dealt Reading
  rw [run_bind]
  refine (take_reads h len).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
    refine Runs.step (spec_mono (((deals c.words).2 d D hd).2.1 me (hm ▸ c.isKey.place.2.1)) fun n ⟨n1, n2⟩ => ?_)
    rw [run_bind, ← hm, ← n1]
    refine (take_reads b3 n).bind (fun w r2 y s2 a1 a2 a3 _ => ?_) fun e r2 a1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact Runs.ok (y := Except.ok _) ⟨a1.trans b1, ⟨b2.1, a2.1, b2.2, a2.2 ▸ n2⟩, a3⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨a1.trans b1, rfl⟩
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok ⟨b1, rfl⟩
/-- The points from drafts of this signer. -/
theorem points_on {d D r y} (hd : IsDeal d D) (hq : D.dealer ≠ S.j) (hr : IsDrafts S.j r y) (root : Digest) (x : Slice U8) (s : Bytes) :
    Runs (deal.Deal.points d r root x) (D.points S.j y (bytes root.val) (bytes x.val) s).run
      (Res fun a z => IsPoints a z.1 ∧ z.2 = s ∧ z.1.1.length = D.residues ∧ z.1.2.length = D.small) := by
  have h := ((deals c.words).2 d D hd).2.2.2 r y root x (hr.1 ▸ c.isKey.place.2.1) (hr.1 ▸ hq.symm) hr.2
  rw [hr.1] at h
  rw [points_still _ _ _ _ _ s]
  rcases e : (D.points S.j y (bytes root.val) (bytes x.val) []).run with _ | _ | z <;> rw [e] at h
  · exact h
  · exact spec_mono h fun a ha => by cases a <;> exact ha
  · exact spec_mono h fun a ha => by cases a; exacts [⟨ha, rfl, points_length D _ _ _ _ [] z e⟩, ha]
theorem points_runs {d D} (hd : IsDeal d D) (ha : D.a = S.a) (hq : D.dealer ≠ S.j) (root : Digest) (x : Slice U8) (s : Bytes) :
    Runs (dealt.session.points key d root x) (S.pointsIn O D (bytes root.val) (bytes x.val) s).run
      (Res fun a y => IsPoints a y.1 ∧ y.2 = s ∧ y.1.1.length = D.residues ∧ y.1.2.length = D.small) := by
  unfold dealt.session.points Signer.pointsIn
  rw [run_bind, run_ends, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (c.meets.drafts d D hd (ha.trans c.isKey.group.plan.2.1.symm) (c.isKey.place.1 ▸ hq)) fun r y _ hr => ?_
  exact points_on c hd hq (c.isKey.place.1 ▸ hr) root x s
theorem forget_spec {tr r x} (h : PoolIs S O tr 25 (64 * S.blocks) r x) (b : Usize) (hb : b.val < S.blocks) (_hu : x.blocks[b.val]! = .used) :
    dealt.session.forget r ℓ b ⦃ r' => PoolIs S O tr 25 (64 * S.blocks) r' (S.forget x b.val) ⦄ := by
  obtain ⟨p1, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩, p3, p4, p5, p6, p7, p8, p9⟩ := h
  obtain ⟨l1, l2, l3, l4, -, l6⟩ := c.layout
  have mx := c.words.max
  dsimp only at q5 q6 q9
  have b1 : S.size * (b.val + 1) ≤ S.blocks * S.size := by rw [Nat.mul_comm S.blocks]; exact Nat.mul_le_mul_left _ hb
  have z8 : U8.Insts.ZeroizeDefaultIsZeroes.coredefaultDefaultInst.default = ok 0#u8 := rfl
  have zp : fp.Fp.Insts.ZeroizeDefaultIsZeroes.coredefaultDefaultInst.default = ok (show fp.Fp from 0#u128) := rfl
  have lo : r.passed.own.val.length = 13 * (S.blocks * S.size + S.blocks) + 160 := by rw [← q6, ← q3]; simp [nats]
  unfold dealt.session.forget
  simp only [pingo.params.SCORE_BITS]
  step as ⟨each, e1⟩
  step with first_twin_spec c as ⟨i, e2⟩
  unfold Signer.first at e2
  step as ⟨i1, e3⟩
  step as ⟨twins, e4⟩
  have e1 : each.val = 13 * S.size := by rw [e1, l2]
  have e3 : i1.val = 13 * b.val := e3
  have m1 : each.val * b.val = 13 * (S.size * b.val) := by rw [e1]; ring
  have m2 : each.val * (b.val + 1) = 13 * (S.size * b.val) + 13 * S.size := by rw [e1]; ring
  have m3 : S.size * (b.val + 1) = S.size * b.val + S.size := by ring
  step as ⟨i2, e5⟩
  step as ⟨i3, e6⟩
  step as ⟨i4, e7⟩
  rw [e6] at e7
  refine spec_bind (wipe_range _ _ z8 _ i2 i4 (by omega)) ?_
  rintro ⟨s, back⟩ hs
  refine spec_bind hs fun s1 w1 => ?_
  step as ⟨i5, e8⟩
  refine spec_bind (wipe_range _ _ z8 _ twins i5 (by rw [w1, blank_length]; omega)) ?_
  rintro ⟨s2, back1⟩ hs2
  refine spec_bind hs2 fun s3 w2 => ?_
  let W (l : List ℕ) := wiped (S.first + 13 * b.val) 13 (wiped (13 * S.size * b.val) (13 * S.size) l)
  have two (v : List U8) {a a' d d' : ℕ} (h1 : a = each.val * b.val) (h2 : a' = each.val * (b.val + 1)) (h3 : d = twins.val) (h4 : d' = twins.val + 13) :
      nats (Blank 0#u8 d d' (Blank 0#u8 a a' v)) = W (nats v) := by
    rw [h4, h3, nats_blank, h2, h1, m2, m1, nats_blank, e4, e2, e3, ← Nat.mul_assoc 13 S.size]; rfl
  have lp : r.passed.points.val.length = 25 := by rw [← q8, ← q4]; simp
  have lq : r.pooled.val.length = 25 := p6.length_eq.trans p7
  refine spec_bind (Pₘ := fun z => z.1.val.map (nats ·.val) = x.passed.points.map W ∧
    List.Forall₂ (fun v w => AreFp v.val w) z.2.val (x.pooled.map (wiped (128 + 13 * b.val) 13))) ?_ ?_
  · unfold dealt.session.forget_loop
    refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec fp.Fp)) => z.1.val.length = 25 ∧ z.2.val.length = 25 ∧
      ∀ i < 25, (∀ v ∈ z.1.val[i]?, nats v.val = if i < k then W x.passed.points[i]! else x.passed.points[i]!) ∧
        ∀ v ∈ z.2.val[i]?, AreFp v.val (if i < k then wiped (128 + 13 * b.val) 13 x.pooled[i]! else x.pooled[i]!)) _ _ _ _ (by simp)
      ⟨lp, lq, fun i hi => ⟨fun v hv => ?_, fun v hv => ?_⟩⟩ ?_ ?_
    · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hv
      rw [if_neg (by simp), ← q4, getElem!_pos _ _ (by simp; omega)]; simp
    · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hv
      rw [if_neg (by simp), getElem!_pos _ _ (by omega)]; exact p6.get (by omega) (by omega)
    · rintro k it it' ⟨v, v1⟩ hk e ⟨a1, a2, a3⟩
      have hk : k.val < 25 := by simpa [lq] using hk
      dsimp only at a1 a2 a3
      simp only [dealt.session.forget_loop.body, e, bind_tc_ok, uncurry_apply_pair, pingo.params.SCORE_BITS, pingo.params.KAPPA]
      step as ⟨v2, bk, f1, f2⟩
      have g1 := (a3 _ hk).1 v2 (by rw [f1]; exact List.getElem?_eq_getElem _)
      rw [if_neg (by omega)] at g1
      have l2 : v2.val.length = 13 * (S.blocks * S.size + S.blocks) + 160 := by
        rw [← q9 _ (List.getElem_mem (show k.val < _ by omega)), ← getElem!_pos x.passed.points k.val, ← g1]; simp [nats]
      step as ⟨j, f3⟩
      step as ⟨j1, f4⟩
      step as ⟨j2, f5⟩
      rw [f4] at f5
      refine spec_bind (wipe_range _ _ z8 _ j j2 (by omega)) ?_
      rintro ⟨t, bk1⟩ ht
      refine spec_bind ht fun t1 u1 => ?_
      subst f2
      have lk : k.val < (v.set k (bk1 t1)).val.length := by simp; omega
      step as ⟨v5, bk2, f6, f7⟩
      have f6 : v5 = bk1 t1 := by simpa using f6
      step as ⟨j3, f8⟩
      refine spec_bind (wipe_range _ _ z8 _ twins j3 (by rw [f6, u1, blank_length]; omega)) ?_
      rintro ⟨t2, bk3⟩ ht2
      refine spec_bind ht2 fun t3 u2 => ?_
      step as ⟨v6, bk4, f9, f10⟩
      have g2 := (a3 _ hk).2 v6 (by rw [f9]; exact List.getElem?_eq_getElem _)
      rw [if_neg (by omega)] at g2
      have l6 : v6.val.length = 288 + 13 * S.blocks := by
        rw [g2.length_eq, getElem!_pos x.pooled k.val (by omega), p8 _ (List.getElem_mem _)]; rfl
      step as ⟨j4, f11⟩
      step as ⟨j5, f12⟩
      step as ⟨j6, f13⟩
      step as ⟨j7, f14⟩
      step as ⟨j8, f15⟩
      have f12 : j5.val = 128 + 13 * b.val := by scalar_tac
      have f15 : j8.val = 128 + 13 * b.val + 13 := by scalar_tac
      refine spec_bind (wipe_range _ _ zp _ j5 j8 (by omega)) ?_
      rintro ⟨t4, bk5⟩ ht4
      refine spec_bind ht4 fun t5 u3 => (spec_ok _).2 ⟨_, rfl, by simp [f7, a1], by simp [f10, a2], fun i hi => ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
      · simp only [f7, alloc.vec.Vec.set_val_eq, List.set_set] at hw
        by_cases ei : k.val = i
        · subst ei
          obtain rfl : bk3 t3 = w := by simpa [List.getElem?_set_self (show k.val < v.val.length by omega)] using hw
          rw [if_pos (by omega), u2, f6, u1, two _ f3 f5 rfl f8, g1]
        · rw [(a3 i hi).1 w (by simpa [List.getElem?_set_ne ei] using hw)]; exact if_congr (by omega) rfl rfl
      · simp only [f10, alloc.vec.Vec.set_val_eq] at hw
        by_cases ei : k.val = i
        · subst ei
          obtain rfl : bk5 t5 = w := by simpa [List.getElem?_set_self (show k.val < v1.val.length by omega)] using hw
          rw [if_pos (by omega), u3, f12, f15]; exact areFp_blank _ _ g2
        · have := (a3 i hi).2 w (by simpa [List.getElem?_set_ne ei] using hw)
          rwa [if_congr (show i < k.val ↔ i < k.val + 1 by omega) rfl rfl] at this
    · rintro it it' ⟨v, v1⟩ e ⟨a1, a2, a3⟩
      simp only [dealt.session.forget_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      have n25 : (alloc.vec.Vec.len r.pooled).val = 25 := by simpa using lq
      rw [n25] at a3
      dsimp only at a1 a2 a3
      refine ⟨_, rfl, List.ext_getElem (by simp [a1, q8]) fun i h1 h2 => ?_, List.forall₂_of_length_eq_of_get (by simp [a2, p7]) fun i h1 h2 => ?_⟩
      · have hi : i < 25 := by simpa [a1] using h1
        have := (a3 i hi).1 _ (List.getElem?_eq_getElem (by omega))
        rw [if_pos hi, getElem!_pos x.passed.points i (by omega)] at this
        simpa using this
      · have hi : i < 25 := by simpa [a2] using h1
        have := (a3 i hi).2 _ (List.getElem?_eq_getElem (by omega))
        rw [if_pos hi, getElem!_pos x.pooled i (by omega)] at this
        simpa using this
  rintro ⟨v2, v3⟩ ⟨a1, a2⟩
  refine (spec_ok _).2 ⟨p1, ⟨q1, q2, ?_, a1, q5, by simpa [Signer.forget] using q6, wiped_bits (wiped_bits q7), by simpa [Signer.forget] using q8, fun v hv => ?_⟩,
    p3, p4, p5, a2, by simpa [Signer.forget] using p7, fun v hv => ?_, p9⟩
  · show nats (back1 s3).val = W _
    rw [w2, w1, two _ e5 e7 rfl e8, q3]
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    simpa using q9 w hw
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    simpa using p8 w hw
omit c [Dealing] in
theorem thirteen_spec (v : Slice U8) (i : Usize) (hi : i.val + 13 ≤ v.length) (hv : ∀ b ∈ v.val, b.val ≤ 1) :
    dealt.session.block.thirteen v i ⦃ y => y.val = thirteen (nats v.val) i.val ∧ y.val < 2 ^ 13 ⦄ := by
  unfold dealt.session.block.thirteen dealt.session.block.thirteen_loop
  have s13 : pingo.params.SCORE_BITS.val = 13 := by simp [pingo.params.SCORE_BITS]
  have hi' : i.val + 13 ≤ v.val.length := hi
  refine index_loop _ (fun k (w : U16) => w.val = ∑ l ∈ Finset.range k, (nats v.val)[i.val + l]! * 2 ^ l ∧ w.val < 2 ^ k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' w hk e ⟨h1, h2⟩
    rw [s13] at hk
    simp only [dealt.session.block.thirteen_loop.body, e, bind_tc_ok, lift]
    have := v.property
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    have y1 : y.val ≤ 1 := hv _ (hy ▸ List.getElem_mem _)
    step as ⟨z, hz, _⟩
    have p2 : 2 ^ k.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ez : z.val = 2 ^ k.val * y.val := by
      rw [hz, U8.cast_U16_val_eq, Nat.shiftLeft_eq, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by rw [show U16.size = 2 ^ 16 by simp [U16.size, U16.numBits]]; nlinarith)
    have ew : (w ||| z).val = 2 ^ k.val * y.val + w.val := by rw [UScalar.val_or, ez, Nat.or_comm, Nat.two_pow_add_eq_or_of_lt h2]
    refine ⟨_, rfl, ?_, by rw [ew, pow_succ]; nlinarith⟩
    rw [ew, Finset.sum_range_succ, ← h1, getElem!_pos (nats v.val) _ (by simp [nats]; omega)]
    simp only [nats, List.getElem_map, hy, ha]; ring
  · intro it it' w e hw
    simp only [dealt.session.block.thirteen_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [s13] at hw
    exact ⟨_, rfl, hw⟩
omit c [Dealing] in
theorem digest_at_spec (v : Slice U8) (i : Usize) (hi : i.val + 64 ≤ v.length) :
    dealt.session.digest_at v i ⦃ y => bytes y.val = ((bytes v.val).drop i.val).take 64 ⦄ := by
  unfold dealt.session.digest_at
  have := v.property
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨j, hj⟩
  step as ⟨s1, h1, l1⟩
  step as ⟨s2, h2⟩
  rw [Glaze.back_val _ _ (by rw [h2]; scalar_tac), h2, h1]
  simp [bytes, List.slice, hj]
theorem unmask_spec (x y : Slice fp.Fp) (u v) (hx : AreFp x.val u) (hy : AreFp y.val v) (h : u.length ≤ v.length) :
    dealt.session.unmask x y ⦃ r => AreFp r.val (added u v) ⦄ := by
  have lx := hx.length_eq
  have ly := hy.length_eq
  unfold dealt.session.unmask dealt.session.unmask_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec fp.Fp) => AreFp w.val ((added u v).take k)) _ _ _ _ (by simp) .nil ?_ ?_
  · intro k it it' w hk e hw
    have hk : k.val < x.val.length := by simpa using hk
    have lw : w.val.length = k.val := by rw [hw.length_eq]; simp [added]; omega
    have := x.property
    simp only [dealt.session.unmask_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with ((residue_calls c.words).1 a b u[k.val] v[k.val] (by rw [ha]; exact List.Forall₂.get hx hk (by omega)) (by rw [hb]; exact List.Forall₂.get hy (i := k.val) (by omega) (by omega))).1 as ⟨z, hz⟩
    step as ⟨w1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [h1, List.take_succ_eq_append_getElem (by simp [added]; omega)]
    exact List.rel_append hw (.cons (by simpa [added] using hz) .nil)
  · intro it it' w e hw
    simp only [dealt.session.unmask_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [added]; omega)] at hw⟩

end Refine.PingoHelped.Dealt
