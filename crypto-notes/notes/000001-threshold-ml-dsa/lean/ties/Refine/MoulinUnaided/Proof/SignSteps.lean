import Refine.MoulinUnaided.Statement.Sign
import Refine.MoulinUnaided.Proof.Driver
import Refine.MoulinUnaided.Proof.Plays
import Refine.MoulinUnaided.Proof.OpenW
import Refine.MoulinUnaided.Proof.OpenV
import Refine.MoulinUnaided.Proof.Respond
import Refine.MoulinUnaided.Proof.Assemble
import Refine.MoulinUnaided.Proof.Lifting
/-! # src/sign.rs: the steps of a request -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

/-! ## Loops that pop, and pieces of sums -/
theorem yields_pop {T} : ∀ (l : List T) (v : alloc.vec.Vec T), v.val = l.reverse → Rust.Yields (alloc.vec.Vec.pop Global) v l
  | [], v, h => by
    obtain ⟨r, e, h1, -⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global v)
    exact .nil (s' := r.2) (by rw [e, show r = (r.1, r.2) from rfl, h1, h]; rfl)
  | x :: l, v, h => by
    obtain ⟨r, e, h1, h2⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global v)
    exact .cons (s' := r.2) (by rw [e, show r = (r.1, r.2) from rfl, h1, h]; simp) (yields_pop l _ (by rw [h2, h]; simp))
/-- A loop that pops the values xs in their first order, where the model holds ts. I reads the part that is done. -/
theorem pop_loop {T U σ β : Type} {R : T → U → Prop} {xs ts} (h : List.Forall₂ R xs ts)
    (body : alloc.vec.Vec T × σ → Result (ControlFlow (alloc.vec.Vec T × σ) β)) (I : List (U × ℕ) → σ → Prop) (post : β → Prop)
    {v : alloc.vec.Vec T} (hv : v.val = xs.reverse) {s} (h0 : I [] s)
    (hs : ∀ pre x t v v' s, pre.length < ts.length → R x t → alloc.vec.Vec.pop Global v = ok (some x, v') → I pre s →
      body (v, s) ⦃ r => ∃ s', r = cont (v', s') ∧ I (pre ++ [(t, pre.length)]) s' ⦄)
    (hd : ∀ v v' s, alloc.vec.Vec.pop Global v = ok (none, v') → I ts.zipIdx s → body (v, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (v, s) ⦃ post ⦄ := by
  have hl := h.length_eq
  refine yields_loop body xs (fun pre s => I (ts.zipIdx.take pre.length) s) post
    (fun v v' s e hI => hd v v' s e (by rwa [List.take_of_length_le (by simp [hl])] at hI)) ?_ (yields_pop xs v hv) [] s rfl h0
  rintro pre x rest v v' s rfl e hI
  have lt : pre.length < ts.length := by rw [← hl]; simp
  have r : R x ts[pre.length] := by simpa using h.get (i := pre.length) (by simp) lt
  have n : (ts.zipIdx.take pre.length).length = pre.length := by simp [lt.le]
  refine spec_mono (hs _ x _ v v' s (n.symm ▸ lt) r e hI) ?_
  rintro _ ⟨s', rfl, h'⟩
  refine .inl ⟨s', rfl, ?_⟩
  rw [n] at h'
  rwa [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem (by simpa using lt), List.getElem_zipIdx,
    zero_add]
theorem reversed_spec {T} (v : alloc.vec.Vec T) : sign.reversed v ⦃ r => r.val = v.val.reverse ⦄ := by
  unfold sign.reversed sign.reversed_loop
  refine yields_loop _ v.val.reverse (fun pre (o : alloc.vec.Vec T) => o.val = pre) _ (fun s s' o e h => ?_)
    (fun pre x rest s s' o a e h => ?_) (yields_pop _ v (by simp)) [] _ rfl rfl <;>
    simp only [sign.reversed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨_, rfl, h⟩
  · have := congrArg List.length a
    refine spec_bind (alloc.vec.Vec.push_spec o x ?_) fun r hr => (spec_ok _).2 (.inl ⟨_, rfl, by rw [hr, h]⟩)
    have := v.property; simp_all; omega
theorem Holding.length {ty m} {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) : l.length = v.length := by
  simpa [nats] using congrArg List.length h
theorem Holding.append {ty m} {a b : List (UScalar ty)} {u v : List (ZMod m)} (h : Holding a u) (h' : Holding b v) :
    Holding (a ++ b) (u ++ v) := by simp_all [Holding, nats]
theorem Holding.of {ty m n} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) : Holding l (List.ofFn x) := by
  simpa [Holding, Below, List.map_ofFn, Function.comp_def] using h
theorem Holding.word {ty m} {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) {i} (hi : i < l.length) :
    Word l[i]! (v.getD i 0) := by
  have := congrArg (·[i]?) h
  have hv : i < v.length := h.length ▸ hi
  simpa [nats, hi, hv, Word] using this
theorem Holding.chunk {l : List U64} {v : List Fp} (h : Holding l v) {n k} (hk : n * k + n ≤ l.length) :
    Below P (l.slice (n * k) (n * k + n)) (chunk n v k) := by
  refine List.ext_getElem (by simp [nats, List.slice]; omega) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  have := h.word (i := n * k + i) (by omega)
  rw [getElem!_pos l _ (by omega)] at this
  simpa [nats, List.slice, Wire.chunk, Word] using this
/-- An array filled from a slice. -/
theorem piece_spec {N : Usize} {n} (hN : N.val = n) {s : Slice U64} {g : Fin n → Fp} (hs : Below P s.val g) {β}
    {f : Array U64 N → Result β} {Q} (h : ∀ a, Below P a.val g → f a ⦃ Q ⦄) :
    (do let (t, back) ← Std.lift (Array.to_slice_mut (Array.repeat N moulin_core.field.Fp.ZERO))
        let t ← core.slice.Slice.copy_from_slice moulin_core.field.Fp.Insts.CoreMarkerCopy t s
        f (back t)) ⦃ Q ⦄ := by
  have := hs.length
  simp only [Std.lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨t, ht⟩
  exact h _ (by simpa [ht, Array.from_slice, this, hN] using hs)
theorem whole_array {T N} (a : Array T N) : ∃ y : Slice T, core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok y ∧ y.val = a.val := ⟨a.to_slice, rfl, by simp⟩
theorem len_1280 [Ext] : moulin_core.fips.LEN_L = ok 1280#usize := by
  obtain ⟨r, e, h⟩ := spec_imp_exists len_l_spec
  rw [e]; congr 1; scalar_tac
theorem zipIdx_eq {α} (l : List α) : l.zipIdx = (List.range' 0 l.length).filterMap fun k => l[k]?.map (·, k) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.zipIdx_append, List.length_append, List.length_singleton, List.range'_concat, List.filterMap_append, ih]
    congr 1
    · exact List.filterMap_congr fun k hk => by simp at hk; simp [List.getElem?_append_left hk]
    · simp
theorem ascii_lit (s : String) (t : Bytes) (h : (s.toList.flatMap String.utf8EncodeChar).length ≤ 2 ^ 32 - 1 := by decide)
    (e : ((s.toList.flatMap String.utf8EncodeChar).map fun b => ⟨b.toNat, b.toNat_lt⟩) = t := by decide) :
    bytes (Rust.toStr s).val = t := (toStr_bytes s h).trans e

variable [X : Ext] (w : Wide) {O : Calls} (hO : Answers O)
include w hO
theorem bind_picks_spec {c ch} (h : ChannelIs c ch) (p : Slice (alloc.vec.Vec U8)) (hp : p.val.length ≤ 32) :
    binding.bind_picks c p ⦃ c' => ChannelIs c' { ch with dg := O.digest "pick" (ch.dg :: owned p.val) } ⦄ := by
  have := usize_big
  unfold binding.bind_picks binding.bind_picks_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun v hv => ?_
  refine spec_bind (append_loop (owned ·.val) (fun i => owned [p.val[i]!]) 1 (fun _ => True) _ (by simp) trivial
    (fun _ _ _ => by simp [owned]) (fun i it it' t _ hi e _ _ n => ?_)
    fun it it' t e => by simp only [binding.bind_picks_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun r hr => ?_
  · simp only [binding.bind_picks_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at _ (show i.val < p.val.length by simpa using hi)]
    refine spec_bind (to_vec_spec _) fun x hx => spec_bind (alloc.vec.Vec.push_spec t x ?_) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, trivial, by simp [hy, owned, hx]⟩
    simp [owned, alloc.slice.Slice.into_vec] at n; omega
  · refine spec_bind (hO.owned _ _) fun d hd => (spec_ok _).2 { h with dg := ?_ }
    have e : owned r.val = ch.dg :: owned p.val := by
      rw [hr.2, show (Slice.len p).val - (0#usize).val = p.val.length by simp, show (0#usize).val = 0 from rfl,
        flatMap_range p.val fun x => owned [x]]
      simp [owned, alloc.slice.Slice.into_vec, hv, ← h.dg, ← List.map_eq_flatMap]
    rw [hd, show bytes labels.PICK.val = purpose "pick" by unfold labels.PICK; exact ascii_lit _ _]
    simp [Calls.digest, e]
omit X w hO in
theorem values_fine {ps n} (h : n ≤ 2 ^ 20) : (Field.values n).Fine ps :=
  ⟨by simp [Field.values], by simp [Field.values], by simpa [Field.values] using (sane_small (by omega)).2, fun _ => rfl,
    fun _ _ e => by cases e⟩
omit w hO in
theorem one_field {f : wire.Field} {ps n} (hf : fieldOf f = .values n ∧ f.route = .Summed) (h : n ≤ 2 ^ 20) :
    FieldsAre [f] ps [.values n] :=
  ⟨by simp [hf.1], by simp, by simpa using values_fine h, by simp [hf.2]⟩
theorem padded_spec {s : sign.Signing} {ch} (h : ChannelIs s.channel ch) (hr : s.round.val ≤ 3) {x : alloc.vec.Vec U64}
    {v : List Fp} (hx : Holding x.val v) (hn : v.length ≤ 2 ^ 20) : sign.Signing.padded s x ⦃ r =>
      RoundIs r.1 ch (padded O ch (s.round.val + 1) v) ∧ ∃ i : U8, i.val = s.round.val + 1 ∧ r.2 = { s with round := i } ⦄ := by
  unfold sign.Signing.padded binding.pad_online channel.Round.new
  refine spec_bind (U8.add_spec (by scalar_tac)) fun i hi => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok,
    Std.uncurry_apply_pair, secret_deref, LawfulMonad.bind_assoc]
  refine spec_bind (to_vec_spec _) fun d hd => ?_
  refine spec_bind (add_zero_p w hO h (s := "online") (by unfold labels.ONLINE; exact ascii_lit _ _) (by simp)
    (v := v) hx (by omega)) fun z hz => ?_
  have hi' : i.val = s.round.val + 1 := by simpa using hi
  have e : owned (Array.make 2#usize [alloc.slice.Slice.into_vec (Array.make 1#usize [i]).to_slice, d]).to_slice.val =
      [le 1 (s.round.val + 1), ch.dg] := by
    simp [owned, alloc.slice.Slice.into_vec, hd, ← h.dg, ← hi', le_eq, bytes]
    simp [Rust.le, byte, Fin.ext_iff, Nat.mod_eq_of_lt (show i.val < 256 from (byte i).2)]
  rw [e] at hz
  have hl : z.val.length = v.length := by rw [hz.length]; simp [Chan.pad]
  unfold Wide at w
  refine spec_bind (values_spec _) fun f hf => spec_bind (write_values_p (by simpa using hz) (by simp [Chan.pad]; omega))
    fun y hy => (spec_ok _).2 ⟨⟨?_, by simp [padded, owned, alloc.slice.Slice.into_vec, hy], ?_⟩, i, hi', rfl⟩
  · simpa [padded, alloc.slice.Slice.into_vec] using one_field (by simpa [hl] using hf) hn
  · refine .cons (fun _ c => ?_) .nil
    simp only [Field.values] at c
    simp [Field.values, Field.sent, c, Field.entryOf, packMod, Form.len, Form.mod, Chan.pad]

/-! ## The four steps -/
variable {H : Bytes → Out} (hH : Reads H) {f : Fixed} {msg} {L : online.Loaded} (hL : ∀ t, LoadedIs (f.setting t) L)
  {s : sign.Signing} (hm : Gives H (digest call f.pk msg) (bytes s.mu.val)) {x : Slice U64} {v : List Fp} (hx : Holding x.val v)
omit w hO in
include hH hL hm in
theorem pick_spec' {a t W} (ha : SentWIs (f.setting t) a) {y : Slice U64} (hy : Below P y.val W) {u : alloc.vec.Vec U64}
    (hu : u.val.length ≤ 32) (hp : s.picked.val.length ≤ 32) :
    sign.Signing.pick s a L y u ⦃ r => match f.shareV H msg t W with
      | none => r = (alloc.vec.Vec.new U8, s, u)
      | some (p, z) => bytes r.1.val = le 2 p.offset ++ p.ct ∧ (∃ c, Word c z ∧ r.2.2.val = u.val ++ [c]) ∧
          ∃ b q, SentVIs (f.setting t) H (bytes s.mu.val) W p b ∧ q.val = s.picked.val ++ [b] ∧ r.2.1 = { s with picked := q } ⦄ := by
  have := usize_big
  unfold sign.Signing.pick
  refine piece_spec (by rfl) hy fun y' hy' => spec_bind (openV H hH _ a L s.mu y' _ ha (hL t) hy') fun o ⟨m, h1, h2⟩ => ?_
  have e : f.shareV H msg t W = m := by unfold Fixed.shareV Fixed.mu; rw [value_eq hm]; exact value_eq h1
  rw [e]
  cases h2 with
  | none => exact (spec_ok _).2 rfl
  | @some r m h2 =>
    obtain ⟨b, c⟩ := r; obtain ⟨p, z⟩ := m
    have hk := h2.1.pick.holds
    simp only [online.SentV.impl.pick, Std.lift, bind_tc_ok]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun y1 e1 => spec_bind (extend_spec _ _ (by simp [e1]; omega)) fun y2 e2 =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun u1 e3 => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun q e4 =>
      (spec_ok _).2 ⟨?_, ⟨c, h2.2, e3⟩, b, q, h2.1, e4, rfl⟩
    have lt := p.offset.isLt
    have : (UScalar.cast .U16 b.pick.offset).val = p.offset.val := by have := hk.1; scalar_tac
    rw [e2, e1, le_eq, ← this, ← u16_to_le, ← hk.2.2.1]; simp [bytes]
/-- The pick and the share of v of attempt k, on the returned sums. -/
def got (H : Bytes → Out) (f : Fixed) (msg : Bytes) (v : List Fp) : Item × ℕ → Option (Chosen × Fp) := fun (t, k) =>
  (f.shareV H msg t (chunk 768 v k)).map fun (p, z) => (Chosen.mk t (chunk 768 v k) p, z)
def zOf (f : Fixed) (v : List Fp) : Chosen × ℕ → List Fp := fun (c, k) => List.ofFn (f.shareZ c (coords.symm (chunk 3 v k)))
def pickBytes : Option (Chosen × Fp) → Bytes := fun | some (c, _) => le 2 c.p.offset ++ c.p.ct | none => []
omit w hO in
theorem fclone (a) : moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes.coremarkerCopyInst.cloneInst.clone a = ok a := rfl
include hH hL hm hx in
theorem open_v_spec {ch ts} (hc : ChannelIs s.channel ch) (hr : s.round.val = 1)
    (ho : List.Forall₂ (fun x t => SentWIs (f.setting t) x) s.opened.val ts) (hp : s.picked.val = []) (few : ts.length ≤ 32)
    (hv : v.length = 768 * ts.length) : sign.Signing.open_v s L x ⦃ r =>
      let g := ts.zipIdx.map (got H f msg v); let ch' := { ch with dg := O.digest "pick" (ch.dg :: g.map pickBytes) }
      ChannelIs r.2.channel ch' ∧ r.2.mu = s.mu ∧ r.2.checked = s.checked ∧ r.2.signatures = s.signatures ∧
      if g.reduceOption = [] then r.1 = .Done else ∃ R, r.1 = .Round R ∧ RoundIs R ch' (padded O ch' 2 (g.reduceOption.map (·.2))) ∧
        r.2.round.val = 2 ∧ List.Forall₂ (fun x c => SentVIs (f.setting c.t) H (bytes s.mu.val) c.W' c.p x) r.2.picked.val
          (g.reduceOption.map (·.1)) ⦄ := by
  have := usize_big; have hl := hx.length
  unfold sign.Signing.open_v sign.Signing.open_v_loop
  refine spec_bind (core.mem.take_spec _ _ _ rfl) fun ⟨a, e⟩ ha => ?_
  obtain ⟨rfl, rfl⟩ : a = s.opened ∧ e = alloc.vec.Vec.new _ := by simpa using ha
  simp only [Std.uncurry_apply_pair, secret_new, bind_tc_ok]
  refine spec_bind (reversed_spec _) fun o hrev => ?_
  let I (pre : List (Item × ℕ)) (z : sign.Signing × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U64) : Prop :=
    owned z.2.1.val = (pre.map (got H f msg v)).map pickBytes ∧
    Holding z.2.2.val ((pre.map (got H f msg v)).reduceOption.map (·.2)) ∧ ∃ q : alloc.vec.Vec _,
      z.1 = { s with opened := alloc.vec.Vec.new _, picked := q } ∧ List.Forall₂
        (fun x c => SentVIs (f.setting c.t) H (bytes s.mu.val) c.W' c.p x) q.val ((pre.map (got H f msg v)).reduceOption.map (·.1))
  refine spec_bind (pop_loop ho _ I (I ts.zipIdx) hrev ⟨rfl, rfl, s.picked, rfl, by rw [hp]; exact .nil⟩
    (fun pre a t o o' ⟨s', pk, sh⟩ lt ra e ⟨h1, h2, q, h3, h4⟩ => ?_) fun o o' z e h => ?_) fun ⟨s', pk, sh⟩ ⟨h1, h2, q, h3, h4⟩ => ?_
  · dsimp only at h1 h2 h3
    have n : pk.val.length = pre.length := by simpa [owned] using congrArg List.length h1
    have short := (List.reduceOption_length_le (pre.map (got H f msg v)))
    have n2 := h2.length; have n4 := h4.length_eq
    simp only [List.length_map] at short n2 n4
    simp only [sign.Signing.open_v_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, packed_val,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i, hi⟩; step as ⟨j, hj⟩; step as ⟨y, hy⟩
    have hy : Below P y.val (chunk 768 v pre.length) := by
      rw [hy, show i.val = 768 * pre.length by scalar_tac, show j.val = 768 * pre.length + 768 by scalar_tac]
      exact hx.chunk (by omega)
    subst h3
    refine spec_bind (pick_spec' (s := { s with opened := _, picked := q }) hH hL hm ra hy (by omega) (by dsimp only; omega)) fun ⟨b, s'', u⟩ hr => ?_
    refine spec_bind (alloc.vec.Vec.push_spec pk b (by omega)) fun pk' hpk => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I, List.map_append, List.map_cons, List.map_nil, got]
    rcases es : f.shareV H msg t (chunk 768 v pre.length) with _ | ⟨p, z⟩ <;> simp only [es] at hr
    · cases hr
      exact ⟨by simp [hpk, owned, pickBytes] at h1 ⊢; exact h1, by simpa [List.reduceOption_append] using h2, q, rfl,
        by simpa [List.reduceOption_append] using h4⟩
    · obtain ⟨e1, ⟨c, hc, e2⟩, b', q', hb, e3, rfl⟩ := hr
      refine ⟨by simp [hpk, owned, pickBytes, e1] at h1 ⊢; exact h1, ?_, q', rfl, ?_⟩
      · rw [e2]; simpa [List.reduceOption_append] using h2.append (b := [c]) (v := [z]) (by simpa [Holding, nats, Word] using hc)
      · rw [e3]; simpa [List.reduceOption_append] using List.rel_append h4 (.cons hb .nil)
  · obtain ⟨s', pk, sh⟩ := z
    simp only [sign.Signing.open_v_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  dsimp only at h1 h2 h3; subst h3
  have n : pk.val.length = ts.length := by simpa [owned] using congrArg List.length h1
  have short := (List.reduceOption_length_le (ts.zipIdx.map (got H f msg v)))
  have n4 := h4.length_eq
  simp only [List.length_map, List.length_zipIdx] at short n4
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (bind_picks_spec w hO hc _ (by simp; omega)) fun c hc' => ?_
  rw [show owned (alloc.vec.Vec.deref pk).val = owned pk.val by simp, h1] at hc'
  refine spec_bind (Pₘ := fun b => b = true ↔ q.val.length = 0) (by simp [alloc.vec.Vec.is_empty]) fun emp hemp => ?_
  split
  · have : (ts.zipIdx.map (got H f msg v)).reduceOption = [] := List.length_eq_zero_iff.1 (n4 ▸ hemp.1 ‹_›)
    exact (spec_ok _).2 ⟨hc', rfl, rfl, rfl, by rw [if_pos this]⟩
  · have : (ts.zipIdx.map (got H f msg v)).reduceOption ≠ [] := fun c => by rw [c] at n4; exact ‹¬ _› (hemp.2 n4)
    refine spec_bind (padded_spec w hO (s := { s with opened := _, picked := q, channel := c }) hc' (by simp [hr]) h2
      (by simp; omega)) fun ⟨R, s'⟩ ⟨k1, i, k2, k3⟩ => (spec_ok _).2 ?_
    obtain rfl : s' = _ := k3
    simp only [hr] at k1 k2
    exact ⟨hc', rfl, rfl, rfl, by rw [if_neg this]; exact ⟨R, rfl, k1, k2, h4⟩⟩
include hL hx in
theorem open_check_spec {ch mu cs} (hc : ChannelIs s.channel ch) (hr : s.round.val = 2)
    (ho : List.Forall₂ (fun x (c : Chosen) => SentVIs (f.setting c.t) H mu c.W' c.p x) s.picked.val cs) (hp : s.checked.val = [])
    (few : cs.length ≤ 32) (hv : v.length = cs.length) : sign.Signing.open_check s L x ⦃ r =>
      r.2.channel = s.channel ∧ r.2.mu = s.mu ∧ r.2.signatures = s.signatures ∧ r.2.round.val = 3 ∧
      (∃ R, r.1 = .Round R ∧ RoundIs R ch (padded O ch 3
        (cs.zipIdx.flatMap fun (c, k) => List.ofFn (coords (f.shareCheck c (v.getD k 0)))))) ∧
      List.Forall₂ (fun x c => SentCheckIs (f.setting c.t) H mu c.W' c.p x) r.2.checked.val cs ⦄ := by
  have := usize_big; have hl := hx.length; have := ho.length_eq; have := keys_val
  unfold sign.Signing.open_check sign.Signing.open_check_loop
  refine spec_bind (core.mem.take_spec _ _ _ rfl) fun ⟨a, e⟩ ha => ?_
  obtain ⟨rfl, rfl⟩ : a = s.picked ∧ e = alloc.vec.Vec.new _ := by simpa using ha
  simp only [Std.uncurry_apply_pair, secret_new, bind_tc_ok]
  refine spec_bind (reversed_spec _) fun o hrev => spec_bind (Usize.mul_spec (by simp [hrev, keys_val]; omega)) fun _ _ => ?_
  let I (pre : List (Chosen × ℕ)) (z : alloc.vec.Vec online.SentCheck × alloc.vec.Vec U64) : Prop :=
    Holding z.2.val (pre.flatMap fun (c, k) => List.ofFn (coords (f.shareCheck c (v.getD k 0)))) ∧
      List.Forall₂ (fun x c => SentCheckIs (f.setting c.t) H mu c.W' c.p x) z.1.val (pre.map (·.1))
  have len3 (pre : List (Chosen × ℕ)) := length_flatMap_le (l := pre) (c := 3)
    (g := fun (c, k) => List.ofFn (coords (f.shareCheck c (v.getD k 0)))) fun _ _ => by simp
  refine spec_bind (pop_loop ho _ I (I cs.zipIdx) hrev ⟨rfl, by rw [hp]; exact .nil⟩
    (fun pre a c o o' ⟨ck, sh⟩ lt ra e ⟨h1, h2⟩ => ?_) fun o o' ⟨ck, sh⟩ e h => ?_) fun ⟨ck, sh⟩ ⟨h1, h2⟩ => ?_
  · have n : ck.val.length = pre.length := by simpa using h2.length_eq
    have := h1.length; have := len3 pre
    simp only [sign.Signing.open_check_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair,
      slice_at x (i := alloc.vec.Vec.len ck) (by simp; omega)]
    refine spec_bind (openCheck _ H mu c.W' c.p a L.params _ _ ra (hL c.t).params (hx.word (by simp; omega)))
      fun ⟨b, z⟩ ⟨k1, k2⟩ => ?_
    simp only [Std.uncurry_apply_pair, secret_deref, bind_tc_ok]
    obtain ⟨y, ey, hy⟩ := whole_array z
    rw [ey, bind_tc_ok]
    refine spec_bind (secret_extend _ fclone sh y (by simp [hy] at *; omega)) fun sh' k3 =>
      spec_bind (alloc.vec.Vec.push_spec ck b (by omega)) fun ck' k4 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [k3, List.flatMap_append]; exact h1.append (by simpa [hy, n, Fixed.shareCheck, Fixed.setting] using Holding.of k2)
    · rw [k4, List.map_append]; exact List.rel_append h2 (.cons k1 .nil)
  · simp only [sign.Signing.open_check_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  have := len3 cs.zipIdx
  refine spec_bind (padded_spec w hO (s := { s with picked := _, checked := ck }) hc (by simp [hr]) h1 (this.trans (by rw [List.length_zipIdx]; omega)))
    fun ⟨R, s'⟩ ⟨k1, i, k2, k3⟩ => (spec_ok _).2 ?_
  obtain rfl : s' = _ := k3
  simp only [hr] at k1 k2
  exact ⟨rfl, rfl, rfl, k2, ⟨R, rfl, k1⟩, by simpa using h2⟩
include hx in
theorem respond_spec {ch mu cs} (hc : ChannelIs s.channel ch) (hr : s.round.val = 3) (hq : ch.party = f.party)
    (ho : List.Forall₂ (fun x (c : Chosen) => SentCheckIs (f.setting c.t) H mu c.W' c.p x) s.checked.val cs)
    (few : cs.length ≤ 32) (hv : v.length = 3 * cs.length) {k : Slice U32} (hk : f.party → Below q k.val f.ks) :
    sign.Signing.respond s k x ⦃ r => r.2.channel = s.channel ∧ ∃ R, r.1 = .Last R ∧ if ch.party then RoundIs R ch (padded O ch 4
        (cs.zipIdx.flatMap (zOf f v)))
      else RoundIs R ch ⟨[.values (1280 * cs.length)], [[]]⟩ ∧ ∃ i : U8, i.val = 4 ∧ r.2 = { s with round := i } ⦄ := by
  have := usize_big; have hl := hx.length; have := ho.length_eq
  unfold sign.Signing.respond sign.Signing.respond_loop
  simp only [len_1280, bind_tc_ok, hc.party]
  split
  swap
  · rename_i np
    refine spec_bind (U8.add_spec (by scalar_tac)) fun i hi => spec_bind (Usize.mul_spec (by simp; omega)) fun n hn =>
      spec_bind (values_spec _) fun g hg => ?_
    simp only [Std.lift, bind_tc_ok, channel.Round.silent]
    refine spec_bind (with_first_spec w _ _) fun R ⟨k1, k2⟩ => (spec_ok _).2 ⟨rfl, R, rfl, ⟨?_, ?_, .cons (fun c => absurd c np) .nil⟩,
      i, by scalar_tac, rfl⟩
    · simpa [k1, alloc.slice.Slice.into_vec] using one_field (n := 1280 * cs.length) (by rw [← show n.val = 1280 * cs.length by scalar_tac]; exact hg) (by omega)
    · simpa [alloc.slice.Slice.into_vec, owned] using k2
  rename_i hp
  have hk := hk (hq ▸ hp)
  refine spec_bind (core.mem.take_spec _ _ _ rfl) fun ⟨a, e⟩ ha => ?_
  obtain ⟨rfl, rfl⟩ : a = s.checked ∧ e = alloc.vec.Vec.new _ := by simpa using ha
  simp only [Std.uncurry_apply_pair, secret_new, bind_tc_ok]
  refine spec_bind (reversed_spec _) fun o hrev => spec_bind (Usize.mul_spec (by simp; omega)) fun _ _ => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift, Array.to_slice_mut, bind_tc_ok,
    Std.uncurry_apply_pair]
  have := hk.length
  step as ⟨t, ht⟩
  let I (pre : List (Chosen × ℕ)) (z : alloc.vec.Vec U64 × Usize) : Prop := z.2.val = 3 * pre.length ∧
    Holding z.1.val (pre.flatMap (zOf f v))
  have lenz (pre : List (Chosen × ℕ)) := length_flatMap_le (l := pre) (c := 1280)
    (g := zOf f v) fun _ _ => List.length_ofFn.le
  refine spec_bind (pop_loop ho _ I (fun z => Holding z.val (cs.zipIdx.flatMap (zOf f v))) hrev ⟨rfl, rfl⟩
    (fun pre a c o o' ⟨z, i⟩ lt ra e ⟨h1, h2⟩ => ?_) fun o o' ⟨z, i⟩ e h => ?_) fun z h1 => ?_
  · have l1 := h2.length; have := lenz pre
    dsimp only at h1 l1
    simp only [sign.Signing.respond_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at x (i := i) (by omega), secret_deref]
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i1 e1 => ?_
    have e1 : i1.val = 3 * pre.length + 1 := by simpa [h1] using e1
    rw [slice_at x (by omega), bind_tc_ok]
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i2 e2 => ?_
    have e2 : i2.val = 3 * pre.length + 2 := by simpa [h1] using e2
    rw [slice_at x (by omega), bind_tc_ok]
    refine spec_bind (respond _ H mu c.W' c.p a _ (coords.symm (chunk 3 v pre.length)) _ f.ks ra (hq.symm.trans hp) (Elt.make ?_ ?_ ?_)
      (by simpa [ht, Array.from_slice, hk.length] using hk)) fun y hy => ?_
    · simpa [chunk, h1] using hx.word (i := i.val) (by omega)
    · simpa [chunk, e1] using hx.word (i := i1.val) (by omega)
    · simpa [chunk, e2] using hx.word (i := i2.val) (by omega)
    have := hy.length
    refine spec_bind (secret_extend _ fclone z _ (by simp; omega)) fun z' k3 => spec_bind (Usize.add_spec (by rw [keys_val]; omega))
      fun i' k4 => (spec_ok _).2 ⟨_, rfl, by simp [k4, keys_val, h1]; ring, ?_⟩
    rw [k3, List.flatMap_append]; exact h2.append (by
      rw [List.flatMap_singleton, show (alloc.vec.Vec.deref y).val = y.val by simp]; exact Holding.of hy)
  · simp only [sign.Signing.respond_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, h.2⟩
  have := lenz cs.zipIdx
  refine spec_bind (padded_spec w hO (s := { s with checked := alloc.vec.Vec.new _ }) hc (by simp [hr]) h1 (this.trans (by rw [List.length_zipIdx]; omega)))
    fun ⟨R, s'⟩ ⟨k1, i, k2, k3⟩ => (spec_ok _).2 ?_
  obtain rfl : s' = _ := k3
  simp only [hr] at k1
  exact ⟨rfl, R, rfl, k1⟩
omit w hO in
include hH hL hm hx in
theorem assemble_loop {cs} (ho : List.Forall₂ (fun x (c : Chosen) => SentCheckIs (f.setting c.t) H (bytes s.mu.val) c.W' c.p x) s.checked.val cs)
    (few : cs.length ≤ 32) (hv : v.length = 1280 * cs.length) (h0 : s.signatures.val = []) {u : alloc.vec.Vec U64} (hu : u.deref = x) :
    sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop ⟨0#usize, alloc.vec.Vec.len s.checked⟩ s L u ⦃ r =>
      r.channel = s.channel ∧ owned r.signatures.val =
        (cs.zipIdx.filterMap fun (c, k) => f.signature H msg c (chunk 1280 v k)).map sigBytes ⦄ := by
  have := usize_big; have hl := hx.length; have hn := ho.length_eq
  unfold sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop
  let g (k : ℕ) : List Bytes := (cs[k]?.bind fun c => (f.signature H msg c (chunk 1280 v k)).map sigBytes).toList
  refine spec_mono (append_loop (fun r : sign.Signing => owned r.signatures.val) g 1
    (fun r => r.channel = s.channel ∧ r.mu = s.mu ∧ r.checked = s.checked) _ (by simp) ⟨rfl, rfl, rfl⟩
    (fun _ _ _ => by simp only [g]; exact Option.length_toList_le) (fun i it it' t _ hi e ⟨j1, j2, j3⟩ _ n => ?_) fun it it' t e => by
      simp only [sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair])
    fun r ⟨j, hr⟩ => ⟨j.1, ?_⟩
  · have hi : i.val < cs.length := by simpa [hn] using hi
    simp only [sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair,
      sign.Signing.assemble, len_1280, hu, Std.lift, Array.to_slice_mut, LawfulMonad.bind_assoc]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨y, hy⟩
    have hy : Below P y.val (chunk 1280 v i.val) := by
      rw [hy, show a.val = 1280 * i.val by scalar_tac, show c.val = 1280 * i.val + 1280 by scalar_tac]
      exact hx.chunk (by omega)
    have := hy.length
    step as ⟨z, hz⟩
    have hi' : i.val < s.checked.val.length := by omega
    rw [j3, j2]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ i hi') fun sc hsc => ?_
    refine spec_bind (assembles H hH (f.setting cs[i.val].t) msg cs[i.val].W' cs[i.val].p sc L.key s.mu _ (chunk 1280 v i.val) (by rw [hsc]; exact ho.get hi' hi)
      (hL _).key hm (by simpa [hz, Array.from_slice, this] using hy)) fun o ⟨m, h1, h2⟩ => ?_
    have eg : g i.val = (m.map sigBytes).toList := by
      simp only [g, List.getElem?_eq_getElem hi, Option.bind_some, Fixed.signature]; rw [← value_eq h1]; rfl
    rw [eg, ← h2]
    cases o with
    | none => simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, j1, j2, j3, by simp⟩
    | some σ =>
      simp only [LawfulMonad.bind_assoc, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec t.signatures σ (by simp [owned, h0] at n; omega)) fun r hr => (spec_ok _).2
        ⟨_, rfl, j1, rfl, rfl, by simp [hr, owned]⟩
  · rw [hr, h0, List.map_filterMap, show cs.zipIdx = (List.range' 0 cs.length).filterMap fun k => cs[k]?.map (·, k) from ?_,
      List.filterMap_filterMap, List.filterMap_eq_flatMap_toList]
    · simp only [owned, List.map_nil, List.nil_append, g, Slice.len, alloc.vec.Vec.len_val, hn]
      refine List.flatMap_congr fun k _ => ?_
      cases cs[k]? <;> rfl
    · exact zipIdx_eq cs
omit X w hO in
theorem absorb_same {ch : Chan} (h : ch.task = none) (l) : ch.absorb O l = { ch with dg := l.digest O ch.dg } := by
  simp only [Chan.absorb, h]
omit X w hO in
theorem values_length {ch l n} (hF : Landed.Formed l ch) (hn : ch.parties.new = 0) (hp : ch.party → ch.place ∈ ch.parties.places .all)
    (hf : l.fields = [.values n]) : (l.values P 0).length = n ∧ (l.common.getD 0 []).length = (Form.mod P n).len := by
  have := ((hF.2 0 (.values n) (by simp [hf])).1 fun p => .inl (by
    have := hp p; simp [Parties.places, hn] at this; simpa [Parties.IsNew] using this))
  have e : (Field.values n).common ch.parties = [.mod P n] := by simp [Field.common, Field.values, Form.summed, Form.mod]
  rw [e] at this
  exact ⟨(pack_read count_P this).1, by simpa using this.1⟩
/-- The steps meet the specification, so both drivers do. -/
theorem signing_meets {H} (hH : Reads H) {f c p b} (hp : PreparedIs p b)
    (same : b.ch.sid = c.sid → b.ch.place = c.place → b.fixed.party = f.party → b.fixed = f) :
    Meets (·.channel) (fun s c => { s with channel := c }) (SigningIs H f c) signingCode O (signing O H b) p
      (fun _ _ => True) fun l s => owned l.val = s.map sigBytes where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  keep s ch st fs c h := by
    obtain ⟨msg, fl⟩ := st; cases fl <;> exact ⟨h, h⟩
  first _ _ _ _ h t := (t h.2.2.1).elim
  hand s ch st g x h _ _ _ _ := by
    refine ⟨fun f hf _ _ e => ?_, (spec_ok _).2 List.Forall₂.nil⟩
    obtain ⟨msg, fl⟩ := st
    have : ∃ n, g.fields = [.values n] := by
      obtain ⟨-, -, -, -, -, -, -, h⟩ := h
      cases fl <;> simp only [FlightIs] at h
      · exact ⟨_, h.2.2.2.2.2⟩
      · exact ⟨_, h.2.2.2.2⟩
      · exact ⟨_, h.2.2.2⟩
      · exact ⟨_, h.2.2.2⟩
    obtain ⟨n, hn⟩ := this
    rw [hn, List.mem_singleton] at hf; subst hf; cases e
  step s ch st L l h hc hL hF := by
    obtain ⟨msg, fl⟩ := st
    obtain ⟨h1, h2, h3, h4, h5, hm, h6, h7⟩ := h
    rw [absorb_same h3] at hc ⊢
    dsimp only at hm h7
    show sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step s p L ⦃ _ ⦄
    unfold sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step
    have own : (do let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 p.channel.sid s.channel.sid
                   let own : Bool ← if b then ok (p.channel.place = s.channel.place) else ok false
                   if own then ok (p.channel.is_party = s.channel.is_party) else ok false : Result Bool) =
        ok (decide (b.ch.sid = ch.sid ∧ b.ch.place = ch.place ∧ b.ch.party = ch.party)) := by
      have e1 := hc.sid; have e2 := hc.place; have e3 := hc.party
      dsimp only at e1 e2 e3
      rw [array_eq, ← hp.channel.sid, ← hp.channel.place, ← hp.channel.party, ← e1, ← e2, ← e3]
      have a' : bytes p.channel.sid.val = bytes s.channel.sid.val ↔ p.channel.sid = s.channel.sid :=
        ⟨fun h => by first | exact Array.ext _ _ (bytes_inj.1 h) | exact Array.ext (bytes_inj.1 h) | exact (Array.eq_iff _ _).2 (bytes_inj.1 h) | exact Array.val_injective (bytes_inj.1 h), fun h => h ▸ rfl⟩
      simp only [a', ← UScalar.eq_equiv]
      by_cases a : p.channel.sid = s.channel.sid <;> by_cases b : p.channel.place = s.channel.place <;>
        simp only [a, b, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, bind_tc_ok, true_and, false_and]
    simp only [← LawfulMonad.bind_assoc] at own ⊢
    rw [own]
    simp only [LawfulMonad.bind_assoc, bind_tc_ok, check_eq, signing, check, decide_eq_true_eq]
    by_cases c : b.ch.sid = ch.sid ∧ b.ch.place = ch.place ∧ b.ch.party = ch.party
    swap
    · simp only [c, if_false]; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]; exact (spec_ok _).2 rfl
    simp only [c, and_self, if_true]
    obtain rfl := same (c.1.trans h1) (c.2.1.trans h2) (hp.party.symm.trans (c.2.2.trans h5))
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
    have vals n (hn : n ≤ 2 ^ 20) (e : l.fields = [.values n]) : channel.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        L 0#usize ⦃ x => Holding x.deref.val (l.values P 0) ∧ (l.values P 0).length = n ⦄ := by
      have := values_length hF h4 (fun q => (hc.keys q).1) e
      exact spec_mono (values_p w hL (by simp [e]) (by
        rw [show (0#usize).val = 0 from rfl, this.2]; simp [Form.len, Form.mod, bitsOf_P]; omega)) fun x hx => ⟨by simpa using hx, this.1⟩
    have mu : b.fixed.mu H msg = bytes s.mu.val := value_eq hm
    cases fl <;> simp only [FlightIs] at h7 <;> simp only [ok_bind]
    · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h7
      refine spec_bind (vals _ (by omega) k6) fun x ⟨hx, hn⟩ => ?_
      rw [if_pos (by scalar_tac)]
      refine spec_bind (open_v_spec w hO hH hp.loaded hm hx hc k1 k2 k3 k5 hn) fun ⟨N, s'⟩ ⟨a1, a2, a3, a4, a5⟩ => (spec_ok _).2 ?_
      dsimp only at a2 a3 a4 a5
      split_ifs at a5 with e
      · rw [if_pos (by exact e)]
        obtain rfl : N = _ := a5
        refine ⟨_, rfl, a1, rfl, ?_⟩
        simp only [Left]
        split_ifs
        · exact (spec_ok _).2 trivial
        · exact spec_bind (core.mem.take_spec _ _ _ rfl) fun ⟨u, _⟩ hu => (spec_ok _).2 (by cases hu; simp [Ends, a4, h6, owned, pure, Except.pure])
      · rw [if_neg (by exact e)]
        obtain ⟨R, rfl, b1, b2, b3⟩ := a5
        have short := (List.reduceOption_length_le (_root_.List.zipIdx _ |>.map (got H b.fixed msg (l.values P 0)))).trans_eq
          (by rw [List.length_map, List.length_zipIdx]) |>.trans k5
        exact ⟨_, rfl, a1, rfl, b1, h1, h2, h3, h4, h5, a2 ▸ hm, a4 ▸ h6, b2, a2 ▸ b3, a3 ▸ k4, (List.length_map _).trans_le short, by simp [padded]⟩
    · obtain ⟨k1, k2, k3, k4, k5⟩ := h7
      refine spec_bind (vals _ (by omega) k5) fun x ⟨hx, hn⟩ => ?_
      rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]
      refine spec_bind (open_check_spec w hO hp.loaded hx hc k1 k2 k3 k4 hn) fun ⟨N, s'⟩ ⟨a1, a2, a3, a4, ⟨R, a5, a6⟩, a7⟩ =>
        (spec_ok _).2 ⟨_, rfl, a1 ▸ hc, rfl, ?_⟩
      obtain rfl : N = _ := a5
      refine ⟨a6, h1, h2, h3, h4, h5, a2 ▸ hm, a3 ▸ h6, a4, a2 ▸ a7, k4, ?_⟩
      simp [padded, List.length_flatMap, Function.comp_def, mul_comm]
    · obtain ⟨k1, k2, k4, k5⟩ := h7
      refine spec_bind (vals _ (by omega) k5) fun x ⟨hx, hn⟩ => ?_
      rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac)]
      simp only [secret_deref, bind_tc_ok]
      refine spec_bind (respond_spec w hO hx hc k1 h5 k2 k4 hn fun q => by simpa using hp.share q)
        fun ⟨N, s'⟩ ⟨a1, R, a2, a3⟩ => (spec_ok _).2 ?_
      obtain rfl : N = _ := a2
      dsimp only at a3 ⊢
      split_ifs at a3 ⊢ with q
      · exact ⟨_, rfl, a1 ▸ hc, rfl, a3, fun n => absurd q n⟩
      · obtain ⟨a3, i, hi, rfl⟩ := a3
        exact ⟨_, rfl, hc, rfl, a3, fun _ => ⟨h1, h2, h3, h4, h5, hm, h6, hi, k2, k4, rfl⟩⟩
    · obtain ⟨k1, k2, k4, k5⟩ := h7
      refine spec_bind (vals _ (by omega) k5) fun x ⟨hx, hn⟩ => ?_
      rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
      refine spec_bind (assemble_loop hH hp.loaded hm hx k2 k4 hn h6 rfl) fun s' ⟨a1, a2⟩ => (spec_ok _).2 ⟨_, rfl, a1 ▸ hc, rfl, ?_⟩
      simp only [Left]
      split_ifs
      · exact (spec_ok _).2 trivial
      · exact spec_bind (core.mem.take_spec _ _ _ rfl) fun ⟨u, _⟩ hu => (spec_ok _).2 (by cases hu; exact a2)
omit hO in
theorem rounds : Rounds := fun _ hH _ _ _ _ hp same =>
  ⟨(signing_meets w answers hH hp same).party w answers, (signing_meets w answers hH hp same).coordinator w answers⟩
end Refine.MoulinUnaided.Wire
