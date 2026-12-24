import Refine.MoulinHelped.Core.Proof.Encode.Decode
import Refine.MoulinHelped.Core.Proof.Fips.Key
import Refine.MoulinHelped.Core.Proof.Statistic.Factors
import Refine.MoulinHelped.Proof.Sign.Phase
import Refine.MoulinHelped.Proof.Wire.Back
import Rust.MoulinMajority.Funs.Sign
open Common Refine.Moulin MoulinHelped
/-! # The request, and the start of an online phase -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H : Here G} {keep : OutputShares} {p : ReadyBatch} {b : sign.Batch}

theorem left_spec (h : ReadyAs role pub b H keep p) :
    sign.Batch.left b ⦃ r => nats r.val = (List.range H.l.task.attempts).filter (p.image · ≠ none) ⦄ := by
  have h32 := h.toLoaded.plain.2.2.1
  have hc := h.count
  unfold sign.Batch.left sign.Batch.left_loop
  refine Rust.range_loop _ H.l.task.attempts (fun i (v : alloc.vec.Vec U8) => nats v.val = (List.range i).filter (p.image · ≠ none)) _ _ _
    (by simpa using hc) (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have lv : v.val.length ≤ i.val := by
      have := congrArg List.length hv
      rw [nats_length] at this; exact this ▸ (List.length_filter_le ..).trans (by simp)
    simp only [sign.Batch.left_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    have ha := h.attempts i (by omega)
    rw [show b.attempts.val[i.val]'(by omega) = o by rw [eo]] at ha
    rw [List.range_succ, List.filter_append, ← hv]
    generalize ez : p.image i.val = z at ha
    cases ha with
    | none => exact (spec_ok _).2 ⟨v, rfl, by simp [ez]⟩
    | some _ =>
      simp only [Option.isSome_some, if_true, Std.lift, bind_tc_ok]
      step as ⟨v', ev⟩
      refine ⟨v', rfl, ?_⟩
      have : (UScalar.cast .U8 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      simp [ev, ez, this, nats]
  · intro it v e hv
    simp only [sign.Batch.left_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
theorem counted_nats (l : List U8) : counted (nats l) = .ofNat 256 l.length :: bytes l := by
  rw [counted, nats_length]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, List.singleton_append, List.cons.injEq, true_and,
      nats, List.flatMap_cons, bytes_cons] at ih ⊢
    exact ⟨Fin.ext (Nat.mod_eq_of_lt (byte a).isLt), ih⟩
theorem counted_eq (s : Slice U8) (h : s.val.length < Usize.max) : committee.counted s ⦃ r => bytes r.val = counted (nats s.val) ⦄ := by
  unfold committee.counted
  simp only [Std.lift, bind_tc_ok]
  step as ⟨v, ev⟩
  have lv : v.val.length = 1 := by rw [ev]; rfl
  step as ⟨w, ew⟩
  rw [ew, ev, counted_nats, bytes_append]
  simp only [Array.val_to_slice, Array.make, Array.from_val, bytes_cons, bytes_nil, List.singleton_append, List.cons.injEq, and_true]
  exact Fin.ext (UScalar.cast_val_eq ..)
theorem Loaded.rid (h : Loaded role b H keep p) : bytes b.ch.session.val = H.l.sid := h.ch.session (by have := h.past; show H.l.n ≠ 0; omega)
theorem Loaded.rid_length (h : Loaded role b H keep p) : H.l.sid.length = 64 := by rw [← h.rid]; simp
theorem request_raw (mx : Usize.max = 2 ^ 64 - 1) (b : sign.Batch) (ts m : Slice U8) (hm : m.val.length < 2 ^ 60) (hts : ts.val.length < 2 ^ 60)
    {kind : Slice U8} {k : Fin 256} (hk : bytes kind.val = [k]) :
    sign.Batch.request b ts m kind ⦃ r => bytes r.val = encode [bytes b.ch.session.val, counted (nats ts.val), bytes m.val, [k]] ⦄ := by
  have lr : (bytes b.ch.session.val).length = 64 := by simp
  have lk : kind.val.length = 1 := by simpa using congrArg List.length hk
  unfold sign.Batch.request
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (counted_eq ts (by omega)) fun v ev => ?_
  have lv : (counted (nats ts.val)).length = ts.val.length + 1 := by rw [counted_nats]; simp
  have e : parts (Array.to_slice (Array.make 3#usize [Array.to_slice b.ch.session, v.deref, m])).val =
      [bytes b.ch.session.val, counted (nats ts.val), bytes m.val] := by
    rw [← ev, ← Gate.deref_val v]; simp [parts, Array.make]
  have room : Code.roomOf [bytes b.ch.session.val, counted (nats ts.val), bytes m.val] < 2 ^ 62 := by
    simp only [Code.roomOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lr, lv, bytes_length]; omega
  have sh : Code.ShortParts [bytes b.ch.session.val, counted (nats ts.val), bytes m.val] := by
    simp only [Code.short_cons, lr, lv, bytes_length]; exact ⟨by omega, by omega, by omega, Code.short_nil⟩
  refine spec_bind (encode_spec' _ (e ▸ sh) (by rw [e]; omega)) fun w ew => ?_
  simp only [secret_deref, bind_tc_ok]
  step as ⟨r, er⟩
  have : core.slice.Slice.is_empty kind = ok false := by simp [core.slice.Slice.is_empty, ← List.length_eq_zero_iff, lk]
  rw [this, bind_tc_ok, if_neg nofun]
  have e' : parts (Array.to_slice (Array.make 1#usize [kind])).val = [[k]] := by simp [parts, Array.make, hk]
  refine spec_bind (encode_spec' _ (by rw [e']; exact Code.short_cons.2 ⟨by simp, Code.short_nil⟩) (by rw [e', mx]; simp [Code.roomOf])) fun u eu => ?_
  have l1 : r.val.length ≤ 2 ^ 62 := by rw [er, Gate.deref_val, ← bytes_length, ew, e]; exact (Code.encode_le_room sh).trans room.le
  have l2 : (alloc.vec.Vec.val u).length ≤ 16 := by rw [← bytes_length, eu, e']; exact (Code.encode_le_room (Code.short_cons.2 ⟨by simp, Code.short_nil⟩)).trans (by simp [Code.roomOf])
  refine spec_mono (extend_spec r _ (by rw [Gate.deref_val]; omega)) fun z ez => ?_
  rw [ez, bytes_append, er, Gate.deref_val, Gate.deref_val, ew, eu, e, e', ← Code.encode_append]; rfl
theorem request_spec (h : Loaded role b H keep p) (ts m : Slice U8) (hm : m.val.length < 2 ^ 60) (hts : ts.val.length < 2 ^ 60)
    {kind : Slice U8} {k : Fin 256} (hk : bytes kind.val = [k]) :
    sign.Batch.request b ts m kind ⦃ r => bytes r.val = encode [H.l.sid, counted (nats ts.val), bytes m.val, [k]] ⦄ :=
  h.rid ▸ request_raw h.ch.group.sound.max b ts m hm hts hk
theorem branch_kind {early skew ch} (h : ChannelIs role early skew ch H) (hn : H.l.n ≠ 0) (ts m : Slice U8) {kind : Slice U8} {k : Fin 256}
    (hk : bytes kind.val = [k]) : channel.Channel.branch (X := X.ext) ch ts m kind ⦃ r => ChannelIs role false 0 r
      { H with l := { H.l with start := H.l.n, digest := hashed X "sign" [H.l.digest, bytes ts.val, bytes m.val, [k]] } } ∧ Closed r ⦄ := by
  have lk : kind.val.length = 1 := by simpa using congrArg List.length hk
  unfold channel.Channel.branch
  refine spec_bind (Pₘ := fun r : channel.Channel => _ ∧ Closed r) h.rest_spec fun r ⟨h1, h2⟩ => ?_
  step as ⟨c, hc⟩
  rw [if_neg (by simp [hc, ← List.length_eq_zero_iff, lk])]
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (hash_hashed X label_sign _) fun a ha => (spec_ok _).2 ⟨?_, h2⟩
  exact ⟨h1.group, h1.member, h1.me, h1.session, fun _ => by simp [ha, parts, h.view hn, hk], h1.round, h1.small, h1.keys, h1.own,
    h1.runs, h1.erased, h1.tail⟩
/-- The request names the batch, the message m, the kind k and the rising attempts ts, which are left. -/
def Admits (H : Here G) (p : ReadyBatch) (request m : Bytes) (k : Fin 256) (ts : List ℕ) : Prop :=
  request = encode [H.l.sid, counted ts, m, [k]] ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none
/-- The state in which the phase starts, and the state after its first message. -/
def opened (X : Tables) (H : Here G) (d : ℕ → Moulin.Fp) (ts : List ℕ) (m : Bytes) (k : Fin 256) : Here G :=
  { H with
    l := { H.l with
      runBelow := .inr 0, digest := hashed X "sign" [H.l.digest, counted ts, m, [k]], start := H.l.n, attempts := ts.length, live := 0, picks := []
      fast := decide (k = 1) }
    full := 0, asked := (counted ts).tail, masked := d }
def firstSent (X : Tables) (H : Here G) (d : ℕ → Moulin.Fp) (ts : List ℕ) (m : Bytes) : Here G := (opened X H d ts m 2).sending {} H.l.task.parties false false .other
def less (p : ReadyBatch) (ts : List ℕ) : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
def muAt (X : Tables) (p : ReadyBatch) (m : Bytes) : Bytes := Fips.muOf X.core.H (p.key.pk p.A) m
theorem ReadyAs.low (h : ReadyAs role pub b H keep p) {τ} (e : p.image τ ≠ none) : τ < b.attempts.val.length ∧ τ < 32 := by
  have := h.toLoaded.plain.2.2.1; have := h.count
  have : ¬ H.l.task.attempts ≤ τ := fun u => e (h.beyond τ u)
  omega
theorem ReadyAs.small (h : ReadyAs role pub b H keep p) : b.attempts.val.length ≤ 256 := by
  have := h.toLoaded.plain.2.2.1; have := h.count
  omega
theorem numbered_of (h : b.attempts.val.length ≤ 256) : sign.Batch.numbered b = ok true := congrArg ok (decide_eq_true (by scalar_tac))
theorem numbered_not (h : ¬ b.attempts.val.length ≤ 256) : sign.Batch.numbered b = ok false := congrArg ok (decide_eq_false (by scalar_tac))
theorem ReadyAs.numbered (h : ReadyAs role pub b H keep p) : sign.Batch.numbered b = ok true := numbered_of h.small
theorem ReadyAs.left (h : ReadyAs role pub b H keep p) (τ : ℕ) :
    p.image τ ≠ none ↔ ∃ u : τ < b.attempts.val.length, b.attempts.val[τ].isSome := by
  have (u : τ < b.attempts.val.length) : p.image τ ≠ none ↔ b.attempts.val[τ].isSome := by
    have := h.attempts τ u
    generalize p.image τ = z at this ⊢; generalize b.attempts.val[τ] = o at this ⊢
    cases this <;> simp
  exact ⟨fun e => ⟨(h.low e).1, (this _).1 e⟩, fun ⟨u, e⟩ => (this u).2 e⟩
theorem Admits.asked {request m k ts} (a : Admits H p request m k ts) (h : ReadyAs role pub b H keep p) : Asked ts :=
  ⟨a.2.1, a.2.2.1, fun τ hτ => (h.low (a.2.2.2 τ hτ)).2⟩
theorem counted_back (l : List ℕ) (h : ∀ τ ∈ l, τ < 32) : (counted l).tail.map (·.val) = l := by
  show (l.flatMap (le 1)).map (·.val) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := h a (by simp)
    rw [List.flatMap_cons, List.map_append, ih fun τ u => h τ (by simp [u])]
    show [a / 256 ^ 0 % 256] ++ l = _
    rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]; rfl
theorem counted_inj {l l' : List ℕ} (h : ∀ τ ∈ l, τ < 32) (h' : ∀ τ ∈ l', τ < 32) (e : counted l = counted l') : l = l' := by
  rw [← counted_back l h, e, counted_back l' h']
theorem Admits.unique {request m k ts ts'} (a : Admits H p request m k ts) (a' : Admits H p request m k ts') (h : ReadyAs role pub b H keep p)
    (hl : request.length < 2 ^ 61) : ts = ts' := by
  have := Code.encode_inj (Code.short_of_length (a.1 ▸ hl)) (Code.short_of_length (a'.1 ▸ hl)) (a.1.symm.trans a'.1)
  simp only [List.cons.injEq, true_and, and_true] at this
  exact counted_inj (a.asked h).low (a'.asked h).low this
/-- The test that the numbers rise and name attempts that are left. -/
theorem free_spec (h : ∀ τ, p.image τ ≠ none ↔ ∃ u : τ < b.attempts.val.length, b.attempts.val[τ].isSome) (nb : alloc.vec.Vec U8) (h1 : 1 < nb.val.length) :
    sign.Batch.spend_loop0 ⟨1#usize, nb.len⟩ b nb true ⦃ r => r.1 = b ∧
      (r.2 = true ↔ (nats nb.val.tail).Pairwise (· < ·) ∧ ∀ τ ∈ nats nb.val.tail, p.image τ ≠ none) ⦄ := by
  let f (i : ℕ) := (nats nb.val).getD i 0
  let P (i : ℕ) := (i = 1 ∨ f (i - 1) < f i) ∧ p.image (f i) ≠ none
  have fa (i : ℕ) (hi : i < nb.val.length) : f i = nb.val[i].val := by simp [f, nats, hi]
  unfold sign.Batch.spend_loop0
  refine index_loop _ (fun k (x : Bool) => 1 ≤ k ∧ (x = true ↔ ∀ j, 1 ≤ j → j < k → P j)) _ _ _ _ (by simpa using h1.le)
    ⟨le_rfl, by simp; omega⟩ ?_ ?_
  · rintro i it it' x hi e ⟨lo, hx⟩
    replace hi : i.val < nb.val.length := by simpa using hi
    suffices sign.Batch.spend_loop0.body b nb it x ⦃ r => ∃ x', r = .cont (it', x') ∧ (x' = true ↔ x = true ∧ P i.val) ⦄ by
      refine spec_mono this ?_
      rintro _ ⟨x', rfl, e'⟩
      refine ⟨x', rfl, by omega, e'.trans ⟨fun ⟨a, c⟩ j l u => ?_, fun a => ⟨hx.2 fun j l u => a j l (by omega), a _ lo (by omega)⟩⟩⟩
      by_cases c' : j = i.val
      · exact c' ▸ c
      · exact hx.1 a j l (by omega)
    simp only [sign.Batch.spend_loop0.body, e, bind_tc_ok]
    step as ⟨n, en⟩
    replace en : n.val = f i.val := by rw [fa _ hi, en]
    have cn : (UScalar.cast .Usize n).val = n.val := by scalar_tac
    have held : (if UScalar.cast .Usize n < b.attempts.len then do
          let o1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option sign.Attempt)) b.attempts (UScalar.cast .Usize n)
          ok (ControlFlow.cont (it', core.option.Option.is_some o1))
        else ok (.cont (it', false)) : Result (ControlFlow (Span × Bool) (sign.Batch × Bool))) ⦃ r =>
        ∃ x', r = .cont (it', x') ∧ (x' = true ↔ p.image (f i.val) ≠ none) ⦄ := by
      split <;> rename_i c
      · have c' : n.val < b.attempts.val.length := by scalar_tac
        step as ⟨o, eo⟩
        rw [← en, h, eo]
        simp [cn, c']
      · exact (spec_ok _).2 ⟨_, rfl, by simpa using by_contra fun u => c (by obtain ⟨_, -⟩ := (h _).1 u; scalar_tac)⟩
    simp only [Std.lift, bind_tc_ok]
    cases x
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    rw [if_pos rfl]
    split <;> rename_i c
    · exact spec_mono held fun _ ⟨x', e1, e2⟩ => ⟨x', e1, e2.trans ⟨fun u => ⟨rfl, .inl (by scalar_tac), u⟩, fun u => u.2.2⟩⟩
    · have : i.val ≠ 1 := fun u => c (by scalar_tac)
      step as ⟨j, ej⟩
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      replace eu : u.val = f (i.val - 1) := by rw [fa _ (by omega), eu]; simp only [ej]
      replace ew : w.val = f i.val := by rw [fa _ hi, ew]
      split <;> rename_i c'
      · exact spec_mono held fun _ ⟨x', e1, e2⟩ => ⟨x', e1, e2.trans ⟨fun v => ⟨.inr (by scalar_tac), v⟩, fun v => v.2⟩⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff, P]; rintro ⟨a | a, -⟩ <;> scalar_tac⟩
  · rintro it it' x e ⟨-, hx⟩
    simp only [sign.Batch.spend_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, hx.trans ?_⟩
    have g (j : ℕ) (hj : j < (nats nb.val.tail).length) : (nats nb.val.tail)[j] = f (j + 1) := by
      rw [fa _ (by simp at hj; omega)]; simp [nats]
    have ln : nb.len.val = (nats nb.val.tail).length + 1 := by simp; omega
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem, List.forall_mem_iff_getElem, ln]
    refine ⟨fun a => ⟨fun j hj => ?_, fun j hj => g j hj ▸ (a (j + 1) (by omega) (by omega)).2⟩, fun ⟨a, c⟩ j l u => ⟨?_, ?_⟩⟩
    · rw [g, g]; exact (a (j + 2) (by omega) (by omega)).1.resolve_left (by omega)
    · by_cases c1 : j = 1
      · exact .inl c1
      · have := a (j - 2) (by omega)
        rw [g, g, show j - 2 + 1 = j - 1 by omega, show j - 1 + 1 = j by omega] at this
        exact .inr this
    · have := c (j - 1) (by omega)
      rwa [g, show j - 1 + 1 = j by omega] at this
/-- The named attempts leave the batch. -/
theorem move_spec (h : ReadyAs role pub b H keep p) (nb : alloc.vec.Vec U8) (h1 : 1 < nb.val.length) {ts} (e : nats nb.val.tail = ts)
    (ha : Asked ts) (hl : ∀ τ ∈ ts, p.image τ ≠ none) :
    sign.Batch.spend_loop1 ⟨1#usize, nb.len⟩ b nb (alloc.vec.Vec.new _) ⦃ r => r.1.ch = b.ch ∧ r.1.key = b.key ∧ r.1.extra = b.extra ∧
      ReadyAs role pub r.1 H keep (less p ts) ∧ LiveIs role keep pub (imageIn p ts) r.2.val ts ⦄ := by
  have ln : nb.val.length = ts.length + 1 := by rw [← e]; simp; omega
  have h32 := ha.le
  unfold sign.Batch.spend_loop1
  refine index_loop _ (fun k (x : sign.Batch × alloc.vec.Vec (Option sign.Attempt)) => 1 ≤ k ∧ x.1.ch = b.ch ∧ x.1.key = b.key ∧ x.1.extra = b.extra ∧
    ReadyAs role pub x.1 H keep (less p (ts.take (k - 1))) ∧ LiveIs role keep pub (imageIn p ts) x.2.val (ts.take (k - 1))) _ _ _ _
    (by simpa using h1.le) ⟨le_rfl, rfl, rfl, rfl, by simpa [less] using h, by simp [LiveIs]⟩ ?_ ?_
  · rintro i it it' ⟨x, live⟩ hi en ⟨lo, e1, e2, e0, hx, hv⟩
    dsimp only at e1 e2 e0 hx hv
    replace hi : i.val < nb.val.length := by simpa using hi
    have hk : i.val - 1 < ts.length := by omega
    have ll : live.val.length ≤ 32 := by rw [hv.length_eq, List.length_take]; omega
    simp only [sign.Batch.spend_loop1.body, en, bind_tc_ok]
    step as ⟨n, e3⟩
    replace e3 : n.val = ts[i.val - 1] := by subst e; simp [nats, e3, show i.val - 1 + 1 = i.val by omega]
    have cn : (UScalar.cast .Usize n).val = ts[i.val - 1] := by scalar_tac
    have fresh : ts[i.val - 1] ∉ ts.take (i.val - 1) := fun u => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem u
      rw [List.getElem_take, ha.nodup.getElem_inj_iff] at ej
      simp at hj; omega
    have mem := List.getElem_mem hk
    have im : (less p (ts.take (i.val - 1))).image ts[i.val - 1] = p.image ts[i.val - 1] := if_neg fresh
    have lt := (hx.low (im ▸ hl _ mem)).1
    have at' := hx.attempts _ lt
    simp only [Std.lift, bind_tc_ok]
    step as ⟨o, back, eo, eb⟩
    rw [show x.attempts.val[ts[i.val - 1]] = o by rw [eo]; simp only [cn], im] at at'
    step as ⟨live', el⟩
    have t1 : ts.take (i.val + 1 - 1) = ts.take (i.val - 1) ++ [ts[i.val - 1]] := by
      rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega]; exact List.take_succ_eq_append_getElem hk
    refine ⟨_, rfl, by omega, e1, e2, e0, ⟨⟨hx.ch, hx.task, hx.past, hx.keyed, hx.key, hx.table, hx.params, hx.difference, hx.gram, hx.s1⟩,
      by simpa [eb] using hx.count, fun τ u => ?_, fun τ u => ?_⟩, ?_⟩
    · have := hx.beyond τ u
      simp only [less, t1, List.mem_append] at this ⊢
      split_ifs at this ⊢ <;> simp_all
    · simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set, cn, less, t1, List.mem_append, List.mem_singleton]
      split <;> rename_i c
      · rw [if_pos (.inr c.symm)]; exact .none
      · have := hx.attempts τ (by simpa [eb] using u)
        simp only [less] at this
        rw [if_congr (or_iff_left (Ne.symm c)) rfl rfl]; exact this
    · rw [el, t1]
      refine List.rel_append hv (.cons ?_ .nil)
      obtain ⟨z, ez⟩ := Option.ne_none_iff_exists'.1 (hl _ mem)
      rw [ez] at at'
      cases at' with
      | some u => exact ⟨_, rfl, by rw [imageIn, if_pos mem, ez]; exact u⟩
  · rintro it it' ⟨x, live⟩ en ⟨-, e1, e2, e0, hx, hv⟩
    simp only [sign.Batch.spend_loop1.body, en, bind_tc_ok]
    rw [show nb.len.val - 1 = ts.length by simp; omega, List.take_length] at hx hv
    exact (spec_ok _).2 ⟨_, rfl, e1, e2, e0, hx, hv⟩
/-- spend takes just the requests that Admits names. The batch is ready, or else has no attempt left. -/
theorem spend_core (hs : bytes b.ch.session.val = H.l.sid) (mx : Usize.max = 2 ^ 64 - 1)
    (left : ∀ τ, p.image τ ≠ none ↔ ∃ u : τ < b.attempts.val.length, b.attempts.val[τ].isSome) (hb : ∀ τ, p.image τ ≠ none → ReadyAs role pub b H keep p)
    (request m : Slice U8) (hr : request.val.length < 2 ^ 60) (hm : m.val.length < 2 ^ 60)
    {kind : Slice U8} {k : Fin 256} (hk : bytes kind.val = [k]) : sign.Batch.spend (X := X.ext) b request m kind ⦃ r =>
      if (bytes m.val).take 1 = [255] then r = (.Err .Task, b) else
      (∀ ts, Admits H p (bytes request.val) (bytes m.val) k ts → ∃ s, r.1 = .Ok s ∧ r.2.key = b.key ∧ ReadyAs role pub r.2 H keep (less p ts) ∧
        LiveIs role keep pub (imageIn p ts) s.live.val ts ∧ ChannelIs role false 0 s.ch (opened X H p.maskedKey ts (bytes m.val) k) ∧
        nats s.numbers.val = ts ∧ Closed s.ch ∧ r.2.ch = b.ch ∧ r.2.extra = b.extra ∧
        bytes s.mu.val = muAt X p (bytes m.val)) ∧
      ((∀ ts, ¬ Admits H p (bytes request.val) (bytes m.val) k ts) → r = (.Err .Task, b)) ⦄ := by
  have lk : kind.val.length = 1 := by simpa using congrArg List.length hk
  have short {x : Bytes} (e : encode [H.l.sid, x, bytes m.val, [k]] = bytes request.val) : Code.ShortParts [H.l.sid, x, bytes m.val, [k]] :=
    Code.short_of_length (by rw [e, bytes_length]; omega)
  unfold sign.Batch.spend
  have : core.slice.Slice.is_empty kind = ok false := by simp [core.slice.Slice.is_empty, ← List.length_eq_zero_iff, lk]
  rw [this, bind_tc_ok, if_neg nofun, bind_tc_ok]
  refine spec_bind (spans_spec request 4#usize) fun o ho => ?_
  refine spec_bind (Pₘ := fun nb : alloc.vec.Vec U8 => nb.val.length < 2 ^ 60 ∧
    ∀ x, encode [H.l.sid, x, bytes m.val, [k]] = bytes request.val → bytes nb.val = x) ?_ fun nb ⟨ln, hnb⟩ => ?_
  · cases o with
    | none => exact (spec_ok _).2 ⟨by simp, fun x e => absurd e (ho _ (short e) rfl)⟩
    | some l =>
      obtain ⟨q, h1, h2, h3, h4⟩ := ho
      refine Code.vec_part_bind h1 1#usize (by rw [show q.length = 4 from h3]; decide) fun s es => ?_
      refine spec_mono (to_vec_spec s) fun v ev => ⟨?_, fun x e => ?_⟩
      · have := h1.get 1 (by rw [h1.length, show q.length = 4 from h3]; decide)
        rw [ev, ← bytes_length, es]
        obtain ⟨a1, a2, a3⟩ := this
        show (q.getD 1 []).length < _
        rw [← a3, Code.between_length a2]; rw [bytes_length] at a2; omega
      · rw [ev, es, Code.encode_inj h2 (short e) (h4.trans e.symm)]; rfl
  have of_admits {ts} (a : Admits H p (bytes request.val) (bytes m.val) k ts) : 1 < nb.val.length ∧ nats nb.val.tail = ts := by
    have e := hnb _ a.1.symm
    have h := hb _ (a.2.2.2 _ (List.head_mem a.2.1))
    have low := (a.asked h).low
    have e' : nats nb.val.tail = ts := by
      rw [← counted_back ts low, ← e]; simp [bytes, nats, List.map_tail, Function.comp_def]
    refine ⟨?_, e'⟩
    have := (a.asked h).pos
    rw [← e'] at this; simp at this; omega
  refine spec_bind (Pₘ := fun c : Bool => c = true ↔ 1 < nb.val.length ∧
    encode [H.l.sid, counted (nats nb.val.tail), bytes m.val, [k]] = bytes request.val) ?_ fun c hc => ?_
  · split <;> rename_i u
    · have u' : 1 < nb.val.length := by scalar_tac
      step as ⟨s, es⟩
      replace es : s.val = nb.val.tail := by rw [es]; simp
      refine spec_bind (request_raw mx b s m hm (by rw [es]; simp; omega) hk) fun v ev => ?_
      rw [es, hs] at ev
      unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
      rw [← ev, bytes_inj]
      split <;> rename_i w
      · rw [core.cmp.listEq_lawful _ fun _ _ => rfl]; simp [u']
      · exact (spec_ok _).2 ⟨nofun, fun a => absurd (congrArg _ a.2) w⟩
    · exact (spec_ok _).2 ⟨nofun, fun a => absurd (by scalar_tac) u⟩
  cases c
  · simp only [req_false, try_err, try_back, bind_tc_ok]
    rw [spec_ok]
    split
    · rfl
    refine ⟨fun ts a => ?_, fun _ => rfl⟩
    obtain ⟨a1, a2⟩ := of_admits a
    exact absurd (hc.2 ⟨a1, a2 ▸ a.1.symm⟩) nofun
  obtain ⟨l1, enc⟩ := hc.1 rfl
  simp only [req_true, try_ok, bind_tc_ok]
  refine spec_bind (core.slice.Slice.is_empty_spec m) fun z hz => ?_
  refine spec_bind (Pₘ := fun c : Bool => c = true ↔ ¬ (bytes m.val).take 1 = [255]) ?_ fun c hc' => ?_
  · split <;> rename_i u
    · have : m.val = [] := by simpa [hz] using u
      exact (spec_ok _).2 (by simp [this])
    · obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (show m.val ≠ [] by simpa [hz] using u)
      step as ⟨i, hi⟩
      simp only [hi, e, bytes, List.map_cons, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, List.getElem_cons_zero, bne_iff_ne]
      exact not_congr ⟨fun v => v ▸ rfl, fun v => UScalar.eq_of_val_eq (congrArg Fin.val v)⟩
  cases c
  · simp only [req_false, try_err, try_back, bind_tc_ok]
    rw [spec_ok, if_pos (by simpa using hc')]
  simp only [req_true, try_ok, bind_tc_ok, if_neg (hc'.1 rfl)]
  by_cases few : b.attempts.val.length ≤ 256
  swap
  · simp only [numbered_not few, req_false, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun ts a => absurd (hb _ (a.2.2.2 _ (List.head_mem a.2.1))).small few, fun _ => rfl⟩
  simp only [numbered_of few, req_true, try_ok, bind_tc_ok]
  refine spec_bind (free_spec left nb l1) ?_
  rintro ⟨b0, free⟩ ⟨e0, hf⟩
  obtain rfl : b = b0 := e0.symm
  cases free
  · simp only [req_false, try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨fun ts a => ?_, fun _ => rfl⟩
    obtain ⟨a1, a2⟩ := of_admits a
    exact absurd (hf.2 (a2 ▸ a.2.2)) nofun
  have adm : Admits H p (bytes request.val) (bytes m.val) k (nats nb.val.tail) :=
    ⟨enc.symm, fun u => by have := congrArg List.length u; simp at this; omega, hf.1 rfl⟩
  have h := hb _ (adm.2.2.2 _ (List.head_mem adm.2.1))
  simp only [req_true, try_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (move_spec h nb l1 rfl (adm.asked h) adm.2.2.2) ?_
  rintro ⟨b', live⟩ ⟨e1, e2, e0, hb', hl⟩
  dsimp only at e1 e2 e0 hb' hl ⊢
  refine spec_bind (branch_kind (X := X) hb'.ch (by have := h.past; show H.l.n ≠ 0; omega) _ m hk) fun c ⟨hc', cl⟩ => ?_
  step as ⟨s, es⟩
  step as ⟨v, ev⟩
  refine spec_bind (Fips.mu_spec (X := X.core) hb'.key m) fun u eu => (spec_ok _).2 ?_
  refine ⟨fun ts a => ?_, fun a => absurd adm (a _)⟩
  obtain ⟨-, rfl⟩ := of_admits a
  refine ⟨_, rfl, e2, hb', hl, hc'.congr rfl rfl rfl rfl ?_ rfl rfl fun _ => rfl, by show nats v.val = _; rw [ev, es]; simp, cl, e1, e0, eu⟩
  rw [Gate.deref_val, hnb _ enc]; rfl
theorem spend_spec (h : ReadyAs role pub b H keep p) (request m : Slice U8) (hr : request.val.length < 2 ^ 60) (hm : m.val.length < 2 ^ 60)
    {kind : Slice U8} {k : Fin 256} (hk : bytes kind.val = [k]) : sign.Batch.spend (X := X.ext) b request m kind ⦃ r =>
      if (bytes m.val).take 1 = [255] then r = (.Err .Task, b) else
      (∀ ts, Admits H p (bytes request.val) (bytes m.val) k ts → ∃ s, r.1 = .Ok s ∧ r.2.key = b.key ∧ ReadyAs role pub r.2 H keep (less p ts) ∧
        LiveIs role keep pub (imageIn p ts) s.live.val ts ∧ ChannelIs role false 0 s.ch (opened X H p.maskedKey ts (bytes m.val) k) ∧
        nats s.numbers.val = ts ∧ Closed s.ch ∧ r.2.ch = b.ch ∧ r.2.extra = b.extra ∧
        bytes s.mu.val = muAt X p (bytes m.val)) ∧
      ((∀ ts, ¬ Admits H p (bytes request.val) (bytes m.val) k ts) → r = (.Err .Task, b)) ⦄ :=
  spend_core h.toLoaded.rid h.ch.group.sound.max h.left (fun _ _ => h) request m hr hm hk
theorem Admits.phase {d ts} (m : Bytes) : InPhase H ts 0 (opened X H d ts m 2) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl⟩
/-- A long phase starts on the attempts that spend took. -/
theorem start_spec (h : Loaded role b H keep p) {ts m} (ask : Asked ts) {s : sign.Spent} (hl : LiveIs role keep pub (imageIn p ts) s.live.val ts)
    (hc : ChannelIs role false 0 s.ch (opened X H p.maskedKey ts m 2)) (eu : bytes s.mu.val = muAt X p m) :
    sign.Signing.start (X := X.ext) s ⦃ r => bytes r.2.val = sentAt X role (firstSent X H p.maskedKey ts m) {} ∧
      SignAt X role pub H keep p ts (muAt X p m) 0 (fun _ => none) r.1 (firstSent X H p.maskedKey ts m) (after1 H.l.task H.l.party p ts (muAt X p m)) ⦄ := by
  have ph := (Admits.phase (X := X) (H := H) (d := p.maskedKey) (ts := ts) m).sending {} H.l.task.parties false false .other
  have fs : (firstSent X H p.maskedKey ts m).l.fields = [.echo "sign" H.l.task.partyList H.l.task.partyList] := ph.fields ask
  have fl : Flies role (firstSent X H p.maskedKey ts m) := ph.flies h ask (by omega) (.inr rfl) fun _ _ _ u => by
    change _ ∈ (firstSent X H p.maskedKey ts m).l.fields at u; rw [fs] at u; simp at u
  unfold sign.Signing.start
  simp only [Std.lift, empty_eq, secret_new, LawfulMonad.bind_assoc, bind_tc_ok]
  refine spec_bind (echo_spec (l := (firstSent X H p.maskedKey ts m).l) (w := "sign") (F := []) hc.group
    (by unfold suite.SIGN_ECHO; simp [Array.make]; rfl) (by simp [Std.Array.empty])) fun f hf => ?_
  refine spec_bind (single_spec f _) fun g ⟨g1, g2⟩ => ?_
  have hm' : MessageIs X role (firstSent X H p.maskedKey ts m) {} g := by
    refine ⟨?_, ?_⟩
    · rw [FieldsAre, g1, fs]; exact .cons (h.holders ▸ hf) .nil
    · rw [g2, fs]; exact .cons (fun _ _ => by simp [Here.entryAt, Field.entry, MoulinHelped.pack]) .nil
  have hc' : ChannelIs role false 0 s.ch (firstSent X H p.maskedKey ts m) := hc.sending ..
  refine spec_bind (hc'.send_spec fl (fun _ => sized_of_values (by rw [fs]; simp)) hm') ?_
  rintro ⟨v, ch⟩ ⟨ev, rfl⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  exact (spec_ok _).2 ⟨ev, ⟨hc'.fields .., ⟨hm', by rw [fs]; simp⟩, fl, eu⟩, fun _ => back_of_quiet X rfl, ask, ph, .one hl rfl rfl⟩
end Refine.Helped.Sign
