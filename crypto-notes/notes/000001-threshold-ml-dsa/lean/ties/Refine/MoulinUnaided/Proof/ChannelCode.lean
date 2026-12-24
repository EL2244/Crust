import Refine.MoulinUnaided.Proof.ChannelTask
import Refine.MoulinUnaided.Proof.CoreDraws
import Refine.MoulinUnaided.Proof.Append
/-! # src/channel.rs: messages, checks, digests and zero-shares, with the parts of src/task.rs that fix sid -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
/-- What the message holds of the field f with the entry x. -/
def Chan.piece (O : Calls) (ch : Chan) (f : Field) (x : Bytes) : Bytes :=
  if ch.place ∈ ch.parties.places f.src then x ++ match f.route with
    | .echo title => (ch.parties.others f.dst ch.place).flatMap fun j => ch.tag O title ch.place j x
    | _ => []
  else []
theorem tag_length (O : Calls) (ch : Chan) (t i j x) : (ch.tag O t i j x).length = 32 := by simp [Chan.tag, Stream.first]
theorem flatMap_length {α : Type} {l : List α} {F : α → Bytes} {n} (h : ∀ a, (F a).length = n) : (l.flatMap F).length = n * l.length := by
  simp [List.length_flatMap, h, mul_comm]
theorem piece_length {O : Calls} {ch : Chan} (hp : ch.party) {f x} (h : Sized ch f x) :
    (ch.piece O f x).length = len (f.sent ch.parties ch.place) := by
  unfold Chan.piece
  split
  · rename_i s
    have := h hp s
    unfold Field.sent at *
    rw [if_pos s] at *
    cases e : f.route <;> simp_all [flatMap_length (tag_length O ch _ _ · _)]
  · rename_i s; simp [sent_nil s]
theorem ChannelIs.are {c ch} (h : ChannelIs c ch) : PartiesAre c.parties ch.parties := ⟨h.parties, h.fine⟩
theorem others_all {ps : Parties} {s j k} (h : k ∈ ps.others s j) : k ∈ ps.others .all j :=
  mem_others.2 ⟨(mem_others.1 h).1, places_all (mem_others.1 h).2⟩
theorem towards_cut {ps : Parties} {j} (hj : ps.IsNew j) : ∀ (fs : List Field) (y : Bytes),
    towards fs (cut (fs.map fun f => len (if f.ReadBy ps j then f.common ps else [])) y) true = []
  | [], _ => rfl
  | f :: fs, y => by
    rw [List.map_cons, cut, towards_cons, towards_cut hj fs]
    by_cases d : f.dst = .signers <;> simp [d, Field.ReadBy, hj]
theorem land_some {fs ch y l} (fine : ch.parties.Fine) (hj : ch.place ∈ ch.parties.places .all) (h : land fs ch.parties ch.place y = some l) :
    l.fields = fs ∧ l.parties = ch.parties ∧ (ch.party → l.Formed ch) ∧ (l.rest ≠ none → l.parties.reshare ∧ l.toward true = []) := by
  simp only [land, Option.ite_none_right_eq_some] at h
  obtain ⟨⟨h1, h2, h3⟩, h⟩ := h
  obtain rfl := Option.some.inj h
  refine ⟨rfl, rfl, fun hp => ⟨rfl, fun i f hf => ?_⟩, fun r => ?_⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    refine ⟨fun rd => ?_, fun _ => fits_piece _ fs h3 i hi⟩
    have := fits_piece (fun f : Field => if f.ReadBy ch.parties ch.place then f.common ch.parties else []) fs (fits_append.1 h2).1 i hi
    rwa [cut_take _ _ (by rw [len_flatMap]), cut_take _ _ (by rw [len_append, len_flatMap]; omega), if_pos (rd hp)] at this
  · have new : ch.parties.IsNew ch.place := by by_contra n; simp [n] at r
    refine ⟨by_contra fun n => ?_, towards_cut new fs y⟩
    have := fine.2.2 n
    simp only [Parties.places, List.mem_range, Parties.IsNew] at hj new; omega
theorem chunks_iff {F : ℕ → Bytes} (hF : ∀ k, (F k).length = 32) : ∀ {l : List ℕ} {y : Bytes}, y.length = 32 * l.length →
    (y = l.flatMap F ↔ ∀ i (h : i < l.length), F l[i] = (y.drop (32 * i)).take 32)
  | [], y, h => by simpa using h
  | k :: l, y, h => by
    rw [List.flatMap_cons]
    have ih := chunks_iff hF (l := l) (y := y.drop 32) (by simp at h ⊢; omega)
    constructor
    · rintro rfl i hi
      cases i with
      | zero => simp [← hF k]
      | succ i =>
        have := ih.1 (by rw [← hF k]; simp) i (by simpa using hi)
        rwa [List.drop_drop, show 32 + 32 * i = 32 * (i + 1) by ring] at this
    · intro a
      have h0 : F k = y.take 32 := a 0 (by simp)
      rw [h0, ← ih.2 fun i hi => by
        have := a (i + 1) (by simpa using hi)
        rwa [List.drop_drop, show 32 + 32 * i = 32 * (i + 1) by ring], List.take_append_drop]

variable [X : Ext] (w : Wide) {O : Calls} (hO : Answers O) {c : channel.Channel} {ch : Chan} (h : ChannelIs c ch)

include h in
theorem key_spec (hp : ch.party) {j : Usize} (hj : j.val ∈ ch.parties.others .all ch.place) :
    channel.Channel.key c j ⦃ k => bytes k.val = ch.key j.val ⦄ := by
  obtain ⟨-, h1, h2⟩ := h.keys hp
  have lt := places_all_iff.1 (mem_others.1 hj).2
  have := places_le h.fine .all
  have big := usize_big
  have pk : channel.PAIR_KEY.val = 32 := by unfold channel.PAIR_KEY; rfl
  unfold channel.Channel.key
  simp only [secret_deref, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  rw [pk] at ha hd
  refine spec_mono (vec_range c.keys (by omega) (by omega)) fun k hk => ?_
  rw [hk, h2 j hj, ha]; congr 1; omega
include w hO h
theorem tag_spec (hp : ch.party) {e} (he : ∀ n, e = .Toss n → n.val ≤ 9) {k i j : Usize} (x : Slice U8)
    (hk : k.val ∈ ch.parties.others .all ch.place) (one : i.val = ch.place ∧ j = k ∨ i = k ∧ j.val = ch.place) :
    channel.Channel.tag c e k i j x ⦃ t => bytes t.val = ch.tag O (titleOf e) i j (bytes x.val) ⦄ := by
  have lab : bytes labels.ECHO.val = purpose "echo" := by unfold labels.ECHO; rw [toStr_bytes _ (by decide)]; decide
  have mine := (h.keys hp).1
  have other := mem_others.1 hk
  have both : i.val ∈ ch.parties.places .all ∧ j.val ∈ ch.parties.places .all ∧ (if i.val = ch.place then j.val else i.val) = k.val := by
    rcases one with ⟨a, rfl⟩ | ⟨rfl, b⟩
    · exact ⟨a ▸ mine, other.2, if_pos a⟩
    · exact ⟨other.2, b ▸ mine, if_neg other.1⟩
  unfold channel.Channel.tag
  refine spec_bind (number_bytes_spec h.are both.1) fun a ha => ?_
  refine spec_bind (number_bytes_spec h.are both.2.1) fun b hb => ?_
  refine spec_bind (key_spec h hp hk) fun s hs => ?_
  refine spec_bind (title_spec he) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (hO.prf _ _ _) fun r hr => ?_
  refine spec_bind (stream_bytes hr 32#usize) fun ⟨t, _⟩ ht => (spec_ok _).2 ?_
  rw [ht.1, Chan.tag, both.2.2, hs, lab]
  simp [parts, ha, hb, hv, h.dg]
theorem append_tags_spec (hp : ch.party) {e} (he : ∀ n, e = .Toss n → n.val ≤ 9) (m : alloc.vec.Vec U8) (s : parties.Side)
    (x : Slice U8) (room : m.val.length ≤ 2 ^ 62) : channel.Channel.append_tags c m e s x ⦃ r => bytes r.val = bytes m.val ++
      (ch.parties.others (sideOf s) ch.place).flatMap fun j => ch.tag O (titleOf e) ch.place j (bytes x.val) ⦄ := by
  unfold channel.Channel.append_tags
  refine spec_bind (places_spec h.are s) ?_
  rintro ⟨a, b⟩ ⟨hab, top, hs⟩
  have mem := fun x => mem_range_iff hs hab (x := x)
  dsimp only at hab top mem
  unfold channel.Channel.append_tags_loop
  refine spec_mono (run_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ 2 ^ 62 + 32 * k ∧ bytes r.val = bytes m.val ++
      ((ch.parties.others (sideOf s) ch.place).filter (· < k)).flatMap fun j => ch.tag O (titleOf e) ch.place j (bytes x.val))
    id hab ⟨by omega, ?_⟩ (fun k it it' r h1 h2 e' hr => ?_)
    fun it it' s e => by simp only [channel.Channel.append_tags_loop.body, e, bind_tc_ok]; rfl) ?_
  · rw [filter_none fun y hy => ((mem y).1 (mem_others.1 hy).2).1]; simp
  · simp only [channel.Channel.append_tags_loop.body, e', Std.lift, bind_tc_ok, Std.uncurry_apply_pair, filter_succ (others_sorted ..)]
    have := hr.1
    split
    · have mo : k.val ∈ ch.parties.others (sideOf s) ch.place := mem_others.2 ⟨by rw [← h.place]; scalar_tac, (mem k).2 ⟨h1, h2⟩⟩
      refine spec_bind (tag_spec w hO h hp he x (others_all mo) (.inl ⟨h.place, rfl⟩)) fun t ht => ?_
      have tl : t.to_slice.val.length = 32 := by simp
      refine spec_bind (extend_spec r t.to_slice (by rw [w]; omega)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [hr', List.length_append]; omega
      · rw [hr', bytes_append, hr.2, if_pos mo, to_slice_val, ht, h.place]; simp
    · have mo : k.val ∉ ch.parties.others (sideOf s) ch.place := fun c => (mem_others.1 c).1 (by rw [← h.place]; scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [if_neg mo, List.append_nil]; exact hr.2⟩
  · rintro r ⟨_, hr, rfl⟩
    rw [hr.2, filter_all fun y hy => ((mem y).1 (mem_others.1 hy).2).2]
theorem append_spec (hp : ch.party) {f : wire.Field} (he : ∀ n, f.route = .Echo (.Toss n) → n.val ≤ 9) (m : alloc.vec.Vec U8)
    (x : Slice U8) (room : m.val.length + (ch.piece O (fieldOf f) (bytes x.val)).length ≤ 2 ^ 62) :
    channel.Channel.append c m f x ⦃ r => bytes r.val = bytes m.val ++ ch.piece O (fieldOf f) (bytes x.val) ⦄ := by
  unfold channel.Channel.append
  refine spec_bind (sends_spec h.are) fun b hb => ?_
  rw [h.place] at hb
  unfold Chan.piece at *
  split
  · rename_i yes
    rw [if_pos (hb.1 yes)] at room ⊢
    rw [List.length_append, bytes_length] at room
    refine spec_bind (extend_spec m x (by rw [w]; omega)) fun r hr => ?_
    cases e : f.route with
    | Echo t =>
      refine spec_mono (append_tags_spec w hO h hp (fun n c => he n (c ▸ e)) r f.to x (by rw [hr, List.length_append]; omega))
        fun z hz => ?_
      simp [hz, hr, fieldOf, e]
    | _ => exact (spec_ok _).2 (by simp [hr, fieldOf, e])
  · rename_i no
    exact (spec_ok _).2 (by rw [if_neg (mt hb.2 no), List.append_nil])
theorem message_spec (hp : ch.party) {R r} (hr : RoundIs R ch r) :
    channel.Channel.message c R ⦃ y => bytes y.val = ch.message O r ⦄ := by
  have fl := hr.fields.size
  have dl : R.data.val.length = r.data.length := by rw [← hr.data]; simp [owned]
  have both := hr.sized.length_eq
  have few := hr.fields.few
  have forms := fun f hf => Field.Fine.forms w h.fine (hr.fields.fine f hf) ch.place
  have total := fields_sum few fun f m => (forms f m).2.1
  have lens : (r.fields.zip r.data).map (fun p => (ch.piece O p.1 p.2).length) = r.fields.map fun f => len (f.sent ch.parties ch.place) :=
    List.ext_getElem (by simp [both]) fun i a b => by
      simpa using piece_length hp ((List.forall₂_iff_get.1 hr.sized).2 i (by simpa using b) (by simp at b; omega))
  unfold channel.Channel.message
  step
  refine spec_bind (sent_by_spec h.are (fs := R.fields.deref) (by simpa using hr.fields)) fun v hv => ?_
  rw [h.place] at hv
  refine spec_bind (len_ok w (l := v.deref) (fun f hf => ?_) (by rw [deref_val, hv, len_flatMap]; exact total)) fun n hn => ?_
  · obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 (by simpa [hv] using hf)
    exact (forms a ha).1 f (by simp [hf])
  rw [deref_val, hv, len_flatMap, ← lens, ← List.length_flatMap] at hn
  unfold channel.Channel.message_loop
  refine spec_bind (run_loop _ (fun k (m : alloc.vec.Vec U8) => bytes m.val = ((r.fields.zip r.data).take k).flatMap fun p => ch.piece O p.1 p.2)
    id (by simp) rfl (fun i it it' m _ hi e hm => ?_)
    fun it it' s e => by simp only [channel.Channel.message_loop.body, e, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < R.fields.val.length := by simpa using hi
    have hz : i.val < (r.fields.zip r.data).length := by simp; omega
    simp only [channel.Channel.message_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    step as ⟨x, ex⟩
    have at_i : (r.fields.zip r.data)[i.val] = (fieldOf f, bytes x.deref.val) := by simp [← hr.data, ← hr.fields.get hi', ef, ex, owned]
    have next : (((r.fields.zip r.data).take (i + 1)).flatMap fun p => ch.piece O p.1 p.2) =
        bytes m.val ++ ch.piece O (fieldOf f) (bytes x.deref.val) := by
      rw [List.take_succ_eq_append_getElem hz, List.flatMap_append, ← hm, at_i]; simp
    have : (((r.fields.zip r.data).take (i + 1)).flatMap fun p => ch.piece O p.1 p.2).length ≤ 2 ^ 60 := by
      rw [List.length_flatMap, List.map_take, lens]; exact (sum_take_le ..).trans total
    rw [next, List.length_append, bytes_length] at this
    refine spec_bind (append_spec w hO h hp (hr.fields.digit f (ef ▸ List.getElem_mem hi')) m x.deref (by omega)) fun m' hm' => ?_
    exact (spec_ok _).2 ⟨_, rfl, next ▸ hm'⟩
  · rintro m ⟨_, hm, rfl⟩
    rw [List.take_of_length_le (by simp; omega)] at hm
    have : m.val.length = n.val := by rw [hn, ← hm, bytes_length]
    step
    simp only [ct.open_slice, bind_tc_ok]
    exact (spec_ok _).2 hm
theorem send_spec (hp : ch.party) {R r} (hr : RoundIs R ch r) : channel.Channel.send c R ⦃ x =>
    ChannelIs x.2 ch.sent ∧ Awaits x.2 ch.sent r ∧
      x.1.map (bytes ·.val) = if ch.place ∈ ch.parties.places (senders r.fields) then some (ch.message O r) else none ⦄ := by
  have fl := hr.fields.size
  have dl : R.data.val.length = r.data.length := by rw [← hr.data]; simp [owned]
  have both := hr.sized.length_eq
  have few := hr.fields.few
  have big := usize_big
  unfold channel.Channel.send
  refine spec_bind (senders_spec (fs := R.fields.deref) (by simpa using hr.fields)) fun s hs => ?_
  refine spec_bind (holds_spec h.are s c.place) fun b hb => ?_
  rw [hs, h.place] at hb
  refine spec_bind (message_spec w hO h hp hr) fun m hm => ?_
  unfold channel.Channel.send_loop
  refine spec_bind (push_each (fun k (v : alloc.vec.Vec U8) => ∀ (a : k < r.fields.length) (b : k < r.data.length),
      bytes v.val = if r.fields[k].Lists then r.data[k] else []) _ (fun i it it' v hi e hv => ?_)
    fun it it' s e => by simp only [channel.Channel.send_loop.body, e, bind_tc_ok]; rfl) fun v hv => ?_
  · have hi' : i.val < R.fields.val.length := by simpa using hi
    simp only [channel.Channel.send_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    refine spec_bind lists_spec fun l hl => ?_
    rw [ef, hr.fields.get hi'] at hl
    split
    · rename_i yes
      step as ⟨x, ex⟩
      step as ⟨z, hz⟩
      step as ⟨v', hv'⟩
      exact ⟨_, z, rfl, hv', fun _ _ => by simp [hl.1 yes, hz, ex, ← hr.data, owned]⟩
    · rename_i no
      step as ⟨v', hv'⟩
      exact ⟨_, _, rfl, hv', fun _ _ => by simp [mt hl.2 no]⟩
  have vl : v.val.length = r.fields.length := by simpa [fl] using hv.1
  have own : owned v.val = List.zipWith (fun f x => if f.Lists then x else []) r.fields r.data :=
    List.ext_getElem (by simp [owned, vl, both]) fun k a _ => by
      have a' : k < v.val.length := by simpa [owned] using a
      simpa [owned] using hv.2 k a' (by omega) (by omega)
  have next : (core.num.U16.wrapping_add c.next 1#u16).val = (ch.next + 1) % 2 ^ 16 := by simp [← h.next, U16.size, U16.numBits]
  simp only [Std.lift, bind_tc_ok]
  split
  all_goals
    rename_i d
    refine (spec_ok _).2 ⟨⟨h.parties, h.fine, h.place, h.sid, h.dg, h.party, next, h.task, h.listed, h.crs, h.kind, h.keys⟩,
      ⟨_, rfl, hr.fields, own, both.symm⟩, ?_⟩
  · simp [hb.1 d, hm]
  · simp [mt hb.2 d]
theorem absorb_spec {L l} (hl : LandedIs L l) (hr : l.rest ≠ none → l.parties.reshare ∧ l.toward true = [])
    (first : ch.task ≠ none → l.fields ≠ []) :
    channel.Channel.absorb c L ⦃ c' => ChannelIs c' (ch.absorb O l) ⦄ := by
  have task := h.task
  unfold channel.Channel.absorb Chan.absorb
  cases e : c.task with
  | none =>
    rw [e] at task
    simp only [core.option.Option.take, Std.uncurry_apply_pair, bind_tc_ok, ← task, Option.map_none]
    refine spec_bind (digest_spec w hl hO _ hr) fun d hd => (spec_ok _).2 ?_
    exact ⟨h.parties, h.fine, h.place, h.sid, h.dg ▸ hd, h.party, h.next, rfl, by simp, h.crs, h.kind, h.keys⟩
  | some t =>
    rw [e] at task
    have some := first (by simp [← task])
    have few : t.signers.val.length ≤ 2 ^ 16 := by
      have := h.fine.1
      rw [← h.parties] at this
      rw [h.listed t e]; simp [partiesOf, nats] at this; omega
    simp only [core.option.Option.take, Std.uncurry_apply_pair, ← task, Option.map_some, LawfulMonad.bind_assoc]
    refine spec_bind (common_spec w hl (i := 0#usize) (List.length_pos_iff.2 some)) fun s hs => ?_
    have sl : s.val.length ≤ 2 ^ 60 := by
      have := lengths_succ l.common 0
      have := hl.short
      rw [← bytes_length, hs]; simp only [UScalar.ofNatCore_val_eq]; omega
    refine spec_bind (sid_spec hO few sl) fun a ha => ?_
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    rw [← bytes_length, hs] at ha
    refine spec_bind (digest_spec w hl hO _ hr) fun d hd => (spec_ok _).2 ?_
    exact ⟨h.parties, h.fine, h.place, ha, ha ▸ hd, h.party, h.next, rfl, by simp, h.crs, h.kind, h.keys⟩
omit w hO h in
theorem and_loop (p : ℕ → Prop) (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) {n : Usize}
    (hs : ∀ (i : Usize) it it' b, i.val < n.val → nextOf it = ok (some i, it') →
      body (it, b) ⦃ r => ∃ d, r = cont (it', b && d) ∧ (d = true ↔ p i) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, n⟩, true) ⦃ b => b = true ↔ ∀ i < n.val, p i ⦄ := by
  refine spec_mono (run_loop body (fun k b => b = true ↔ ∀ i < k, p i) id (by simp) (by simp) (fun i it it' b _ hi e hb => ?_) hd) ?_
  · refine spec_mono (hs i it it' b hi e) ?_
    rintro _ ⟨d, rfl, hd⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, hb, hd, Nat.forall_lt_succ_right]⟩
  · rintro b ⟨_, hb, rfl⟩; exact hb
section Reply
variable (hp : ch.party) {L l} (hl : LandedIs L l) (formed : l.Formed ch) {i : Usize} (hi : i.val < l.fields.length)
include hp hl formed hi
omit hO in
theorem lists_own_spec {data : List Bytes} (hd : data.length = l.fields.length)
    (own : owned c.own.val = List.zipWith (fun f x => if f.Lists then x else []) l.fields data) :
    channel.Channel.lists_own c L i ⦃ b => b = true ↔ (l.fields[i.val].Lists → ch.place ∈ ch.parties.places l.fields[i.val].src →
      l.fields[i.val].ReadBy ch.parties ch.place → l.entry i ch.place = data.getD i []) ⦄ := by
  have hi' : i.val < L.fields.val.length := hl.fields.size ▸ hi
  have ol : c.own.val.length = l.fields.length := by simpa [owned, hd] using congrArg List.length own
  unfold channel.Channel.lists_own channel.Landed.field
  step as ⟨f, ef⟩
  have hfi : fieldOf f = l.fields[i.val] := ef ▸ hl.fields.get hi'
  refine spec_bind lists_spec fun a ha => ?_
  rw [hfi] at ha
  split
  swap; · rename_i n; exact (spec_ok _).2 (by simp [mt ha.2 n])
  rename_i a1
  refine spec_bind (sends_spec h.are) fun a hb => ?_
  rw [hfi, h.place] at hb
  split
  swap; · rename_i n; exact (spec_ok _).2 (by simp [mt hb.2 n])
  rename_i a2
  refine spec_bind (read_by_spec h.are) fun a hc => ?_
  rw [hfi, h.place] at hc
  split
  swap; · rename_i n; exact (spec_ok _).2 (by simp [mt hc.2 n])
  rename_i a3
  have fits := (formed.2 i _ (List.getElem?_eq_getElem hi)).1 fun _ => hc.1 a3
  refine spec_bind (entry_spec w hl (List.getElem?_eq_getElem hi) (ha.1 a1) (formed.1 ▸ fits.1)
    (by rw [formed.1, h.place]; exact hb.1 a2)) fun s hs => ?_
  step as ⟨v, ev⟩
  have hv : bytes v.val = data.getD i [] := by
    have := List.getElem_of_eq own (i := i.val) (by simpa [owned, ol] using hi)
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa [owned, ← ev, ha.1 a1] using this
  refine spec_mono (same_spec s v.deref) fun b hb' => ?_
  rw [hb', deref_val, ← bytes_inj, hs, hv, h.place]
  simp [ha.1 a1, hb.1 a2, hc.1 a3]
theorem tags_hold_spec {e} (route : (L.fields.val[i.val]'(hl.fields.size ▸ hi)).route = .Echo e)
    (gets : ch.place ∈ ch.parties.places l.fields[i.val].dst) : channel.Channel.tags_hold c L i e ⦃ b => b = true ↔
      l.own.getD i [] = (ch.parties.others l.fields[i.val].src ch.place).flatMap fun k => ch.tag O (titleOf e) k ch.place (l.entry i k) ⦄ := by
  have hi' : i.val < L.fields.val.length := hl.fields.size ▸ hi
  have digit := fun n c => hl.fields.digit _ (List.getElem_mem hi') n (route.trans (congrArg _ c))
  have big := usize_big
  unfold channel.Channel.tags_hold channel.Landed.field
  step as ⟨f, ef⟩
  have hfi : fieldOf f = l.fields[i.val] := ef ▸ hl.fields.get hi'
  have echo : l.fields[i.val].route = .echo (titleOf e) := by rw [← hfi, fieldOf, ef, route]
  have both := formed.2 i _ (List.getElem?_eq_getElem hi)
  have read : l.fields[i.val].ReadBy ch.parties ch.place := by
    by_cases d : l.fields[i.val].dst = .signers
    · exact .inl (by simpa [d, Parties.places, Parties.IsNew] using gets)
    · exact .inr d
  have ol : (l.own.getD i []).length = 32 * (ch.parties.others l.fields[i.val].src ch.place).length := by
    simpa [Field.own, gets, echo] using (both.2 hp).1
  refine spec_bind (places_spec h.are f.from) ?_
  rintro ⟨a, b⟩ ⟨hab, top, hs⟩
  have src : sideOf f.from = l.fields[i.val].src := congrArg Field.src hfi
  have mem := fun x => mem_range_iff hs hab (x := x)
  rw [src] at mem
  dsimp only at hab top mem
  have sorted := others_sorted ch.parties l.fields[i.val].src ch.place
  have few := others_le h.fine l.fields[i.val].src ch.place
  rw [chunks_iff (fun k => tag_length ..) ol]
  generalize hS : ch.parties.others l.fields[i.val].src ch.place = S at *
  have inS : ∀ {k}, k ∈ S ↔ k ≠ ch.place ∧ a.val ≤ k ∧ k < b.val := by intro k; rw [← hS, mem_others, mem]
  unfold channel.Channel.tags_hold_loop
  refine spec_mono (run_loop _ (fun m (x : Bool × Usize) => x.2.val = (S.filter (· < m)).length ∧ (x.1 = true ↔ ∀ k ∈ S, k < m →
      ch.tag O (titleOf e) k ch.place (l.entry i k) = ((l.own.getD i []).drop (32 * S.idxOf k)).take 32))
    (·.1) hab ⟨by rw [filter_none fun y hy => (inS.1 hy).2.1]; rfl, by simpa using fun k hk c => by have := inS.1 hk; omega⟩
    (fun m it it' x h1 h2 e' hx => ?_)
    fun it it' s e => by simp only [channel.Channel.tags_hold_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨holds, k⟩ := x
    obtain ⟨h3, h4⟩ := hx
    dsimp only at h3 h4
    have next := congrArg List.length (filter_succ sorted m)
    simp only [channel.Channel.tags_hold_loop.body, e', Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · have mo : m.val ∈ S := inS.2 ⟨by rw [← h.place]; scalar_tac, h1, h2⟩
      rw [if_pos mo, List.length_append, List.length_singleton] at next
      have le : (S.filter (· < m.val + 1)).length ≤ S.length := List.length_filter_le ..
      refine spec_bind (entry_spec w hl (List.getElem?_eq_getElem hi) (by simp [Field.Lists, echo]) (formed.1 ▸ (both.1 fun _ => read).1)
        (by rw [formed.1]; exact (mem m).2 ⟨h1, h2⟩)) fun s hs => ?_
      refine spec_bind (tag_spec w hO h hp digit s (others_all (hS ▸ mo)) (.inr ⟨rfl, h.place⟩)) fun t ht => ?_
      refine spec_bind (private_spec w hl hi) fun z hz => ?_
      have zl : z.val.length = 32 * S.length := by rw [← bytes_length, hz, ol]
      have tv := tag_val
      step as ⟨p, hp'⟩
      step as ⟨k1, hk1⟩
      step as ⟨q, hq⟩
      rw [tv] at hp' hq
      refine spec_bind (slice_range z (by omega) (by omega)) fun u hu => ?_
      refine spec_bind (same_spec _ u) fun d hd => ?_
      step as ⟨k2, hk2⟩
      refine ⟨_, rfl, by dsimp only; omega, ?_⟩
      rw [to_slice_val, ← bytes_inj, ht, hu, hs, hz, h.place, hp', h3, ← idxOf_sorted sorted mo,
        show q.val - 32 * S.idxOf m.val = 32 by rw [idxOf_sorted sorted mo]; omega] at hd
      rw [Bool.and_eq_true, h4, hd]
      exact ⟨fun y k hk lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (y.1 k hk) fun c => c ▸ y.2,
        fun y => ⟨fun k hk lt => y k hk (by omega), y _ mo (by omega)⟩⟩
    · have mo : m.val ∉ S := fun c => (inS.1 c).1 (by rw [← h.place]; scalar_tac)
      rw [if_neg mo, List.append_nil] at next
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, h4.trans ⟨fun y k hk lt => y k hk ?_, fun y k hk lt => y k hk (by omega)⟩⟩
      have : k ≠ m.val := fun c => mo (c ▸ hk)
      omega
  · rintro _ ⟨⟨holds, k⟩, ⟨-, h4⟩, rfl⟩
    have nodup : S.Nodup := sorted.imp ne_of_lt
    refine h4.trans ⟨fun y j hj => ?_, fun y k hk _ => ?_⟩
    · simpa [nodup.idxOf_getElem] using y _ (List.getElem_mem hj) (inS.1 (List.getElem_mem hj)).2.2
    · simpa using y _ (List.idxOf_lt_length_of_mem hk)
theorem echoed_spec : channel.Channel.echoed c L i ⦃ b => b = true ↔ ∀ title, l.fields[i.val].route = .echo title →
    ch.place ∈ ch.parties.places l.fields[i.val].dst → l.own.getD i [] =
      (ch.parties.others l.fields[i.val].src ch.place).flatMap fun k => ch.tag O title k ch.place (l.entry i k) ⦄ := by
  have hi' : i.val < L.fields.val.length := hl.fields.size ▸ hi
  unfold channel.Channel.echoed channel.Landed.field
  step as ⟨f, ef⟩
  have hfi : fieldOf f = l.fields[i.val] := ef ▸ hl.fields.get hi'
  refine spec_bind (gets_spec h.are) fun g hg => ?_
  rw [hfi, h.place] at hg
  step as ⟨f1, ef1⟩
  obtain rfl : f1 = f := ef1.trans ef.symm
  have route : l.fields[i.val].route = (fieldOf f1).route := by rw [hfi]
  cases e : f1.route with
  | Echo t =>
    simp only [fieldOf, e] at route
    dsimp only
    split
    · rename_i y
      exact spec_mono (tags_hold_spec w hO h hp hl formed hi (ef ▸ e) (hg.1 y)) fun b hb => by simp [hb, route, hg.1 y]
    · rename_i n; exact (spec_ok _).2 (by simp [mt hg.2 n])
  | _ => simp only [fieldOf, e] at route; exact (spec_ok _).2 (by simp [route])
end Reply
omit w hO h in
theorem checked {β : Type} (a : Abort) (b : Bool) {k : _ → Result β} {Q} (yes : b = true → k (.Continue ()) ⦃ Q ⦄)
    (no : b = false → k (.Break (.Err a)) ⦃ Q ⦄) :
    (do let r ← error.check a b; let cf ← core.result.Result.Insts.CoreOpsTry.branch r; k cf) ⦃ Q ⦄ := by
  cases b <;> simp only [error.check, ct.open, bind_tc_ok, Bool.false_eq_true, if_false, if_true,
    core.result.Result.Insts.CoreOpsTry.branch]
  exacts [no rfl, yes rfl]
omit w hO h X in
theorem aborted {β : Type} (a : Abort) (x : β) {Q : core.result.Result channel.Landed Abort × β → Prop} (h : Q (.Err a, x)) :
    (do let r ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual channel.Landed
          (core.convert.FromSame Abort) (.Err a)
        ok (r, x)) ⦃ Q ⦄ := by
  simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using h
theorem receive_spec (hp : ch.party) {r} (ha : Awaits c ch r) (first : ch.task ≠ none → r.fields ≠ []) (y : Slice U8) :
    channel.Channel.receive c y ⦃ x => match ch.receive O r (bytes y.val) with
      | .error a => x.1 = .Err a
      | .ok (l, ch') => ∃ L, x.1 = .Ok L ∧ LandedIs L l ∧ l.fields = r.fields ∧ ch' = ch.absorb O l ∧ l.Formed ch ∧
          ChannelIs x.2 ch' ⦄ := by
  obtain ⟨fs, hw, hf, own, hd⟩ := ha
  have few := hf.few
  have forms := fun f m => Field.Fine.forms w h.fine (hf.fine f m) ch.place
  have h0 : ChannelIs { c with waiting := none } ch :=
    ⟨h.parties, h.fine, h.place, h.sid, h.dg, h.party, h.next, h.task, h.listed, h.crs, h.kind, h.keys⟩
  unfold channel.Channel.receive
  simp only [hw, core.option.Option.take, Std.uncurry_apply_pair, error.due, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (common_to_spec h.are (fs := fs.deref) (by simpa using hf)) fun u hu => ?_
  refine spec_bind (private_to_spec h.are (fs := fs.deref) (by simpa using hf)) fun v hv => ?_
  rw [h.place] at hu hv
  have uf : ∀ a ∈ formsOf u.deref.val, a.Fine := fun a ha => by
    rw [deref_val, hu, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨f, m, ha⟩ := List.mem_flatMap.1 ha
      exact (forms f m).1 a (by split at ha <;> simp_all)
    · split at ha <;> simp at ha
      exact ha ▸ sane_fine w (sane_small (by norm_num)).1
  have ul : len (formsOf u.deref.val) ≤ 2 ^ 60 + 64 := by
    have := fields_sum (F := fun f => len (if f.ReadBy ch.parties ch.place then f.common ch.parties else [])) few fun f m => by
      have := (forms f m).2.2.1; split; exacts [this, by simp]
    rw [deref_val, hu, len_append, len_flatMap]; split <;> simp <;> omega
  have vf : ∀ a ∈ formsOf v.deref.val, a.Fine := fun a ha => by
    obtain ⟨f, m, ha⟩ := List.mem_flatMap.1 (by simpa [hv] using ha)
    exact (forms f m).1 a (by simp [ha])
  have vl : len (formsOf v.deref.val) ≤ 2 ^ 60 := by
    rw [deref_val, hv, len_flatMap]; exact fields_sum few fun f m => (forms f m).2.2.2.1
  refine spec_bind (len_spec (fun a ha => by have := (uf a ha).1; omega) (by rw [w]; omega)) fun n hn => ?_
  have land_iff : (land r.fields ch.parties ch.place (bytes y.val)).isSome ↔ n.val ≤ y.val.length ∧
      Fits (formsOf u.val) ((bytes y.val).take n.val) ∧ Fits (formsOf v.val) ((bytes y.val).drop n.val) := by
    rw [hn, deref_val, hu, hv]; simp [land]
  have form : ¬ (land r.fields ch.parties ch.place (bytes y.val)).isSome → ch.receive O r (bytes y.val) = .error .Form := fun c => by
    simp only [Chan.receive, Option.not_isSome_iff_eq_none.1 c]
  refine checked _ _ (fun long => ?_) fun short => aborted _ _ (by rw [form fun c => by have := (land_iff.1 c).1; scalar_tac])
  have long' : n.val ≤ y.val.length := by scalar_tac
  dsimp only
  step as ⟨s4, e4, _⟩
  have b4 : bytes s4.val = (bytes y.val).take n.val := by simp [e4, List.slice, bytes_take]
  refine spec_bind (fits_spec uf (by rw [w]; omega) s4) fun b hb => ?_
  refine spec_bind (Pₘ := fun b1 : Bool => b1 = true ↔ (land r.fields ch.parties ch.place (bytes y.val)).isSome) ?_ fun b1 hb1 => ?_
  · rw [deref_val, b4] at hb
    split
    · rename_i yes
      step as ⟨s6, e6, _⟩
      refine spec_mono (fits_spec vf (by rw [w]; omega) s6) fun d hd => ?_
      rw [hd, land_iff, deref_val, e6, bytes_drop]; simp [long', hb.1 yes]
    · rename_i no
      exact (spec_ok _).2 (by simp [land_iff, mt hb.2 no])
  refine checked _ _ (fun fit => ?_) fun bad => aborted _ _ (by rw [form fun c => by simp [hb1.2 c] at bad])
  obtain ⟨l, el⟩ := Option.isSome_iff_exists.1 (hb1.1 fit)
  obtain ⟨l1, l2, l3, l4⟩ := land_some h.fine (h.keys hp).1 el
  have formed := l3 hp
  dsimp only
  step as ⟨s5, e5, _⟩
  step as ⟨cm, ecm⟩
  step as ⟨s6, e6, _⟩
  step as ⟨pv, epv⟩
  simp only [secret_new, parties_clone, bind_tc_ok]
  have cl : cm.val.length = n.val := by simp [ecm, e5, List.slice, long']
  refine spec_bind (at_spec w h.are hf (h.place ▸ el) (by simp [cl, ecm, e5, List.slice, bytes_take, long']) ?_
    (by rw [cl, epv, e6, bytes_drop])) fun L hL => ?_
  · have el' := el
    simp only [land, Option.ite_none_right_eq_some] at el'
    obtain ⟨⟨g1, -⟩, rfl⟩ := el'.imp_right Option.some.inj
    rw [cl, hn, deref_val, hu]
    rw [len_append, len_flatMap] at g1 ⊢
    rw [flatten_cut]
    split <;> simp_all <;> omega
  have fl : L.fields.len.val = l.fields.length := by simpa using hL.fields.size
  simp only [channel.Landed.count, bind_tc_ok]
  unfold channel.Channel.receive_loop0 channel.Channel.receive_loop1
  refine spec_bind (and_loop (fun i => ∀ hi : i < l.fields.length, l.fields[i].Lists → ch.place ∈ ch.parties.places l.fields[i].src →
      l.fields[i].ReadBy ch.parties ch.place → l.entry i ch.place = r.data.getD i []) _ (fun i it it' b hi e => ?_)
    fun it it' s e => by simp only [channel.Channel.receive_loop0.body, e, bind_tc_ok]; rfl) fun listed h1 => ?_
  · simp only [channel.Channel.receive_loop0.body, e, bind_tc_ok]
    exact spec_bind (lists_own_spec w h0 hp hL formed (fl ▸ hi) (l1 ▸ hd) (l1 ▸ own)) fun d hd =>
      (spec_ok _).2 ⟨d, rfl, hd.trans ⟨fun x _ => x, fun x => x _⟩⟩
  have c2 : listed = true ↔ ∀ i f, r.fields[i]? = some f → f.Lists → ch.place ∈ ch.parties.places f.src →
      f.ReadBy ch.parties ch.place → l.entry i ch.place = r.data.getD i [] := by
    rw [h1, fl, ← l1]
    refine ⟨fun x i f hf => ?_, fun x i hi _ => x i _ (List.getElem?_eq_getElem hi)⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    exact x i hi hi
  refine checked _ _ (fun mine => ?_) fun bad => aborted _ _ (by
    simp only [Chan.receive, el, check, if_neg (mt c2.2 (by simp [bad]))]; rfl)
  dsimp only
  refine spec_bind (and_loop (fun i => ∀ hi : i < l.fields.length, ∀ title, l.fields[i].route = .echo title →
      ch.place ∈ ch.parties.places l.fields[i].dst → l.own.getD i [] =
        (ch.parties.others l.fields[i].src ch.place).flatMap fun k => ch.tag O title k ch.place (l.entry i k)) _
    (fun i it it' b hi e => ?_) fun it it' s e => by simp only [channel.Channel.receive_loop1.body, e, bind_tc_ok]; rfl) fun tagged h2 => ?_
  · simp only [channel.Channel.receive_loop1.body, e, bind_tc_ok]
    exact spec_bind (echoed_spec w hO h0 hp hL formed (fl ▸ hi)) fun d hd =>
      (spec_ok _).2 ⟨d, rfl, hd.trans ⟨fun x _ => x, fun x => x _⟩⟩
  have c4 : tagged = true ↔ ∀ i f title, r.fields[i]? = some f → f.route = .echo title → ch.place ∈ ch.parties.places f.dst →
      l.own.getD i [] = (ch.parties.others f.src ch.place).flatMap fun k => ch.tag O title k ch.place (l.entry i k) := by
    rw [h2, fl, ← l1]
    refine ⟨fun x i f t hf => ?_, fun x i hi _ t => x i _ t (List.getElem?_eq_getElem hi)⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    exact x i hi hi t
  refine checked _ _ (fun good => ?_) fun bad => aborted _ _ (by
    simp only [Chan.receive, el, check, if_pos (c2.1 mine), if_neg (mt c4.2 (by simp [bad]))]; rfl)
  have done : ch.receive O r (bytes y.val) = .ok (l, ch.absorb O l) := by
    simp only [Chan.receive, el, check, if_pos (c2.1 mine), if_pos (c4.1 good)]; rfl
  rw [done]
  exact spec_bind (absorb_spec w hO h0 hL l4 (l1 ▸ first)) fun c' hc => (spec_ok _).2 ⟨L, rfl, hL, l1, rfl, formed, hc⟩
omit w hO in
theorem on_spec (d : Array U8 64#usize) :
    channel.Channel.on c d ⦃ c' => ChannelIs c' { ch with dg := bytes d.val, task := none, next := 1 } ⦄ := by
  unfold channel.Channel.on
  simp only [parties_clone, secret_deref, secret_new, to_vec_eq, bind_tc_ok]
  exact (spec_ok _).2 ⟨h.parties, h.fine, h.place, h.sid, rfl, h.party, rfl, rfl, by simp, h.crs, h.kind, by simpa using h.keys⟩
omit w hO in
theorem kept_spec : channel.Channel.kept c ⦃ c' => ChannelIs c' { ch with task := none, next := 1 } ⦄ :=
  spec_mono (on_spec h c.digest) fun _ hc => h.dg ▸ hc
theorem branch_spec (a m : Slice U8) : channel.Channel.branch c a m ⦃ c' =>
    ChannelIs c' { ch with dg := O.digest "sign" [ch.dg, bytes a.val, bytes m.val], task := none, next := 1 } ⦄ := by
  have lab : bytes labels.SIGN.val = purpose "sign" := by unfold labels.SIGN; rw [toStr_bytes _ (by decide)]; decide
  unfold channel.Channel.branch
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (hO.hash _ _) fun d hd => spec_mono (on_spec h d) fun c' hc => ?_
  rwa [hd, lab, show parts _ = [ch.dg, bytes a.val, bytes m.val] by simp [parts, h.dg]] at hc
variable {s : String} {label : Str} (hs : bytes label.val = purpose s) {input : Slice (alloc.vec.Vec U8)}
  (hi : input.val.length = 1 ∨ input.val.length = 2)
include hs hi
theorem zero_stream_spec (hp : ch.party) {j : Usize} (hj : j.val ∈ ch.parties.others .all ch.place) :
    channel.Channel.zero_stream c j label input =
      ok (moulin_core.hash.opened 136#usize (ch.shared O s (owned input.val) j.val)) := by
  have mine := (h.keys hp).1
  have other := (mem_others.1 hj).2
  have pair : channel.Channel.pair_numbers c j ⦃ r => bytes r.1.val = ch.parties.number (min ch.place j) ∧
      bytes r.2.val = ch.parties.number (max ch.place j) ⦄ := by
    unfold channel.Channel.pair_numbers
    rw [← h.place] at mine ⊢
    split <;> simp only [bind_tc_ok, Std.uncurry_apply_pair]
    · have : c.place.val ≤ j.val := by scalar_tac
      exact spec_bind (number_bytes_spec h.are mine) fun a ha => spec_bind (number_bytes_spec h.are other) fun b hb =>
        (spec_ok _).2 (by simp [this, ha, hb])
    · have : j.val ≤ c.place.val := by scalar_tac
      exact spec_bind (number_bytes_spec h.are other) fun a ha => spec_bind (number_bytes_spec h.are mine) fun b hb =>
        (spec_ok _).2 (by simp [this, ha, hb])
  obtain ⟨⟨a, b⟩, e1, ha, hb⟩ := spec_imp_exists pair
  obtain ⟨k, e2, hk⟩ := spec_imp_exists (key_spec h hp hj)
  dsimp only at ha hb
  unfold channel.Channel.zero_stream
  simp only [e1, e2, Std.lift, bind_tc_ok, Std.uncurry_apply_pair, hO.prf_eq, Chan.shared, hk, hs]
  rcases hi with one | two
  · obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 one
    rw [if_pos (by scalar_tac), slice_at _ (by simp [one])]
    simp [ex, parts, owned, ha, hb]
  · obtain ⟨x, y, ex⟩ := List.length_eq_two.1 two
    rw [if_neg (by scalar_tac), slice_at _ (by simp [two]), slice_at _ (by simp [two])]
    simp [ex, parts, owned, ha, hb]
/-- The part of the zero-share from the signers below place k. -/
def Chan.below (O : Calls) (ch : Chan) (s : String) (input : List Bytes) (m n k : ℕ) : Fin n → ZMod m :=
  (((ch.parties.others .signers ch.place).filter (· < k)).map fun j =>
    if ch.place < j then filled m n (ch.shared O s input j) else -filled m n (ch.shared O s input j)).sum
theorem add_four_spec (hp : ch.party) {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m} (draws : Draws I m)
    {first : Usize} (lt : first.val ≤ 256) {n} (hn : n ≤ 2 ^ 32) {x : Slice (UScalar ty)} {v : Fin n → ZMod m}
    (hx : Holding x.val (List.ofFn (v + ch.below O s (owned input.val) m n first))) :
    channel.Channel.add_four I c first label input x ⦃ z =>
      Holding z.val (List.ofFn (v + ch.below O s (owned input.val) m n (first + 4))) ⦄ := by
  have big := usize_big
  have sorted := others_sorted ch.parties .signers ch.place
  have sl : c.parties.signers.val.length = ch.parties.signers.length := by rw [← h.parties]; simp [partiesOf, nats]
  unfold channel.Channel.add_four channel.Channel.add_four_loop
  step as ⟨e, he⟩
  refine spec_bind (run_loop _ (fun k (p : alloc.vec.Vec moulin_core.hash.Stream × alloc.vec.Vec Usize × alloc.vec.Vec Bool) =>
      ∃ l : List ℕ, l.length ≤ k - first.val ∧ (ch.parties.others .signers ch.place).filter (· < k) =
        (ch.parties.others .signers ch.place).filter (· < first.val) ++ l ∧
        p.1.val = l.map (fun j => moulin_core.hash.opened 136#usize (ch.shared O s (owned input.val) j)) ∧
        nats p.2.1.val = l.map (fun _ => 0) ∧ p.2.2.val = l.map fun j => decide (ch.place < j))
    id (by omega) ⟨[], by simp, by simp, rfl, rfl, rfl⟩ (fun k it it' p h1 h2 e' hq => ?_)
    fun it it' s e => by simp only [channel.Channel.add_four_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨A, B, C⟩ := p
    obtain ⟨l, l1, l2, l3, l4, l5⟩ := hq
    dsimp only at l3 l4 l5
    have skip : k.val ∉ ch.parties.others .signers ch.place → (ch.parties.others .signers ch.place).filter (· < k.val + 1) =
        (ch.parties.others .signers ch.place).filter (· < first.val) ++ l := fun no => by
      rw [filter_succ sorted, if_neg no, List.append_nil, l2]
    simp only [channel.Channel.add_four_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, l, by omega, skip fun c => by have := (mem_others.1 c).2; simp [Parties.places] at this; scalar_tac,
        l3, l4, l5⟩
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, l, by omega, skip fun c => (mem_others.1 c).1 (by rw [← h.place]; scalar_tac), l3, l4, l5⟩
    have mo : k.val ∈ ch.parties.others .signers ch.place :=
      mem_others.2 ⟨by rw [← h.place]; scalar_tac, by simp [Parties.places]; scalar_tac⟩
    have al : A.val.length = l.length := by simp [l3]
    have bl : B.val.length = l.length := by simpa [nats] using congrArg List.length l4
    have cl : C.val.length = l.length := by simp [l5]
    rw [zero_stream_spec w hO h hs hi hp (others_all mo), bind_tc_ok]
    step as ⟨A', hA⟩
    step as ⟨B', hB⟩
    step as ⟨C', hC⟩
    refine ⟨_, rfl, l ++ [k.val], by simp; omega, by rw [filter_succ sorted, if_pos mo, l2, List.append_assoc], by simp [hA, l3], ?_, ?_⟩
    · simpa [hB, nats] using l4
    · simp [hC, l5, ← h.place]
  · rintro ⟨A, B, C⟩ ⟨_, ⟨l, l1, l2, l3, l4, l5⟩, rfl⟩
    dsimp only at l3 l4 l5
    have e4 : e.val = first.val + 4 := by simpa using he
    rw [e4] at l1 l2
    have sum : ch.below O s (owned input.val) m n (first + 4) = ch.below O s (owned input.val) m n first + (l.map fun j =>
        if ch.place < j then filled m n (ch.shared O s (owned input.val) j) else -filled m n (ch.shared O s (owned input.val) j)).sum := by
      rw [Chan.below, l2, List.map_append, List.sum_append]; rfl
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ A) fun emp hemp => ?_
    split
    swap
    · refine spec_mono (draws A (l.map fun j => (ch.shared O s (owned input.val) j, decide (ch.place < j))) x _ B.deref C.deref
        (by simp [l3]) (by simp [l5]) (by simpa [Function.comp_def] using l4) (by simp; omega) hx (by simpa using hn)) fun z hz => ?_
      refine hz.trans (congrArg _ (List.ext_getElem (by simp) fun i _ b => ?_))
      have cast : ∀ {k} (e : k = n) (i : Fin k) (l : List ℕ), (l.map fun j => if ch.place < j then filled m k (ch.shared O s (owned input.val) j)
          else -filled m k (ch.shared O s (owned input.val) j)).sum i = (l.map fun j => if ch.place < j then
          filled m n (ch.shared O s (owned input.val) j) else -filled m n (ch.shared O s (owned input.val) j)).sum (i.cast e) := by
        rintro _ rfl _ _; rfl
      simp only [List.getElem_ofFn, List.map_map, Function.comp_def, decide_eq_true_eq, sum, cast (List.length_ofFn ..)]
      simp [add_assoc]
    · have : l = [] := by simpa [l3, hemp] using ‹emp = true›
      exact (spec_ok _).2 (by simpa [sum, this] using hx)
theorem add_zero_spec {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m} (draws : Draws I m) {x : Slice (UScalar ty)}
    {v : List (ZMod m)} (hx : Holding x.val v) (hn : v.length ≤ 2 ^ 32) :
    channel.Channel.add_zero I c label input x ⦃ z => Holding z.val (ch.pad O s (owned input.val) v) ⦄ := by
  have big := usize_big
  have sl : c.parties.signers.val.length = ch.parties.signers.length := by rw [← h.parties]; simp [partiesOf, nats]
  have few := h.fine.1
  unfold channel.Channel.add_zero
  split
  swap
  · rename_i no
    exact (spec_ok _).2 (by simpa [Chan.pad, Chan.zero, ← h.party, no] using hx)
  rename_i yes
  have hp : ch.party := h.party ▸ yes
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have eb : b.val = (ch.parties.signers.length + 3) / 4 := by simp [hb, ha, sl]
  unfold channel.Channel.add_zero_loop
  refine spec_mono (run_loop _ (fun k (z : Slice (UScalar ty)) => Holding z.val
      (List.ofFn ((fun i : Fin v.length => v[i]) + ch.below O s (owned input.val) m v.length (4 * k)))) id (by simp)
    (by simpa [Chan.below] using hx) (fun k it it' z _ h2 e hz => ?_)
    fun it it' s e => by simp only [channel.Channel.add_zero_loop.body, e, bind_tc_ok]; rfl) ?_
  · simp only [channel.Channel.add_zero_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have ef : f.val = 4 * k.val := by simpa using hf
    refine spec_bind (add_four_spec w hO h hs hi hp draws (by omega) hn (ef ▸ hz)) fun z' hz' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [ef] at hz'
  · rintro z ⟨_, hz, rfl⟩
    rw [Chan.below, filter_all fun y hy => by have := (mem_others.1 hy).2; simp [Parties.places] at this; omega] at hz
    simp only [Chan.pad, Chan.zero, hp, if_true]
    exact hz
theorem add_zero_p {x : Slice U64} {v : List Fp} (hx : Holding x.val v) (hn : v.length ≤ 2 ^ 32) : channel.Channel.add_zero
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar c label input x ⦃ z => Holding z.val (ch.pad O s (owned input.val) v) ⦄ :=
  add_zero_spec w hO h hs hi (draws_p w) hx hn
theorem add_zero_q {x : Slice U32} {v : List Fq} (hx : Holding x.val v) (hn : v.length ≤ 2 ^ 32) : channel.Channel.add_zero
    moulin_core.field.Fq.Insts.Moulin_coreFieldScalar c label input x ⦃ z => Holding z.val (ch.pad O s (owned input.val) v) ⦄ :=
  add_zero_spec w hO h hs hi (draws_q w) hx hn
end Refine.MoulinUnaided.Wire
