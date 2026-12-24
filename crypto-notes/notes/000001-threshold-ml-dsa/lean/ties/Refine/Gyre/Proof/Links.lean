import Refine.Gyre.Proof.Defs
import Rust.Gyre.Funs.Links
import Refine.Gyre.Proof.Basic
import Refine.Gyre.Proof.Wire
import Refine.Gyre.Proof.Poly
import Refine.Gyre.Proof.Task
/-! # links.rs: requests for parts, pads, tags, quorums and robust openings

Each lemma binds a call of links.rs to the definition of `Gyre.Party` that a member reads. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre

/-! ## Requests -/
theorem parties_some {b : Bytes} {i : ℕ} {within l : List ℕ} (h : Party.parties b i within = some l) :
    i < b.length ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, 0 < x ∧ x ∈ within := by
  unfold Party.parties at h
  dsimp only at h
  split_ifs at h with c
  cases h
  exact ⟨c.1, c.2.2.1, c.2.2.2⟩

theorem parties_le {b : Bytes} {i : ℕ} {within l : List ℕ} (h : Party.parties b i within = some l) : l.length ≤ 255 := by
  unfold Party.parties at h
  dsimp only at h
  split_ifs at h with c
  cases h
  rw [c.2.1]; exact Nat.le_of_lt_succ (b.getD i 0).isLt
theorem links_max (h : Words64) : Usize.max = 2 ^ 64 - 1 := by
  unfold Words64 at h
  simp [Usize.max, Usize.numBits, h]
/-- What a request that `Party.request` accepts meets: a rising active list of more than `2f` members, and block numbers
from 1 to the number of members. -/
structure ReqOk (members : List ℕ) (f : ℕ) (m : Party.Request) : Prop where
  (rising : m.active.Pairwise (· < ·)) (active : ∀ i ∈ m.active, i ∈ members) (many : 2 * f < m.active.length)
  (blocks : ∀ b ∈ m.blocks, 1 ≤ b ∧ b ≤ members.length) (short : m.active.length ≤ 255 ∧ m.blocks.length ≤ 255)

theorem request_ok {b : Bytes} {i : ℕ} {members : List ℕ} {f : ℕ} {m : Party.Request}
    (h : Party.request b i members f = some m) : ReqOk members f m := by
  unfold Party.request at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨active, ha, blocks, hb, h⟩ := h
  split_ifs at h with c
  cases h
  obtain ⟨-, ra, ma⟩ := parties_some ha
  obtain ⟨-, -, mb⟩ := parties_some hb
  refine ⟨ra, fun i hi => (ma i hi).2, c.1, fun b hb' => ?_, parties_le ha, parties_le hb⟩
  have := (mb b hb').2
  simp only [Party.upTo, List.mem_range'_1] at this
  omega

theorem block_loop_spec (v : alloc.vec.Vec U32) (f fr size : Usize) (hs : size.val = v.val.length) (hv : v.val.length < 2 ^ 31)
    (hf : 2 * f.val < 2 ^ 31) (hsz : 0 < size.val) :
    links.Request.block_loop ⟨0#usize, size⟩ v f fr (alloc.vec.Vec.new U32) size ⦃ g => nats g.val =
      ((List.range size.val).filter fun k => (k + size.val - fr.val % size.val) % size.val ≤ 2 * f.val).map
        fun k => (v.val.getD k 0#u32).val ⦄ := by
  unfold links.Request.block_loop
  refine index_loop _ (fun k (g : alloc.vec.Vec U32) => nats g.val =
      ((List.range k).filter fun k => (k + size.val - fr.val % size.val) % size.val ≤ 2 * f.val).map
        (fun k => (v.val.getD k 0#u32).val) ∧ g.val.length ≤ k) _ _ _ _ (by simp) ⟨by simp [nats], by simp⟩ ?_ ?_
  · rintro i it it' g hi e ⟨h1, h2⟩
    simp only [links.Request.block_loop.body, e, bind_tc_ok]
    have hm : fr.val % size.val < size.val := Nat.mod_lt _ hsz
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨e2, he2⟩
    split
    · step as ⟨x, hx⟩
      step as ⟨g', hg'⟩
      refine ⟨_, rfl, ?_, by simp [hg']; omega⟩
      rw [hg', nats, List.map_append, ← nats, h1, List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil]
      rw [if_pos (by simp_all)]
      simp [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < v.val.length)]
    · refine ⟨_, rfl, ?_, by omega⟩
      rw [h1, List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil]
      rw [if_neg (by simp_all)]
      simp
  · rintro it it' g e ⟨h1, h2⟩
    simp only [links.Request.block_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem cast_usize_u32 (b : U32) : (UScalar.cast .Usize b).val = b.val := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) (by rcases System.Platform.numBits_eq with h | h <;> omega)
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by scalar_tac)
theorem parties_len {b : Bytes} {i : ℕ} {within l : List ℕ} (h : Party.parties b i within = some l) :
    i + 1 + l.length ≤ b.length := by
  unfold Party.parties at h
  dsimp only at h
  split_ifs at h with c
  cases h
  have := c.2.1
  simp only [List.length_map, Party.cut, List.length_take, List.length_drop] at this
  omega
@[step] theorem request_block_spec (r : links.Request) (m : Party.Request) (hr : RequestIs r m) (b : U32) (mm f n : Usize)
    (hb : 1 ≤ b.val) (hf : 2 * f.val < m.active.length) (ha : m.active.length < 2 ^ 31) (hm : 0 < mm.val)
    (hn : b.val * n.val < 2 ^ 32) :
    links.Request.block r b mm f n ⦃ k => k.start.val = (b.val - 1) * n.val / mm.val ∧ k.end.val = b.val * n.val / mm.val ∧
      nats k.group.val = m.group f.val b.val ⦄ := by
  unfold links.Request.block
  have hv := congrArg List.length hr.1
  simp only [nats, List.length_map] at hv
  have big := Rust.usize_big
  step as ⟨i, hi⟩
  have ei : i.val = b.val := by rw [hi]; exact cast_usize_u32 b
  step as ⟨fr, hfr⟩
  refine spec_bind (block_loop_spec r.active f fr (alloc.vec.Vec.len r.active) rfl (by omega) (by omega) (by simp; omega)) fun g hg => ?_
  have h1 : fr.val * n.val < 2 ^ 32 := by rw [hfr, ei]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hn
  have h2 : (fr.val + 1) * n.val < 2 ^ 32 := by rw [hfr, ei, Nat.sub_add_cancel hb]; exact hn
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  refine ⟨by rw [ha2, ha1, hfr, ei], by rw [ha5, ha4, ha3, hfr, ei, Nat.sub_add_cancel hb], ?_⟩
  rw [hg]
  have e1 := hr.1
  simp only [Party.Request.group, ← e1, nats, List.length_map, alloc.vec.Vec.len_val, hfr, ei]
  apply List.map_congr_left
  intro k hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.active.val[k]? <;> rfl

@[step] theorem request_read_spec (bytes : Slice U8) (at' : Usize) (members : Slice U32) (f : Usize)
    (hm : members.val.length < 2 ^ 31) (hf : 2 * f.val < 2 ^ 31) :
    links.Request.read bytes at' members f ⦃ r =>
      Option.Rel RequestIs r (Party.request (Rust.bytes bytes.val) at'.val (nats members.val) f.val) ⦄ := by
  unfold links.Request.read
  have big := Rust.usize_big
  have hb := bytes.property
  have e2 : (Rust.bytes bytes.val).length = bytes.val.length := by simp [Rust.bytes]
  step as ⟨o, ho⟩
  rcases o with _ | a
  · simp only [Option.map_none] at ho
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    simp [Party.request, ← ho]
  · simp only [Option.map_some] at ho
    have pa := parties_len ho.symm
    have e1 : (nats a.val).length = a.val.length := by simp [nats]
    simp only [Rust.branch_some, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i2, hi2⟩
    step as ⟨v, hv⟩
    have ev : nats v.deref.val = Party.upTo (nats members.val).length := by
      have := hv
      simp only [nats, List.length_map] at this ⊢
      simpa [alloc.vec.Vec.deref] using this
    have e3 : at'.val + 1 + (nats a.val).length = i2.val := by rw [hi2, hi, e1]; simp
    step as ⟨o1, ho1⟩
    rcases o1 with _ | c
    · simp only [Option.map_none] at ho1
      simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
      have : Party.request (Rust.bytes bytes.val) at'.val (nats members.val) f.val = none := by
        simp only [Party.request, ← ho, Option.bind_eq_bind]
        dsimp only [Option.bind]
        rw [e3, ← ev, ← ho1]
      rw [this]; exact Option.Rel.none
    · simp only [Option.map_some] at ho1
      have pc := parties_len ho1.symm
      have e4 : (nats c.val).length = c.val.length := by simp [nats]
      simp only [Rust.branch_some, bind_tc_ok]
      have hR : Party.request (Rust.bytes bytes.val) at'.val (nats members.val) f.val =
          if 2 * f.val < (nats a.val).length ∧ (Rust.bytes bytes.val).length = at'.val + 2 + (nats a.val).length + (nats c.val).length
          then some ⟨nats a.val, nats c.val⟩ else none := by
        simp only [Party.request, ← ho, Option.bind_eq_bind]
        dsimp only [Option.bind]
        rw [e3, ← ev, ← ho1]
      rw [hR]
      step*
      all_goals first
        | (rw [if_pos (by constructor <;> scalar_tac)]; exact Option.Rel.some ⟨rfl, rfl⟩)
        | (rw [if_neg (by intro h; obtain ⟨h1, h2⟩ := h; scalar_tac)]; exact Option.Rel.none)
@[step] theorem request_put_spec (r : links.Request) (m : Party.Request) (hr : RequestIs r m) (out : alloc.vec.Vec U8)
    (h : out.val.length + 2 + m.active.length + m.blocks.length ≤ Usize.max) :
    links.Request.put r out ⦃ o => Rust.bytes o.val = Rust.bytes out.val ++ Party.putParties m.active ++ Party.putParties m.blocks ⦄ := by
  unfold links.Request.put
  have e1 : (nats r.active.val) = m.active := hr.1
  have e2 : (nats r.blocks.val) = m.blocks := hr.2
  have l1 : r.active.val.length = m.active.length := by rw [← e1]; simp [nats]
  have l2 : r.blocks.val.length = m.blocks.length := by rw [← e2]; simp [nats]
  step as ⟨o1, h1⟩
  · simp [alloc.vec.Vec.deref]; omega
  step as ⟨o2, h2⟩
  · have : o1.val.length = out.val.length + 1 + r.active.val.length := by
      have := congrArg List.length h1; simp [Party.putParties, Rust.bytes, alloc.vec.Vec.deref] at this; omega
    simp [alloc.vec.Vec.deref]; omega
  rw [h2, h1]
  simp [alloc.vec.Vec.deref, e1, e2, List.append_assoc]
variable {O : Party.Oracles}

/-- The links read the member's party, batch and seed, and the members and keys of its run, and nothing else. -/
theorem LinksIs.congr {l : links.Links} {x x' : Party.Member} {r r' : Party.Run} {p : Bool} (hl : LinksIs O l x r p)
    (hx : x'.me = x.me ∧ x'.batch = x.batch ∧ x'.seed = x.seed) (hr : r'.members = r.members ∧ r'.got = r.got) :
    LinksIs O l x' r' p := by
  obtain ⟨e1, e2, e3⟩ := hx
  obtain ⟨e4, e5⟩ := hr
  have hm (i : ℕ) : x'.made O i = x.made O i := by simp only [Party.Member.made, e1, e2, e3]
  exact ⟨e1 ▸ hl.me, e4 ▸ hl.members, e2 ▸ hl.session, e4 ▸ hl.rising, by rw [e4, e2]; exact hl.listed, by rw [e4, e1]; exact hl.mine,
    by rw [e4, e5]; exact hl.got, by rw [e4, e5, e2, e1]; exact hl.sending, by simp only [e4, hm, e2, e1]; exact hl.checking,
    fun h => by simp only [e4, e5, hm, e2, e1]; exact hl.pad h⟩

/-- The tags of `tags_spec` are those of `Member.vouch`. -/
theorem vouch_tags (x : Party.Member) (r : Party.Run) (kind : ℕ) (body : Bytes) :
    (x.vouch O r kind body).1 = ((r.members.zip r.got).filter (·.1 ≠ x.me)).flatMap fun a =>
      O.tag (O.tagKey a.2 x.batch.sid a.1 x.me) x.batch.sid x.me a.1 (x.statement O r kind body) := by
  rfl

/-! ## Tags and statements -/
variable [X : Ext]

@[step] theorem topic_on_spec (hA : Answers O) (t : links.Topic) (body : Array U8 64#usize) :
    links.Topic.on t body ⦃ r =>
      Rust.bytes r.val = O.digest 17 (Rust.byte t.kind :: Rust.bytes t.session.val ++ Rust.bytes t.view.val ++ Rust.bytes body.val) ⦄ := by
  unfold links.Topic.on
  have big := Rust.usize_big
  simp only [lift, bind_tc_ok, Std.Array.to_slice, alloc.slice.Slice.into_vec]
  step as ⟨r1, hr1⟩
  · simp; omega
  step as ⟨r2, hr2⟩
  · simp [hr1]; omega
  step as ⟨r3, hr3⟩
  · simp [hr2, hr1]; omega
  refine spec_mono (hA.digest _ _) fun y hy => ?_
  rw [hy]
  simp [hr3, hr2, hr1, Rust.bytes, message.OF_STATEMENT, Array.make]
/-- The topic of a statement of the kind `kind` by the member `x` at its run `r`. A vote covers no view. -/
def TopicIs (t : links.Topic) (x : Party.Member) (r : Party.Run) (kind : ℕ) : Prop :=
  t.kind.val = kind ∧ Rust.bytes t.session.val = x.batch.sid ∧ Rust.bytes t.view.val = if kind = 7 then Party.zeros 64 else r.view

theorem on_statement (hA : Answers O) {t : links.Topic} {x : Party.Member} {r : Party.Run} {kind : ℕ} (ht : TopicIs t x r kind)
    (body : Array U8 64#usize) :
    links.Topic.on t body ⦃ y => Rust.bytes y.val = x.statement O r kind (Rust.bytes body.val) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hb : Rust.byte t.kind = Party.byte kind := by
    apply Fin.ext
    simp only [Rust.byte, Party.byte, Fin.val_ofNat]
    rw [← h1, Nat.mod_eq_of_lt (by scalar_tac)]
  refine spec_mono (topic_on_spec hA t body) fun y hy => ?_
  rw [hy, Party.Member.statement, h2, h3, hb]
/-! ## The keys of a member -/
omit X in
theorem links_byte_xor {a b c : U8} (h : c.bv = a.bv ^^^ b.bv) : Rust.byte c = Rust.byte a ^^^ Rust.byte b := by
  refine Fin.ext ?_
  have : c.val = a.val ^^^ b.val := by show c.bv.toNat = _; rw [h, BitVec.toNat_xor]; rfl
  show c.val = (a.val ^^^ b.val) % 256
  rw [← this, Nat.mod_eq_of_lt (by scalar_tac)]
omit X in
theorem xor_loop_spec (key other : Array U8 32#usize) :
    links.Links.new_loop0_loop0 ⟨0#usize, 32#usize⟩ key other ⦃ r =>
      Rust.bytes r.val = Party.xor (Rust.bytes key.val) (Rust.bytes other.val) ⦄ := by
  unfold links.Links.new_loop0_loop0
  refine spec_mono (fill_loop _ (fun j v => Rust.byte v = Rust.byte key.val[j]! ^^^ Rust.byte other.val[j]!) _ _ _ (by simp)
    (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' k _ hj e _ hk
    simp only [links.Links.new_loop0_loop0.body, e, bind_tc_ok]
    have hj' : j.val < 32 := by simpa using hj
    step as ⟨v1, hv1⟩
    step as ⟨v2, hv2⟩
    simp only [lift, bind_tc_ok]
    step as ⟨k', hk'⟩
    refine ⟨v2 ^^^ v1, ?_, by rw [hk']⟩
    have e1 : v2 = key.val[j.val]! := by
      rw [hv2, ← getElem!_pos k.val j.val (by simp; omega), hk j.val (Or.inr le_rfl)]
    have e2 : v1 = other.val[j.val]! := by rw [hv1, ← getElem!_pos other.val j.val (by simp; omega)]
    rw [← e1, ← e2]
    exact links_byte_xor (by simp)
  · intro it it' x e
    simp only [links.Links.new_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  have l1 : r.val.length = 32 := by simp
  have l2 : key.val.length = 32 := by simp
  have l3 : other.val.length = 32 := by simp
  apply List.ext_getElem (by simp [Party.xor, Rust.bytes, l1, l2, l3])
  intro j h1 h2
  have hj : j < 32 := by simpa [Rust.bytes, l1] using h1
  have := hr.1 j (by simp) (by simpa using hj)
  simp only [Rust.bytes, List.getElem_map, Party.xor, List.getElem_zipWith]
  rw [← getElem!_pos r.val j (by omega), this, getElem!_pos key.val j (by omega), getElem!_pos other.val j (by omega)]
@[step] theorem links_new_spec (hA : Answers O) (x : Party.Member) (r : Party.Run) (session : Array U8 64#usize) (me : U32)
    (members : Slice U32) (made received : Slice (Array U8 32#usize))
    (hs : Rust.bytes session.val = x.batch.sid) (hme : me.val = x.me) (hm : nats members.val = r.members)
    (hmade : r.members.length ≤ made.val.length ∧ ∀ k < r.members.length, Rust.bytes made.val[k]!.val = x.made O (r.members.getD k 0))
    (hrec : r.members.length ≤ received.val.length ∧ ∀ k < r.members.length, Rust.bytes received.val[k]!.val = r.got.getD k [])
    (hgot : r.members.length ≤ r.got.length)
    (hrise : r.members.Pairwise (· < ·)) (hlisted : ∀ i ∈ r.members, i ∈ x.batch.listed) (hmine : x.me ∈ r.members)
    (hlen : r.members.length < 2 ^ 31) :
    links.Links.new session me members made received ⦃ l => LinksIs O l x r true ⦄ := by
  unfold links.Links.new
  have big := Rust.usize_big
  have lm : members.val.length = r.members.length := by rw [← hm]; simp [nats]
  let Pad (a : ℕ × Bytes) : Bytes := Party.xor (O.padHalf (x.made O a.1) x.batch.sid x.me a.1) (O.padHalf a.2 x.batch.sid a.1 x.me)
  let Snd (a : ℕ × Bytes) : Bytes := O.tagKey a.2 x.batch.sid a.1 x.me
  let Chk (i : ℕ) : Bytes := O.tagKey (x.made O i) x.batch.sid x.me i
  have hz (k : ℕ) (hk : k < r.members.length) : (r.members.zip r.got)[k]? = some (r.members.getD k 0, r.got.getD k []) := by
    rw [List.getElem?_zip_eq_some]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega : k < r.got.length)]
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (Array U8 32#usize)) =>
      s.1.val.map (Rust.bytes ·.val) = ((r.members.zip r.got).take k).map Pad ∧
      s.2.1.val.map (Rust.bytes ·.val) = ((r.members.zip r.got).take k).map Snd ∧
      s.2.2.val.map (Rust.bytes ·.val) = (r.members.take k).map Chk ∧ s.1.val.length = k ∧ s.2.1.val.length = k ∧ s.2.2.val.length = k)
    (fun s => s.1.val.map (Rust.bytes ·.val) = (r.members.zip r.got).map Pad ∧ s.2.1.val.map (Rust.bytes ·.val) = (r.members.zip r.got).map Snd ∧
      s.2.2.val.map (Rust.bytes ·.val) = r.members.map Chk) _ _ _ (by simp) (by simp) ?_ ?_) fun s hres => ?_
  · rintro i it it' ⟨p1, s1, c1⟩ hi e ⟨h1, h2, h3, l1, l2, l3⟩
    simp only [links.Links.new_loop0.body, e, bind_tc_ok]
    have hi' : i.val < r.members.length := by simpa [lm] using hi
    have em : (members.val[i.val]!).val = r.members.getD i.val 0 := by
      rw [← hm]; simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < members.val.length),
        getElem!_pos members.val i.val (by omega)]
    step as ⟨a, ha⟩
    step as ⟨m1, hm1⟩
    refine spec_bind (hA.padHalf a session me m1) fun key hkey => ?_
    step as ⟨a1, ha1⟩
    step as ⟨m2, hm2⟩
    refine spec_bind (hA.padHalf a1 session m2 me) fun other hother => ?_
    refine spec_bind (xor_loop_spec key other) fun key1 hkey1 => ?_
    step as ⟨p2, hp2⟩
    step as ⟨a2, ha2⟩
    step as ⟨m3, hm3⟩
    refine spec_bind (hA.tagKey a2 session m3 me) fun t1 ht1 => ?_
    step as ⟨s2, hs2⟩
    step as ⟨a4, ha4⟩
    step as ⟨m4, hm4⟩
    refine spec_bind (hA.tagKey a4 session me m4) fun t2 ht2 => ?_
    step as ⟨c2, hc2⟩
    have ea : Rust.bytes a.val = x.made O (r.members.getD i.val 0) := by
      rw [ha, ← getElem!_pos made.val i.val (by omega)]; exact hmade.2 i.val hi'
    have ea1 : Rust.bytes a1.val = r.got.getD i.val [] := by
      rw [ha1, ← getElem!_pos received.val i.val (by omega)]; exact hrec.2 i.val hi'
    have ea2 : Rust.bytes a2.val = r.got.getD i.val [] := by
      rw [ha2, ← getElem!_pos received.val i.val (by omega)]; exact hrec.2 i.val hi'
    have ea4 : Rust.bytes a4.val = x.made O (r.members.getD i.val 0) := by
      rw [ha4, ← getElem!_pos made.val i.val (by omega)]; exact hmade.2 i.val hi'
    have e1 : m1.val = r.members.getD i.val 0 := by rw [hm1, ← getElem!_pos members.val i.val (by omega), em]
    have e2 : m2.val = r.members.getD i.val 0 := by rw [hm2, ← getElem!_pos members.val i.val (by omega), em]
    have e3 : m3.val = r.members.getD i.val 0 := by rw [hm3, ← getElem!_pos members.val i.val (by omega), em]
    have e4 : m4.val = r.members.getD i.val 0 := by rw [hm4, ← getElem!_pos members.val i.val (by omega), em]
    have ht : (r.members.zip r.got).take (i.val + 1) = (r.members.zip r.got).take i.val ++ [(r.members.getD i.val 0, r.got.getD i.val [])] := by
      rw [List.take_add_one, hz i.val hi']; rfl
    have ht' : r.members.take (i.val + 1) = r.members.take i.val ++ [r.members.getD i.val 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    refine ⟨_, rfl, ?_, ?_, ?_, by simp [hp2, l1], by simp [hs2, l2], by simp [hc2, l3]⟩
    · rw [hp2, List.map_append, h1, ht, List.map_append]
      simp [hkey1, hkey, hother, ea, ea1, e1, e2, hs, hme, Pad]
    · rw [hs2, List.map_append, h2, ht, List.map_append]
      simp [ht1, ea2, e3, hs, hme, Snd]
    · rw [hc2, List.map_append, h3, ht', List.map_append]
      simp [ht2, ea4, e4, hs, hme, Chk]
  · rintro it it' s e ⟨h1, h2, h3, -, -, -⟩
    simp only [links.Links.new_loop0.body, e, bind_tc_ok]
    have e5 : (Slice.len members).val = r.members.length := by simp [lm]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [h1, e5, List.take_of_length_le (by simp)]
    · rw [h2, e5, List.take_of_length_le (by simp)]
    · rw [h3, e5, List.take_of_length_le le_rfl]
  obtain ⟨v, hv, ev⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 members fun _ _ => rfl)
  rw [hv]
  simp only [bind_tc_ok]
  refine (spec_ok _).2 ⟨hme, ?_, hs, hrise, hlisted, hmine, hgot, ?_, ?_, fun _ => ?_⟩
  · rw [← hm, ev]; rfl
  · rw [hres.2.1]
  · rw [hres.2.2]
  · rw [hres.1]
omit X in
theorem links_each {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons a l ih =>
    unfold zeroize.each
    exact spec_bind (h a) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
omit X in
theorem wipe_keys (v : alloc.vec.Vec (Array U8 32#usize)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v ⦃ r => r.val = [] ⦄ := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (links_each _ (fun a => spec_bind (links_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ =>
    (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 (by simp [alloc.vec.Vec.new])
omit X in
@[step] theorem links_forget_pads_spec {l : links.Links} {x : Party.Member} {r : Party.Run} {p : Bool} (hl : LinksIs O l x r p) :
    links.Links.forget_pads l ⦃ l' => LinksIs O l' x r false ∧ l'.pad.val = [] ⦄ := by
  unfold links.Links.forget_pads
  refine spec_bind (wipe_keys l.pad) fun v hv => (spec_ok _).2 ⟨?_, hv⟩
  exact ⟨hl.me, hl.members, hl.session, hl.rising, hl.listed, hl.mine, hl.got, hl.sending, hl.checking, fun h => nomatch h⟩
/-! ## Parts, tags, quorums and openings -/
omit X in
theorem pad_loop (hW : Words64) (me other : U32) (s : alloc.vec.Vec U32) (fr len : Usize) (pad : field.Shares) (F p : ℕ → Fq)
    (hs : Has s.val (fr.val + len.val) F) (hp : Streams pad len.val p) :
    links.Links.block_parts_loop1_loop0 ⟨0#usize, len⟩ me s fr other pad ⦃ r => Has r.val (fr.val + len.val) fun i =>
      if fr.val ≤ i then F i + if me.val < other.val then p (i - fr.val) else -p (i - fr.val) else F i ⦄ := by
  unfold links.Links.block_parts_loop1_loop0
  have hp' := (holds_range.1 hp).reads
  have hl := hs.1
  have hmax := s.property
  let δ (c : ℕ) : Fq := if me.val < other.val then p c else -p c
  refine index_loop _ (fun k (a : alloc.vec.Vec U32 × field.Shares) => a.2 = pad ∧ Has a.1.val (fr.val + len.val) fun i =>
    if fr.val ≤ i ∧ i < fr.val + k then F i + δ (i - fr.val) else F i) _ _ _ _ (by simp)
    ⟨rfl, hs.congr fun i _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro c it it' ⟨a, pd⟩ hc e ⟨rfl, h⟩
    simp only [links.Links.block_parts_loop1_loop0.body, e, bind_tc_ok]
    have la := h.1
    dsimp only at la h
    step as ⟨i1, hi1⟩
    refine spec_bind (read_vec h.reads hi1 (by omega)) fun part hpart => ?_
    rw [if_neg (by omega)] at hpart
    have hnew : (if me < other then do
          let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) pd c
          mldsa.ring.add part i3
        else do
          let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) pd c
          mldsa.ring.sub part i3) ⦃ y => Is y (F (fr.val + c.val) + δ c.val) ⦄ := by
      split
      · rename_i hlt
        refine spec_bind (read_vec hp' rfl hc) fun y hy => spec_mono (add_is hpart hy) fun z hz => hz.of_eq ?_
        simp only [δ, if_pos (show me.val < other.val from hlt)]
      · rename_i hlt
        refine spec_bind (read_vec hp' rfl hc) fun y hy => spec_mono (sub_is hpart hy) fun z hz => hz.of_eq ?_
        simp only [δ, if_neg (show ¬ me.val < other.val from hlt), sub_eq_add_neg]
    refine spec_bind hnew fun y hy => ?_
    step as ⟨i3, hi3⟩
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hback]
    refine (by simpa using h.set (i := i3.val) hy : Has _ _ _).congr fun i hi => ?_
    by_cases ei : i = i3.val
    · subst ei; rw [Function.update_self, if_pos (by omega), hi3, Nat.add_sub_cancel_left]
    · rw [Function.update_of_ne ei]
      by_cases c1 : fr.val ≤ i ∧ i < fr.val + c.val
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1, if_neg (by omega)]
  · rintro it it' ⟨a, pd⟩ e ⟨rfl, h⟩
    simp only [links.Links.block_parts_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun i hi => ?_⟩
    by_cases c1 : fr.val ≤ i
    · rw [if_pos ⟨c1, hi⟩, if_pos c1]
    · rw [if_neg fun c => c1 c.1, if_neg c1]
/-- The pad of the pair with `j` on value `c` of a block, with its sign. -/
def signedPad (O : Party.Oracles) (x : Party.Member) (r : Party.Run) (G : List ℕ) (b j c : ℕ) : Fq :=
  let pad := O.pads (Party.xor (O.padHalf (x.made O j) x.batch.sid x.me j)
    (O.padHalf (r.got.getD (r.members.idxOf j) []) x.batch.sid j x.me)) x.batch.sid (min x.me j) (max x.me j)
    (O.digest 18 (r.view ++ Party.putParties G)) b c
  if x.me < j then pad else -pad
theorem block_parts_spec (hW : Words64) (hA : Answers O) {l : links.Links} {x : Party.Member} {r : Party.Run} (hl : LinksIs O l x r true)
    (out : field.Shares) (w₀ : List Fq) (ho : Holds out.val w₀) (lc : Slice U32) (v : List Fq) (hv : Holds lc.val v)
    (at' : links.Block) (G : List ℕ) (hG : nats at'.group.val = G) (nd : G.Nodup) (sub : ∀ j ∈ G, j ∈ r.members) (mine : x.me ∈ G)
    (few : G.length ≤ 255) (hq : ∀ i ∈ r.members, i ≤ 128) (hse : at'.start.val ≤ at'.end.val) (he : at'.end.val ≤ v.length)
    (hn : w₀.length + v.length < 2 ^ 40) (hcap : v.length ≤ 2 ^ 25) (view : Array U8 64#usize) (hview : Rust.bytes view.val = r.view) (b : U32) :
    links.Links.block_parts l out lc at' view b ⦃ o => Holds o.val (w₀ ++ (List.range (at'.end.val - at'.start.val)).map fun c =>
      Party.weight G 0 x.me * v.getD (at'.start.val + c) 0 + ((G.erase x.me).map fun j => signedPad O x r G b.val j c).sum) ⦄ := by
  unfold links.Links.block_parts
  have big := links_max hW
  have lG : at'.group.val.length = G.length := by rw [← hG]; simp [nats]
  have lo := ho.length
  step as ⟨s, hs⟩
  step as ⟨by0, hby0⟩
  refine spec_bind (put_parties_spec by0 _ (by rw [Rust.deref_val, hby0, hs]; simp; omega)) fun by1 hby1 => ?_
  refine spec_bind (hA.digest _ _) fun nm hnm => ?_
  rw [Rust.deref_val, hby1, Rust.deref_val, hG, hby0, hs, Rust.to_slice_val, hview,
    show message.OF_GROUP.val = 18 by unfold message.OF_GROUP; rfl] at hnm
  refine spec_bind (weights_spec _ 0#u32 (by rwa [Rust.deref_val, hG])
    (fun p hp => (hq p (sub p (by rwa [Rust.deref_val, hG] at hp))).trans_lt (by decide)) (by decide) (by rw [Rust.deref_val]; omega))
    fun ws hws => ?_
  refine spec_bind (place_spec _ l.me (by rwa [Rust.deref_val, hG])) fun i hi => ?_
  rw [Rust.deref_val, hG] at hws hi
  rw [hl.me] at hi
  have hix := List.idxOf_lt_length_of_mem mine
  refine spec_bind (read_vec hws.reads hi (by simpa using hix)) fun wt hwt => ?_
  have hwt : Is wt (Party.weight G 0 x.me) := hwt.of_eq (by simp [List.getD_eq_getElem?_getD, hix])
  let g (c : ℕ) : Fq := Party.weight G 0 x.me * v.getD (at'.start.val + c) 0
  let F₀ (i : ℕ) : Fq := if i < w₀.length then w₀.getD i 0 else g (i - w₀.length)
  unfold links.Links.block_parts_loop0
  refine spec_bind (index_loop _ (fun k (a : alloc.vec.Vec U32) => at'.start.val ≤ k ∧ Has a.val (w₀.length + (k - at'.start.val)) F₀)
    (fun a : alloc.vec.Vec U32 => Has a.val (w₀.length + (at'.end.val - at'.start.val)) F₀) _ _ _ hse
    ⟨le_rfl, by rw [Nat.sub_self, Nat.add_zero]; exact (holds_iff.1 ho).congr fun i hi => (if_pos hi).symm⟩ ?_ ?_) fun v1 hv1 => ?_
  · rintro k it it' a hk e ⟨h0, h1⟩
    simp only [links.Links.block_parts_loop0.body, e, bind_tc_ok]
    refine spec_bind (read_slice hv.reads rfl (by omega)) fun y hy => spec_bind (mul_is hwt hy) fun z hz => ?_
    have la := h1.1
    step as ⟨a1, ha1⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ha1, show w₀.length + (k.val + 1 - at'.start.val) = w₀.length + (k.val - at'.start.val) + 1 by omega]
    refine h1.push (hz.of_eq ?_)
    simp only [F₀, g, if_neg (show ¬ w₀.length + (k.val - at'.start.val) < w₀.length by omega), Nat.add_sub_cancel_left,
      Nat.add_sub_cancel' h0]
  · rintro it it' a e ⟨-, h1⟩
    simp only [links.Links.block_parts_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  step as ⟨len, hlen⟩
  have efr : (alloc.vec.Vec.len out).val = w₀.length := by simp [lo]
  let S (k i : ℕ) : Fq := if w₀.length ≤ i then F₀ i +
    (((G.take k).filter (· != x.me)).map fun j => signedPad O x r G b.val j (i - w₀.length)).sum else F₀ i
  unfold links.Links.block_parts_loop1
  refine spec_bind (index_loop _ (fun k (a : alloc.vec.Vec U32) => Has a.val (w₀.length + len.val) (S k))
    (fun a : alloc.vec.Vec U32 => Has a.val (w₀.length + len.val) (S G.length)) _ _ _ (by simp)
    (by rw [hlen]; exact hv1.congr fun i _ => by simp [S]) ?_ ?_) fun v2 hv2 => ?_
  · rintro k it it' a hk e h1
    simp only [links.Links.block_parts_loop1.body, e, bind_tc_ok]
    have hk' : k.val < G.length := by simpa [lG] using hk
    step as ⟨j, hj⟩
    have ej : j.val = G[k.val] := by rw [hj]; simp [← hG, nats]
    have ht : G.take (k.val + 1) = G.take k.val ++ [j.val] := by rw [List.take_add_one, List.getElem?_eq_getElem hk', ej]; rfl
    have mj : j.val ∈ r.members := sub _ (ej ▸ List.getElem_mem _)
    split
    · rename_i hne
      have hne' : j.val ≠ x.me := fun c => by simp [bne_iff_ne] at hne; exact hne (by rw [c, hl.me])
      have hlh : (if l.me < j then Result.ok (l.me, j) else Result.ok (j, l.me)) ⦃ (a : U32 × U32) =>
          a.1.val = min x.me j.val ∧ a.2.val = max x.me j.val ⦄ := by
        have := hl.me
        split <;> refine (spec_ok _).2 ⟨?_, ?_⟩ <;> scalar_tac
      refine spec_bind hlh fun ⟨lo', hi'⟩ ⟨h2, h3⟩ => ?_
      refine spec_bind (place_spec _ j (by rw [Rust.deref_val, hl.members]; exact hl.rising.imp ne_of_lt)) fun i1 hi1 => ?_
      rw [Rust.deref_val, hl.members] at hi1
      have hlt := List.idxOf_lt_length_of_mem mj
      have hg := hl.got
      have lp : l.pad.val.length = r.members.length := by have := congrArg List.length (hl.pad rfl); simp at this; omega
      step as ⟨key, hkey⟩
      have ek : Rust.bytes key.val = Party.xor (O.padHalf (x.made O j.val) x.batch.sid x.me j.val)
          (O.padHalf (r.got.getD (r.members.idxOf j.val) []) x.batch.sid j.val x.me) := by
        have := congrArg (·[i1.val]?) (hl.pad rfl)
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i1.val < l.pad.val.length),
          List.getElem?_eq_getElem (by simp; omega : i1.val < (r.members.zip r.got).length), Option.map_some, Option.some.injEq,
          List.getElem_zip] at this
        rw [hkey, this]
        simp only [hi1, List.getElem_idxOf, List.getD_eq_getElem _ _ (by omega : r.members.idxOf j.val < r.got.length)]
      refine spec_bind (hA.pads key l.session lo' hi' nm b len (by omega)) fun pd hpd => ?_
      refine spec_bind (pad_loop hW l.me j a _ len pd _ _ (by rw [efr]; exact h1) hpd) fun a1 ha1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [efr] at ha1
      refine ha1.congr fun i _ => ?_
      dsimp only at h2 h3
      by_cases c1 : w₀.length ≤ i
      · simp only [S, if_pos c1, ht, List.filter_append, List.map_append, List.sum_append, add_assoc, signedPad, ek, hl.session, h2,
          h3, hnm, hl.me]
        simp [hne']
      · simp only [S, if_neg c1]
    · rename_i heq
      have : j.val = x.me := by simp [bne_iff_ne] at heq; rw [heq, hl.me]
      exact (spec_ok _).2 ⟨_, rfl, h1.congr fun i _ => by simp [S, ht, this]⟩
  · rintro it it' a e h1
    simp only [links.Links.block_parts_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lG] using h1⟩
  refine (spec_ok _).2 (holds_iff.2 ?_)
  rw [List.length_append, List.length_map, List.length_range, ← hlen]
  refine hv2.congr fun i hi => ?_
  by_cases c1 : i < w₀.length
  · simp only [S, F₀, if_neg (not_le.2 c1), if_pos c1, List.getD_append _ _ _ _ c1]
  · have c2 : i - w₀.length < len.val := by omega
    rw [List.getD_append_right _ _ _ _ (not_lt.1 c1)]
    simp only [S, F₀, g, if_pos (not_lt.1 c1), if_neg c1, List.take_length, nd.erase_eq_filter]
    simp [List.getD_eq_getElem?_getD, c2]
omit X in
theorem group_facts {members : List ℕ} {f : ℕ} {m : Party.Request} (h : ReqOk members f m) (b : ℕ) :
    (m.group f b).Nodup ∧ (∀ j ∈ m.group f b, j ∈ members) ∧ (m.group f b).length ≤ 255 := by
  have sl : (m.group f b).Sublist m.active := by
    unfold Party.Request.group
    have e : (List.range m.active.length).map (m.active.getD · 0) = m.active :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h2]
    conv_rhs => rw [← e]
    exact List.filter_sublist.map _
  exact ⟨(h.rising.imp ne_of_lt).sublist sl, fun j hj => h.active j (sl.subset hj), sl.length_le.trans h.short.1⟩

@[step] theorem links_parts_spec (hW : Words64) (hA : Answers O) {l : links.Links} {x : Party.Member} {r : Party.Run} (hl : LinksIs O l x r true)
    (out : alloc.vec.Vec U8) (local' : Slice U32) (v : List Fq) (hv : Holds local'.val v) (req : links.Request)
    (m : Party.Request) (hreq : RequestIs req m) (hok : ReqOk r.members x.batch.f m) (f : Usize) (hf : f.val = x.batch.f)
    (view : Array U8 64#usize) (hview : Rust.bytes view.val = r.view) (hn : v.length < 2 ^ 24) (hq : ∀ i ∈ r.members, i ≤ 128)
    (hmn : r.members.length ≤ 128) (hout : out.val.length < 2 ^ 32) :
    links.Links.parts l out local' req f view ⦃ o => Rust.bytes o.val = Rust.bytes out.val ++ (x.parts O r v m).tail ⦄ := by
  classical
  unfold links.Links.parts
  have big := links_max hW
  have lv := hv.length
  have lm : l.members.val.length = r.members.length := by rw [← hl.members]; simp [nats]
  have lb : req.blocks.val.length = m.blocks.length := by rw [← hreq.2]; simp [nats]
  have pos : 0 < r.members.length := List.length_pos_of_mem hl.mine
  let B (b : ℕ) : List Fq := if x.me ∈ m.group x.batch.f b then
    (List.range (b * v.length / r.members.length - (b - 1) * v.length / r.members.length)).map fun c =>
      Party.weight (m.group x.batch.f b) 0 x.me * v.getD ((b - 1) * v.length / r.members.length + c) 0 +
        (((m.group x.batch.f b).erase x.me).map fun j => signedPad O x r (m.group x.batch.f b) b j c).sum else []
  have short := hok.short
  step as ⟨p0, hp0⟩
  unfold links.Links.parts_loop
  refine spec_bind (index_loop _ (fun k (a : field.Shares) => Holds a.val ((m.blocks.take k).flatMap B) ∧ a.val.length ≤ k * 2 ^ 24)
    (fun a : field.Shares => Holds a.val (m.blocks.flatMap B) ∧ a.val.length ≤ 255 * 2 ^ 24) _ _ _ (by simp)
    ⟨by rw [hp0]; exact holds_nil, by simp [hp0]⟩ ?_ ?_) fun a ⟨ha, la⟩ => ?_
  · rintro k it it' a hk e ⟨h1, h2⟩
    simp only [links.Links.parts_loop.body, e, bind_tc_ok]
    have hk' : k.val < m.blocks.length := by simpa [lb] using hk
    step as ⟨b, hb⟩
    have eb : b.val = m.blocks[k.val] := by rw [hb]; simp [← hreq.2, nats]
    have ht : m.blocks.take (k.val + 1) = m.blocks.take k.val ++ [b.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', eb]; rfl
    obtain ⟨b1, b2⟩ := hok.blocks b.val (eb ▸ List.getElem_mem _)
    have hbn : b.val * v.length ≤ r.members.length * v.length := Nat.mul_le_mul_right _ b2
    have hbn' : r.members.length * v.length ≤ 128 * 2 ^ 24 := Nat.mul_le_mul hmn hn.le
    have en : (Slice.len local').val = v.length := by simp [lv]
    have em : (alloc.vec.Vec.len l.members).val = r.members.length := by simp [lm]
    refine spec_bind (request_block_spec req m hreq b _ f _ b1 (hf ▸ hok.many) (by omega) (by omega) (by rw [en]; omega))
      fun at' ⟨hs, he, hG⟩ => ?_
    rw [en, em] at hs he
    rw [hf] at hG
    obtain ⟨nd, sub, few⟩ := group_facts hok b.val
    have hend : at'.end.val ≤ v.length := by rw [he]; exact Nat.div_le_of_le_mul hbn
    have hse : at'.start.val ≤ at'.end.val := by rw [hs, he]; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    refine spec_bind (place_absent _ l.me) fun i ⟨hi, hi'⟩ => ?_
    rw [Rust.deref_val] at hi hi'
    rw [hG, hl.me] at hi
    split
    · rename_i hlt
      have mine : x.me ∈ m.group x.batch.f b.val := by
        by_contra c; have := hi.2 c; have : i.val < at'.group.val.length := by simpa using hlt
        omega
      step as ⟨b', hb'⟩
      obtain rfl : b' = b := by rw [hb', hb]
      have l1 := h1.length
      refine spec_bind (block_parts_spec hW hA hl a _ h1 local' v hv at' _ hG nd sub mine few hq hse hend (by omega) (by omega) view hview b')
        fun a1 ha1 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [ht, List.flatMap_append, List.flatMap_singleton]
        simp only [B, if_pos mine, ← hs, ← he]; exact ha1
      · rw [ha1.length, List.length_append, List.length_map, List.length_range]; omega
    · rename_i hlt
      have hge : ¬ i.val < at'.group.val.length := by simpa using hlt
      have mine : x.me ∉ m.group x.batch.f b.val := hi.1 (by omega)
      refine (spec_ok _).2 ⟨_, rfl, ?_, h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      rw [ht, List.flatMap_append, List.flatMap_singleton]
      simp only [B, if_neg mine, List.append_nil]; exact h1
  · rintro it it' a e ⟨h1, h2⟩
    simp only [links.Links.parts_loop.body, e, bind_tc_ok]
    have : (alloc.vec.Vec.len req.blocks).val = m.blocks.length := by simp [lb]
    rw [this] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2.trans (Nat.mul_le_mul_right _ short.2)⟩
  have l1 := ha.length
  refine spec_mono (pack_spec out _ 0#usize _ _ (by simp) (by simp) (by simpa using ha) (by unfold Party.packedLen; omega)) fun o ho => ?_
  rw [ho]; rfl
@[step] theorem links_tags_spec (hA : Answers O) {l : links.Links} {x : Party.Member} {r : Party.Run} {p : Bool}
    (hl : LinksIs O l x r p) (out : alloc.vec.Vec U8) (statement : Array U8 64#usize) (hout : out.val.length < 2 ^ 31)
    (hmn : r.members.length ≤ 128) :
    links.Links.tags l out statement ⦃ o => Rust.bytes o.val = Rust.bytes out.val ++
      ((r.members.zip r.got).filter (·.1 ≠ x.me)).flatMap fun a =>
        O.tag (O.tagKey a.2 x.batch.sid a.1 x.me) x.batch.sid x.me a.1 (Rust.bytes statement.val) ⦄ := by
  unfold links.Links.tags
  have big := Rust.usize_big
  have hmem := hl.members
  have hsend := hl.sending
  have hgot := hl.got
  have lm : l.members.val.length = r.members.length := by rw [← hmem]; simp [nats]
  have ls : l.sending.val.length = r.members.length := by
    have := congrArg List.length hsend; simp at this; omega
  let T (a : ℕ × Bytes) : Bytes := O.tag (O.tagKey a.2 x.batch.sid a.1 x.me) x.batch.sid x.me a.1 (Rust.bytes statement.val)
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => Rust.bytes o.val = Rust.bytes out.val ++
      (((r.members.zip r.got).take k).filter (·.1 ≠ x.me)).flatMap T ∧ o.val.length ≤ out.val.length + 32 * k) _ _ _ _
    (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    simp only [links.Links.tags_loop.body, e, bind_tc_ok]
    have hi' : i.val < r.members.length := by simpa [lm] using hi
    step as ⟨m, hm⟩
    have em : m.val = r.members.getD i.val 0 := by
      rw [hm, ← hmem]; simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < l.members.val.length)]
    have ez : (r.members.zip r.got)[i.val]? = some (r.members.getD i.val 0, r.got.getD i.val []) := by
      rw [List.getElem?_zip_eq_some]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega : i.val < r.got.length)]
    have ht : List.take (i.val + 1) (r.members.zip r.got) = List.take i.val (r.members.zip r.got) ++ [(r.members.getD i.val 0, r.got.getD i.val [])] := by
      rw [List.take_add_one, ez]; rfl
    split
    · rename_i hne
      step as ⟨k, hk⟩
      step as ⟨m2, hm2⟩
      refine spec_bind (hA.tag k l.session l.me m2 statement) fun tg htg => ?_
      step as ⟨s, hs⟩
      have hsl : s.val.length = 32 := by simp [hs]
      step as ⟨o1, ho1⟩
      refine ⟨_, rfl, ?_, by simp [ho1, hs]; omega⟩
      have ek : Rust.bytes k.val = O.tagKey (r.got.getD i.val []) x.batch.sid (r.members.getD i.val 0) x.me := by
        have := congrArg (·[i.val]?) hsend
        simp only [List.getElem?_map, ez, Option.map_some] at this
        rw [List.getElem?_eq_getElem (by omega : i.val < l.sending.val.length)] at this
        rw [hk]; simpa using this
      rw [ho1, hs, Rust.bytes_append, h1, ht, List.filter_append, List.flatMap_append, List.append_assoc]
      have hne2 : m ≠ l.me := by simpa [bne_iff_ne] using hne
      have hne' : r.members.getD i.val 0 ≠ x.me := by
        intro c; apply hne2; rw [← em, ← hl.me] at c; exact UScalar.eq_of_val_eq c
      simp only [List.filter_cons, List.filter_nil, hne', decide_not, decide_false, Bool.not_false, if_true]
      have em2 : m2.val = r.members[i.val]?.getD 0 := by rw [hm2, ← hm, em, List.getD_eq_getElem?_getD]
      simp [T, htg, ek, em2, hl.session, hl.me, List.getD_eq_getElem?_getD]
    · refine ⟨_, rfl, ?_, by omega⟩
      rename_i heq
      have : r.members[i.val]?.getD 0 = x.me := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
        rw [← List.getD_eq_getElem?_getD, ← em, heq, hl.me]
      rw [h1, ht, List.filter_append]
      simp [List.getD_eq_getElem?_getD, this]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [links.Links.tags_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e3 : (alloc.vec.Vec.len l.members).val = r.members.length := by simp [lm]
    rw [h1, e3, List.take_of_length_le (by simp)]
/-- The senders of a list of tags or signatures from place `i`, with the size of each proof. -/
def sendersOf (r : Party.Run) (b : Bytes) (i : ℕ) : Option (List ℕ × ℕ) := do
  let l ← Party.parties b i r.members
  let size ← [32, Party.sigBytes].find? fun size => b.length = i + 1 + (1 + size) * l.length
  some (l, size)
omit X in
theorem proofs_eq (r : Party.Run) (b : Bytes) (i : ℕ) : Party.Member.proofs r b i =
    (sendersOf r b i).map fun p => p.1.mapIdx fun k j => (j, Party.cut b (i + 1 + p.1.length + p.2 * k) p.2) := by
  unfold Party.Member.proofs sendersOf
  simp only [Option.bind_eq_bind]
  cases Party.parties b i r.members with
  | none => rfl
  | some l =>
    dsimp only [Option.bind]
    cases [32, Party.sigBytes].find? fun size => decide (b.length = i + 1 + (1 + size) * l.length) <;> rfl

omit X in
theorem bytes_arr_inj {N : Usize} (u v : Array U8 N) : u = v ↔ Rust.bytes u.val = Rust.bytes v.val := by
  constructor
  · rintro rfl; rfl
  · intro h
    have : u.val = v.val := List.map_injective_iff.2 (fun a c e => UScalar.eq_of_val_eq (congrArg Fin.val e)) h
    exact Aeneas.Std.Array.ext u v this

omit X in
@[step] theorem links_senders_spec (hW : Words64) {l : links.Links} {x : Party.Member} {r : Party.Run} {p : Bool} (hl : LinksIs O l x r p)
    (b : Slice U8) (i : Usize) (hb : b.val.length < 2 ^ 60) :
    links.Links.senders l b i ⦃ o => o.map (fun q => (nats q.1.val, q.2.val)) = sendersOf r (Rust.bytes b.val) i.val ⦄ := by
  unfold links.Links.senders
  have big := links_max hW
  have e2 : (Rust.bytes b.val).length = b.val.length := by simp [Rust.bytes]
  step as ⟨o, ho⟩
  rcases o with _ | a
  · simp only [Option.map_none] at ho
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    rw [deref_val, hl.members] at ho
    simp only [sendersOf, ← ho, Option.bind_eq_bind]; rfl
  · simp only [Option.map_some] at ho
    simp only [Rust.branch_some, bind_tc_ok]
    rw [deref_val, hl.members] at ho
    have pa := parties_len ho.symm
    have la : (nats a.val).length ≤ 255 := parties_le ho.symm
    have e1 : (nats a.val).length = a.val.length := by simp [nats]
    have hS : sendersOf r (Rust.bytes b.val) i.val = ([32, Party.sigBytes].find? fun size =>
        (Rust.bytes b.val).length = i.val + 1 + (1 + size) * (nats a.val).length).map fun s => (nats a.val, s) := by
      simp only [sendersOf, ← ho, Option.bind_eq_bind]
      dsimp only [Option.bind]
      cases [32, Party.sigBytes].find? _ <;> rfl
    rw [hS]
    have eid : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
    have elen : (alloc.vec.Vec.len a).val = a.val.length := by simp
    have hl2 : (Rust.bytes b.val).length < 2 ^ 60 := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    split
    · rename_i hc
      have c1 : (Rust.bytes b.val).length = i.val + 1 + (1 + 32) * (nats a.val).length := by
        have := congrArg UScalar.val hc; simp at this; rw [e2, e1]; omega
      rw [List.find?_cons_of_pos (by simpa using c1)]; exact (spec_ok _).2 (by simp)
    · rename_i hc
      have c1 : (Rust.bytes b.val).length ≠ i.val + 1 + (1 + 32) * (nats a.val).length := by
        intro c; apply hc; apply UScalar.eq_of_val_eq; simp; rw [hi4, hi1, hi3, ← e2, c, e1, elen]
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      split
      · rename_i hd
        have c2 : (Rust.bytes b.val).length = i.val + 1 + (1 + Party.sigBytes) * (nats a.val).length := by
          have := congrArg UScalar.val hd; simp at this; rw [e2, e1, Party.sigBytes]; rw [hi10, hi6, hi9, hi7, eid, elen] at this; omega
        rw [List.find?_cons_of_neg (by simpa using c1), List.find?_cons_of_pos (by simpa using c2)]
        exact (spec_ok _).2 (by simp [eid, Party.sigBytes])
      · rename_i hd
        have c2 : (Rust.bytes b.val).length ≠ i.val + 1 + (1 + Party.sigBytes) * (nats a.val).length := by
          intro c; apply hd; apply UScalar.eq_of_val_eq; simp; rw [hi10, hi6, hi9, hi7, eid, ← e2, c, e1, Party.sigBytes, elen]
        rw [List.find?_cons_of_neg (by simpa using c1), List.find?_cons_of_neg (by simpa using c2)]
        exact (spec_ok _).2 (by simp)

theorem links_valid_spec (hA : Answers O) {l : links.Links} {x : Party.Member} {r : Party.Run} {p : Bool} (hl : LinksIs O l x r p)
    (who : task.Committee) (hw : committee who = x.task.who) (sender : U32) (hs : sender.val ∈ r.members)
    (hkeys : Entry who sender.val) (statement : Array U8 64#usize) (b : Slice U8) (i size : Usize)
    (hsz : size.val = 32 ∨ size.val = 4627) (hb : i.val + size.val ≤ b.val.length) :
    links.Links.valid l who sender statement b i size ⦃ v =>
      v = true ↔ x.Vouched O sender.val (Party.cut (Rust.bytes b.val) i.val size.val) (Rust.bytes statement.val) ⦄ := by
  unfold links.Links.valid
  have big := Rust.usize_big
  have hcut : (Party.cut (Rust.bytes b.val) i.val size.val).length = size.val := by
    simp [Party.cut, Rust.bytes]; omega
  split
  · rename_i h
    refine (spec_ok _).2 ?_
    simp only [Bool.false_eq_true, false_iff]
    intro hv; exact hv.1 (by rw [h, hl.me])
  · rename_i hne
    have hne' : sender.val ≠ x.me := fun c => hne (UScalar.eq_of_val_eq (by rw [c, hl.me]))
    split
    · rename_i h32
      have hnd : (nats l.members.deref.val).Nodup := by
        rw [deref_val, hl.members]; exact hl.rising.imp (fun h => ne_of_lt h)
      step as ⟨idx, hidx⟩
      have hmem : sender.val ∈ nats l.members.deref.val := by rw [deref_val, hl.members]; exact hs
      have hlt : idx.val < r.members.length := by
        rw [hidx, deref_val, hl.members]; exact List.idxOf_lt_length_of_mem hs
      have lc : l.checking.val.length = r.members.length := by
        have := congrArg List.length hl.checking; simpa using this
      step as ⟨key, hkey⟩
      refine spec_bind (hA.tag key l.session sender l.me statement) fun a ha => ?_
      have e32 : size.val = 32 := by simpa using congrArg UScalar.val h32
      step as ⟨a1, ha1⟩
      step as ⟨e, he⟩
      rw [he]
      have ek : Rust.bytes key.val = O.tagKey (x.made O sender.val) x.batch.sid x.me sender.val := by
        have := congrArg (·[idx.val]?) hl.checking
        simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (by omega : idx.val < l.checking.val.length),
          Option.map_some, Option.some.injEq] at this
        have e : idx.val = r.members.idxOf sender.val := by rw [hidx, deref_val, hl.members]
        have hm : r.members[idx.val]'hlt = sender.val := by simp only [e, List.getElem_idxOf]
        rw [hkey, this, hm]
      rw [Party.Member.Vouched, if_pos (hcut.trans e32), decide_eq_true_eq, bytes_arr_inj, ha, ha1, ek, hl.session, hl.me, e32]
      exact ⟨fun h => ⟨hne', h.symm⟩, fun h => h.2.symm⟩
    · rename_i h32
      have e4627 : size.val = 4627 := by
        rcases hsz with h | h
        · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h32
        · exact h
      step as ⟨i2, hi2⟩
      step as ⟨s, hs2⟩
      refine spec_mono (committee_signed_spec who sender message.STATEMENT statement s hkeys hA) fun v hv => ?_
      rw [hv]
      have es : Rust.bytes s.val = Party.cut (Rust.bytes b.val) i.val size.val := by
        rw [hs2]; simp [Party.cut, Rust.bytes, List.slice, hi2, List.map_take, List.map_drop]
      rw [Party.Member.Vouched, if_neg (by rw [hcut, e4627]; decide), Party.Committee.signed, ← hw, statement_bytes, es]
      exact ⟨fun h => ⟨hne', h⟩, fun h => h.2⟩
omit X in
theorem sendersOf_some {r : Party.Run} {b : Bytes} {i s : ℕ} {l : List ℕ} (h : sendersOf r b i = some (l, s)) :
    Party.parties b i r.members = some l ∧ (s = 32 ∨ s = 4627) ∧ b.length = i + 1 + (1 + s) * l.length := by
  simp only [sendersOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨l', hl, s', hs, rfl, rfl⟩ := h
  have h1 := List.mem_of_find?_eq_some hs
  have h2 := List.find?_some hs
  exact ⟨hl, by simpa [Party.sigBytes] using h1, by simpa using h2⟩
omit X in
theorem countP_proofs (l : List ℕ) (g : ℕ → Bytes) (P : ℕ × Bytes → Bool) :
    (l.mapIdx fun k j => (j, g k)).countP P = (List.range l.length).countP fun k => P (l.getD k 0, g k) := by
  have : (l.mapIdx fun k j => (j, g k)) = (List.range l.length).map fun k => (l.getD k 0, g k) :=
    List.ext_getElem (by simp) fun k h1 h2 => by
      have : k < l.length := by simpa using h1
      simp [List.getD_eq_getElem?_getD, this]
  rw [this, List.countP_map]; rfl
omit X in
/-- Entry k of a Rust list of parties. -/
theorem party_at {v : alloc.vec.Vec U32} {k : ℕ} (hk : k < v.val.length) : (v.val[k]).val = (nats v.val).getD k 0 := by
  simp [nats, List.getD_eq_getElem?_getD, hk]

@[step] theorem links_quorum_spec (hW : Words64) (hA : Answers O) {l : links.Links} {x : Party.Member} {r : Party.Run} {p : Bool}
    (hl : LinksIs O l x r p) (who : task.Committee) (hw : committee who = x.task.who) (t : links.Topic) (kind : ℕ)
    (ht : TopicIs t x r kind) (b : Slice U8) (hb : b.val.length < 2 ^ 60)
    (hkeys : ∀ i ∈ r.members, 1 ≤ i ∧ i ≤ who.keys.val.length) :
    links.Links.quorum l who b t ⦃ ok => ok = true ↔ x.Quorum O r kind (Rust.bytes b.val) ⦄ := by
  classical
  unfold links.Links.quorum
  have big := links_max hW
  have e2 : (Rust.bytes b.val).length = b.val.length := by simp [Rust.bytes]
  refine spec_bind (links_senders_spec hW hl b 0#usize hb) fun o ho => ?_
  rcases o with _ | ⟨ps, size⟩
  · refine (spec_ok _).2 ?_
    have : sendersOf r (Rust.bytes b.val) 0 = none := ho.symm
    simp [Party.Member.Quorum, proofs_eq, this]
  have hS : sendersOf r (Rust.bytes b.val) 0 = some (nats ps.val, size.val) := ho.symm
  obtain ⟨hp, hs, hlen⟩ := sendersOf_some hS
  have e1 : (nats ps.val).length = ps.val.length := by simp [nats]
  have hle := parties_le hp
  refine spec_bind (on_statement hA ht _) fun st hst => ?_
  have hz : Rust.bytes (Array.repeat 64#usize 0#u8).val = Party.zeros 64 := by simp [Rust.bytes, Party.zeros]; rfl
  rw [hz] at hst
  let P (k : ℕ) : Bool := decide (x.Vouched O ((nats ps.val).getD k 0)
    (Party.cut (Rust.bytes b.val) (0 + 1 + (nats ps.val).length + size.val * k) size.val) (x.statement O r kind (Party.zeros 64)))
  refine spec_bind (index_loop _ (fun k (c : Usize) => c.val = 1 + (List.range k).countP P)
    (fun c : Usize => c.val = 1 + (List.range ps.val.length).countP P) _ _ _ (by simp) (by simp) ?_ ?_) fun c hc => ?_
  · rintro k it it' c hk e h1
    simp only [links.Links.quorum_loop.body, e, bind_tc_ok]
    have hk' : k.val < ps.val.length := by simpa using hk
    have hcl : (List.range k.val).countP P ≤ k.val := by simpa using List.countP_le_length (p := P) (l := List.range k.val)
    have hmul : size.val * k.val + size.val ≤ size.val * ps.val.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk'
    have hexp : (1 + size.val) * ps.val.length = ps.val.length + size.val * ps.val.length := by ring
    step as ⟨j, hj⟩
    have ej : j.val = (nats ps.val).getD k.val 0 := by rw [hj]; exact party_at hk'
    have mj : j.val ∈ r.members := ((parties_some hp).2.2 _ (by rw [hj]; exact List.mem_map_of_mem (List.getElem_mem _))).2
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e4 : i4.val = 0 + 1 + (nats ps.val).length + size.val * k.val := by rw [hi4, hi2, hi3, e1]; simp
    refine spec_bind (links_valid_spec hA hl who hw j mj (hkeys _ mj) st b i4 size hs (by rw [e1] at hlen e4; omega)) fun v hv => ?_
    rw [hst, e4, ej] at hv
    have hP : P k.val = v := by cases v <;> simp_all [P]
    split
    · rename_i hv1
      step as ⟨c1, hc1⟩
      exact ⟨_, rfl, by rw [hc1, h1, List.range_succ, List.countP_append]; simp [hP, hv1]; omega⟩
    · rename_i hv1
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.range_succ, List.countP_append]; simp [hP, hv1]⟩
  · rintro it it' c e h1
    simp only [links.Links.quorum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
  refine (spec_ok _).2 ?_
  have hT : x.task.who.T = who.t.val := by rw [← hw]; rfl
  simp only [Party.Member.Quorum, proofs_eq, hS, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left',
    countP_proofs, hT, decide_eq_true_eq]
  rw [← e1] at hc
  show c ≥ who.t ↔ who.t.val ≤ 1 + (List.range (nats ps.val).length).countP P
  constructor <;> intro h <;> scalar_tac
omit X in
theorem mapM_range {α : Type} (U : ℕ → Option α) (d : α) (n : ℕ) :
    (List.range n).mapM U = if ∀ k < n, (U k).isSome then some ((List.range n).map fun k => (U k).getD d) else none := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, ih]
    by_cases h : ∀ k < n, (U k).isSome
    · rw [if_pos h]
      cases hu : U n with
      | none => rw [if_neg fun c => by simpa [hu] using c n (Nat.lt_succ_self n)]; simp [hu]
      | some a =>
        rw [if_pos fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h k) fun e => by simp [e, hu]]
        simp [hu]
    · rw [if_neg h, if_neg fun c => h fun k hk => c k (Nat.lt_succ_of_lt hk)]; rfl
omit X in
/-- The vectors of the other members in an opening. -/
theorem open_vectors (hW : Words64) (who : task.Committee) (b : Slice U8) (len size : Usize) (hf : who.f.val ≤ 64)
    (hn : len.val < 2 ^ 24) (hs : size.val = Party.packedLen len.val) :
    links.Links.open_loop0 who ⟨0#usize, who.f⟩ b len size (alloc.vec.Vec.new field.Shares) ⦃ vs =>
      let U (k : ℕ) := Party.unpack (Rust.bytes b.val) (1 + who.f.val + k * Party.packedLen len.val) len.val
      (vs.val.length = who.f.val ↔ ∀ k < who.f.val, (U k).isSome) ∧ (vs.val.length = who.f.val →
        List.Forall₂ (fun s a => len.val ≤ s.val.length ∧ Holds (s.val.take len.val) a) vs.val
          ((List.range who.f.val).map fun k => (U k).getD [])) ⦄ := by
  unfold links.Links.open_loop0
  have big := links_max hW
  let U (k : ℕ) := Party.unpack (Rust.bytes b.val) (1 + who.f.val + k * Party.packedLen len.val) len.val
  refine index_loop _ (fun n (vs : alloc.vec.Vec field.Shares) => vs.val.length ≤ n ∧ (vs.val.length = n ↔ ∀ k < n, (U k).isSome) ∧
    (vs.val.length = n → List.Forall₂ (fun s a => len.val ≤ s.val.length ∧ Holds (s.val.take len.val) a) vs.val
      ((List.range n).map fun k => (U k).getD []))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' vs hk e ⟨h1, h2, h3⟩
    simp only [links.Links.open_loop0.body, e, bind_tc_ok]
    have hsz : size.val ≤ 2 ^ 27 := by rw [hs, Party.packedLen]; omega
    have hm : k.val * size.val ≤ 64 * 2 ^ 27 := Nat.mul_le_mul (by omega) hsz
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    refine spec_bind (unpack_spec b i2 len (by omega)) fun o ho => ?_
    rw [show i2.val = 1 + who.f.val + k.val * Party.packedLen len.val by rw [hi2, hi, hi1, hs]] at ho
    change Option.Rel _ o (U k.val) at ho
    generalize hu : U k.val = u at ho
    cases ho with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, by omega, ⟨fun c => by omega, fun c => ?_⟩, fun c => by omega⟩
      simpa [hu] using c k.val (Nat.lt_succ_self _)
    | @some v w hv =>
      step as ⟨vs1, hvs⟩
      have hl : w.length = len.val := (Party.unpack_some hu).1
      refine ⟨_, rfl, by simp [hvs]; omega, ?_, fun c => ?_⟩
      · simp only [hvs, List.length_append, List.length_singleton, Nat.add_right_cancel_iff, h2]
        exact ⟨fun c j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (c j) fun e => by simp [e, hu], fun c j hj => c j (by omega)⟩
      · rw [hvs, List.range_succ, List.map_append]
        refine List.rel_append (h3 (by simpa [hvs] using c)) (List.Forall₂.cons ⟨by rw [hv.length, hl], ?_⟩ .nil)
        simp only [hu, Option.getD_some]
        rw [List.take_of_length_le (by rw [hv.length, hl])]; exact hv
  · rintro it it' vs e ⟨-, h2, h3⟩
    simp only [links.Links.open_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
omit X in
/-- The point at `j` of the polynomials through the vectors. -/
theorem point_spec {β : Type} (base : alloc.vec.Vec U32) (vs : alloc.vec.Vec field.Shares) (len : Usize) (j : U32) (v : List (List Fq))
    (hd : (nats base.val).Nodup) (hq : ∀ i ∈ nats base.val, i ≤ 128) (hj : j.val ≤ 128) (hl : base.val.length = v.length)
    (hb : base.val.length ≤ 65) (hn : len.val < 2 ^ 24)
    (hv : List.Forall₂ (fun s a => len.val ≤ s.val.length ∧ Holds (s.val.take len.val) a) vs.val v)
    (k : field.Shares → Result β) (post : β → Prop)
    (hk : ∀ s : field.Shares, Holds s.val (Party.through (nats base.val) v j.val len.val) → k s ⦃ post ⦄) :
    (do let w ← poly.weights base.deref j
        let s ← poly.combine w.deref vs.deref len
        k s) ⦃ post ⦄ := by
  refine spec_bind (weights_spec _ j (by rwa [Rust.deref_val]) (fun p hp => (hq p (by rwa [Rust.deref_val] at hp)).trans_lt (by decide))
    (hj.trans_lt (by decide)) (by rw [Rust.deref_val]; omega)) fun w hw => ?_
  rw [Rust.deref_val] at hw
  have lw := hw.length
  simp only [List.length_map, nats] at lw
  refine spec_bind (combine_spec _ _ len _ v (by rwa [Rust.deref_val]) (by rwa [Rust.deref_val]) (by simp [nats, hl]) (by omega)
    (by rw [Rust.deref_val]; omega)) fun s hs => hk s ?_
  rwa [through_eq]

@[step] theorem links_open_spec (hW : Words64) (hA : Answers O) {l : links.Links} {x : Party.Member} {r : Party.Run} {p : Bool}
    (hl : LinksIs O l x r p) (who : task.Committee) (hw : committee who = x.task.who) (t : links.Topic) (kind : ℕ)
    (ht : TopicIs t x r kind) (b : Slice U8) (own : Slice U32) (w : List Fq) (hown : Holds own.val w)
    (hb : b.val.length < 2 ^ 60) (hn : w.length < 2 ^ 24) (hq : ∀ i ∈ r.members, i ≤ 128) (hf : who.f.val ≤ 64)
    (hkeys : ∀ i ∈ r.members, 1 ≤ i ∧ i ≤ who.keys.val.length) :
    links.Links.open l who b t own ⦃ res =>
      Option.Rel (fun v u => Holds v.val u) res (x.opened O r kind w (Rust.bytes b.val)) ⦄ := by
  classical
  unfold links.Links.open
  have big := links_max hW
  have e2 : (Rust.bytes b.val).length = b.val.length := by simp [Rust.bytes]
  have hF : x.task.who.f = who.f.val := by rw [← hw]; rfl
  have lo := hown.length
  refine spec_bind (parties_at_spec b 0#usize _) fun o ho => ?_
  rw [Rust.deref_val, hl.members] at ho
  change _ = Party.parties _ 0 _ at ho
  rcases o with _ | base
  · simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    simp only [Party.Member.opened, ← ho, Option.map_none, Option.bind_eq_bind, Option.bind_none]
    exact .none
  simp only [Option.map_some] at ho
  obtain ⟨-, rb, mb⟩ := parties_some ho.symm
  have lb : (nats base.val).length = base.val.length := by simp [nats]
  simp only [Rust.branch_some, bind_tc_ok]
  refine spec_bind (packed_len_spec _ (by simp; omega)) fun size hs => ?_
  have el : (Slice.len own).val = w.length := by simp [lo]
  rw [el] at hs
  have refuse (h : (nats base.val).length ≠ who.f.val ∨ x.me ∈ nats base.val) : x.opened O r kind w (Rust.bytes b.val) = none := by
    simp only [Party.Member.opened, ← ho, Option.bind_eq_bind, Option.bind_some, hF, if_pos h, Option.bind_none]
  split
  · rename_i hc
    rw [refuse (.inl (by rw [lb]; intro c; simp at hc; exact hc c))]
    exact (spec_ok _).2 .none
  rename_i hc
  have lf : base.val.length = who.f.val := by simpa using hc
  refine spec_bind (place_absent _ l.me) fun i2 ⟨hi2, hi2'⟩ => ?_
  rw [Rust.deref_val] at hi2 hi2'
  rw [hl.me] at hi2
  split
  · rename_i hc2
    rw [refuse (.inr (by by_contra c; have := hi2.2 c; scalar_tac))]
    exact (spec_ok _).2 .none
  rename_i hc2
  have hme : x.me ∉ nats base.val := hi2.1 (by have : ¬ i2.val < who.f.val := hc2; omega)
  have hsz : size.val ≤ 2 ^ 27 := by rw [hs, Party.packedLen]; omega
  have hm : who.f.val * size.val ≤ 64 * 2 ^ 27 := Nat.mul_le_mul hf hsz
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨at', hat⟩
  have eat : at'.val = 1 + who.f.val + who.f.val * Party.packedLen w.length := by rw [hat, hi3, hi4, hs]
  refine spec_bind (links_senders_spec hW hl b at' hb) fun o1 ho1 => ?_
  rw [eat] at ho1
  let U (k : ℕ) := Party.unpack (Rust.bytes b.val) (1 + who.f.val + k * Party.packedLen w.length) w.length
  have go : x.opened O r kind w (Rust.bytes b.val) =
      (Party.Member.proofs r (Rust.bytes b.val) (1 + who.f.val + who.f.val * Party.packedLen w.length)).bind fun ps =>
        ((List.range who.f.val).mapM U).bind fun v =>
          if 2 * who.f.val + 1 ≤ 1 + ps.countP fun a => decide (x.Vouched O a.1 a.2 (x.statement O r kind (O.digest 19
            (Party.pack (Party.through (nats base.val ++ [x.me]) (v ++ [w]) a.1 w.length)))))
          then some (Party.through (nats base.val ++ [x.me]) (v ++ [w]) 0 w.length) else none := by
    simp only [Party.Member.opened, ← ho, Option.bind_eq_bind, Option.bind_some, hF]
    rw [if_neg (by rw [lb, lf]; simpa using hme)]
  rw [go, proofs_eq, ← ho1]
  rcases o1 with _ | ⟨ps, each⟩
  · simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    exact .none
  obtain ⟨hp, he, hlen⟩ := sendersOf_some (l := nats ps.val) (s := each.val) ho1.symm
  have e1 : (nats ps.val).length = ps.val.length := by simp [nats]
  have hle := parties_le hp
  simp only [Rust.branch_some, bind_tc_ok, Option.map_some, Option.bind_some, countP_proofs, mapM_range U []]
  refine spec_bind (open_vectors hW who b _ size hf (by omega) (by rw [hs, el])) fun vs ⟨hv1, hv2⟩ => ?_
  rw [el] at hv1 hv2
  split
  · rename_i hc3
    rw [if_neg fun c => by simp at hc3; exact hc3 (hv1.2 c)]
    exact (spec_ok _).2 .none
  rename_i hc3
  have lv : vs.val.length = who.f.val := by simpa using hc3
  rw [if_pos (hv1.1 lv), Option.bind_some]
  generalize hV : (List.range who.f.val).map (fun k => (U k).getD []) = V at *
  have lV : V.length = who.f.val := by rw [← hV]; simp
  step as ⟨base1, hb1⟩
  obtain ⟨ow, hv, ev⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 own fun _ _ => rfl)
  have ev' : ow.val = own.val := by rw [ev]; rfl
  rw [hv, bind_tc_ok]
  step as ⟨vs1, hvs1⟩
  have eB : nats base1.val = nats base.val ++ [x.me] := by rw [hb1, ← hl.me]; simp [nats]
  have nd : (nats base1.val).Nodup := by
    rw [eB]; exact List.nodup_append.2 ⟨rb.imp ne_of_lt, by simp, fun a ha c hc e => hme (by simp at hc; rw [← hc, ← e]; exact ha)⟩
  have qB : ∀ i ∈ nats base1.val, i ≤ 128 := by
    rw [eB]; intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact hq i (mb i h).2
    · simp at h; exact h ▸ hq _ hl.mine
  have lB : base1.val.length = (V ++ [w]).length := by simp [hb1, lf, lV]
  have lB' : base1.val.length ≤ 65 := by simp [hb1, lf]; omega
  have fV : List.Forall₂ (fun s a => (Slice.len own).val ≤ s.val.length ∧ Holds (s.val.take (Slice.len own).val) a) vs1.val (V ++ [w]) := by
    rw [hvs1, el]
    refine List.rel_append (hv2 lv) (.cons ⟨by rw [ev', lo], ?_⟩ .nil)
    rw [ev', List.take_of_length_le lo.le]; exact hown
  let P (k : ℕ) : Bool := decide (x.Vouched O ((nats ps.val).getD k 0) (Party.cut (Rust.bytes b.val)
    (1 + who.f.val + who.f.val * Party.packedLen w.length + 1 + (nats ps.val).length + each.val * k) each.val)
    (x.statement O r kind (O.digest 19 (Party.pack (Party.through (nats base.val ++ [x.me]) (V ++ [w]) ((nats ps.val).getD k 0) w.length)))))
  refine spec_bind (index_loop _ (fun k (c : Usize) => c.val = min (2 * who.f.val + 1) (1 + (List.range k).countP P))
    (fun c : Usize => c.val = min (2 * who.f.val + 1) (1 + (List.range ps.val.length).countP P)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun c hc => ?_
  · rintro k it it' c hk e h1
    simp only [links.Links.open_loop1.body, e, bind_tc_ok]
    have hk' : k.val < ps.val.length := by simpa using hk
    have hstep : (List.range (k.val + 1)).countP P = (List.range k.val).countP P + if P k.val then 1 else 0 := by
      rw [List.range_succ, List.countP_append]; simp [List.countP_cons]
    step as ⟨f2, hf2⟩
    split
    · rename_i hle2
      have hle3 : c.val ≤ 2 * who.f.val := by scalar_tac
      step as ⟨j, hj⟩
      have ej : j.val = (nats ps.val).getD k.val 0 := by rw [hj]; exact party_at hk'
      have mj : j.val ∈ r.members := ((parties_some hp).2.2 _ (by rw [hj]; exact List.mem_map_of_mem (List.getElem_mem _))).2
      refine point_spec base1 vs1 _ j _ nd qB (hq _ mj) lB lB' (by omega) fV _ _ fun pt hpt => ?_
      rw [eB, el] at hpt
      refine spec_bind (packed_spec _ _ (by rwa [Rust.deref_val]) (by simp [Party.through]; omega)) fun pk hpk => ?_
      refine spec_bind (hA.digest _ _) fun dg hdg => ?_
      refine spec_bind (on_statement hA ht _) fun st hst => ?_
      rw [hdg, Rust.deref_val, hpk, show message.OF_BODY.val = 19 by unfold message.OF_BODY; rfl] at hst
      have hmul : each.val * k.val + each.val ≤ each.val * ps.val.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk'
      have hexp : (1 + each.val) * ps.val.length = ps.val.length + each.val * ps.val.length := by ring
      rw [e1] at hlen
      step as ⟨j2, hj2⟩
      obtain rfl : j2 = j := by rw [hj2, hj]
      step as ⟨i6, hi6⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      have e10 : i10.val = 1 + who.f.val + who.f.val * Party.packedLen w.length + 1 + (nats ps.val).length + each.val * k.val := by
        rw [hi10, hi8, hi6, hi9, eat, e1]; simp
      refine spec_bind (links_valid_spec hA hl who hw j2 mj (hkeys _ mj) st b i10 each he (by rw [e1] at e10; omega)) fun v hv => ?_
      rw [hst, e10, ej] at hv
      have hP : P k.val = v := by cases v <;> simp_all [P]
      split
      · rename_i hv1
        step as ⟨c1, hc1⟩
        exact ⟨_, rfl, by rw [hc1, hstep, hP, if_pos hv1]; omega⟩
      · rename_i hv1
        exact (spec_ok _).2 ⟨_, rfl, by rw [hstep, hP, if_neg hv1]; omega⟩
    · rename_i hle2
      have hle3 : ¬ c.val ≤ 2 * who.f.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rw [hstep]; omega⟩
  · rintro it it' c e h1
    simp only [links.Links.open_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
  rw [← e1] at hc
  step as ⟨i7, hi7⟩
  split
  · rename_i hgt
    rw [if_pos (show 2 * who.f.val + 1 ≤ 1 + (List.range (nats ps.val).length).countP P by scalar_tac)]
    refine point_spec base1 vs1 _ 0#u32 _ nd qB (by simp) lB lB' (by omega) fV _ _ fun pt hpt => ?_
    rw [eB, el] at hpt
    rw [clone32, bind_tc_ok]
    exact (spec_ok _).2 (.some hpt)
  · rename_i hgt
    rw [if_neg (show ¬ 2 * who.f.val + 1 ≤ 1 + (List.range (nats ps.val).length).countP P by scalar_tac)]
    exact (spec_ok _).2 .none
end Refine.Gyre
