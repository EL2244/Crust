import Refine.Stateless.Proof.LinkDecode
import Refine.Stateless.Proof.LinkSeal
/-! # Replies, and the encoders of requests -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (bitsAt)
open nunatak_stateless

theorem macs_from_spec (p : Slice U8) (h : p.val.length = 128) : link.macs_from p ⦃ _ => True ⦄ := by
  have mb : link.MAC_BYTES.val = 32 := by simp [global_simps]
  have pa : params.PARTIES.val = 4 := by simp [global_simps]
  have := usize_big
  unfold link.macs_from link.macs_from_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' d hi e _
    simp only [link.macs_from_loop.body, e, bind_tc_ok]
    step as ⟨u, back⟩
    step as ⟨s, back', hs⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨l, hl⟩
    rw [mb] at hj hl
    step as ⟨t, ht, lt⟩
    have : s.length = t.length := by rw [lt, Slice.length, hs]; simp; omega
    step
    exact Exists.intro _ rfl
  · intro it it' d e _
    simp only [link.macs_from_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, trivial⟩
/-- A report: the fact, the cookie and the four MACs. -/
def readReported : Reader Told := do let f ← readTold; let _ ← take 32; let _ ← take 128; pure f
theorem reports_cap : ∃ c, link.REPORTS_CAP = ok c ∧ c.val = 68 := by
  have span : params.NONCE_SPAN.val = 4 := by simp [global_simps]
  have most : params.MOST_ATTEMPTS.val = 16 := by simp [global_simps]
  have := usize_big
  have := cast_size params.NONCE_SPAN
  refine spec_imp_exists (?_ : link.REPORTS_CAP ⦃ c => c.val = 68 ⦄)
  unfold link.REPORTS_CAP
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  have e : (UScalar.cast .Usize params.NONCE_SPAN).val * b.val = 68 := by rw [hb, most, this, span]
  step as ⟨c, hc⟩
  omega
theorem got_report (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length) : link.read_report x a ⦃ r a' =>
    Got x a (times 68 readReported) (fun o l => List.Forall₂ (fun z f => IsTold z.fact f) o.val l ∧ l.length ≤ 68) r a' ⦄ := by
  obtain ⟨c, ec, hc⟩ := reports_cap
  have mb : link.MAC_BYTES.val = 32 := by simp [global_simps]
  have pa : params.PARTIES.val = 4 := by simp [global_simps]
  have := usize_big
  unfold link.read_report times
  refine got_try (got_word x a ha) fun n _ a₁ e h₁ => ?_
  subst e
  have cs := cast_size n
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, ec]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 Got.fail
  have hn : n.val ≤ 68 := by scalar_tac
  rw [if_neg (by omega), ← cs]
  unfold link.read_report_loop
  refine got_close x a₁ (many_loop _ (fun _ a s => link.read_reported x a s) readReported
    (fun s l => List.Forall₂ (fun z f => IsTold z.fact f) s.val l) _ _ h₁ .nil ?_ ?_ ?_) (fun _ _ h => ⟨h.1, by omega⟩)
    fun _ _ _ _ => rfl
  · intro it it' i a s b e en
    simp only [link.read_report_loop.body, en, bind_tc_ok]; rfl
  · rintro it it' ⟨a, s, b, e⟩ en
    simp only [link.read_report_loop.body, en, bind_tc_ok]; rfl
  · intro i a s l hi hl h hJ
    have := hJ.length_eq
    unfold link.read_reported readReported
    refine spec_bind (got_fact x a h) ?_
    rintro ⟨r, a₂⟩ (⟨f, y, rfl, e, hf, g2, h₂⟩ | ⟨rfl, e⟩)
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]; exact (spec_ok _).2 (Got.stop e)
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine spec_bind (got_key x a₂ h₂) ?_
    rintro ⟨r, a₃⟩ (⟨k, _, rfl, e₃, -, g3, h₃⟩ | ⟨rfl, e₃⟩)
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]; exact (spec_ok _).2 (Got.next e g2 (Got.stop e₃))
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨m, hm⟩
    have hm : m.val = 128 := by rw [hm, mb, pa]
    refine spec_bind (got_take x a₃ m h₃) ?_
    rw [hm]
    rintro ⟨r, a₄⟩ (⟨p, _, rfl, e₄, lp, g4, h₄⟩ | ⟨rfl, e₄⟩)
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
      exact (spec_ok _).2 (Got.next e g2 (Got.next e₃ g3 (Got.stop e₄)))
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with macs_from_spec p lp.2 as ⟨d⟩
    step as ⟨o, ho⟩
    exact Got.next e g2 (Got.next e₃ g3 (Got.next e₄ g4 (Got.done (ho ▸ List.rel_append hJ (.cons hf .nil)) h₄)))
/-- A reply decodes or is malformed, and a decoded reply meets the caps. -/
theorem reply_decode_spec (x : Slice U8) : link.Reply.decode x ⦃ r => r = .Err .Malformed ∨ ∃ y, r = .Ok y ∧
    (∀ z ∈ y.out.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 19) ∧ y.report.val.length ≤ 68 ∧
    (∀ z ∈ y.report.val, ∃ f, IsTold z.fact f) ∧ ∀ m ∈ y.signature, m.val.length ≤ 2 ^ 16 ⦄ := by
  obtain ⟨c, ec, hc⟩ := shifted 16#i32 16 rfl (by norm_num)
  unfold link.Reply.decode
  refine spec_bind (got_view x 0#usize (by simp)) ?_
  rintro ⟨r, a₁⟩ (⟨v, _, rfl, -, -, -, h₁⟩ | ⟨rfl, -⟩)
  swap; · simp [branch_err, try_err]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (got_messages x a₁ h₁) ?_
  rintro ⟨r, a₂⟩ (⟨o, _, rfl, -, ⟨-, ho⟩, -, h₂⟩ | ⟨rfl, -⟩)
  swap; · simp [branch_err, try_err]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (got_report x a₂ h₂) ?_
  rintro ⟨r, a₃⟩ (⟨l, _, rfl, -, ⟨hl, ll⟩, -, h₃⟩ | ⟨rfl, -⟩)
  swap; · simp [branch_err, try_err]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ec]
  refine spec_bind (got_optional x a₃ h₃ c) ?_
  rintro ⟨r, a₄⟩ (⟨σ, _, rfl, -, ⟨-, hσ⟩, -, h₄⟩ | ⟨rfl, -⟩)
  swap; · simp [branch_err, try_err]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (got_byte x a₄ h₄) ?_
  rintro ⟨r, a₅⟩ (⟨b, _, rfl, -, -, -, h₅⟩ | ⟨rfl, -⟩)
  swap; · simp [branch_err, try_err]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split_ifs
  · exact (spec_ok _).2 (.inl rfl)
  · exact (spec_ok _).2 (.inl rfl)
  · refine (spec_ok _).2 (.inr ⟨_, rfl, ho, hl.length_eq ▸ ll, fun z hz => ?_, hc ▸ hσ⟩)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    exact ⟨_, (List.forall₂_iff_get.1 hl).2 j hj (hl.length_eq ▸ hj)⟩

/-! ## Encoders -/

/-- A flag 0, or a flag 1 and a string. -/
def flagged (x : Option Bytes) : Bytes := x.elim [0] fun y => 1 :: (le 4 y.length ++ y)
theorem put_flagged (o : Option (alloc.vec.Vec U8)) (x : alloc.vec.Vec U8)
    (h : x.val.length + (flagged (o.map (bytes ·.val))).length ≤ Usize.max) {β : Type} (k : alloc.vec.Vec U8 → β) :
    (match o with
      | none => do let y ← x.push 0#u8; ok (k y)
      | some m => do let y ← x.push 1#u8; let z ← link.put_string y m.deref; ok (k z)) ⦃ r =>
      ∃ y, r = k y ∧ bytes y.val = bytes x.val ++ flagged (o.map (bytes ·.val)) ⦄ := by
  rcases o with _ | m <;> simp only [flagged, Option.map, Option.elim, List.length_cons, List.length_append, le_length, bytes_length] at h ⊢
  · step as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, bytes_append]; rfl⟩
  · step as ⟨y, hy⟩
    step with put_string_spec y m.deref (by simp [hy]; omega) as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hy, bytes_append, deref_val, List.append_assoc]; rfl⟩
theorem messages_loop (a : Std.Array (Option (alloc.vec.Vec U8)) 3#usize) (o : alloc.vec.Vec U8)
    (h : o.val.length + ((a.val.map (·.map (bytes ·.val))).flatMap flagged).length ≤ Usize.max) :
    link.Reply.encode_loop0 ⟨0#usize, 3#usize⟩ a o ⦃ r =>
      bytes r.val = bytes o.val ++ (a.val.map (·.map (bytes ·.val))).flatMap flagged ⦄ := by
  have rf := range_flatMap a.val fun z => flagged (z.map (bytes ·.val))
  rw [show a.val.length = (3#usize).val by simp] at rf
  rw [List.flatMap_map, ← rf] at h ⊢
  unfold link.Reply.encode_loop0
  refine spec_mono (append_loop _ id id _ 3#usize o h ?_ ?_) fun r ⟨y, e, h⟩ => by subst e; exact h
  · intro i it it' x hi e hm
    simp only [link.Reply.encode_loop0.body, e, bind_tc_ok, id]
    step as ⟨z, hz⟩
    rw [getElem!_pos a.val i.val (by simpa using hi), ← hz] at hm ⊢
    have := put_flagged z x hm fun y => (cont (it', y) : ControlFlow _ (alloc.vec.Vec U8))
    cases z <;> exact this
  · intro it it' x e
    simp [link.Reply.encode_loop0.body, e]
theorem report_turn (v : alloc.vec.Vec link.Reported) (i : Usize) (hi : i.val < v.val.length) (o : alloc.vec.Vec U8)
    (h : o.val.length + 128 ≤ Usize.max) : link.Reply.encode_loop1_loop0 ⟨0#usize, params.PARTIES⟩ v o i ⦃ r =>
      bytes r.val = bytes o.val ++ v.val[i.val].directed.val.flatMap (bytes ·.val) ⦄ := by
  have pa : params.PARTIES.val = 4 := by simp [global_simps]
  have rf := range_flatMap v.val[i.val].directed.val (bytes ·.val)
  rw [show v.val[i.val].directed.val.length = params.PARTIES.val by simp [pa]] at rf
  rw [← rf]
  unfold link.Reply.encode_loop1_loop0
  refine spec_mono (append_loop _ id id (fun j => bytes (v.val[i.val].directed.val[j]!).val) params.PARTIES o (by simpa [pa, List.range_succ] using h) ?_ ?_)
    fun r ⟨y, e, h⟩ => by subst e; exact h
  · intro p it it' x hp e hm
    simp only [bytes_length] at hm
    simp only [link.Reply.encode_loop1_loop0.body, e, bind_tc_ok, id, lift, alloc.vec.Vec.index_slice_index]
    step as ⟨z, hz⟩
    step as ⟨a, ha⟩
    rw [getElem!_pos _ p.val (by simp; omega), ← hz, ← ha] at hm ⊢
    step as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, bytes_append, to_slice_val]⟩
  · intro it it' x e
    simp [link.Reply.encode_loop1_loop0.body, e]
theorem report_length (z : link.Reported) (f : Bytes) : (reportBytes z f).length = f.length + 160 := by
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, z.directed.val = [a, b, c, d] := ⟨_, _, _, _, four_list _ (by simp)⟩
  simp [reportBytes, e]
theorem reports_loop (v : alloc.vec.Vec link.Reported) (told : List Told) (o : alloc.vec.Vec U8)
    (ht : List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) v.val told)
    (h : o.val.length + (List.zipWith (fun z f => reportBytes z f.bytes) v.val told).flatten.length ≤ Usize.max) :
    link.Reply.encode_loop1 ⟨0#usize, v.len⟩ v o ⦃ r =>
      bytes r.val = bytes o.val ++ (List.zipWith (fun z f => reportBytes z f.bytes) v.val told).flatten ⦄ := by
  have ll := ht.length_eq
  set l := List.zipWith (fun z f => reportBytes z f.bytes) v.val told with hl
  have rf := range_flatMap l id
  rw [show l.length = v.len.val by simp [hl, ll], List.flatMap_id] at rf
  rw [← rf] at h ⊢
  unfold link.Reply.encode_loop1
  refine spec_mono (append_loop _ id id _ v.len o h ?_ ?_) fun r ⟨y, e, h⟩ => by subst e; exact h
  · intro i it it' x hi e hm
    have hi : i.val < v.val.length := by simpa using hi
    have at' : l[i.val]! = reportBytes v.val[i.val] told[i.val].bytes := by
      rw [getElem!_pos l _ (by simp [hl]; omega)]; simp [hl]
    rw [id, at'] at hm ⊢
    rw [report_length] at hm
    simp only [link.Reply.encode_loop1.body, e, bind_tc_ok, id, lift, alloc.vec.Vec.index_slice_index]
    step as ⟨z, hz⟩
    step with fact_encode_spec z.fact told[i.val] (by rw [hz]; exact (List.forall₂_iff_get.1 ht).2 _ hi (ll ▸ hi)) as ⟨f, hf⟩
    have lf : f.val.length = told[i.val].bytes.length := by rw [← hf, bytes_length]
    step with extend_spec x f.deref (by simp; omega) as ⟨a, ha⟩
    step as ⟨z', hz'⟩
    have la : a.val.length = x.val.length + f.val.length := by simp [ha]
    step as ⟨b, hb⟩
    step with report_turn v i hi b (by simp [hb]; omega) as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [hc, hb, ha, hz']; simp [reportBytes, hf]⟩
  · intro it it' x e
    simp [link.Reply.encode_loop1.body, e]
/-- The bytes of a reply. With the digest of the request as its first field, they are replyBytes. -/
theorem reply_encode_spec (y : link.Reply) (told : List Told)
    (ht : List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) y.report.val told) :
    let b := bytes y.answers.val ++ (y.out.val.map (·.map (bytes ·.val))).flatMap flagged ++ le 4 y.report.val.length ++
      (List.zipWith (fun z f => reportBytes z f.bytes) y.report.val told).flatten ++ flagged (y.signature.map (bytes ·.val)) ++
      [if y.done then 1 else 0]
    b.length ≤ Usize.max → link.Reply.encode y ⦃ r => bytes r.val = b ⦄ := by
  intro b h
  simp only [b, List.length_append, bytes_length, le_length, List.length_singleton] at h
  unfold link.Reply.encode
  simp only [lift, bind_tc_ok]
  step with extend_spec (alloc.vec.Vec.new U8) y.answers.to_slice (by simp at h ⊢; omega) as ⟨o, ho⟩
  have ho : o.val = y.answers.val := by simpa using ho
  step with messages_loop y.out o (by rw [ho]; omega) as ⟨o1, h1⟩
  have l1 := congrArg List.length h1
  simp only [List.length_append, bytes_length, ho] at l1
  step as ⟨o2, h2⟩
  have l2 : o2.val.length = o1.val.length + 4 := by simp [h2]
  step with reports_loop y.report told o2 ht (by omega) as ⟨o3, h3⟩
  have l3 := congrArg List.length h3
  simp only [List.length_append, bytes_length] at l3
  have sig : (match y.signature with
      | none => o3.push 0#u8
      | some s2 => do let o5 ← o3.push 1#u8; link.put_string o5 s2.deref) ⦃ r =>
      bytes r.val = bytes o3.val ++ flagged (y.signature.map (bytes ·.val)) ⦄ := by
    have hs : o3.val.length + (flagged (y.signature.map (bytes ·.val))).length ≤ Usize.max := by omega
    revert hs
    rcases y.signature with _ | m <;>
      simp only [flagged, Option.map, Option.elim, List.length_cons, List.length_append, le_length, bytes_length] <;> intro hs
    · step as ⟨z, hz⟩
      rw [hz, bytes_append]; rfl
    · step as ⟨z, hz⟩
      refine spec_mono (put_string_spec z m.deref (by simp [hz]; omega)) fun r hr => ?_
      rw [hr, hz, bytes_append, deref_val, List.append_assoc]; rfl
  refine spec_bind sig fun o4 h4 => ?_
  have l4 := congrArg List.length h4
  simp only [List.length_append, bytes_length] at l4
  step as ⟨r, hr⟩
  rw [hr, bytes_append, h4, h3, h2, bytes_append, h1, ho, u32_bytes, le_cast]
  simp only [b]
  cases y.done <;> rfl

/-- The bytes of an offered fact, of a delivery and of a request. -/
def Offered.code (x : Offered) : Bytes := x.fact.bytes ++ match x.proof with | .inl c => 0 :: c | .inr (a, b) => 1 :: (a ++ b)
def carriedCode (x : Carried) : Bytes := x.1.flatMap flagged ++ x.2.flatMap fun s => s.elim [0] (1 :: ·)
def Asked.code : Asked → Bytes
  | .start s l => 0 :: (le 4 s.code.length ++ s.code ++ (le 4 l.length ++ l.flatMap Offered.code))
  | .next v d => 1 :: (v ++ carriedCode d)
  | .replay s l ds => 2 :: (le 4 s.code.length ++ s.code ++ (le 4 l.length ++ l.flatMap Offered.code) ++ le 4 ds.length ++
      ds.flatMap carriedCode)
theorem given_encode_spec (g : link.Given) (x : Offered) (o : alloc.vec.Vec U8) (hx : IsOffered g x)
    (h : o.val.length + x.code.length ≤ Usize.max) : link.Given.encode g o ⦃ r => bytes r.val = bytes o.val ++ x.code ⦄ := by
  obtain ⟨hf, hp⟩ := hx
  unfold Offered.code at h ⊢
  rw [hp] at h ⊢
  unfold link.Given.encode
  step with fact_encode_spec _ _ hf as ⟨f, ef⟩
  have lf : f.val.length = x.fact.bytes.length := by rw [← ef, bytes_length]
  cases hg : g.proof <;> simp only [hg, List.length_append, List.length_cons, bytes_length, lift, bind_tc_ok] at h ⊢
  all_goals
    step with extend_spec o f.deref (by simp; omega) as ⟨a, ha⟩
    have la : a.val.length = o.val.length + f.val.length := by simp [ha]
    step as ⟨b, hb⟩
    have lb : b.val.length = a.val.length + 1 := by simp [hb]
    step as ⟨c, hc⟩
  · rw [hc, hb, ha]; simp [ef]; rfl
  · have lc : c.val.length = b.val.length + 32 := by simp [hc]
    step as ⟨d, hd⟩
    rw [hd, hc, hb, ha]; simp [ef]; rfl
/-- A loop that appends the code of each entry. -/
theorem codes_loop {β : Type} [Inhabited β] (body : Span × alloc.vec.Vec U8 →
      Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8))) (l : List β) (code : β → Bytes) (n : Usize)
    (hn : n.val = l.length) (o : alloc.vec.Vec U8) (h : o.val.length + (l.flatMap code).length ≤ Usize.max)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8) (hi : i.val < l.length), nextOf it = ok (some i, it') →
      x.val.length + (code l[i.val]).length ≤ Usize.max →
      body (it, x) ⦃ r => ∃ y : alloc.vec.Vec U8, r = cont (it', y) ∧ bytes y.val = bytes x.val ++ code l[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, o) ⦃ r => bytes r.val = bytes o.val ++ l.flatMap code ⦄ := by
  rw [← range_flatMap l code, ← hn] at h ⊢
  refine spec_mono (append_loop _ id id _ n o h (fun i it it' x hi e hm => ?_) hd) fun r ⟨y, e, h⟩ => by subst e; exact h
  rw [getElem!_pos l _ (hn ▸ hi)] at hm ⊢
  exact hs i it it' x _ e hm
instance : Inhabited Offered := ⟨⟨.high 0, .inl []⟩⟩
theorem put_givens_spec (o : alloc.vec.Vec U8) (g : Slice link.Given) (l : List Offered) (hl : List.Forall₂ IsOffered g.val l)
    (h : o.val.length + 4 + (l.flatMap Offered.code).length ≤ Usize.max) :
    link.put_givens o g ⦃ r => bytes r.val = bytes o.val ++ (le 4 l.length ++ l.flatMap Offered.code) ⦄ := by
  have ll := hl.length_eq
  unfold link.put_givens link.put_givens_loop
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have : a.val.length = o.val.length + 4 := by simp [ha]
  refine spec_mono (codes_loop _ l Offered.code g.len (by simpa using ll) a (by omega)
    ?_ ?_) fun r hr => by rw [hr, ha, bytes_append, u32_bytes, le_cast, List.append_assoc, ← ll]; rfl
  · intro i it it' x hi e hm
    simp only [link.put_givens_loop.body, e, bind_tc_ok]
    step as ⟨z, hz⟩
    step with given_encode_spec z l[i.val] x (by rw [hz]; exact (List.forall₂_iff_get.1 hl).2 _ (ll ▸ hi) hi) hm as ⟨y, hy⟩
    exact ⟨y, rfl, hy⟩
  · intro it it' x e
    simp [link.put_givens_loop.body, e]
theorem delivery_encode_spec (d : link.Delivery) (x : Carried) (o : alloc.vec.Vec U8) (hx : IsCarried d x)
    (h : o.val.length + (carriedCode x).length ≤ Usize.max) :
    link.Delivery.encode d o ⦃ r => bytes r.val = bytes o.val ++ carriedCode x ⦄ := by
  obtain ⟨h1, h2⟩ := hx
  rw [carriedCode, List.length_append] at h
  have rf := range_flatMap d.inbox.val fun z => flagged (z.map (bytes ·.val))
  rw [show d.inbox.val.length = (3#usize).val by simp, ← List.flatMap_map (l := d.inbox.val), h1] at rf
  unfold link.Delivery.encode link.Delivery.encode_loop0 link.Delivery.encode_loop1
  refine spec_bind (append_loop _ id (d, ·) _ 3#usize o (by rw [rf]; omega) ?_ ?_) ?_
  · intro i it it' y hi e hm
    simp only [link.Delivery.encode_loop0.body, e, bind_tc_ok, id]
    step as ⟨z, hz⟩
    rw [getElem!_pos d.inbox.val i.val (by simpa using hi), ← hz] at hm ⊢
    have := put_flagged z y hm fun y => (cont (it', y) : ControlFlow _ (link.Delivery × alloc.vec.Vec U8))
    cases z <;> exact this
  · intro it it' x e
    simp [link.Delivery.encode_loop0.body, e]
  rintro _ ⟨a, rfl, ha⟩
  rw [rf] at ha
  have la := congrArg List.length ha
  simp only [List.length_append, bytes_length] at la
  refine spec_mono (codes_loop _ x.2 (fun s => s.elim [0] (1 :: ·)) 6#usize (by simp [← h2]) a (by omega) ?_ ?_)
    fun r hr => by rw [hr, ha, carriedCode, List.append_assoc]
  · intro i it it' y hi e hm
    have hi' : i.val < 6 := by simpa [← h2] using hi
    simp only [link.Delivery.encode_loop1.body, e, bind_tc_ok, lift]
    step as ⟨z, hz⟩
    have : x.2[i.val] = z.map (bytes ·.val) := by simp [← h2, hz]
    rw [this] at hm ⊢
    cases z <;> simp only [Option.map, Option.elim, List.length_cons, bytes_length] at hm ⊢
    · step as ⟨b, hb⟩
      exact ⟨b, rfl, by rw [hb, bytes_append]; rfl⟩
    · step as ⟨b, hb⟩
      have lb : b.val.length = y.val.length + 1 := by simp [hb]
      step as ⟨c, hc⟩
      exact ⟨c, rfl, by rw [hc, hb]; simp; rfl⟩
  · intro it it' x e
    simp [link.Delivery.encode_loop1.body, e]
theorem request_encode_spec (q : link.Request) (y : Asked) (hq : IsAsked q y) (st : Std.Array U8 32#usize)
    (h : 32 + y.code.length ≤ Usize.max) : link.Request.encode q st ⦃ r => bytes r.val = bytes st.val ++ y.code ⦄ := by
  unfold link.Request.encode
  simp only [lift, bind_tc_ok]
  step as ⟨z, ez⟩
  have ez : z.val = st.val := by simpa using ez
  have lz : z.val.length = 32 := by simp [ez]
  cases q <;> cases y <;> simp only [IsAsked] at hq <;>
    simp only [Asked.code, List.length_cons, List.length_append, le_length, lift, bind_tc_ok] at h ⊢
  · rename_i s g _ l
    obtain ⟨rfl, hg⟩ := hq
    step as ⟨o, ho⟩
    step with session_encode_spec s (by omega) as ⟨v, hv⟩
    have lv : v.val.length = (listing s).code.length := by rw [← hv, bytes_length]
    step with put_string_spec o v.deref (by simp [ho, lz]; omega) as ⟨a, ha⟩
    have la : a.val.length = 37 + v.val.length := by have := congrArg List.length ha; simp [ho, lz] at this; omega
    refine spec_mono (put_givens_spec a g.deref l (by simpa using hg) (by omega)) fun r hr => ?_
    rw [hr, ha, ho, deref_val, hv, lv, ez]; simp; rfl
  · rename_i v d _ x
    obtain ⟨rfl, hd⟩ := hq
    rw [bytes_length] at h
    step as ⟨o, ho⟩
    have lo : o.val.length = 33 := by simp [ho, lz]
    step as ⟨a, ha⟩
    refine spec_mono (delivery_encode_spec d x a hd (by simp [ha, lo] at h ⊢; omega)) fun r hr => ?_
    rw [hr, ha, ho, ez]; simp; rfl
  · rename_i s g ds _ l xs
    obtain ⟨rfl, hg, hd⟩ := hq
    have ll := hd.length_eq
    step as ⟨o, ho⟩
    step with session_encode_spec s (by omega) as ⟨v, hv⟩
    have lv : v.val.length = (listing s).code.length := by rw [← hv, bytes_length]
    step with put_string_spec o v.deref (by simp [ho, lz]; omega) as ⟨a, ha⟩
    have la : a.val.length = 37 + v.val.length := by have := congrArg List.length ha; simp [ho, lz] at this; omega
    step with put_givens_spec a g.deref l (by simpa using hg) (by omega) as ⟨b, hb⟩
    have lb := congrArg List.length hb
    simp only [List.length_append, bytes_length, le_length] at lb
    step as ⟨c, hc⟩
    have lc : c.val.length = b.val.length + 4 := by simp [hc]
    unfold link.Request.encode_loop
    refine spec_mono (codes_loop _ xs carriedCode ds.len (by simpa using ll) c (by omega) ?_ ?_) fun r hr => ?_
    · intro i it it' x hi e hm
      simp only [link.Request.encode_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step as ⟨w, hz⟩
      step with delivery_encode_spec w xs[i.val] x (by rw [hz]; exact (List.forall₂_iff_get.1 hd).2 _ (ll ▸ hi) hi) hm as ⟨y, hy⟩
      exact ⟨y, rfl, hy⟩
    · intro it it' x e
      simp [link.Request.encode_loop.body, e]
    · rw [hr, hc, bytes_append, u32_bytes, le_cast, hb, ha, ho, deref_val, hv, lv, ← ll, ez]; simp; rfl

/-! ## Copies and places -/

theorem clone_eq {T : Type} {f : T → Result T} (h : ∀ x, f x ⦃ r => r = x ⦄) (x : T) : f x = ok x := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (h x); exact e
theorem option_clone {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (o : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone inst o = ok o := by
  cases o <;> simp [core.option.Option.Insts.CoreCloneClone.clone, h]
theorem given_clone (g : link.Given) : link.Given.Insts.CoreCloneClone.clone g = ok g := by
  obtain ⟨f, p⟩ := g
  cases p <;> simp [link.Given.Insts.CoreCloneClone.clone, link.Proof.Insts.CoreCloneClone.clone, clone_eq fact_clone_spec,
    array_clone]
theorem delivery_clone (d : link.Delivery) : link.Delivery.Insts.CoreCloneClone.clone d = ok d := by
  unfold link.Delivery.Insts.CoreCloneClone.clone
  rw [clone_array _ (option_clone _ vec_clone), clone_array _ (option_clone _ array_clone)]; simp
theorem reported_clone (d : link.Reported) : link.Reported.Insts.CoreCloneClone.clone d = ok d := by
  unfold link.Reported.Insts.CoreCloneClone.clone
  rw [clone_eq fact_clone_spec, array_clone, clone_array _ array_clone]; simp
theorem reply_clone (d : link.Reply) : link.Reply.Insts.CoreCloneClone.clone d = ok d := by
  unfold link.Reply.Insts.CoreCloneClone.clone
  rw [array_clone, clone_array _ (option_clone _ vec_clone), clone_vec _ reported_clone, option_clone _ vec_clone]
  simp [lift]
@[step] theorem slot_place_spec (x y : Usize) (hx : x.val < 3) (hy : y.val < 3) (h : x.val ≠ y.val) :
    link.slot_place x y ⦃ r => r.val = slotAt x.val y.val ∧ r.val < 6 ⦄ := by
  have := usize_big
  unfold link.slot_place slotAt
  step as ⟨i, hi⟩
  split
  · simp only [bind_tc_ok]
    step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)]; scalar_tac
  · step as ⟨j, hj⟩
    step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac)]; scalar_tac

end Refine.Stateless
