import Refine.ChainBoard.Proof.FormBase

/-! # The readers of entries and records -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

/-! ## Entries -/

/-- The bytes before the signature, by kind. -/
def fieldsLen (k : ℕ) : ℕ := if k = 0 then 58 else if k = 1 then 37 else if k = 2 then 57 else 21

theorem under_sig (e : Entry) : (e.under []).under e.sig = e := by cases e <;> rfl

theorem shape (y : board.Entry) : (∃ r c p, y = .Root r c p) ∨ (entry y).place.isSome ∧ ∃ k t, ∃ s : Slice U8, k ≤ 3 ∧
    (entry y).fields = k :: t ∧ (entry y).fields.length = fieldsLen k ∧ (entry y).sig = nats s.val ∧
    (entry y).bytes = (entry y).fields ++ Spec.string (nats s.val) ∧ ((entry y).Capped ↔ s.val.length = 3309) := by
  cases y with
  | Root r c p => exact .inl ⟨r, c, p, rfl⟩
  | Post r j p s | Heads r j h p s | Show r j z d s | Bundles r j h s =>
    exact .inr ⟨rfl, _, _, s, by omega, rfl, by simp [entry, Entry.fields, fieldsLen], rfl,
      by simp [entry, Entry.bytes, Entry.sig], by simp [entry, Entry.Capped, Entry.sig]⟩

theorem root_bytes (r : Array U8 48#usize) (c p : Slice U8) : (entry (.Root r c p)).bytes =
    4 :: (Log.bytesOf (dig r) ++ (Spec.string (nats c.val) ++ Spec.string (nats p.val))) := by
  simp [entry, Entry.bytes, Entry.fields, Entry.sig]

theorem cover_val : board.COVER ⦃ x => x.val = 593 ⦄ := by
  have := consts.1
  unfold board.COVER
  step*

theorem root_spec (hw : Wide) (b : Slice U8) (a : Usize) (h : [4] <+: rest b a.val) :
    form.root b a ⦃ Reads (fun e => (entry e).bytes) (fun e => (entry e).Capped) b a.val ⦄ := by
  have k1 := consts.1
  have l0 := (one_prefix.1 h).1
  have parts : ∀ y, (entry y).Capped → (entry y).bytes <+: rest b a.val → ∃ r c p, y = .Root r c p ∧
      c.val.length ≤ 593 ∧ p.val.length ≤ 285317 ∧ Log.bytesOf (dig r) <+: rest b (a.val + 1) ∧
      Spec.string (nats c.val) <+: rest b (a.val + 49) ∧
      Spec.string (nats p.val) <+: rest b (a.val + 49 + (Spec.string (nats c.val)).length) := by
    intro y o g
    rcases shape y with ⟨r, c, p, rfl⟩ | ⟨-, k, t, s, u, v, -, -, w, -⟩
    · rw [root_bytes, prefix_cons, prefix_split, prefix_split, digest_length] at g
      exact ⟨r, c, p, rfl, by simpa using o.1, by simpa using o.2, g.2.1, g.2.2.1, g.2.2.2⟩
    · rw [w, v, List.cons_append, prefix_cons] at g
      have := same g.1 h rfl
      simp at this; omega
  unfold form.root
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
  refine spec_bind (uadd hw (by simp [k1])) fun i hi => spec_bind (left_spec b a i l0.le) fun y hy => ?_
  rw [hi, k1] at hy
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · refine ret (reads_none fun y o g => k (hy.2 ?_))
    obtain ⟨r, -, -, -, -, -, u, -⟩ := parts y o g
    have := prefix_le u
    simp at this; omega
  have l := hy.1 k
  refine spec_bind (plus b a 1#usize l0) fun i1 h1 => ?_
  simp only [UScalar.ofNatCore_val_eq] at h1
  refine spec_bind (plus b i1 _ (by omega)) fun i2 h2 => spec_bind cover_val fun i3 h3 => ?_
  have e2 : i2.val = a.val + 49 := by omega
  refine spec_bind (string_spec b i2 _ i3 (by omega) (by omega)) fun o ⟨s1, c1⟩ => ?_
  simp only [e2, h3, UScalar.ofNatCore_val_eq, zero_le, true_and] at s1 c1
  rcases o with _ | ⟨cv, n⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret (reads_none fun y o g => ?_)
    obtain ⟨r, c, p, -, u, -, -, v, -⟩ := parts y o g
    cases c1 c u v
  obtain ⟨o1, p1, e1, l1⟩ := s1 _ rfl
  dsimp only at o1 p1 e1 l1
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  have m : varve.setup.MAX_PARTIES.val = 128 := by unfold varve.setup.MAX_PARTIES; rfl
  refine spec_bind (max_entry_spec hw _ (by omega) (by omega)) fun i4 h4 => ?_
  replace h4 : i4.val = 285317 := by rw [h4, m]; rfl
  refine spec_bind (string_spec b n _ i4 l1 (by omega)) fun o ⟨s2, c2⟩ => ?_
  simp only [e1, h4, UScalar.ofNatCore_val_eq, zero_le, true_and] at s2 c2
  rcases o with _ | ⟨pf, e⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret (reads_none fun y o g => ?_)
    obtain ⟨r, c, p, -, u, u', -, v, w⟩ := parts y o g
    obtain rfl : cv = c := by simpa using c1 c u v
    cases c2 p u' w
  obtain ⟨o2, p2, e3, l2⟩ := s2 _ rfl
  dsimp only at o2 p2 e3 l2
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (plus b a 1#usize l0) fun i5 h5 => ?_
  simp only [UScalar.ofNatCore_val_eq] at h5
  refine spec_bind (digest_at_prefix b i5 (by omega)) fun d hd => ret ⟨?_, fun y o g => ?_⟩
  · rintro _ ⟨⟩
    refine ⟨⟨by simpa using o1, by simpa using o2⟩, ?_, ?_, l2⟩
    · simp only [root_bytes]
      rw [prefix_cons, prefix_split, prefix_split, digest_length]
      exact ⟨h, h5 ▸ hd, p1, p2⟩
    · simp only [root_bytes, List.length_cons, List.length_append, digest_length]
      omega
  · obtain ⟨r, c, p, rfl, u, u', z, v, w⟩ := parts y o g
    obtain rfl : cv = c := by simpa using c1 c u v
    obtain rfl : pf = p := by simpa using c2 p u' w
    rw [← dig_inj (bytesOf_inj (same (h5 ▸ hd) z (by simp)))]; rfl

theorem kinds (x : U8) (h : x.val ≤ 3) : x = 0#uscalar ∨ x = 1#uscalar ∨ x = 2#uscalar ∨ x = 3#uscalar := by
  have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
  rcases this with e | e | e | e
  exacts [.inl (UScalar.eq_of_val_eq e), .inr (.inl (UScalar.eq_of_val_eq e)),
    .inr (.inr (.inl (UScalar.eq_of_val_eq e))), .inr (.inr (.inr (UScalar.eq_of_val_eq e)))]

theorem fields_len (hw : Wide) (x : U8) (h : x.val ≤ 3) : form.fields x ⦃ n => n.val = fieldsLen x.val ⦄ := by
  have k1 := consts.1
  rcases kinds x h with rfl | rfl | rfl | rfl
  · exact spec_mono (uadd hw (x := 10#usize) (by simp [k1])) fun n e => by rw [e, k1]; rfl
  · exact ret rfl
  · exact spec_mono (uadd hw (x := 9#usize) (by simp [k1])) fun n e => by rw [e, k1]; rfl
  · exact ret rfl

theorem signed_at (b : Slice U8) (a : Usize) (sig : Slice U8) (l0 : a.val < b.val.length) (h : b.val[a.val].val ≤ 3)
    (l : a.val + fieldsLen b.val[a.val].val ≤ b.val.length) : form.signed b a sig ⦃ e =>
      (entry e).fields <+: rest b a.val ∧ (entry e).place.isSome ∧ (entry e).sig = nats sig.val ⦄ := by
  have l21 : a.val + 21 ≤ b.val.length := by unfold fieldsLen at l; split_ifs at l <;> omega
  have step : ∀ (k : Usize), a.val + k.val ≤ b.val.length → ∀ {β : Type} (f : Usize → Result β) (P : β → Prop),
      (∀ i : Usize, i.val = a.val + k.val → f i ⦃ P ⦄) → (a + k >>= f) ⦃ P ⦄ :=
    fun k g _ f P hf => spec_bind (plus b a k g) hf
  unfold form.signed
  simp only [lift, bind_tc_ok]
  refine step _ (by simp; omega) _ _ fun i hi => spec_bind (fixed_spec _ b i (by simp at hi ⊢; omega)) fun x hx => ?_
  refine step _ (by simp; omega) _ _ fun i1 h1 => spec_bind (fixed_spec _ b i1 (by simp at h1 ⊢; omega)) fun x1 hx1 => ?_
  rw [← from_be16, hi] at hx
  rw [← from_be16, h1] at hx1
  have head : ∀ {k : ℕ} {t : Bytes}, b.val[a.val].val = k → t <+: rest b (a.val + 5) →
      k :: (be 2 (core.num.U16.from_be_bytes x).val ++ be 2 (core.num.U16.from_be_bytes x1).val ++ t) <+: rest b a.val :=
    fun e g => prefix_cons.2 ⟨one_prefix.2 ⟨l0, e⟩, by
      rw [List.append_assoc, prefix_split, prefix_split, be_length, be_length]; exact ⟨hx, hx1, g⟩⟩
  rw [index_at b a l0]
  simp only [bind_tc_ok]
  generalize b.val[a.val] = kind at h l head
  rcases kinds kind h with rfl | rfl | rfl | rfl
  · replace l : a.val + 58 ≤ b.val.length := l
    refine step 5#usize (by simp; omega) _ _ fun i3 h3 => spec_bind (post_at b i3 (by simp at h3; omega)) fun p hp => ?_
    exact ret ⟨head rfl (h3 ▸ hp), rfl, rfl⟩
  · replace l : a.val + 37 ≤ b.val.length := l
    refine step 5#usize (by simp; omega) _ _ fun i3 h3 => spec_bind (set_at b i3 (by simp at h3; omega)) fun p hp => ?_
    refine step 21#usize (by simp; omega) _ _ fun i5 h5 => spec_bind (set_at b i5 (by simp at h5; omega)) fun q hq => ?_
    refine ret ⟨?_, rfl, rfl⟩
    simp only [entry, Entry.fields]
    rw [List.append_assoc _ (bitmap _)]
    exact head rfl (prefix_split.2 ⟨h3 ▸ hp, by rw [bitmap_length]; exact h5 ▸ hq⟩)
  · replace l : a.val + 57 ≤ b.val.length := l
    refine step 5#usize (by simp; omega) _ _ fun i3 h3 => spec_bind (fixed_spec _ b i3 (by simp at h3 ⊢; omega)) fun p hp => ?_
    refine step 9#usize (by simp; omega) _ _ fun i5 h5 =>
      spec_bind (digest_at_prefix b i5 (by simp at h5; omega)) fun q hq => ret ⟨?_, rfl, rfl⟩
    simp only [entry, Entry.fields]
    rw [List.append_assoc _ (be 4 _)]
    exact head rfl (prefix_split.2 ⟨by rw [from_be32]; exact h3 ▸ hp, by rw [be_length]; exact h5 ▸ hq⟩)
  · refine step 5#usize (by simp; omega) _ _ fun i3 h3 => spec_bind (set_at b i3 (by simp at h3; omega)) fun p hp => ?_
    exact ret ⟨head rfl (h3 ▸ hp), rfl, rfl⟩

theorem entry_spec (hw : Wide) (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) :
    form.entry b a ⦃ Reads (fun e => (entry e).bytes) (fun e => (entry e).Capped) b a.val ⦄ := by
  have k4 := consts.2.2.2.1
  have tag : ∀ y, (entry y).bytes <+: rest b a.val → ∃ l : a.val < b.val.length, b.val[a.val].val ≤ 4 ∧
      (b.val[a.val].val ≠ 4 → (entry y).place.isSome ∧ ∃ s : Slice U8, (entry y).fields <+: rest b a.val ∧
        (entry y).fields.length = fieldsLen b.val[a.val].val ∧ (entry y).sig = nats s.val ∧
        Spec.string (nats s.val) <+: rest b (a.val + fieldsLen b.val[a.val].val) ∧
        ((entry y).Capped ↔ s.val.length = 3309)) := by
    intro y g
    rcases shape y with ⟨r, c, p, rfl⟩ | ⟨q, k, t, s, u, v, w, x, z, o⟩
    · rw [root_bytes, prefix_cons, one_prefix] at g
      obtain ⟨⟨l, e⟩, -⟩ := g
      exact ⟨l, e.le, fun n => absurd e n⟩
    · rw [z, prefix_split] at g
      obtain ⟨l, e⟩ := one_prefix.1 (prefix_cons.1 (v ▸ g.1)).1
      exact ⟨l, by omega, fun _ => ⟨q, s, g.1, e ▸ w, x, by rw [e, ← w]; exact g.2, o⟩⟩
  unfold form.entry
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
  refine spec_bind (left_spec b a _ h) fun y hy => ?_
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · exact ret (reads_none fun y _ g => k (hy.2 (tag y g).1))
  have l0 : a.val < b.val.length := hy.1 k
  rw [index_at b a l0]
  simp only [bind_tc_ok, nums]
  split_ifs with k1 k2
  · exact ret (reads_none fun y _ g => by obtain ⟨_, u, -⟩ := tag y g; omega)
  · exact root_spec hw b a (one_prefix.2 ⟨l0, k2⟩)
  refine spec_bind (fields_len hw _ (by omega)) fun n hn => spec_bind (left_spec b a n h) fun y hy => ?_
  rw [hn] at hy
  split_ifs with k3
  swap
  · refine ret (reads_none fun y _ g => k3 (hy.2 ?_))
    obtain ⟨_, -, u⟩ := tag y g
    obtain ⟨-, s, v, w, -⟩ := u k2
    have := prefix_le v
    omega
  have l := hy.1 k3
  refine spec_bind (plus b a n (by omega)) fun i hi => ?_
  refine spec_bind (string_spec b i _ _ (by omega) (by omega)) fun o ⟨s1, c1⟩ => ?_
  simp only [hi, hn, k4] at s1 c1
  rcases o with _ | ⟨sg, e⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret (reads_none fun y o g => ?_)
    obtain ⟨_, -, u⟩ := tag y g
    obtain ⟨-, s, -, -, -, v, w⟩ := u k2
    cases c1 s (by have := w.1 o; omega) v
  obtain ⟨o1, p1, e1, l1⟩ := s1 _ rfl
  dsimp only at o1 p1 e1 l1
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (signed_at b a sg l0 (by omega) l) fun x ⟨f1, f2, f3⟩ => ret ?_
  rcases shape x with ⟨r, c, p, rfl⟩ | ⟨-, kd, t, s, -, v, w, z, u, o⟩
  · cases f2
  obtain rfl : s = sg := slice_inj (z.symm.trans f3)
  obtain ⟨_, rfl⟩ := one_prefix.1 (prefix_cons.1 (v ▸ f1)).1
  refine ⟨?_, fun y oy g => ?_⟩
  · rintro _ ⟨⟩
    refine ⟨o.2 (by omega), ?_, ?_, l1⟩ <;> dsimp only <;> rw [u]
    · exact prefix_split.2 ⟨f1, w ▸ p1⟩
    · rw [List.length_append, w]; omega
  · obtain ⟨_, -, q⟩ := tag y g
    obtain ⟨-, s', v', w', z', u', o'⟩ := q k2
    obtain rfl : s = s' := by simpa using c1 s' (by have := o'.1 oy; omega) u'
    have := fields_bind x y (same f1 v' (w.trans w'.symm)) f2
    rw [entry_inj ((under_sig _).symm.trans (by rw [this, z, ← z', under_sig]) : entry x = entry y)]; rfl

theorem entry_from_bytes (hw : Wide) (b : Slice U8) :
    form.Entry.from_bytes b ⦃ r => ∀ e, r = some e ↔ (entry e).Capped ∧ nats b.val = (entry e).bytes ⦄ := by
  unfold form.Entry.from_bytes
  refine spec_bind (entry_spec hw b _ (by simp)) fun o ⟨s1, c1⟩ => ?_
  simp only [UScalar.ofNatCore_val_eq, rest_zero, zero_add] at s1 c1
  rcases o with _ | ⟨x, e⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret fun y => ⟨by simp, fun ⟨o, g⟩ => by cases c1 y o (g ▸ List.prefix_refl _)⟩
  obtain ⟨o1, p1, e1, -⟩ := s1 _ rfl
  dsimp only at o1 p1 e1
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, bytes.bytes.Bytes.len, nums]
  split_ifs with k
  · refine ret fun y => ⟨?_, fun ⟨o, g⟩ => by simpa using c1 y o (g ▸ List.prefix_refl _)⟩
    rintro ⟨⟩
    exact ⟨o1, (p1.eq_of_length (by simp at k ⊢; omega)).symm⟩
  · refine ret fun y => ⟨by simp, fun ⟨o, g⟩ => absurd ?_ k⟩
    obtain rfl : x = y := by simpa using c1 y o (g ▸ List.prefix_refl _)
    rw [e1, ← g]; simp

/-! ## Records -/

theorem via {α β : Type} {m : Result α} {k : α → Result β} {Q : β → Prop} (P : α → Prop) (h : m ⦃ P ⦄)
    (hk : ∀ x, P x → k x ⦃ Q ⦄) : (m >>= k) ⦃ Q ⦄ := spec_bind h hk

/-- The seeds and the entries, each list behind its length. -/
def seedBytes (l : List (Array U8 32#usize)) : Bytes := l.flatMap fun s => nats s.val
def entryBytes (l : List board.Entry) : Bytes := l.flatMap fun e => (entry e).bytes

theorem key_bytes (a : Array U8 32#usize) : (List.ofFn fun i => (key a i).val) = nats a.val := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have : i < a.val.length := by simpa using h2
  rw [List.getElem_ofFn]
  simp [key, nats, List.getElem?_eq_getElem this]

theorem record_bytes (r : board.Record) : (record r).bytes = be 8 r.view.val ++ (be 8 r.parent.val ++
    ((Spec.length r.seeds.val.length ++ seedBytes r.seeds.val) ++ ((roots r.next).bytes ++
      (Spec.length r.entries.val.length ++ entryBytes r.entries.val)))) := by
  simp only [Record.bytes, record, seedBytes, entryBytes, List.flatMap_map, key_bytes, List.length_map, List.append_assoc]

theorem seedBytes_length (l : List (Array U8 32#usize)) : (seedBytes l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [seedBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; simp [ih]; omega

theorem seedBytes_inj {l m : List (Array U8 32#usize)} (e : seedBytes l = seedBytes m) : l = m := by
  induction l generalizing m with
  | nil =>
    have := congrArg List.length e
    simp only [seedBytes_length, List.length_nil] at this
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons a l ih =>
    cases m with
    | nil => have := congrArg List.length e; simp [seedBytes_length] at this
    | cons b m =>
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
      rw [Std.Array.ext _ _ (Refine.Seed.Proof.nats_injective e1), ih e2]

/-- A list of at most cap items begins with a length that the reader of lengths takes. -/
theorem counted_head {T : Type} {b : Slice U8} {a cap : ℕ} {o : Option (Usize × Usize)} (hc : cap < 2 ^ 21)
    (c : ∀ y : Usize, y.val < 2 ^ 21 → Spec.length y.val <+: rest b a → o.map (·.1) = some y) (v : alloc.vec.Vec T)
    (l : v.val.length ≤ cap) {t : Bytes} (g : Spec.length v.val.length ++ t <+: rest b a) :
    o.map (·.1.val) = some v.val.length ∧ t <+: rest b (a + (Spec.length v.val.length).length) := by
  obtain ⟨g1, g2⟩ := prefix_split.1 g
  have := c v.len (by simp; omega) (by simpa using g1)
  refine ⟨?_, g2⟩
  cases o with
  | none => cases this
  | some p => simp only [Option.map_some, Option.some.injEq] at this ⊢; simp [this]

theorem seeds_spec (hw : Wide) (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) :
    form.seeds b a ⦃ Reads (fun v => Spec.length v.val.length ++ seedBytes v.val) (fun v => v.val.length ≤ 17) b a.val ⦄ := by
  have sk := consts.2.2.2.2.2.2.2.2.2.2.1
  have times : ∀ x : Usize, x.val ≤ 17 → 32#usize * x ⦃ z => z.val = 32 * x.val ⦄ :=
    fun x l => umul hw (by show 32 * x.val < _; omega)
  unfold form.seeds
  refine spec_bind (length_spec b a h) fun o ⟨s1, c1⟩ => ?_
  have head := fun (v : alloc.vec.Vec (Array U8 32#usize)) l => counted_head (cap := 17) (by omega) c1 v l (t := seedBytes v.val)
  rcases o with _ | ⟨n, f⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret (reads_none fun y l g => by cases (head y l g).1)
  obtain ⟨o1, p1, e1, l1⟩ := s1 _ rfl
  dsimp only at o1 p1 e1 l1
  replace head : ∀ v : alloc.vec.Vec (Array U8 32#usize), v.val.length ≤ 17 →
      Spec.length v.val.length ++ seedBytes v.val <+: rest b a.val →
      v.val.length = n.val ∧ seedBytes v.val <+: rest b f.val := fun v l g => by
    obtain ⟨u, w⟩ := head v l g
    have u : n.val = v.val.length := by simpa using u
    exact ⟨u.symm, by rwa [e1, u]⟩
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, lift]
  have ec : (UScalar.cast .Usize board.SKIPPED).val = 16 := by
    rw [UScalar.cast_val_eq, sk]; exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with e | e <;> simp [e])
  refine spec_bind (uadd hw (by simp [ec])) fun i hi => ?_
  simp only [ec, UScalar.ofNatCore_val_eq] at hi
  simp only [nums]
  split_ifs with k1
  · exact ret (reads_none fun y l g => by have := (head y l g).1; omega)
  refine spec_bind (times n (by omega)) fun i2 h2 => spec_bind (left_spec b f i2 l1) fun y hy => ?_
  rw [h2] at hy
  split_ifs with k
  swap
  · refine ret (reads_none fun y l g => k (hy.2 ?_))
    obtain ⟨u, w⟩ := head y l g
    have := prefix_le w
    rw [seedBytes_length] at this; omega
  have l := hy.1 k
  refine via (fun v : alloc.vec.Vec (Array U8 32#usize) => v.val.length = n.val ∧ seedBytes v.val <+: rest b f.val) ?_ ?_
  · unfold form.seeds_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec (Array U8 32#usize)) => v.val.length = k ∧ seedBytes v.val <+: rest b f.val)
      _ _ _ _ (by simp) ⟨rfl, by simp [seedBytes]⟩ ?_ ?_
    · rintro j it it' v hj e ⟨u, w⟩
      unfold form.seeds_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (times j (by omega)) fun j1 g1 => spec_bind (plus b f j1 (by omega)) fun j2 g2 => ?_
      refine spec_bind (Log.Proof.key_at_spec b j2 (by show _ ≤ b.val.length; omega)) fun x hx => ?_
      have big := usize_big
      refine spec_bind (alloc.vec.Vec.push_spec v x (by omega)) fun v' hv => ret ⟨_, rfl, by simp [hv, u], ?_⟩
      rw [hv, seedBytes, List.flatMap_append, ← seedBytes, prefix_split, seedBytes_length, u, ← g1, ← g2]
      exact ⟨w, by simpa using take_prefix hx⟩
    · rintro it it' v e hv
      unfold form.seeds_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact ret ⟨_, rfl, hv⟩
  rintro v ⟨u, w⟩
  refine spec_bind (times n (by omega)) fun i3 h3 => spec_bind (plus b f i3 (by omega)) fun i4 h4 => ret ⟨?_, fun y l g => ?_⟩
  · rintro _ ⟨⟩
    dsimp only
    rw [prefix_split, List.length_append, seedBytes_length, u]
    exact ⟨by omega, ⟨p1, e1 ▸ w⟩, by omega, by omega⟩
  · obtain ⟨u', w'⟩ := head y l g
    rw [← vec_ext (seedBytes_inj (same w w' (by simp only [seedBytes_length]; omega)))]; rfl

theorem entryBytes_take (l : List board.Entry) {k : ℕ} (h : k < l.length) :
    entryBytes (l.take k) ++ (entry l[k]).bytes <+: entryBytes l := by
  have : l = l.take k ++ l[k] :: l.drop (k + 1) := by simp
  conv => rhs; rw [this]
  simp only [entryBytes, List.flatMap_append, List.flatMap_cons]
  rw [← List.append_assoc]
  exact List.prefix_append _ _

theorem entries_spec (hw : Wide) (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) : form.entries b a ⦃ r =>
    (∀ v ∈ r, (v.val.length ≤ 1024 ∧ ∀ e ∈ v.val, (entry e).Capped) ∧
      Spec.length v.val.length ++ entryBytes v.val <+: rest b a.val) ∧
    ∀ y : alloc.vec.Vec board.Entry, y.val.length ≤ 1024 → (∀ e ∈ y.val, (entry e).Capped) →
      Spec.length y.val.length ++ entryBytes y.val <+: rest b a.val → r = some y ⦄ := by
  have ent := consts.2.2.2.2.2.2.2.2.2.2.2
  unfold form.entries
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
  refine spec_bind (length_spec b a h) fun o ⟨s1, c1⟩ => ?_
  have head := fun (v : alloc.vec.Vec board.Entry) l => counted_head (cap := 1024) (by omega) c1 v l (t := entryBytes v.val)
  rcases o with _ | ⟨n, f⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret ⟨by simp, fun y l _ g => by cases (head y l g).1⟩
  obtain ⟨o1, p1, e1, l1⟩ := s1 _ rfl
  dsimp only at o1 p1 e1 l1
  replace head : ∀ v : alloc.vec.Vec board.Entry, v.val.length ≤ 1024 →
      Spec.length v.val.length ++ entryBytes v.val <+: rest b a.val →
      v.val.length = n.val ∧ entryBytes v.val <+: rest b f.val := fun v l g => by
    obtain ⟨u, w⟩ := head v l g
    have u : n.val = v.val.length := by simpa using u
    exact ⟨u.symm, by rwa [e1, u]⟩
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, nums]
  split_ifs with k1
  · exact ret ⟨by simp, fun y l _ g => by have := (head y l g).1; omega⟩
  let I : ℕ → alloc.vec.Vec board.Entry → Bool → Prop := fun k v valid =>
    (valid = true → v.val.length = k ∧ (∀ e ∈ v.val, (entry e).Capped) ∧ entryBytes v.val <+: rest b f.val) ∧
    ∀ ys : List board.Entry, k ≤ ys.length → (∀ e ∈ ys, (entry e).Capped) → entryBytes ys <+: rest b f.val →
      valid = true ∧ ys.take k = v.val
  refine via (fun x : alloc.vec.Vec board.Entry × Bool => I n.val x.1 x.2) ?_ ?_
  · unfold form.entries_loop
    refine index_loop _ (fun k (x : Usize × alloc.vec.Vec board.Entry × Bool) => I k x.2.1 x.2.2 ∧
      (x.2.2 = true → x.1.val = f.val + (entryBytes x.2.1.val).length ∧ x.1.val ≤ b.val.length)) _ _ _ _ (by simp)
      ⟨⟨fun _ => ⟨rfl, by simp, List.nil_prefix⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩, fun _ => ⟨rfl, l1⟩⟩ ?_ ?_
    · rintro j it it' ⟨p, v, valid⟩ hj e ⟨⟨i1, i2⟩, i3⟩
      dsimp only at i1 i2 i3
      unfold form.entries_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      cases valid
      · exact ret ⟨_, rfl, ⟨by simp, fun ys l c g => by cases (i2 ys (by omega) c g).1⟩, by simp⟩
      obtain ⟨u1, u2, u3⟩ := i1 rfl
      obtain ⟨w1, w2⟩ := i3 rfl
      have next : ∀ (ys : List board.Entry) (l : j.val < ys.length), (∀ e ∈ ys, (entry e).Capped) →
          entryBytes ys <+: rest b f.val → ys.take j.val = v.val ∧ (entry ys[j.val]).bytes <+: rest b p.val := by
        intro ys l c g
        have t := (i2 ys l.le c g).2
        exact ⟨t, by rw [w1, ← t]; exact (prefix_split.1 ((entryBytes_take ys l).trans g)).2⟩
      simp only [if_true]
      refine spec_bind (entry_spec hw b p w2) fun o ⟨s2, c2⟩ => ?_
      rcases o with _ | ⟨x, q⟩
      · exact ret ⟨_, rfl, ⟨by simp, fun ys l c g => by cases c2 _ (c _ (List.getElem_mem l)) (next ys l c g).2⟩, by simp⟩
      obtain ⟨o2, p2, e2, l2⟩ := s2 _ rfl
      dsimp only at o2 p2 e2 l2
      have big := usize_big
      simp only [uncurry_apply_pair]
      refine spec_bind (alloc.vec.Vec.push_spec v x (by omega)) fun v' hv => ?_
      have eb : entryBytes v'.val = entryBytes v.val ++ (entry x).bytes := by simp [hv, entryBytes]
      refine ret ⟨_, rfl, ⟨fun _ => ⟨by simp [hv, u1], fun e he => ?_, ?_⟩, fun ys l c g => ⟨rfl, ?_⟩⟩, fun _ => ⟨?_, l2⟩⟩
      · rcases List.mem_append.1 (hv ▸ he) with m | m
        · exact u2 e m
        · rwa [List.mem_singleton.1 m]
      · exact eb ▸ prefix_split.2 ⟨u3, w1 ▸ p2⟩
      · obtain ⟨t1, t2⟩ := next ys l c g
        have : x = ys[j.val] := by simpa using c2 _ (c _ (List.getElem_mem l)) t2
        dsimp only
        rw [List.take_add_one, List.getElem?_eq_getElem l, t1, hv, this]; rfl
      · dsimp only
        rw [eb, List.length_append]; omega
    · rintro it it' ⟨p, v, valid⟩ e ⟨i, -⟩
      unfold form.entries_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact ret ⟨_, rfl, i⟩
  rintro ⟨v, valid⟩ ⟨i1, i2⟩
  dsimp only at i1 i2
  simp only [uncurry_apply_pair]
  split_ifs with k
  · obtain ⟨u1, u2, u3⟩ := i1 k
    refine ret ⟨?_, fun y l c g => ?_⟩
    · rintro _ ⟨⟩
      exact ⟨⟨by omega, u2⟩, prefix_split.2 (u1 ▸ ⟨p1, e1 ▸ u3⟩)⟩
    · obtain ⟨t1, t2⟩ := head y l g
      have := (i2 y.val t1.ge c t2).2
      rw [List.take_of_length_le t1.le] at this
      rw [vec_ext this]
  · refine ret ⟨by simp, fun y l c g => ?_⟩
    obtain ⟨t1, t2⟩ := head y l g
    exact absurd (i2 y.val t1.ge c t2).1 k

theorem record_from_head (hw : Wide) (b : Slice U8) :
    service.record b ⦃ o => ∀ r, o = some r ↔ (record r).Capped ∧ (record r).bytes <+: nats b.val ⦄ := by
  have parts : ∀ r : board.Record, (record r).Capped ∧ (record r).bytes <+: nats b.val ↔
      r.parent.val + 1 < 2 ^ 64 ∧ r.seeds.val.length ≤ 17 ∧ r.entries.val.length ≤ 1024 ∧
      (∀ e ∈ r.entries.val, (entry e).Capped) ∧ be 8 r.view.val <+: rest b 0 ∧ be 8 r.parent.val <+: rest b 8 ∧
      Spec.length r.seeds.val.length ++ seedBytes r.seeds.val <+: rest b 16 ∧
      (roots r.next).bytes <+: rest b (16 + (Spec.length r.seeds.val.length ++ seedBytes r.seeds.val).length) ∧
      Spec.length r.entries.val.length ++ entryBytes r.entries.val <+: rest b (16 +
        (Spec.length r.seeds.val.length ++ seedBytes r.seeds.val).length + (roots r.next).bytes.length) := by
    intro r
    rw [record_bytes, ← rest_zero, prefix_split, prefix_split, prefix_split,
      prefix_split (x := (roots r.next).bytes), be_length, be_length]
    simp only [Record.Capped, record, List.length_map, List.forall_mem_map, and_assoc, zero_add]
  simp only [parts]
  clear parts
  unfold service.record form.Record.from_head
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, lift]
  refine spec_bind (left_spec b _ _ (by simp)) fun y hy => ?_
  simp only [UScalar.ofNatCore_val_eq] at hy
  split_ifs with k
  swap
  · refine ret fun r => ⟨by simp, fun ⟨_, _, _, _, _, g, _⟩ => absurd (hy.2 ?_) k⟩
    have := prefix_le g
    simp at this; omega
  have l := hy.1 k
  refine spec_bind (fixed_spec _ b _ (by simp; omega)) fun x hx => spec_bind (fixed_spec _ b _ (by simp; omega)) fun x1 hx1 => ?_
  simp only [UScalar.ofNatCore_val_eq, ← from_be64] at hx hx1
  generalize core.num.U64.from_be_bytes x = view at hx ⊢
  generalize core.num.U64.from_be_bytes x1 = parent at hx1 ⊢
  have par : ∀ {y : U64}, be 8 y.val <+: rest b 8 → parent = y := fun g => be64_inj (same hx1 g (by simp))
  have top : parent = core.num.U64.MAX ↔ ¬ parent.val + 1 < 2 ^ 64 := by
    have m : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [U64.rMax]
    rw [UScalar.eq_equiv, m]; scalar_tac
  split_ifs with k1
  · exact ret fun r => ⟨by simp, fun ⟨o, _, _, _, _, g, _⟩ => absurd (par g ▸ o) (top.1 k1)⟩
  refine spec_bind (seeds_spec hw b _ (by simp; omega)) fun o ⟨s1, c1⟩ => ?_
  simp only [UScalar.ofNatCore_val_eq] at s1 c1
  rcases o with _ | ⟨sd, a1⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret fun r => ⟨by simp, fun ⟨_, o, _, _, _, _, g, _⟩ => by cases c1 _ o g⟩
  obtain ⟨o1, p1, e1, l1⟩ := s1 _ rfl
  dsimp only at o1 p1 e1 l1
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (roots_spec b a1 l1) fun o ⟨s2, c2⟩ => ?_
  rw [e1] at s2 c2
  rcases o with _ | ⟨nx, a2⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret fun r => ⟨by simp, fun ⟨_, o, _, _, _, _, g, g', _⟩ => ?_⟩
    obtain rfl : sd = r.seeds := by simpa using c1 _ o g
    cases c2 _ trivial g'
  obtain ⟨-, p2, e2, l2⟩ := s2 _ rfl
  dsimp only at p2 e2 l2
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (entries_spec hw b a2 l2) fun o ⟨s3, c3⟩ => ?_
  rw [e2] at s3 c3
  have found : ∀ r : board.Record, r.seeds.val.length ≤ 17 → r.entries.val.length ≤ 1024 →
      (∀ e ∈ r.entries.val, (entry e).Capped) → Spec.length r.seeds.val.length ++ seedBytes r.seeds.val <+: rest b 16 →
      (roots r.next).bytes <+: rest b (16 + (Spec.length r.seeds.val.length ++ seedBytes r.seeds.val).length) →
      Spec.length r.entries.val.length ++ entryBytes r.entries.val <+: rest b (16 +
        (Spec.length r.seeds.val.length ++ seedBytes r.seeds.val).length + (roots r.next).bytes.length) →
      sd = r.seeds ∧ nx = r.next ∧ o = some r.entries := by
    intro r u1 u2 u3 g1 g2 g3
    obtain rfl : sd = r.seeds := by simpa using c1 _ u1 g1
    obtain rfl : nx = r.next := by simpa using c2 _ trivial g2
    exact ⟨rfl, rfl, c3 _ u2 u3 g3⟩
  rcases o with _ | es
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact ret fun r => ⟨by simp, fun ⟨_, u1, u2, u3, _, _, g1, g2, g3⟩ => by cases (found r u1 u2 u3 g1 g2 g3).2.2⟩
  obtain ⟨o3, p3⟩ := s3 _ rfl
  simp only [branch_some, bind_tc_ok]
  refine ret fun r => ⟨?_, fun ⟨_, u1, u2, u3, v1, v2, g1, g2, g3⟩ => ?_⟩
  · rintro ⟨⟩
    exact ⟨not_not.1 (mt top.2 k1), o1, o3.1, o3.2, hx, hx1, p1, p2, p3⟩
  · obtain ⟨t1, t2, t3⟩ := found r u1 u2 u3 g1 g2 g3
    rw [be64_inj (same hx v1 (by simp)), par v2, t1, t2, Option.some.inj t3]

end Refine.ChainBoard.Proof
