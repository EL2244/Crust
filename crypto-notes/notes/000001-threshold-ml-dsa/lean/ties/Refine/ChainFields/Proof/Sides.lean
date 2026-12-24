import Refine.ChainFields.Proof.Forms
import Refine.Seed.Proof.Tree
import Refine.Seed.Proof.TableCode
/-! # The calls of the side half -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

open Refine.Maps alloc.collections.btree.map
variable [Ext] {p : votes.Prepared} {A : Table} {s : votes.Side} {S : Side}
set_option linter.unusedSectionVars false

@[simp] theorem deref_arc {T : Type} (a : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a = ok a.val := rfl

theorem len_spec (h : Answers p A) (j : U16) : votes.Prepared.len p j ⦃ r => r.val = A.len j.val ∧ r.val ≤ 4144 ⦄ := by
  have big := Rust.usize_big
  obtain ⟨-, -, hf, hf', hd, -⟩ := h
  unfold votes.Prepared.len Table.len long
  refine spec_bind (Refine.Seed.Proof.sets.1 _ j) fun o ho => ?_
  have mem : j.val ∈ A.dealers ↔ j ∈ p.table.head.dealers.val := by
    rw [hd]; exact List.mem_map_of_injective fun _ _ e => UScalar.eq_of_val_eq e
  rw [Rust.deref_val] at ho
  cases o with
  | none =>
    have : j ∉ p.table.head.dealers.val := List.idxOf?_eq_none_iff.1 ho.symm
    simp only [deref_arc, bind_tc_ok]
    step as ⟨i, hi⟩
    have : varve.wire.KEY.val * i.val ≤ 4128 := by rw [key_val]; omega
    step as ⟨k, hk⟩
    have := set_val
    step as ⟨m, hm⟩
    rw [if_neg (mem.not.2 ‹_›), hm, hk, key_val, hi, hf]; omega
  | some x =>
    have : j ∈ p.table.head.dealers.val := by
      by_contra c
      rw [List.idxOf?_eq_none_iff.2 c] at ho; cases ho
    simp [mem.2 this, key_val]

theorem cut_spec (h : Answers p A) (voters : Slice U16) (b : Slice U8) :
    votes.Prepared.cut p voters b ⦃ r => r.map (Rust.owned ·.val) = A.cut (Rust.nats voters.val) (Rust.bytes b.val) ⦄ := by
  unfold votes.Prepared.cut votes.Prepared.cut_loop
  refine Rust.span_loop Rust.stepsSize _ (fun i x => x.1.val.length = i ∧ x.2.val ≤ b.val.length ∧
    (A.cut (Rust.nats (voters.val.drop i)) (Rust.bytes (b.val.drop x.2.val))).map (Rust.owned x.1.val ++ ·) =
      A.cut (Rust.nats voters.val) (Rust.bytes b.val)) _ _ _ _ (by simp [alloc.vec.Vec.with_capacity, Rust.owned]) ?_ ?_
  · rintro i it it' ⟨fields, place⟩ - hi e ⟨h1, h2, h3⟩
    have hi : i.val < voters.val.length := by simpa using hi
    have := voters.bound
    dsimp only at h1 h2 h3
    simp only [votes.Prepared.cut_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    refine spec_bind (len_spec h j) fun len ⟨hl, _⟩ => ?_
    step as ⟨i3, h4⟩
    have h4 : i3.val = b.val.length - place.val := by simpa using h4
    rw [List.drop_eq_getElem_cons hi, ← hj, Rust.nats, List.map_cons, Table.cut, ← hl] at h3
    split
    · rename_i c
      have c : i3.val < len.val := c
      rw [if_neg (by simp; omega)] at h3
      exact (spec_ok _).2 (.inr ⟨_, rfl, h3⟩)
    rename_i c
    have c : ¬ i3.val < len.val := c
    rw [if_pos (by simp; omega)] at h3
    step as ⟨i4, h5⟩
    step as ⟨t, ht⟩
    step as ⟨v, hv⟩
    step as ⟨f, hf⟩
    step as ⟨a, ha⟩
    refine .inl ⟨_, rfl, by simp [hf, h1], by dsimp only; omega, ?_⟩
    rw [← h3, Option.map_map, ← Rust.bytes_drop, List.drop_drop, ha]
    congr 1
    funext l
    simp [hf, hv, ht, h5, Rust.owned, List.slice, Rust.bytes_take]
  · rintro it it' ⟨fields, place⟩ e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [votes.Prepared.cut_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← h3, List.drop_of_length_le (by simp), Rust.nats, List.map_nil, Table.cut]
    split
    · rename_i c
      have c : place.val = b.val.length := by rw [c]; simp
      simp [c]
    · rename_i c
      have c : place.val ≠ b.val.length := fun z => c (UScalar.eq_of_val_eq (by simpa using z))
      have : ¬ b.val.length ≤ place.val := by omega
      simp [Rust.bytes, this]

theorem gave_eq (o) : votes.gave o = ok (core.option.Option.is_some o) := by
  unfold votes.gave
  cases o <;> simp [zeroize.Zeroizing.new]

theorem hashed_eq {p : votes.Prepared} {hh} (h : Hashes p hh) (row view j keys) :
    votes.Prepared.check_hashed p hh row view j keys = votes.Prepared.check p row view j keys := by
  unfold votes.Prepared.check_hashed votes.Prepared.check
  simp only [gave_eq, fun st rw view j b => (Refine.Seed.Proof.hashed.2 st hh rw view j b).1 h.2, h.1]

/-- The row of a view, for a half with or without a table. -/
theorem row_spec (h : Is s S) (view : U64) : votes.Side.row s view ⦃ o =>
    match o with
    | none => S.table view.val = none
    | some row => ∃ p A hh, s.reads = .Table p hh ∧ S.table view.val = some A ∧ Answers p.val A ∧ A.n = S.members ∧
      votes.Prepared.row p.val view = ok (some row) ∧
      (∀ j keys, votes.Prepared.check_hashed p.val hh.val row view j keys ⦃ b => b = A.check view.val j.val (Rust.bytes keys.val) ⦄) ∧
      ∀ voters fields, votes.Prepared.open p.val row view voters fields ⦃ r =>
        r.map toValue = A.opens view.val (Rust.nats voters.val) (Rust.owned fields.val) ⦄ ⦄ := by
  obtain ⟨-, -, -, -, h⟩ := h
  unfold votes.Side.row Side.table
  cases e : s.reads with
  | Nothing => simp only [e] at h; simp [h]
  | Unchecked => simp only [e] at h; simp [h]
  | Table p hh =>
    simp only [e] at h
    obtain ⟨A, h1, h2, h3, h4⟩ := h
    obtain ⟨o, eo, ho, hr⟩ := spec_imp_exists (h2.2.2.2.2.2 view)
    simp only [deref_arc, bind_tc_ok, eo, spec_ok, h1, ← ho]
    cases o with
    | none => simp
    | some row =>
      exact ⟨p, A, hh, rfl, by simp, h2, h3, eo, fun j keys => hashed_eq h4 .. ▸ (hr row rfl).1 j keys, (hr row rfl).2⟩

theorem checks_spec (h : Is s S) : votes.Side.checks s ⦃ b => b = true ↔ ¬S.Stored ⦄ := by
  obtain ⟨-, -, -, -, h⟩ := h
  unfold votes.Side.checks Side.Stored
  cases e : s.reads with
  | Nothing => simp only [e] at h; simp [h]
  | Unchecked => simp only [e] at h; simp [h]
  | Table p hh => simp only [e] at h; obtain ⟨A, h, -⟩ := h; simp [h]

theorem epoch_ne (h : Is s S) (epoch : U64) : (epoch != s.epoch) = true ↔ epoch.val ≠ S.epoch := by
  rw [h.1, bne_iff_ne]; exact ⟨fun c z => c (UScalar.eq_of_val_eq z), fun c z => c (z ▸ rfl)⟩

theorem sign_spec (w : Words64) (h : Is s S) (size : Usize) (voter own) (epoch view : U64) (ho : Owns s voter own) :
    votes.Side.sign s size voter epoch view ⦃ r => octets r = S.sign size.val own epoch.val view.val ⦄ := by
  unfold votes.Side.sign Side.sign
  split
  · rename_i c
    simp [octets, (epoch_ne h epoch).1 c]
  rename_i c
  rw [if_pos (not_not.1 fun z => c ((epoch_ne h epoch).2 z))]
  refine spec_bind (Pₘ := fun v => v.length < 2 ^ 32 ∧
    Rust.bytes v.val = ((S.table view.val).bind fun _ => own view.val).getD []) ?_ ?_
  · unfold votes.Side.keys
    refine spec_bind (row_spec h view) fun o hr => ?_
    cases o with
    | none => cases s.reads <;> simp [show S.table view.val = none from hr]
    | some row =>
      obtain ⟨p, A, hh, e, ht, -, -, er, -⟩ := hr
      rw [e, ht]
      cases voter with
      | none => simp [show own = fun _ => none from ho]
      | some vt =>
        simp only [deref_arc, bind_tc_ok]
        refine spec_bind (ho p hh e view row er) fun r ⟨h1, h2⟩ => ?_
        cases r with
        | none => simp [← h1, octets]
        | some k => simpa [← h1, octets] using h2 k rfl
  rintro v ⟨h1, h2⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [← h2, ← Rust.deref_val v]
  exact field_spec w _ _ _ (by simpa [Rust.deref_val] using h1)

/-- The party of a member's index. -/
theorem party_spec (signer : U32) (h : signer.val < 1024) :
    (UScalar.cast .U16 signer + 1#u16 : Result U16) ⦃ j => j.val = signer.val + 1 ⦄ := by
  have e : (UScalar.cast .U16 signer).val = signer.val := by scalar_tac
  step as ⟨j, hj⟩
  omega

theorem keys_slice {b : Slice U8} {len : ℕ} (h : (keysOf (Rust.bytes b.val) len).isSome) :
    8 + len ≤ b.val.length ∧ keysOf (Rust.bytes b.val) len = some (Rust.bytes (b.val.slice 8 (8 + len))) := by
  unfold keysOf at h ⊢
  split at h
  · rename_i c
    exact ⟨by simpa using c.1, by rw [if_pos c]; simp [List.slice, Rust.bytes_take, Rust.bytes_drop]⟩
  · cases h

theorem passes_spec (h : Is s S) (epoch view : U64) (signer : U32) (b : Slice U8) (hb : 8 ≤ b.length) :
    votes.Side.passes s epoch view signer b ⦃ r => r = true ↔ S.Passes epoch.val view.val signer.val (Rust.bytes b.val) ⦄ := by
  have big := Rust.usize_big
  unfold votes.Side.passes Side.Passes
  split
  · rename_i c
    simp [(epoch_ne h epoch).1 c]
  rename_i c
  have c : epoch.val = S.epoch := not_not.1 fun z => c ((epoch_ne h epoch).2 z)
  step as ⟨v, hv⟩
  split
  · rename_i d
    have d : viewOf (Rust.bytes b.val) ≠ view.val := by rw [← hv]; exact fun z => by simp [UScalar.eq_of_val_eq z] at d
    simp [d]
  rename_i d
  have d : viewOf (Rust.bytes b.val) = view.val := by rw [← hv]; simpa using d
  simp only [lift, bind_tc_ok]
  have e : (UScalar.cast .Usize signer).val = signer.val := by scalar_tac
  split
  · rename_i m
    have m : ¬ signer.val < S.members := by rw [h.2.1, ← e]; exact not_lt.2 m
    simp [m]
  rename_i m
  have m : signer.val < S.members := by rw [h.2.1, ← e]; exact not_le.1 m
  simp only [c, d, m, true_and]
  have bare : (do let x ← votes.Side.checks s; if x then votes.ends_at b 0#usize else ok false) ⦃ r =>
      r = true ↔ ¬S.Stored ∧ (keysOf (Rust.bytes b.val) 0).isSome ⦄ := by
    refine spec_bind (checks_spec h) fun x hx => ?_
    cases x
    · simp [← hx]
    · exact spec_mono (ends_at_spec b 0#usize hb) fun r hr => by simp [hr, ← hx]
  refine spec_bind (row_spec h view) fun o hr => ?_
  cases o with
  | none =>
    rw [show S.table view.val = none from hr]
    cases s.reads <;> exact bare
  | some row =>
    obtain ⟨p, A, hh, er, ht, hA, -, -, hc, -⟩ := hr
    rw [er, ht]
    refine spec_bind (party_spec signer (by have := h.2.2.2.1; omega)) fun j hj => ?_
    simp only [deref_arc, bind_tc_ok]
    refine spec_bind (len_spec hA j) fun len ⟨hl, _⟩ => ?_
    refine spec_bind (ends_at_spec b len hb) fun x hx => ?_
    rw [← hj, ← hl]
    cases x
    · have : keysOf (Rust.bytes b.val) len.val = none := by simpa using hx.symm
      simp [this]
    · obtain ⟨k1, k2⟩ := keys_slice hx.symm
      simp only [if_true]
      step as ⟨i, hi⟩
      step as ⟨t, ht⟩
      refine spec_mono (hc j t) fun r hr => ?_
      simp [k2, hr, ht, hi]

theorem is_empty_spec (c : votes.Certificate) : votes.Certificate.is_empty c ⦃ b => b = true ↔ toCert c = {} ⦄ := by
  obtain ⟨seed, tail, voters, fields⟩ := c
  have z : (∀ x ∈ Rust.bytes voters.val, x = 0) ↔ Rust.bytes voters.val = zeros 16 := by
    rw [zeros, List.eq_replicate_iff]; simp
  have n : ∀ l : List U8, Rust.bytes l = [] ↔ l = [] := fun l => by simp [Rust.bytes]
  unfold votes.Certificate.is_empty
  simp only [toCert, Cert.mk.injEq, n, bytes.bytes.Bytes.is_empty, bind_tc_ok, lift, ← z]
  cases seed with
  | some x => simp
  | none =>
    by_cases t : tail.val = []
    · simp only [core.option.Option.is_none, Option.isNone_none, if_true, t, List.isEmpty_nil]
      refine spec_bind (zero_spec _) fun x hx => ?_
      rw [Array.val_to_slice] at hx
      cases x <;> simp [← hx]
    · simp [t]

theorem set_of_eq (v : Array U8 16#usize) (n : Usize) : varve.setup.set_of (Array.to_slice v) 0#usize n ⦃ r =>
    r.map (Rust.nats ·.val) = if ∀ j ∈ parties (Rust.bytes v.val), j ≤ n.val then some (parties (Rust.bytes v.val)) else none ⦄ := by
  have := Refine.Seed.Proof.sets.2.2.2 (Array.to_slice v) 0#usize n (by simp)
  simpa [parties] using this

theorem verify_spec (h : Is s S) (epoch view : U64) (c : votes.Certificate) : votes.Side.verify s epoch view c ⦃ r =>
    r.map (·.map toValue) = S.verify epoch.val view.val (toCert c) ⦄ := by
  unfold votes.Side.verify Side.verify
  split
  · rename_i d
    simp [(epoch_ne h epoch).1 d]
  rename_i d
  rw [if_neg fun z => d ((epoch_ne h epoch).2 z)]
  have bare : (do
      let x ← votes.Side.checks s
      if x then do
        let y ← votes.Certificate.is_empty c
        if y then ok (some none) else ok none
      else ok (some none) : Result (Option (Option RValue))) ⦃ r =>
      r.map (·.map toValue) = if S.Stored ∨ toCert c = {} then some none else none ⦄ := by
    refine spec_bind (checks_spec h) fun x hx => ?_
    cases x
    · simp [show S.Stored by simpa using hx]
    · refine spec_bind (is_empty_spec c) fun y hy => ?_
      cases y <;> simp [← hy, hx.1 rfl]
  refine spec_bind (row_spec h view) fun o hr => ?_
  cases o with
  | none =>
    rw [show S.table view.val = none from hr]
    cases s.reads <;> exact bare
  | some row =>
    obtain ⟨p, A, hh, er, ht, hA, -, -, -, ho⟩ := hr
    rw [er, ht]
    simp only [deref_arc, bind_tc_ok, lift, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref]
    refine spec_bind (set_of_eq c.voters _) fun o1 h1 => ?_
    rw [← hA.1] at h1
    have cv : (toCert c).voters = Rust.bytes c.voters.val := rfl
    rw [cv]
    cases o1 with
    | none =>
      refine Rust.try_none rfl ?_
      split at h1
      · cases h1
      · simp [*]
    | some voters =>
      refine Rust.try_some ?_
      split at h1
      swap
      · cases h1
      rename_i all
      rw [if_pos all, ← Option.some.inj h1]
      refine spec_bind (cut_spec hA _ c.fields) fun o2 h2 => ?_
      rw [Rust.deref_val] at h2
      rw [show (toCert c).fields = Rust.bytes c.fields.val from rfl, ← h2]
      cases o2 with
      | none => exact Rust.try_none rfl (by simp)
      | some fields =>
        refine Rust.try_some ?_
        refine spec_bind (ho _ _) fun o3 h3 => ?_
        rw [Rust.deref_val, Rust.deref_val] at h3
        simp only [Option.map_some, Option.bind_some, ← h3]
        cases o3 with
        | none => exact Rust.try_none rfl (by simp)
        | some v =>
          refine Rust.try_some ?_
          obtain ⟨seed, tail⟩ := v
          obtain ⟨named, t, vs, fs⟩ := c
          cases named with
          | none => simp [toCert]
          | some named =>
            by_cases a : named.val = seed.val <;> by_cases b : t.val = tail.val <;>
              simp [toCert, toValue, Rust.array_eq, bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq, a, b,
                Aeneas.Std.Array.ext_iff (s0 := named)]

/-- The fields that are held, by party. -/
def byNumber (l : List (U16 × bytes.bytes.Bytes)) : List (ℕ × Bytes) := l.map fun x => (x.1.val, Rust.bytes x.2.val)
abbrev given (l : List (U32 × Option bytes.bytes.Bytes)) := l.map fun x => (x.1.val, x.2.map (Rust.bytes ·.val))
/-- What by_party keeps: rising parties of the committee, with fields that show a view. -/
def Holds (S : Side) (l : List (U16 × bytes.bytes.Bytes)) : Prop :=
  Rises l ∧ ∀ x ∈ l, 1 ≤ x.1.val ∧ x.1.val ≤ S.members ∧ 8 ≤ x.2.length

theorem by_party_spec (h : Is s S) (l : Slice (U32 × Option bytes.bytes.Bytes)) (hl : ∀ x ∈ l.val, ∀ b ∈ x.2, 8 ≤ b.length) :
    votes.by_party s.members l ⦃ r => match r with
      | .Ok m => S.byParty (given l.val) [] = .ok (byNumber m.items) ∧ Holds S m.items
      | .Err e => S.byParty (given l.val) [] = .error (toRefusal e) ⦄ := by
  unfold votes.by_party votes.by_party_loop
  simp only [BTreeMapKVGlobal.new, bind_tc_ok]
  refine Rust.span_loop Rust.stepsSize _ (fun i m => Holds S m.items ∧
    S.byParty (given (l.val.drop i)) (byNumber m.items) = S.byParty (given l.val) []) _ _ _ _
    ⟨⟨rises_nil, by simp⟩, rfl⟩ ?_ ?_
  · rintro i it it' m - hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [votes.by_party_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    rw [List.drop_eq_getElem_cons hi] at h2
    have hx := hl _ (List.getElem_mem hi)
    have ix : Slice.index_usize l i = ok l.val[i.val] := by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l i hi); exact e
    rw [ix]
    generalize l.val[i.val] = x at h2 hx
    obtain ⟨signer, o⟩ := x
    simp only [bind_tc_ok, uncurry_apply_pair]
    rw [← h2]
    cases o with
    | none => exact (spec_ok _).2 (.inr ⟨_, rfl, rfl⟩)
    | some b =>
      have e : (UScalar.cast .Usize signer).val = signer.val := by scalar_tac
      simp only [given, List.map_cons, Option.map_some, Side.byParty]
      split
      · rename_i c
        have c : S.members ≤ signer.val := by rw [h.2.1, ← e]; exact c
        exact (spec_ok _).2 (.inr ⟨_, rfl, by simp [c, toRefusal]⟩)
      rename_i c
      have c : ¬ S.members ≤ signer.val := by rw [h.2.1, ← e]; exact c
      rw [if_neg c]
      refine spec_bind (party_spec signer (by have := h.2.2.2.1; omega)) fun j hj => ?_
      simp only [bytes.bytes.Bytes.Insts.CoreCloneClone.clone, bind_tc_ok]
      have := h1.1
      step as ⟨old, m', ho, hm⟩
      have twice : old.isSome ↔ signer.val + 1 ∈ (byNumber m.items).map (·.1) := by
        rw [ho, look_isSome, ← hj]; simp [byNumber]
      by_cases d : old.isSome = true
      · erw [if_pos d]
        exact (spec_ok _).2 (.inr ⟨_, rfl, by simp only [if_pos (twice.1 d)]; rfl⟩)
      erw [if_neg d]
      rw [if_neg fun z => d (twice.2 z)]
      refine (spec_ok _).2 (.inl ⟨_, rfl, ⟨hm ▸ h1.1.put _ _, fun x hx' => ?_⟩, ?_⟩)
      · rcases mem_put.1 (hm ▸ hx') with rfl | ⟨z, -⟩
        exacts [⟨by dsimp only; omega, by dsimp only; omega, hx b rfl⟩, h1.2 x z]
      · congr 1
        simp [hm, byNumber, put, below, above, List.filter_map, Function.comp_def, hj]
  · rintro it it' m e ⟨h1, h2⟩
    simp only [votes.by_party_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [← h2]; simp [Side.byParty], h1⟩

theorem allSome_snoc {α : Type} (l : List (Option α)) (x : Option α) :
    (l ++ [x]).allSome = l.allSome.bind fun a => x.map (a ++ [·]) := by
  simp only [List.allSome, List.mapM_append]
  cases l.mapM id <;> cases x <;> simp

/-- The state of take after the entries done. -/
def Taken (A : Table) (count : ℕ) (done : List (U16 × bytes.bytes.Bytes))
    (x : alloc.vec.Vec U16 × alloc.vec.Vec (alloc.vec.Vec U8) × Bool) : Prop :=
  x.1.val = (done.take count).map (·.1) ∧ x.2.1.length = x.1.length ∧ (∀ k ∈ x.2.1.val, k.length ≤ 4144) ∧
    (((byNumber done).take count).map fun x => keysOf x.2 (A.len x.1)).allSome =
      if x.2.2 then some (Rust.owned x.2.1.val) else none

theorem take_spec (hA : Answers p A) (m : BTreeMap U16 bytes.bytes.Bytes Global) (count : Usize)
    (hm : ∀ x ∈ m.items, 8 ≤ x.2.length) : votes.Prepared.take p m count ⦃ r =>
      r.map (Rust.owned ·.2.val) = (((byNumber m.items).take count.val).map fun x => keysOf x.2 (A.len x.1)).allSome ∧
      ∀ x ∈ r, x.1.val = (m.items.take count.val).map (·.1) ∧ x.2.length = x.1.length ∧ ∀ k ∈ x.2.val, k.length ≤ 4144 ⦄ := by
  have big := Rust.usize_big
  unfold votes.Prepared.take votes.Prepared.take_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine spec_bind (Rust.yields_loop _ m.items (Taken A count.val) (Taken A count.val m.items) ?_ ?_ (yields_iter ⟨m.items⟩) [] _
    rfl (by simp [Taken, byNumber, Rust.owned, List.allSome])) ?_
  · rintro it it' ⟨v, f, b⟩ e h
    simp only [votes.Prepared.take_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro pre ⟨j, field⟩ rest it it' ⟨v, f, b⟩ all e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have h8 : 8 ≤ field.length := hm (j, field) (by simp [all])
    have lv : v.val.length = min count.val pre.length := by simp [h1]
    have lf : f.val.length = v.val.length := h2
    simp only [votes.Prepared.take_loop.body, e, bind_tc_ok, uncurry_apply_pair,
      bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref]
    split
    swap
    · rename_i c
      have c : count.val ≤ pre.length := by have : ¬ v.val.length < count.val := by simpa using c
                                            omega
      refine (spec_ok _).2 (.inl ⟨_, rfl, by rw [List.take_append_of_le_length c]; exact h1, h2, h3, ?_⟩)
      rw [byNumber, List.map_append, List.take_append_of_le_length (by simpa using c)]; exact h4
    rename_i c
    have c : pre.length < count.val := by have : v.val.length < count.val := by simpa using c
                                          omega
    have := count.hBounds
    have cm : count.val ≤ Usize.max := by scalar_tac
    have t1 : (pre ++ [(j, field)]).take count.val = pre ++ [(j, field)] := List.take_of_length_le (by simp; omega)
    have t2 : (byNumber (pre ++ [(j, field)])).take count.val = byNumber pre ++ [(j.val, Rust.bytes field.val)] := by
      rw [List.take_of_length_le (by simp [byNumber]; omega)]; simp [byNumber]
    rw [List.take_of_length_le c.le] at h1
    rw [List.take_of_length_le (by simpa [byNumber] using c.le)] at h4
    refine spec_bind (len_spec hA j) fun len ⟨hl, hl'⟩ => ?_
    refine spec_bind (Pₘ := fun x => x = (b && (keysOf (Rust.bytes field.val) len.val).isSome)) ?_ fun x hx => ?_
    · cases b
      · simp
      · exact spec_mono (ends_at_spec field len h8) fun r hr => by simp [hr]
    step as ⟨v', hv⟩
    split
    · rename_i d
      obtain ⟨rfl, d⟩ : b = true ∧ (keysOf (Rust.bytes field.val) len.val).isSome = true := by simpa [hx] using d
      obtain ⟨k1, k2⟩ := keys_slice d
      step as ⟨i, hi⟩
      step as ⟨t, ht⟩
      step as ⟨u, hu⟩
      step as ⟨f', hf⟩
      refine .inl ⟨_, rfl, by simp [t1, hv, h1], by simp [hv, hf, lf], fun k hk => ?_, ?_⟩
      · rcases List.mem_append.1 (hf ▸ hk) with z | z
        · exact h3 k z
        · obtain rfl : k = u := by simpa using z
          simp [hu, ht, hi, List.slice]; omega
      · rw [t2, List.map_append, List.map_singleton, allSome_snoc, h4, ← hl, k2]
        simp [hf, hu, ht, hi, Rust.owned]
    · rename_i d
      step as ⟨f', hf⟩
      refine .inl ⟨_, rfl, by simp [t1, hv, h1], by simp [hv, hf, lf], fun k hk => ?_, ?_⟩
      · rcases List.mem_append.1 (hf ▸ hk) with z | z
        · exact h3 k z
        · obtain rfl : k = alloc.vec.Vec.new U8 := by simpa using z
          simp
      · rw [t2, List.map_append, List.map_singleton, allSome_snoc, h4, ← hl]
        cases b
        · simp
        · have : keysOf (Rust.bytes field.val) len.val = none := by simpa [hx] using d
          simp [this]
  · rintro ⟨v, f, b⟩ ⟨h1, h2, h3, h4⟩
    cases b <;> simp_all

theorem joined_spec (w : Words64) (l : Slice (alloc.vec.Vec U8)) (hl : l.length ≤ 1024) (hk : ∀ k ∈ l.val, k.length ≤ 4144) :
    votes.joined l ⦃ r => Rust.bytes r.val = (Rust.owned l.val).flatten ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold votes.joined votes.joined_loop
  refine Rust.index_loop _ (fun i x => x.val.length ≤ 4144 * i ∧ Rust.bytes x.val = (Rust.owned (l.val.take i)).flatten)
    _ _ _ _ (by simp) (by simp [Rust.owned]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    have hl : l.val.length ≤ 1024 := hl
    simp only [votes.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have : v.val.length ≤ 4144 := hk v (hv ▸ List.getElem_mem hi)
    refine spec_bind (Rust.extend_spec _ _ (by rw [Rust.deref_val]; omega)) fun y hy => ?_
    rw [Rust.deref_val] at hy
    refine (spec_ok _).2 ⟨_, rfl, by simp [hy]; omega, ?_⟩
    rw [List.take_add_one, hy, Rust.bytes_append, h2]
    simp only [Rust.owned, List.map_append, List.flatten_append]
    simp [hi, hv]
  · rintro it it' x e ⟨-, h⟩
    simpa [votes.joined_loop.body, e] using h

theorem quorum_spec (n : Usize) (h : 1 ≤ n.val) : chain_fields.chain_core.committee.quorum n ⦃ q => q.val = quorum n.val ⦄ := by
  unfold chain_fields.chain_core.committee.quorum chain_fields.chain_core.committee.faults quorum faults
  simp only [bind_assoc]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hb : b.val = a.val / 3 := hb
  have : b.val ≤ n.val := by omega
  step as ⟨c, hc⟩
  omega

theorem of_nats (l : List U8) : (Rust.nats l).map (Fin.ofNat 256) = Rust.bytes l := by
  rw [Rust.nats, List.map_map]
  exact List.map_congr_left fun x _ => Fin.ext (Nat.mod_eq_of_lt x.hBounds)

theorem length_le {l : List (U16 × bytes.bytes.Bytes)} (h : Holds S l) : l.length ≤ S.members := by
  have : (l.map (·.1.val)).toFinset ⊆ Finset.Icc 1 S.members := fun j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact Finset.mem_Icc.2 ⟨(h.2 x hx).1, (h.2 x hx).2.1⟩
  have c := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup (l := l.map (·.1.val)) h.1.nodup] at c
  simpa using c

theorem assemble_spec (w : Words64) (h : Is s S) (l : Slice (U32 × Option bytes.bytes.Bytes))
    (hl : ∀ x ∈ l.val, ∀ b ∈ x.2, 8 ≤ b.length) : votes.Side.assemble s l ⦃ r =>
    (match r with | .Ok x => .ok (toCert x.1, x.2.val) | .Err e => .error (toRefusal e)) = S.assemble (given l.val) ⦄ := by
  have big := Rust.usize_big
  have h1024 := h.2.2.2.1
  unfold votes.Side.assemble Side.assemble
  refine spec_bind (by_party_spec h l hl) fun r hr => ?_
  cases r with
  | Err e =>
    rw [show S.byParty (given l.val) [] = _ from hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Except.bind]
  | Ok m =>
    obtain ⟨e, hm⟩ := hr
    have len := length_le hm
    rw [e]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Except.bind, lift,
      bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref]
    refine spec_bind (quorum_spec _ (h.2.1 ▸ h.2.2.1)) fun q hq => ?_
    rw [← h.2.1] at hq
    have qle : q.val ≤ 1024 := by rw [hq]; unfold quorum; omega
    step as ⟨i, hi⟩
    have lb : (byNumber m.items).length = i.val := by simp [byNumber, hi]
    rw [← hq, lb]
    split
    · rename_i c
      rw [if_pos (show i.val < q.val from c)]
      step as ⟨k, hk⟩
      have e1 : (UScalar.cast .U32 q).val = q.val := by scalar_tac
      have e2 : (UScalar.cast .U32 k).val = i.val := by scalar_tac
      simp [toRefusal, e1, e2]
    rename_i c
    rw [if_neg (show ¬ i.val < q.val from c)]
    simp only [BTreeMap.first_key_value, bind_tc_ok]
    cases hf : m.items with
    | nil => simp [byNumber, toRefusal]
    | cons x rest =>
      obtain ⟨j, first⟩ := x
      have h8 := (hm.2 (j, first) (by simp [hf])).2.2
      have hd : (byNumber ((j, first) :: rest)).head? = some (j.val, Rust.bytes first.val) := rfl
      simp only [List.head?_cons, uncurry_apply_pair, hd]
      rw [← hf]
      refine spec_bind (view_of_spec first h8) fun view hv => ?_
      rw [← hv]
      have bare : (do
          let x ← votes.Side.checks s
          if x then do
            let c ← votes.Certificate.empty
            ok (core.result.Result.Ok (c, view))
          else ok (core.result.Result.Err votes.Refusal.Failed)) ⦃ r =>
          (match r with | .Ok x => .ok (toCert x.1, x.2.val) | .Err e => .error (toRefusal e)) =
            (if S.Stored then .error .failed else .ok ({}, view.val) : Except Refusal (Cert × ℕ)) ⦄ := by
        refine spec_bind (checks_spec h) fun x hx => ?_
        cases x
        · simp [show S.Stored by simpa using hx, toRefusal]
        · simp [hx.1 rfl, votes.Certificate.empty, bytes.bytes.Bytes.new, toCert, zeros, Rust.bytes, Rust.byte]
      refine spec_bind (row_spec h view) fun o hr => ?_
      cases o with
      | none =>
        rw [show S.table view.val = none from hr]
        cases s.reads <;> exact bare
      | some row =>
        obtain ⟨p, A, hh, er, ht, hA, hn, -, -, ho⟩ := hr
        rw [er, ht]
        simp only [deref_arc, bind_tc_ok]
        refine spec_bind (take_spec hA m q fun x hx => (hm.2 x hx).2.2) fun o2 ⟨h2, h3⟩ => ?_
        rw [← h2]
        cases o2 with
        | none => simp [toRefusal]
        | some y =>
          obtain ⟨voters, fields⟩ := y
          obtain ⟨v1, v2, v3⟩ := h3 _ rfl
          dsimp only at v1 v2 v3
          have vs : Rust.nats voters.val = ((byNumber m.items).take q.val).map (·.1) := by
            simp [v1, byNumber, Rust.nats, List.map_take, Function.comp_def]
          simp only [uncurry_apply_pair, Option.map_some, Option.bind_some, ← vs]
          refine spec_bind (ho _ _) fun o3 h3 => ?_
          rw [Rust.deref_val, Rust.deref_val] at h3
          rw [← h3]
          cases o3 with
          | none => simp [toRefusal]
          | some v =>
            obtain ⟨seed, tail⟩ := v
            simp only [uncurry_apply_pair]
            refine spec_bind (Refine.Seed.Proof.sets.2.2.1 _ fun j hj => ?_) fun set hs => ?_
            · rw [Rust.deref_val, v1] at hj
              obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
              have := hm.2 x (List.mem_of_mem_take hx)
              have := hA.2.1
              omega
            refine spec_bind (joined_spec w _ ?_ ?_) fun all ha => ?_
            · have : fields.val.length = voters.val.length := v2
              simp [Rust.deref_val, this, v1]; omega
            · simpa [Rust.deref_val] using v3
            rw [Rust.deref_val] at hs ha
            have : Rust.bytes set.val = bitmap (Rust.nats voters.val) := by
              rw [bitmap, ← hs, of_nats]
            step as ⟨f, hf⟩
            simp [toCert, toValue, this, hf, ha]

theorem sides (w : Words64) : Sides := fun _ _ h =>
  ⟨fun size voter own epoch view ho => sign_spec w h size voter own epoch view ho, passes_spec h, verify_spec h,
    assemble_spec w h⟩

theorem admits : Starts := by
  refine fun p => ⟨fun members helpers => ?_, fun A j vt own hA row hf => ?_⟩
  · unfold votes.Prepared.serves
    by_cases a : p.setup.val.n = members <;> by_cases b : p.setup.val.f.val < helpers.val <;>
      simp [a, b, alloc.vec.Vec.is_empty]
  · unfold votes.Prepared.fits
    obtain ⟨o, eo, -, hr⟩ := spec_imp_exists (hA.2.2.2.2.2 1#u64)
    obtain rfl : o = some 0#usize := by simpa [row] using eo.symm
    refine spec_bind hf fun r h => ?_
    cases r with
    | none => simp [← h, octets]
    | some k =>
      simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      refine spec_mono ((hr _ rfl).1 j _) fun b hb => ?_
      simp [← h, octets, hb, Rust.deref_val]

end Refine.ChainFields
