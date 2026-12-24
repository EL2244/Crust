import Refine.Pingo.Proof.Keys.Base
/-! # Descriptions and certificates -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace Kg
theorem bget {T : Type} [Inhabited T] (l : List T) (i : ℕ) (h : i < l.length) : l[i]! = l[i] := getElem!_pos ..
theorem vec_full (v : alloc.vec.Vec U8) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok (alloc.vec.Vec.deref v) := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref, Slice.eq_iff]; rfl
theorem shared_ne (a b : Slice U8) : core.cmp.impls.PartialEqShared.ne
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, slice_eq]
theorem same_list (a b : List U8) : core.cmp.sameList core.cmp.PartialEqU8 a b = ok (decide (bytes a = bytes b)) := by
  unfold core.cmp.sameList
  split
  · rw [core.cmp.listEq_lawful _ (fun x y => by simp)]; simp
  · rename_i h; have : a ≠ b := fun e => h (by rw [e]); simp [this]
theorem cut_slice (l : List U8) (n j a b : ℕ) (ha : a = n * j) (hb : b = n * j + n) : bytes (l.slice a b) = slice (bytes l) n j := by
  simp [List.slice, slice, bytes_take, bytes_drop, ha, hb]

/-- Eight bytes written at the place of word i. -/
theorem put_word {N : Usize} (out : Std.Array U8 N) (i a b : Usize) (ha : a.val = 8 * i.val) (hb : b.val = 8 * i.val + 8) (hN : b.val ≤ N.val)
    (w : Std.Array U8 8#usize) {γ} (k : Std.Array U8 N → γ) (l : Bytes) (h : (bytes out.val).take (8 * i.val) = l) (Q : γ → Prop)
    (hq : ∀ o, (bytes o.val).take (8 * (i.val + 1)) = l ++ bytes w.val → Q (k o)) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) out ⟨a, b⟩ = ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s w.to_slice ⦃ s2 => Q (k (back s2)) ⦄ := by
  have : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) out ⟨a, b⟩ ⦃ s back =>
      s.length = 8 ∧ ∀ s', s'.length = 8 → (back s').val = out.val.take a.val ++ s'.val ++ out.val.drop b.val ⦄ := by
    step as ⟨s, back, h1, h2, h3⟩
    refine ⟨by omega, fun s' e => ?_⟩
    have : s'.val.length = 8 := e
    have ln : out.val.length = N.val := by simp
    rw [h3, List.setSlice!]; simp only [this, ln]
    rw [min_eq_left (by omega), List.take_of_length_le this.le, ha, hb]
  obtain ⟨⟨s, back⟩, e, h1, h2⟩ := spec_imp_exists this
  refine ⟨s, back, e, ?_⟩
  step as ⟨s2, e2⟩
  refine hq _ ?_
  rw [h2 _ (by simp [e2]), e2, bytes_append, bytes_append, List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega),
    bytes_take, ha, h]; simp
theorem u64_le (x : U64) : bytes (core.num.U64.to_le_bytes x).val = le 8 x.val := by
  simpa [core.num.U64.to_le_bytes] using toLE_bytes 8 x.bv
theorem words_done {N : Usize} (o : Std.Array U8 N) (n : ℕ) (h : N.val = 8 * n) : (bytes o.val).take (8 * n) = bytes o.val :=
  List.take_of_length_le (by simp [h])
theorem take_flat (l : List ℕ) (i : ℕ) (h : i < l.length) : (l.take (i + 1)).flatMap (le 8) = (l.take i).flatMap (le 8) ++ le 8 l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.flatMap_append]; simp
theorem ramp_bytes (g : ramp.Ramp) : ramp.Ramp.bytes g ⦃ r => bytes r.val = (nats g.numbers.val).flatMap (le 8) ⦄ := by
  unfold ramp.Ramp.bytes ramp.Ramp.bytes_loop
  refine index_loop _ (fun k (o : Std.Array U8 88#usize) => (bytes o.val).take (8 * k) = ((nats g.numbers.val).take k).flatMap (le 8)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e q
    have hi : i.val < 11 := hi
    simp only [ramp.Ramp.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    obtain ⟨s, back, e1, e2⟩ := put_word o i a c ha (by omega) (by simp; omega) (core.num.U64.to_le_bytes (g.numbers.val[i.val]'(by simpa using hi))) id _ q
      (fun o => (bytes o.val).take (8 * (i.val + 1)) = ((nats g.numbers.val).take (i.val + 1)).flatMap (le 8))
      fun o h => by rw [id, h, take_flat _ _ (by simpa [nats]), u64_le]; simp [nats]
    simp only [e1, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    rw [hx]
    step with e2 as ⟨s2, h2⟩
    exact ⟨_, rfl, h2⟩
  · rintro it it' o e q
    simp only [ramp.Ramp.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [← words_done o 11 rfl]; exact q.trans (by rw [List.take_of_length_le (by simp [nats])])
theorem row_loop (all : Std.Array I64 9#usize) (l : List ℕ) (h : ints all.val = l.map (↑)) (o) :
    params.Row.bytes_loop ⟨0#usize, 9#usize⟩ all o ⦃ r => bytes r.val = l.flatMap (le 8) ⦄ := by
  have len : l.length = 9 := by simpa [ints] using (congrArg List.length h).symm
  unfold params.Row.bytes_loop
  refine index_loop _ (fun k (o : Std.Array U8 72#usize) => (bytes o.val).take (8 * k) = (l.take k).flatMap (le 8)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e q
    have hi : i.val < 9 := hi
    simp only [params.Row.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have v : (all.val[i.val]'(by simpa using hi)).val = (l[i.val] : ℤ) := by
      have := List.getElem_of_eq h (i := i.val) (by simpa [ints] using hi); simpa [ints] using this
    obtain ⟨s, back, e1, e2⟩ := put_word o i a c ha (by omega) (by simp; omega) (pingo.core.num.I64.to_le_bytes (all.val[i.val]'(by simpa using hi))) id _ q
      (fun o => (bytes o.val).take (8 * (i.val + 1)) = (l.take (i.val + 1)).flatMap (le 8))
      fun o h => by
        rw [id, h, take_flat _ _ (by omega), pingo.core.num.I64.to_le_bytes, u64_le, IScalar.hcast_val_eq, v, ← Nm.le_mod 8 l[i.val]]
        congr 2
    simp only [e1, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    rw [hx]
    step with e2 as ⟨s2, h2⟩
    exact ⟨_, rfl, h2⟩
  · rintro it it' o e q
    simp only [params.Row.bytes_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [← words_done o 9 rfl]; exact q.trans (by rw [List.take_of_length_le (by simp [len])])

/-- x is the row ρ of the list. -/
def Listed (x : params.Row) (ρ : Row) : Prop := x ∈ params.ROWS.val ∧ x.b.val = ρ.B4 ∧ x.level.val = ρ.level2 ∧
  ∃ d, params.derive x = ok d ∧ d.row = x ∧ OnRow d ρ
theorem listed_at (a : ℕ) (h : a < 10) : ∃ (h1 : a < params.ROWS.val.length) (h2 : a < (Coin.rows.take 10).length), Listed params.ROWS.val[a] (Coin.rows.take 10)[a] := by
  have h1 : a < params.ROWS.val.length := by simpa using h
  have h2 : a < (Coin.rows.take 10).length := derives.1.length_eq ▸ h1
  obtain ⟨d, e, q⟩ := spec_imp_exists (List.forall₂_iff_get.1 derives.1 |>.2 a h1 h2)
  have := List.getElem_of_eq derives.2.2 (i := a) (by simpa using h)
  simp only [List.getElem_map, Prod.mk.injEq] at this
  exact ⟨h1, h2, List.getElem_mem _, this.1, this.2, d, e, q⟩
theorem head_length (ρ : Row) : (head ρ).length = 161 := by simp [head, le_length, List.range_succ]
theorem describe_spec {x ρ} (h : Listed x ρ) : keygen.describe x (Std.Array.empty _).to_slice ⦃ r => ∃ v, r = .Ok v ∧ bytes v.val = head ρ ⦄ := by
  obtain ⟨-, hb, hl, d, -, rfl, h⟩ := h
  obtain ⟨g, hg⟩ := ramp_exists h
  have f := row_facts h
  have nE : ∀ r ∈ Coin.rows.take 10, r.nE < 64 := by decide
  have nE := nE _ h.2
  have wh : keygen.whole (Std.Array.empty (alloc.vec.Vec U8)).to_slice ⦃ o => o = true ⦄ := by
    unfold keygen.whole keygen.whole_loop
    refine index_loop _ (fun _ o => o = true) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi) ?_
    rintro it it' o e rfl
    simp [keygen.whole_loop.body, e]
  unfold keygen.describe
  refine spec_bind wh ?_
  rintro _ rfl
  simp only [lift, bind_tc_ok, hg, core.option.Option.ok_or, branch_ok, if_true, keys_eq, head_eq, Mem.space_eq]
  have rb : params.Row.bytes d.row ⦃ r => bytes r.val = [ρ.T, ρ.N, ρ.f, ρ.active, ρ.dev1, ρ.dev2, ρ.B4, ρ.level2, ρ.nE].flatMap (le 8) ⦄ := by
    unfold params.Row.bytes
    simp only [lift, bind_tc_ok]
    refine row_loop _ _ ?_ _
    have c (u : Usize) (hu : u.val < 64) : (UScalar.hcast .I64 u).val = u.val := by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    simp [ints, c _ (h.1.T ▸ (by omega : ρ.T < 64)), c _ (h.1.N ▸ (by omega : ρ.N < 64)), c _ (h.1.f ▸ (by omega : ρ.f < 64)),
      c _ (h.1.active ▸ (by omega : ρ.active < 64)), c _ (h.1.nE ▸ nE), h.1.T, h.1.N, h.1.f, h.1.active, h.1.nE, h.1.dev1, h.1.dev2, hb, hl]
  step as ⟨n1, _⟩
  step as ⟨n2, _⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun u hu => ?_
  replace hu : u.val = [keygen.VERSION] := by simpa [alloc.vec.Vec.with_capacity] using hu
  have big := @usize_big
  step with rb as ⟨a, ha⟩
  refine spec_bind (extend_spec _ _ (by simp [hu]; omega)) fun v hv => ?_
  step with ramp_bytes g as ⟨c, hc⟩
  refine spec_bind (extend_spec _ _ (by simp [hv, hu]; omega)) fun w hw => ?_
  have lp : keygen.describe_loop ⟨0#usize, (Std.Array.empty (alloc.vec.Vec U8)).to_slice.len⟩ (Std.Array.empty _).to_slice w ⦃ o => o = w ⦄ := by
    unfold keygen.describe_loop
    refine index_loop _ (fun _ o => o = w) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi) ?_
    rintro it it' o e rfl
    simp [keygen.describe_loop.body, e]
  step with lp as ⟨o, eo⟩
  subst eo
  refine ⟨_, rfl, ?_⟩
  rw [hw, hv, hu, bytes_append, bytes_append, to_slice_val, to_slice_val, ha, hc, numbers_eq h hg, head]
  simp [keygen.VERSION, bytes]; rfl
def Names (desc : Bytes) (ρ : Row) : Prop := desc.length = 161 + 4160 * ρ.N ∧ desc.take 161 = head ρ
theorem names_spec {x ρ} (h : Listed x ρ) (desc : Slice U8) : keygen.Setup.names desc x ⦃ r => r = .Ok (decide (Names (bytes desc.val) ρ)) ⦄ := by
  have n : x.n.val = ρ.N ∧ ρ.N ≤ 25 := by obtain ⟨-, -, -, d, -, rfl, h⟩ := h; exact ⟨h.1.N, (row_facts h).2.2.2.2⟩
  unfold keygen.Setup.names
  simp only [lift, bind_tc_ok]
  refine spec_bind (describe_spec h) ?_
  rintro _ ⟨v, rfl, hv⟩
  simp only [branch_ok, bind_tc_ok, keys_eq, head_eq, vec_full, slice_eq]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  split
  · rename_i c
    have c : desc.val.length = 161 + 4160 * ρ.N := by have := congrArg UScalar.val c; simp at this; omega
    step as ⟨s, hs, _⟩
    simp [Names, c, ← hv, hs, ← bytes_take, deref_val]
  · rename_i c
    have c : desc.val.length ≠ 161 + 4160 * ρ.N := fun e => c (by scalar_tac)
    simp [Names, c]
theorem head_inj : ∀ r ∈ Coin.rows.take 10, ∀ r' ∈ Coin.rows.take 10, head r = head r' → r = r' := by decide +kernel
theorem row_spec (desc : Slice U8) : keygen.Setup.impl.row desc ⦃ r => ∃ o, r = .Ok o ∧
    match o, (Coin.rows.take 10).find? fun ρ => Names (bytes desc.val) ρ with
    | some x, some ρ => Listed x ρ | none, none => True | _, _ => False ⦄ := by
  unfold keygen.Setup.impl.row keygen.Setup.impl.row_loop
  simp only [lift, bind_tc_ok]
  refine span_loop stepsSize _ (fun k (o : Option params.Row) => match o with
    | some x => ∃ ρ ∈ Coin.rows.take 10, Listed x ρ ∧ Names (bytes desc.val) ρ
    | none => ∀ a < k, ∀ ρ ∈ (Coin.rows.take 10)[a]?, ¬ Names (bytes desc.val) ρ) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' o - hi e q
    obtain ⟨h1, h2, li⟩ := listed_at i.val (by simpa using hi)
    simp only [keygen.Setup.impl.row_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, ex⟩
    subst ex
    step with names_spec li desc as ⟨r, er⟩
    subst er
    simp only [branch_ok, bind_tc_ok]
    split
    · rename_i c
      step as ⟨x, ex⟩
      subst ex
      exact .inl ⟨_, rfl, _, List.getElem_mem _, li, by simpa using c⟩
    · rename_i c
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      cases o with
      | some x => exact q
      | none =>
        intro a ha ρ hρ
        rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
        · exact q a ha ρ hρ
        · rw [List.getElem?_eq_getElem h2] at hρ; cases hρ; simpa using c
  · rintro it it' o e q
    simp only [keygen.Setup.impl.row_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, o, rfl, ?_⟩
    cases o with
    | some x =>
      obtain ⟨ρ, m, li, n⟩ := q
      rcases f : (Coin.rows.take 10).find? fun ρ => Names (bytes desc.val) ρ with _ | ρ'
      · exact List.find?_eq_none.1 f ρ m (by simpa using n)
      · have n' : Names (bytes desc.val) ρ' := by simpa using List.find?_some f
        rwa [← head_inj ρ m ρ' (List.mem_of_find?_eq_some f) (n.2.symm.trans n'.2)]
    | none =>
      have : (Coin.rows.take 10).find? (fun ρ => Names (bytes desc.val) ρ) = none := List.find?_eq_none.2 fun ρ m => ?_
      · rw [this]; trivial
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem m
      simpa using q a (by simpa [show (Coin.rows.take 10).length = 10 from rfl] using ha) _ (List.getElem?_eq_getElem ha)

/-- s was read from the description desc on the row ρ. -/
structure IsSetup (s : keygen.Setup) (ρ : Row) (desc : Bytes) : Prop where
  row : Listed s.row ρ
  ramp : ramp.Ramp.new s.row = ok (some s.ramp)
  did : bytes s.did.val = didOf desc
  keys : bytes s.keys.val = desc.drop 161 ∧ s.keys.val.length = 4160 * ρ.N
theorem Listed.n {x ρ} (h : Listed x ρ) : x.n.val = ρ.N ∧ ρ.N ≤ 25 := by obtain ⟨-, -, -, d, -, rfl, h⟩ := h; exact ⟨h.1.N, (row_facts h).2.2.2.2⟩
section
variable {s ρ desc} (h : IsSetup s ρ desc) (j : Usize) (hj : j.val < ρ.N)
include h hj
theorem kem_spec : keygen.Setup.kem s j ⦃ r => bytes r.val = kemOf desc j.val ⦄ := by
  have := h.row.n; have := h.keys.2
  have : 4160 * (j.val + 1) ≤ 4160 * ρ.N := Nat.mul_le_mul_left _ hj
  unfold keygen.Setup.kem ext.IDENTITY
  simp only [keys_eq, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  step as ⟨r, hr, _⟩
  rw [hr, kemOf, slice, ← h.keys.1, List.slice, bytes_take, bytes_drop, List.drop_take, List.drop_drop, show e.val - b.val = 4160 - 2592 by omega, hb, ha]
theorem identity_spec : keygen.Setup.identity s j ⦃ r => bytes r.val = identityOf desc j.val ⦄ := by
  have := h.row.n; have := h.keys.2
  have : 4160 * (j.val + 1) ≤ 4160 * ρ.N := Nat.mul_le_mul_left _ hj
  unfold keygen.Setup.identity ext.IDENTITY
  simp only [keys_eq, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr, _⟩
  rw [hr, identityOf, slice, ← h.keys.1, List.slice, bytes_take, bytes_drop, List.take_take, show c.val - a.val = min 2592 4160 by omega, ha]
variable [Keys] {C : Crypto} (hC : Obeys C)
include hC
theorem fine_spec : keygen.Setup.fine s j ⦃ r => (r = true ↔ C.valid (kemOf desc j.val) ∧
    ∀ l < j.val, kemOf desc j.val ≠ kemOf desc l ∧ identityOf desc j.val ≠ identityOf desc l) ⦄ := by
  unfold keygen.Setup.fine keygen.Setup.fine_loop
  step with kem_spec h j hj as ⟨k, hk⟩
  rw [hC.valid, hk, bind_tc_ok]
  refine index_loop _ (fun n (b : Bool) => b = true ↔ C.valid (kemOf desc j.val) ∧
    ∀ l < n, kemOf desc j.val ≠ kemOf desc l ∧ identityOf desc j.val ≠ identityOf desc l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' b hl e q
    simp only [keygen.Setup.fine_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have : keygen.Setup.apart s j l ⦃ r => (r = true ↔ kemOf desc j.val ≠ kemOf desc l.val ∧ identityOf desc j.val ≠ identityOf desc l.val) ⦄ := by
      unfold keygen.Setup.apart
      step with kem_spec h j hj as ⟨u, hu⟩
      step with kem_spec h l (by omega) as ⟨v, hv⟩
      rw [shared_ne, bind_tc_ok, hu, hv]
      split
      · step with identity_spec h j hj as ⟨x, hx⟩
        step with identity_spec h l (by omega) as ⟨y, hy⟩
        rw [shared_ne, hx, hy]; simp_all
      · simp_all
    step with this as ⟨r, hr⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, q, hr, Nat.forall_lt_succ_right, and_assoc]⟩
  · rintro it it' b e q
    simpa only [keygen.Setup.fine_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left'] using q
theorem certifier_spec (kid : Digest) (sig : Slice U8) : keygen.Setup.certifier s kid j sig ⦃ r =>
    r = C.verify (identityOf desc j.val) context (bytes kid.val ++ two j.val) (bytes sig.val) ⦄ := by
  unfold keygen.Setup.certifier
  step with identity_spec h j hj as ⟨x, hx⟩
  step with certifies_spec kid j as ⟨v, hv⟩
  rw [hC.verify, hx, deref_val, hv, show bytes keygen.CONTEXT.val = context by unfold keygen.CONTEXT; decide +kernel]; simp
end
variable [Keys] {C : Crypto} (hC : Obeys C)
include hC
theorem read_does (desc : Slice U8) : Doing (fun s ρ => IsSetup s ρ (bytes desc.val) ∧ s.seeds.val = []) (keygen.Setup.read desc) (setup C (bytes desc.val)) := by
  intro m
  unfold keygen.Setup.read
  refine Runs.step (spec_mono (row_spec desc) ?_)
  rintro _ ⟨o, rfl, q⟩
  have fe : (fun ρ : Row => decide ((bytes desc.val).length = 161 + 4160 * ρ.N ∧ (bytes desc.val).take 161 = head ρ)) =
    fun ρ => decide (Names (bytes desc.val) ρ) := funext fun _ => by simp only [Names]; congr
  simp only [setup, run_bind, run_orElse, fe, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  rcases f : (Coin.rows.take 10).find? fun ρ => Names (bytes desc.val) ρ with _ | ρ <;> rcases o with _ | x <;> rw [f] at q <;>
    first | exact q.elim | skip
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  have n : Names (bytes desc.val) ρ := by simpa using List.find?_some f
  obtain ⟨g, hg⟩ : ∃ g, ramp.Ramp.new x = ok (some g) := by obtain ⟨-, -, -, d, -, rfl, h⟩ := q; exact ramp_exists h
  have ln : desc.val.length = 161 + 4160 * ρ.N := by simpa using n.1
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, hg, head_eq, Option.elim, run_need, run_pure, Option.bind_some]
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  simp only [Mem.copy_eq, bind_assoc, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨keys, hk⟩
  have dg : keygen.digest desc ⦃ r => bytes r.val = didOf (bytes desc.val) ⦄ := by
    unfold keygen.digest
    simp only [lift, bind_tc_ok]
    refine spec_bind (hash_spec "pingo/key-description" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
    simpa [didOf] using digest64_spec hy
  refine Runs.step ?_; step with dg as ⟨a, ha⟩
  have st : IsSetup ⟨x, g, a, keys, .new _⟩ ρ (bytes desc.val) := ⟨q, hg, ha, by rw [hk, ht, bytes_drop], by rw [hk, ht]; simp [ln]⟩
  have : keygen.Setup.read_loop ⟨0#usize, x.n⟩ x.t x.n x.f x.active x.dev1 x.dev2 x.b x.level x.chain g a keys (.new _) ⦃ r =>
      r = if ∀ j < ρ.N, C.valid (kemOf (bytes desc.val) j) ∧ ∀ l < j, kemOf (bytes desc.val) j ≠ kemOf (bytes desc.val) l ∧
        identityOf (bytes desc.val) j ≠ identityOf (bytes desc.val) l then .Ok ⟨x, g, a, keys, .new _⟩ else .Err .Refused ⦄ := by
    unfold keygen.Setup.read_loop
    refine span_scan stepsSize _ (fun n => ∀ j < n, C.valid (kemOf (bytes desc.val) j) ∧ ∀ l < j, kemOf (bytes desc.val) j ≠ kemOf (bytes desc.val) l ∧
        identityOf (bytes desc.val) j ≠ identityOf (bytes desc.val) l) _ _ _ (by simp) ?_ ?_
    · rintro j it it' - hj e p
      rw [q.n.1] at hj
      simp only [keygen.Setup.read_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with fine_spec st j hj hC as ⟨b, hb⟩
      by_cases q : b = true
      · rw [if_pos q]; exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, hb.1 q⟩⟩)
      · rw [if_neg q]; exact (spec_ok _).2 (.inr (by rw [if_neg fun c => q (hb.2 (c _ hj))]))
    · rintro it it' e p
      simp only [keygen.Setup.read_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [if_pos (by simpa [q.n.1] using p)]⟩
  obtain ⟨r, e, rfl⟩ := spec_imp_exists this
  rw [e]
  split
  · exact Runs.ok (by exact And.intro st (And.intro rfl rfl))
  · exact Runs.ok rfl
theorem certified_spec {s ρ desc} (h : IsSetup s ρ desc) (kid : Digest) (cert : Slice U8) : keygen.Setup.certified s kid cert ⦃ r =>
    r = if cert.val.length = 4627 * ρ.N then if ∀ j < ρ.N, C.verify (identityOf desc j) context (bytes kid.val ++ two j) (slice (bytes cert.val) 4627 j)
      then .Ok () else .Err .Test else .Err .Malformed ⦄ := by
  have := h.row.n
  unfold keygen.Setup.certified ext.SIGNATURE
  step as ⟨a, ha⟩
  split
  · rename_i c; rw [if_neg fun e => by simp at c; exact c (by scalar_tac)]; simp
  rename_i c
  have c : cert.val.length = 4627 * ρ.N := by simp at c; rw [c, ha, this.1]
  rw [if_pos c]
  unfold keygen.Setup.certified_loop
  refine span_scan stepsSize _ (fun n => ∀ j < n, C.verify (identityOf desc j) context (bytes kid.val ++ two j) (slice (bytes cert.val) 4627 j)) _ _ _ (by simp) ?_ ?_
  · rintro j it it' - hj e p
    rw [this.1] at hj
    have : 4627 * (j.val + 1) ≤ 4627 * ρ.N := Nat.mul_le_mul_left _ hj
    simp only [keygen.Setup.certified_loop.body, e, bind_tc_ok, uncurry_apply_pair, ext.SIGNATURE]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨t, ht, _⟩
    step with certifier_spec h j hj hC kid t as ⟨b, hb⟩
    rw [ht, cut_slice _ 4627 j.val _ _ (by simpa using hu) (by omega)] at hb
    by_cases q : b = true
    · rw [if_pos q]; exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, hb ▸ q⟩⟩)
    · rw [if_neg q]; exact (spec_ok _).2 (.inr (by rw [if_neg fun c => q (hb ▸ c _ hj)]))
  · rintro it it' e p
    simp only [keygen.Setup.certified_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [if_pos (by simpa [this.1] using p)]⟩

end Kg

end Refine.Pingo
