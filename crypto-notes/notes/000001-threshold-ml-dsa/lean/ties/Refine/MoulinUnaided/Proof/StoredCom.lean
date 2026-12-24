import Refine.MoulinUnaided.Statement.Sessions
import Refine.MoulinUnaided.Proof.SignStart
import Refine.MoulinUnaided.Proof.Ring.Patch
/-! # src/committee.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
open Ring (get_of)
theorem either {β : Type} {c : Prop} [Decidable c] {a b : Result β} {post} (h : c → a ⦃ post ⦄) (h' : ¬ c → b ⦃ post ⦄) :
    (if c then a else b) ⦃ post ⦄ := by split <;> [exact h ‹_›; exact h' ‹_›]
theorem every_loop (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (P : ℕ → Prop) (n : Usize) (b₀ : Bool)
    (hs : ∀ (i : Usize) it it' b, i.val < n.val → nextOf it = ok (some i, it') →
      body (it, b) ⦃ r => ∃ c, r = cont (it', b && c) ∧ (c = true ↔ P i.val) ⦄)
    (hd : ∀ it it' b, nextOf it = ok (none, it') → body (it, b) = ok (done b)) :
    loop body (⟨0#usize, n⟩, b₀) ⦃ r => r = true ↔ b₀ = true ∧ ∀ i < n.val, P i ⦄ := by
  refine index_loop body (fun k b => b = true ↔ b₀ = true ∧ ∀ i < k, P i) _ _ _ _ (by simp) (by simp) (fun i it it' b hi e h => ?_)
    fun it it' b e h => by rw [hd it it' b e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_mono (hs i it it' b hi e) ?_
  rintro _ ⟨c, rfl, hc⟩
  exact ⟨_, rfl, by rw [Bool.and_eq_true, h, hc, Nat.forall_lt_succ_right, and_assoc]⟩
theorem first_at {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} {i : ℕ} (hi : i < l.length) (h : i ≤ l.idxOf a) :
    l[i] = a ↔ l.idxOf a = i := by
  refine ⟨fun e => le_antisymm (not_lt.1 fun c => ?_) h, fun e => by subst e; exact List.getElem_idxOf hi⟩
  simpa [e] using List.not_of_lt_findIdx (p := (· == a)) c
theorem le_number (y : Bytes) : le y.length (number y) = y := by
  rw [le_eq]
  induction y with
  | nil => rfl
  | cons a y ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number y) / 256 = number y by omega, ih]
    exact congrArg (· :: y) (Fin.ext (by simp))
theorem sets : moulin_core.params.PARAM_SETS ⦃ a => ∃ p q r s, a.val = [p, q, r, s] ∧ ParamsAre p .small ∧ ParamsAre q .large ∧
    (p.id.val = 1 ∧ p.signers.val = 40 ∧ p.key = .Fips204) ∧ (q.id.val = 2 ∧ q.signers.val = 128 ∧ q.key = .Fips204) ∧
    (r.id.val = 32 ∧ r.key = .Wide) ∧ s.id.val = 128 ∧ s.key = .Wide ⦄ := by
  have a : moulin_core.params.FIPS_SMALL ⦃ p => p.id.val = 1 ∧ p.signers.val = 40 ∧ p.key = .Fips204 ⦄ := by
    unfold moulin_core.params.FIPS_SMALL moulin_core.gauss.Gaussian.plus; step*
  have b : moulin_core.params.FIPS_LARGE ⦃ p => p.id.val = 2 ∧ p.signers.val = 128 ∧ p.key = .Fips204 ⦄ := by
    unfold moulin_core.params.FIPS_LARGE moulin_core.gauss.Gaussian.plus; step*
  have c : moulin_core.params.WIDE_SMALL ⦃ p => p.id.val = 32 ∧ p.key = .Wide ⦄ := by
    unfold moulin_core.params.WIDE_SMALL moulin_core.gauss.Gaussian.plus; step*
  have d : moulin_core.params.WIDE_LARGE ⦃ p => p.id.val = 128 ∧ p.key = .Wide ⦄ := by
    unfold moulin_core.params.WIDE_LARGE moulin_core.gauss.Gaussian.plus; step*
  obtain ⟨p, e1, h1⟩ := spec_imp_exists a; obtain ⟨q, e2, h2⟩ := spec_imp_exists b
  obtain ⟨r, e3, h3⟩ := spec_imp_exists c; obtain ⟨s, e4, h4⟩ := spec_imp_exists d
  unfold moulin_core.params.PARAM_SETS
  simp only [e1, e2, e3, e4, bind_tc_ok]
  exact (spec_ok _).2 ⟨p, q, r, s, rfl, e1, e2, h1, h2, h3, h4⟩
theorem named_spec (n : Usize) (h : n.val = 32 ∨ n.val = 128) : moulin_core.params.named n ⦃ o => o.isSome ⦄ := by
  obtain ⟨a, e, p, q, r, s, l, -, -, h1, h2, h3, h4⟩ := spec_imp_exists sets
  unfold moulin_core.params.named moulin_core.params.named_loop
  refine loop.spec_decr_nat (fun i => 4 - i.val) (fun i => i.val ≤ 3 ∧ (n.val = 32 → i.val ≤ 2)) _ _ _ (fun i hi => ?_) (by simp)
  unfold moulin_core.params.named_loop.body
  simp only [e, bind_tc_ok, Std.lift]
  rw [if_pos (by scalar_tac)]
  step as ⟨u, hu⟩
  split
  · step; simp
  · have ne : u.id.val ≠ n.val := by scalar_tac
    step as ⟨j, hj⟩
    obtain e | e | e | e : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    all_goals
      simp only [l, e, List.getElem_cons_zero, List.getElem_cons_succ] at hu
      subst hu
      omega
theorem key_eq (a b : moulin_core.params.KeyDist) :
    moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, read_discriminant,
    moulin_core.params.KeyDist.read_discriminant]
theorem fips_spec (n : Usize) : moulin_core.params.for_signers .Fips204 n ⦃ o =>
    if n.val ≤ 128 then ∃ p, o = some p ∧ ParamsAre p (sizeFor n.val) ∧ p.key = .Fips204 else o = none ⦄ := by
  obtain ⟨a, e, p, q, r, s, l, hp, hq, h1, h2, h3, h4⟩ := spec_imp_exists sets
  unfold moulin_core.params.for_signers moulin_core.params.for_signers_loop
  simp only [e, bind_tc_ok, Std.lift]
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.2.val ≤ 4 ∧ x.1 =
    if x.2.val = 0 ∧ n.val ≤ 40 then some p else if x.2.val ≤ 1 ∧ n.val ≤ 128 then some q else none) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨o, i⟩ ⟨h5, h6⟩
  unfold moulin_core.params.for_signers_loop.body
  simp only [e, bind_tc_ok, Std.lift, key_eq] at *
  split
  · step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    have go {o'} (h : o' = if j.val = 0 ∧ n.val ≤ 40 then some p else if j.val ≤ 1 ∧ n.val ≤ 128 then some q else none) :
        j.val ≤ 4 ∧ (o' = if j.val = 0 ∧ n.val ≤ 40 then some p else if j.val ≤ 1 ∧ n.val ≤ 128 then some q else none) ∧
          j.val < i.val := ⟨by omega, h, by omega⟩
    obtain c | c | c | c : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    all_goals
      simp only [l, c, List.getElem_cons_zero, List.getElem_cons_succ] at hu
      subst hu
    · refine either (fun _ => either (fun _ => either (fun _ => (spec_ok _).2 (go ?_)) fun _ => (spec_ok _).2 (go ?_))
        fun c => absurd (by simp) c) fun c => absurd (by simp [h1.2.2]) c
      all_goals (try rw [h6]); split_ifs <;> first | rfl | scalar_tac
    · refine either (fun _ => either (fun _ => either (fun _ => (spec_ok _).2 (go ?_)) fun _ => (spec_ok _).2 (go ?_))
        fun c => absurd (by simp) c) fun c => absurd (by simp [h2.2.2]) c
      all_goals (try rw [h6]); split_ifs <;> first | rfl | scalar_tac
    · refine either (fun c => by simp [h3.2] at c) fun _ => (spec_ok _).2 (go ?_)
      rw [h6]; split_ifs <;> first | rfl | omega
    · refine either (fun c => by simp [h4.2] at c) fun _ => (spec_ok _).2 (go ?_)
      rw [h6]; split_ifs <;> first | rfl | omega
  · have z : i.val = 0 := by scalar_tac
    refine (spec_ok _).2 ?_
    simp only [h6, z, sizeFor]
    split_ifs <;> first | omega | rfl | exact ⟨_, rfl, hp, h1.2.2⟩ | exact ⟨_, rfl, hq, h2.2.2⟩ | simp_all
theorem narrow_spec (n : Usize) : moulin_core.params.narrow_for_signers n ⦃ o => o.isSome ↔ n.val ≤ 128 ⦄ := by
  have a : moulin_core.params.FIPS_SMALL_NARROW ⦃ p => p.signers.val ≤ 128 ⦄ := by
    unfold moulin_core.params.FIPS_SMALL_NARROW moulin_core.gauss.Gaussian.plus; step*
  have b : moulin_core.params.FIPS_LARGE_NARROW ⦃ p => p.signers.val = 128 ⦄ := by
    unfold moulin_core.params.FIPS_LARGE_NARROW moulin_core.gauss.Gaussian.plus; step*
  obtain ⟨p, e1, h1⟩ := spec_imp_exists a; obtain ⟨q, e2, h2⟩ := spec_imp_exists b
  unfold moulin_core.params.narrow_for_signers
  simp only [e1, e2, bind_tc_ok, Std.lift]
  refine either (fun _ => (spec_ok _).2 (iff_of_true rfl (by scalar_tac))) fun _ => either (fun _ => (spec_ok _).2 ?_) fun _ => (spec_ok _).2 ?_
  · exact iff_of_true rfl (by scalar_tac)
  · exact iff_of_false (by simp) (by scalar_tac)
theorem params_some (s : U8) (n : Usize) : binding.params s n ⦃ o =>
    o.isSome ↔ s.val = 1 ∧ n.val ≤ 32 ∨ s.val ∈ [0, 2, 3] ∧ n.val ≤ 128 ⦄ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  unfold binding.params
  split_ifs
  · exact spec_mono (fips_spec n) fun o ho => by split at ho <;> [obtain ⟨p, rfl, -⟩ := ho; subst ho] <;> simp <;> scalar_tac
  all_goals first
    | exact spec_mono (named_spec _ (by simp)) fun o ho => iff_of_true ho (by scalar_tac)
    | exact (spec_ok _).2 (iff_of_false (by simp) (by scalar_tac))
    | exact spec_mono (narrow_spec _) fun o ho => ho.trans (by constructor <;> intro <;> scalar_tac)
variable [X : Ext] {c : committee.Committee} {C : Com}
/-- The bytes of a committee, of the right length. -/
structure Shaped (c : committee.Committee) (C : Com) : Prop where
  (same : bytes (alloc.vec.Vec.val c) = C.bytes) (size : C.bytes.length = 3 + 1568 * C.N + 40)
theorem ComIs.shaped (h : ComIs c C) : Shaped c C := ⟨h.1, h.2.1⟩
theorem ComIs.few (h : ComIs c C) : C.N ≤ 128 := h.2.2.2.2.1
theorem Shaped.length (h : Shaped c C) : (alloc.vec.Vec.val c).length = 3 + 1568 * C.N + 40 := by rw [← h.size, ← h.same, bytes_length]
theorem keys_length (C : Com) : (C.indices.map C.key).length = C.N := by simp [Com.indices]
theorem keys_at (C : Com) {i : ℕ} (hi : i < (C.indices.map C.key).length) : (C.indices.map C.key)[i] = C.key (i + 1) := by
  simp [Com.indices, Nat.add_comm]
section
variable (h : Shaped c C)
include h
theorem com_size : c.size ⦃ n => n.val = C.N ⦄ := by
  have := h.length
  unfold committee.Committee.size
  step as ⟨x, hx⟩
  rw [Com.N, ← h.same, bytes_getD (by omega)]; scalar_tac
theorem com_threshold : c.threshold ⦃ n => n.val = C.T ⦄ := by
  have := h.length
  unfold committee.Committee.threshold
  step as ⟨x, hx⟩
  rw [Com.T, ← h.same, bytes_getD (by omega)]; scalar_tac
theorem com_set : c.set ⦃ n => n.val = C.set ⦄ := by
  have := h.length
  unfold committee.Committee.set
  step as ⟨x, hx⟩
  rw [Com.set, ← h.same, bytes_getD (by omega)]; scalar_tac
theorem com_key_at {i : U8} (hi : 1 ≤ i.val ∧ i.val ≤ C.N) : c.key i ⦃ y => bytes y.val = C.key i.val ⦄ := by
  have := h.length
  unfold committee.Committee.key ext.KEM_KEY committee.HEAD
  step as ⟨a, ha⟩
  have : a.val = i.val := by scalar_tac
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  step as ⟨y, hy, _⟩
  rw [hy, List.slice, bytes_take, bytes_drop, h.same, Com.key]
  congr 2 <;> scalar_tac
theorem com_order : c.order ⦃ o => o.val = number C.order ∧ C.order.length = 8 ⦄ := by
  have := h.length; have := h.size
  unfold committee.Committee.order ext.KEM_KEY committee.HEAD
  refine spec_bind (com_size h) fun n hn => ?_
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  step as ⟨s, back, s1, s2⟩
  step as ⟨e, he⟩
  step as ⟨y, hy, _⟩
  step as ⟨z, hz⟩
  refine ⟨?_, by simp [Com.order]; omega⟩
  have e : (back z).val = y.val := by rw [s2, hz]; simp [Array.from_slice, show y.val.length = 8 by scalar_tac]
  rw [u64_from_le, e, hy, List.slice, bytes_take, bytes_drop, h.same, Com.order]
  congr 3 <;> scalar_tac
/-- The key at index i + 1, for a place i. -/
theorem key_next {β : Type} (few : C.N ≤ 128) {i : Usize} (hi : i.val < C.N) {f : Slice U8 → Result β} {post}
    (k : ∀ y : Slice U8, bytes y.val = C.key (i.val + 1) → f y ⦃ post ⦄) :
    (do let a ← lift (UScalar.cast .U8 i); let b ← a + 1#u8; let y ← c.key b; f y) ⦃ post ⦄ := by
  step as ⟨a, ha⟩
  have : a.val = i.val := by scalar_tac
  step as ⟨b, hb⟩
  exact spec_bind (com_key_at h (by omega)) fun y hy => k y (by rw [hy, hb, this])
theorem first_place_spec (few : C.N ≤ 128) (y : Slice U8) :
    c.first_place y ⦃ r => r.val = (C.indices.map C.key).idxOf (bytes y.val) ⦄ := by
  have len := keys_length C
  have le := List.idxOf_le_length (a := bytes y.val) (l := C.indices.map C.key)
  unfold committee.Committee.first_place
  refine spec_bind (com_size h) fun f hf => spec_bind (com_size h) fun n hn => ?_
  generalize hx : (C.indices.map C.key).idxOf (bytes y.val) = x at le ⊢
  unfold committee.Committee.first_place_loop
  refine index_loop _ (fun k (r : Usize) => r.val = if x < k then x else C.N) _ _ _ _ (by simp) (by simpa using hf)
    (fun i it it' r hi e hr => ?_) fun it it' r e hr => ?_
  · unfold committee.Committee.first_place_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (com_size h) fun m hm => ?_
    split
    · have ge : i.val ≤ x := by split at hr <;> scalar_tac
      refine key_next h few (by omega) fun s hs => spec_bind (same_spec s y) fun b hb => ?_
      have := first_at (l := C.indices.map C.key) (a := bytes y.val) (i := i.val) (by omega) (hx ▸ ge)
      rw [keys_at, ← hs, bytes_inj, ← hb, hx] at this
      split
      · exact (spec_ok _).2 ⟨i, rfl, by rw [this.1 ‹_›, if_pos (by omega)]⟩
      · have : x ≠ i.val := fun e => absurd (this.2 e) ‹_›
        exact (spec_ok _).2 ⟨r, rfl, by rw [hr]; exact if_congr (by omega) rfl rfl⟩
    · refine (spec_ok _).2 ⟨r, rfl, ?_⟩
      split at hr
      · rw [hr, if_pos (by omega)]
      · scalar_tac
  · unfold committee.Committee.first_place_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr]; split <;> omega⟩
/-- Key sessions read the parameters of set 0 at the sets for blocks. -/
theorem key_params_of (n : Usize) {Q} (hQ : ∀ s : U8, s.val = (if C.set = 6 ∨ C.set = 5 ∧ n.val ≤ 40 then 0 else C.set) →
    binding.params s n ⦃ o => Q (o.elim (core.result.Result.Err .Task) core.result.Result.Ok) ⦄) : c.key_params n ⦃ Q ⦄ := by
  obtain ⟨s, e, hs⟩ := spec_imp_exists (com_set h)
  unfold committee.Committee.key_params committee.WIDE_BLOCKS committee.BLOCKS
  simp only [e, bind_tc_ok]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ C.set = 6 ∨ C.set = 5 ∧ n.val ≤ 40) ?_ fun b hb => ?_
  · split_ifs <;> refine (spec_ok _).2 ?_ <;> simp only [decide_eq_true_eq, true_iff, Bool.false_eq_true, false_iff] <;> scalar_tac
  refine spec_bind (Pₘ := fun s : U8 => s.val = if C.set = 6 ∨ C.set = 5 ∧ n.val ≤ 40 then 0 else C.set) ?_ fun t ht => ?_
  · split
    · exact (spec_ok _).2 (by rw [if_pos (hb.1 ‹_›)]; rfl)
    · exact (spec_ok _).2 (by rw [if_neg (mt hb.2 ‹_›), hs])
  exact spec_bind (hQ t ht) fun o ho => by cases o <;> exact (spec_ok _).2 ho
theorem params_err (n : Usize) : c.key_params n ⦃ r => (∃ p, r = .Ok p ∧ C.Serves n.val) ∨ r = .Err .Task ∧ ¬ C.Serves n.val ⦄ := by
  refine key_params_of h n fun s hs => spec_mono (params_some s n) fun o ho => ?_
  have e : o.isSome ↔ C.Serves n.val := ho.trans (by
    simp only [Com.Serves, List.mem_cons, List.not_mem_nil, or_false]; split at hs <;> omega)
  cases o
  · exact .inr ⟨rfl, fun c => by simpa using e.2 c⟩
  · exact .inl ⟨_, rfl, e.1 rfl⟩
/-- A batch finds no parameters at the sets for blocks. -/
theorem params_refuse (h5 : C.set = 5 ∨ C.set = 6) (n : Usize) : c.params n ⦃ r => r = .Err .Task ⦄ := by
  unfold committee.Committee.params
  refine spec_bind (com_set h) fun s hs => spec_bind (params_some s n) fun o ho => ?_
  cases o
  · exact (spec_ok _).2 rfl
  · have := ho.1 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
end
theorem com_read (y : Slice U8) : committee.Committee.read y ⦃ o =>
    o.map (bytes <| alloc.vec.Vec.val ·) = if (Com.mk (bytes y.val)).Valid then some (bytes y.val) else none ⦄ := by
  have no {p : Prop} (hp : ¬ p) : (ok none : Result (Option committee.Committee)) ⦃ o =>
      o.map (bytes <| alloc.vec.Vec.val ·) = if p then some (bytes y.val) else none ⦄ := (spec_ok _).2 (if_neg hp).symm
  unfold committee.Committee.read ext.KEM_KEY committee.HEAD committee.TRAILER
  dsimp only
  split
  · exact no fun v => by have := v.1; simp only [bytes_length] at this; scalar_tac
  have l3 : 3 ≤ y.val.length := by scalar_tac
  step as ⟨a, ha⟩
  have en : (Com.mk (bytes y.val)).N = a.val := by rw [Com.N, bytes_getD (by omega), ha]
  step as ⟨b, hb⟩
  have : b.val = a.val := by scalar_tac
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  split
  · exact no fun v => by have := v.1; simp only [bytes_length] at this; scalar_tac
  step as ⟨v, hv⟩
  have h : Shaped v ⟨bytes y.val⟩ := ⟨by rw [hv], by simp only [bytes_length]; scalar_tac⟩
  generalize hC : Com.mk (bytes y.val) = C at *
  refine spec_bind (com_threshold h) fun t ht => spec_bind (com_size h) fun n hn => ?_
  split
  · exact no fun v => by have := v.2.1; scalar_tac
  split
  · exact no fun v => by have := v.2.2.1; scalar_tac
  split
  · exact no fun v => by have := v.2.2.2.1; scalar_tac
  have few : C.N ≤ 128 := by scalar_tac
  refine spec_bind (params_err h t) ?_
  rintro _ (⟨p, rfl, hp⟩ | ⟨rfl, hp⟩)
  all_goals simp only [core.result.Result.is_err, core.result.Result.is_ok, bind_tc_ok, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    if_true, if_false]
  swap; · exact no fun v : C.Valid => hp (ht ▸ v.2.2.2.2.1)
  refine spec_bind (Pₘ := fun r => r = true ↔ (C.indices.map C.key).Nodup) ?_ fun r hr => ?_
  · unfold committee.Committee.read_loop
    refine spec_mono (every_loop _ (fun i => (C.indices.map C.key).idxOf (C.key (i + 1)) = i) n true (fun i it it' b hi e => ?_)
      fun it it' b e => ?_) fun r hr => hr.trans ?_
    · unfold committee.Committee.read_loop.body
      simp only [e, bind_tc_ok]
      refine key_next h few (hn ▸ hi) fun s hs => spec_bind (first_place_spec h few s) fun j hj => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← hs, ← hj, decide_eq_true_eq, UScalar.eq_equiv]
    · unfold committee.Committee.read_loop.body
      simp only [e, bind_tc_ok]; rfl
    · rw [hn, ← keys_length C]
      refine ⟨fun a => List.nodup_iff_injective_getElem.2 fun i j e => Fin.ext ?_, fun a => ⟨rfl, fun i hi => ?_⟩⟩
      · dsimp only at e; rw [keys_at, keys_at] at e; rw [← a.2 i i.2, e, a.2 j j.2]
      · rw [← keys_at C hi]; exact a.idxOf_getElem i hi
  split
  · refine (spec_ok _).2 ?_
    rw [if_pos ⟨h.size, by scalar_tac, by scalar_tac, few, ht ▸ hp, hr.1 ‹_›⟩, Option.map_some, hv]
  · exact no fun v => absurd (hr.2 v.2.2.2.2.2) ‹_›
theorem com_new (t s : U8) (keys : Slice (alloc.vec.Vec U8)) (label) (order : U64) (w : Wide) (room : (owned keys.val).flatten.length < 2 ^ 32) :
    committee.Committee.new t s keys label order ⦃ o =>
    let y := le 1 t.val ++ le 1 keys.val.length ++ le 1 s.val ++ (owned keys.val).flatten ++ bytes label.val ++ le 8 order.val
    o.map (bytes <| alloc.vec.Vec.val ·) = if keys.val.length ≤ 128 ∧ (∀ k ∈ keys.val, k.val.length = 1568) ∧ (Com.mk y).Valid
      then some y else none ⦄ := by
  unfold Wide at w
  unfold committee.Committee.new
  simp only [Std.lift, bind_tc_ok]
  let y₀ := le 1 t.val ++ le 1 keys.val.length ++ le 1 s.val
  refine spec_bind (Pₘ := fun r => bytes r.1.val = y₀ ++ (owned keys.val).flatten ∧
    (r.2 = true ↔ keys.val.length ≤ 128 ∧ ∀ k ∈ keys.val, k.val.length = 1568)) ?_ fun ⟨v, b⟩ ⟨h1, h2⟩ => ?_
  · unfold committee.Committee.new_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8 × Bool) => bytes r.1.val = y₀ ++ (owned (keys.val.take k)).flatten ∧
      (r.2 = true ↔ keys.val.length ≤ 128 ∧ ∀ x ∈ keys.val.take k, x.val.length = 1568)) _ _ _ _ (by simp) ⟨?_, by simp⟩
      (fun i it it' ⟨v, b⟩ hi e ⟨h1, h2⟩ => ?_) fun it it' ⟨v, b⟩ e h => ?_
    · simp only [y₀, le_one, byte_ofNat]
      simp [alloc.slice.Slice.into_vec, owned, byte_size]
    · unfold committee.Committee.new_loop.body ext.KEM_KEY
      simp only [e, bind_tc_ok]
      dsimp only at *
      have lt : i.val < keys.val.length := by scalar_tac
      step as ⟨u, hu⟩
      step as ⟨u', hu'⟩
      obtain rfl : u' = u := hu'.trans hu.symm
      have tk : keys.val.take (i.val + 1) = keys.val.take i.val ++ [u'] := by rw [hu, List.take_succ_eq_append_getElem]
      have fl : (owned (keys.val.take (i.val + 1))).flatten = (owned (keys.val.take i.val)).flatten ++ bytes u'.val := by simp [tk, owned]
      have := flatten_take_le (owned keys.val) (i.val + 1)
      rw [show (owned keys.val).take (i.val + 1) = owned (keys.val.take (i.val + 1)) by simp [owned, List.map_take], fl] at this
      have l1 := congrArg List.length h1
      simp only [y₀, List.length_append, bytes_length, length_le] at this l1
      refine spec_bind (extend_spec v u'.deref (by rw [deref_val]; omega)) fun v' hv => (spec_ok _).2 ?_
      refine ⟨(v', _), rfl, by rw [hv, fl, bytes_append, h1, deref_val, List.append_assoc], ?_⟩
      simp only [Bool.and_eq_true, h2, tk, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc,
        decide_eq_true_eq, UScalar.eq_equiv]; simp
    · unfold committee.Committee.new_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  have := congrArg List.length h1
  simp only [y₀, List.length_append, bytes_length, length_le] at this h1
  dsimp only at *
  step as ⟨v1, e1⟩
  have : v1.val.length = v.val.length + 32 := by simp [e1]
  step as ⟨v2, e2⟩
  have e : bytes v2.deref.val = le 1 t.val ++ le 1 keys.val.length ++ le 1 s.val ++ (owned keys.val).flatten ++ bytes label.val ++
      le 8 order.val := by rw [deref_val, e2, e1, bytes_append, bytes_append, h1, to_slice_val, to_slice_val, u64_to_le, ← le_eq]
  split
  · refine spec_mono (com_read _) fun o ho => ?_
    have := h2.1 ‹_›
    rw [ho, e]; exact if_congr ⟨fun a => ⟨this.1, this.2, a⟩, fun a => a.2.2⟩ rfl rfl
  · exact (spec_ok _).2 (if_neg fun a => absurd (h2.2 ⟨a.1, a.2.1⟩) ‹_›).symm
variable (w : Wide) (h : ComIs c C)
include w h
theorem com_numbers : c.threshold ⦃ n => n.val = C.T ⦄ ∧ c.size ⦃ n => n.val = C.N ⦄ ∧ c.set ⦃ n => n.val = C.set ⦄ ∧
    c.order ⦃ o => le 8 o.val = C.order ⦄ ∧ c.hash ⦃ d => bytes d.val = C.hash calls ⦄ ∧ c.indices ⦃ v => nats v.val = C.indices ⦄ ∧
    committee.Committee.Insts.CoreCloneClone.clone c = ok c := by
  have s := h.shaped; have few := h.few
  refine ⟨com_threshold s, com_size s, com_set s, spec_mono (com_order s) fun o ho => by rw [ho.1, ← ho.2, le_number], ?_, ?_, ?_⟩
  · unfold committee.Committee.hash
    have lab : bytes labels.COMMITTEE.val = purpose "committee" := by unfold labels.COMMITTEE; rw [toStr_bytes _ (by decide)]; decide
    simp only [Std.lift, bind_tc_ok]
    exact spec_mono (answers.hash _ _) fun d hd => by rw [hd, lab, Com.hash, Calls.digest, ← h.1]; simp [parts]
  · unfold committee.Committee.indices
    refine spec_bind (com_size s) fun _ _ => spec_bind (com_size s) fun n hn => ?_
    unfold committee.Committee.indices_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec U8) => nats v.val = List.range' 1 k) _ _ _ _ (by simp) rfl
      (fun i it it' v hi e hv => ?_) fun it it' v e hv => ?_
    · unfold committee.Committee.indices_loop.body
      simp only [e, bind_tc_ok]
      have : v.val.length = i.val := by simpa [nats] using congrArg List.length hv
      step as ⟨a, ha⟩
      have : a.val = i.val := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨u, hu⟩
      exact ⟨u, rfl, by rw [List.range'_concat, ← hv, hu]; simp [nats]; omega⟩
    · unfold committee.Committee.indices_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hv, hn]; rfl⟩
  · obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := alloc.vec.Vec.slice c) fun x _ => rfl)
    subst h
    simp only [committee.Committee.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, e, bind_tc_ok]
theorem com_key {i : U8} (hi : 1 ≤ i.val ∧ i.val ≤ C.N) : c.key i ⦃ y => bytes y.val = C.key i.val ⦄ := com_key_at h.shaped hi
theorem com_place {id d} (hd : IdentityIs id d) : c.place_of id ⦃ r => Ends (fun x i => x.val = i ∧ i < C.N) r (C.place d.pub) ⦄ := by
  have len := keys_length C
  unfold committee.Committee.place_of
  refine spec_bind (first_place_spec h.shaped h.few _) fun p hp => spec_bind (com_size h.shaped) fun n hn => ?_
  rw [deref_val, hd.2.2] at hp
  simp only [check_eq, bind_tc_ok, Com.place]
  by_cases c : d.pub ∈ C.indices.map C.key
  · have := List.idxOf_lt_length_of_mem c
    rw [if_pos c, if_pos (by scalar_tac)]
    simp only [branch_ok, bind_tc_ok]
    exact (spec_ok _).2 (And.intro hp (by omega))
  · have := List.idxOf_eq_length_iff.2 c
    rw [if_neg c, if_neg (by scalar_tac)]
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem com_quorum (S : Slice U8) : c.is_quorum S ⦃ b => b = true ↔ C.Quorum (nats S.val) ⦄ := by
  unfold committee.Committee.is_quorum
  refine spec_bind (com_threshold h.shaped) fun t ht => ?_
  unfold committee.Committee.is_quorum_loop
  refine index_loop _ (fun k (r : Bool × U8) => r.2.val = (nats (S.val.take k)).getLastD 0 ∧ (r.1 = true ↔ C.T ≤ S.val.length ∧
    (0 :: nats (S.val.take k)).IsChain (· < ·) ∧ ∀ i ∈ nats (S.val.take k), i ≤ C.N)) _ _ _ _ (by simp) ⟨rfl, by simp [nats]; scalar_tac⟩
    (fun i it it' ⟨b, l⟩ hi e ⟨h1, h2⟩ => ?_) fun it it' ⟨b, l⟩ e ⟨_, h2⟩ => ?_
  · unfold committee.Committee.is_quorum_loop.body
    simp only [e, bind_tc_ok]
    dsimp only at *
    step as ⟨x, hx⟩
    refine spec_bind (Pₘ := fun d => d = true ↔ l.val < x.val ∧ x.val ≤ C.N) ?_ fun d hd => ?_
    · split
      · step as ⟨y, hy⟩
        step as ⟨z, hz⟩
        refine spec_bind (com_size h.shaped) fun n hn => (spec_ok _).2 ?_
        obtain rfl : y = x := hy.trans hx.symm
        simp only [decide_eq_true_eq]; constructor <;> intro <;> scalar_tac
      · exact (spec_ok _).2 (iff_of_false (by simp) (by scalar_tac))
    step as ⟨y, hy⟩
    obtain rfl : y = x := hy.trans hx.symm
    have tk : nats (S.val.take (i.val + 1)) = nats (S.val.take i.val) ++ [y.val] := by
      rw [hx, List.take_succ_eq_append_getElem (by scalar_tac), nats, List.map_append]; rfl
    refine ⟨(_, y), rfl, by simp [tk], ?_⟩
    rw [tk, ← List.cons_append, List.isChain_append, Bool.and_eq_true, h2, hd, h1]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, List.isChain_singleton, List.head?_cons,
      Option.mem_def, Option.some.injEq, forall_eq', List.getLast?_cons, List.getLastD_eq_getLast?]
    tauto
  · unfold committee.Committee.is_quorum_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h2.trans ?_⟩
    rw [List.take_of_length_le (by simp), Com.Quorum, List.isChain_iff_pairwise, List.isChain_iff_pairwise, List.pairwise_cons]
    simp only [nats, List.length_map]
    exact ⟨fun a => ⟨a.1, a.2.1.2, fun i hi => ⟨a.2.1.1 i hi, a.2.2 i hi⟩⟩, fun a => ⟨a.1, ⟨fun i hi => (a.2.2 i hi).1, a.2.1⟩, fun i hi => (a.2.2 i hi).2⟩⟩
theorem com_params (h0 : C.set = 0) {n : Usize} (hn : n.val ≤ 128) :
    c.params n ⦃ r => ∃ p, r = .Ok p ∧ ParamsAre p (sizeFor n.val) ∧ p.key = .Fips204 ⦄ := by
  unfold committee.Committee.params binding.params
  refine spec_bind (com_set h.shaped) fun s hs => ?_
  rw [if_pos (by scalar_tac)]
  refine spec_bind (fips_spec n) fun o ho => ?_
  rw [if_pos hn] at ho
  obtain ⟨p, rfl, hp⟩ := ho
  exact (spec_ok _).2 ⟨p, rfl, hp⟩
theorem com_key_params (h0 : C.set ∈ [0, 5, 6]) {n : Usize} (hn : n.val = C.T) :
    c.key_params n ⦃ r => ∃ p, r = .Ok p ∧ ParamsAre p (sizeFor n.val) ∧ p.key = .Fips204 ⦄ := by
  have serves := h.2.2.2.2.2.1; have le := h.2.2.2.1; have few := h.few
  simp only [Com.Serves, List.mem_cons, List.not_mem_nil, or_false] at serves h0
  refine key_params_of h.shaped n fun s hs => ?_
  unfold binding.params
  rw [if_pos (by split at hs <;> scalar_tac)]
  refine spec_mono (fips_spec n) fun o ho => ?_
  rw [if_pos (by omega)] at ho
  obtain ⟨p, rfl, hp⟩ := ho
  exact ⟨p, rfl, hp⟩
theorem may_follow_spec {c' C'} (h' : ComIs c' C') : binding.may_follow c c' ⦃ b => b = true ↔ C'.Follows C ⦄ := by
  have len := keys_length C'
  unfold binding.may_follow Com.Follows
  refine spec_bind (com_order h'.shaped) fun a ha => spec_bind (com_order h.shaped) fun b hb => ?_
  change _ ⦃ r => r = true ↔ number C.order < number C'.order ∧ _ ⦄
  rw [← ha.1, ← hb.1]
  split
  · unfold committee.Committee.shares_no_key
    refine spec_bind (com_size h.shaped) fun n hn => ?_
    unfold committee.Committee.shares_no_key_loop
    refine spec_mono (every_loop _ (fun i => C.key (i + 1) ∉ C'.indices.map C'.key) n true (fun i it it' b hi e => ?_)
      fun it it' b e => ?_) fun r hr => hr.trans ?_
    · unfold committee.Committee.shares_no_key_loop.body
      simp only [e, bind_tc_ok]
      refine key_next h.shaped h.few (hn ▸ hi) fun s hs => spec_bind (first_place_spec h'.shaped h'.few s) fun j hj => ?_
      refine spec_bind (com_size h'.shaped) fun m hm => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← hs, ← List.idxOf_eq_length_iff, ← hj, len, ← hm, decide_eq_true_eq, UScalar.eq_equiv]
    · unfold committee.Committee.shares_no_key_loop.body
      simp only [e, bind_tc_ok]; rfl
    · rw [hn]
      refine ⟨fun a => ⟨by scalar_tac, fun i hi => ?_⟩, fun a => ⟨rfl, fun i hi => a.2 _ (by simp [Com.indices]; omega)⟩⟩
      simp only [Com.indices, List.mem_range'_1] at hi
      have := a.2 (i - 1) (by omega)
      rwa [Nat.sub_add_cancel hi.1] at this
  · exact (spec_ok _).2 (iff_of_false (by simp) fun a => by have := a.1; scalar_tac)
end Refine.MoulinUnaided.Wire
