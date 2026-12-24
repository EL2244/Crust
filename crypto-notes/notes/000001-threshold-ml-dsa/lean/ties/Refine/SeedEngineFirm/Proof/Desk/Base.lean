import Refine.SeedEngineFirm.Proof.Party.Base
import Refine.SeedEngine.Proof.Relay.Place
/-! # The desk: named senders and replies -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan}

/-! ## Named senders -/
/-- The number U has the bits of the holders whose rank is bad and under k. -/
def Marks (P : Plan) (k U : ℕ) (bad : ℕ → Prop) : Prop := ∀ b, U.testBit b ↔ ∃ j < k, bad j ∧ holder P j = b
variable {k U V : ℕ} {bad bad' : ℕ → Prop}
theorem Marks.zero : Marks P 0 0 bad := fun b => by simp
theorem Marks.none : Marks P k 0 fun _ => False := fun b => by simp
theorem Marks.congr (h : Marks P k U bad) (e : ∀ j < k, bad j ↔ bad' j) : Marks P k U bad' := fun b =>
  (h b).trans ⟨fun ⟨j, a, c, d⟩ => ⟨j, a, (e j a).1 c, d⟩, fun ⟨j, a, c, d⟩ => ⟨j, a, (e j a).2 c, d⟩⟩
theorem Marks.or (h : Marks P k U bad) (h' : Marks P k V bad') : Marks P k (U ||| V) fun j => bad j ∨ bad' j := fun b => by
  rw [Nat.testBit_or, Bool.or_eq_true, h b, h' b]
  exact ⟨fun c => c.elim (fun ⟨j, a, c, d⟩ => ⟨j, a, .inl c, d⟩) fun ⟨j, a, c, d⟩ => ⟨j, a, .inr c, d⟩,
    fun ⟨j, a, c, d⟩ => c.elim (fun c => .inl ⟨j, a, c, d⟩) fun c => .inr ⟨j, a, c, d⟩⟩
theorem Marks.skip (h : Marks P k U bad) (n : ¬ bad k) : Marks P (k + 1) U bad := fun b =>
  (h b).trans ⟨fun ⟨j, a, c⟩ => ⟨j, by omega, c⟩, fun ⟨j, a, c⟩ => ⟨j, lt_of_le_of_ne (by omega) (fun e => n (e ▸ c.1)), c⟩⟩
theorem Marks.add (h : Marks P k U bad) (n : bad k) : Marks P (k + 1) (U ||| 2 ^ holder P k) bad := fun b => by
  rw [Nat.testBit_or, Bool.or_eq_true, h b, Nat.testBit_two_pow, decide_eq_true_eq]
  refine ⟨fun c => c.elim (fun ⟨j, a, c⟩ => ⟨j, by omega, c⟩) fun c => ⟨k, by omega, n, c⟩, fun ⟨j, a, c⟩ => ?_⟩
  by_cases e : j = k
  · exact .inr (e ▸ c.2)
  · exact .inl ⟨j, by omega, c⟩
theorem Marks.eq_zero (h : Marks P k U bad) : U = 0 ↔ ∀ j < k, ¬ bad j :=
  ⟨fun e j a c => by simpa [e] using (h _).2 ⟨j, a, c, rfl⟩,
    fun c => Nat.eq_of_testBit_eq fun b => by
      rw [Nat.zero_testBit, ← Bool.not_eq_true, h b]
      exact fun ⟨j, a, d, _⟩ => c j a d⟩
theorem holder_lt {j k : ℕ} (a : j < k) (b : k < (allTargets P).length) : holder P j < holder P k := by
  rw [holder, holder, getElem!_pos (allTargets P) j (a.trans b), getElem!_pos (allTargets P) k b]
  exact List.pairwise_iff_getElem.1 (listed_sorted _) _ _ _ _ a
theorem marks_sum (bad : ℕ → Prop) (hk : k ≤ (allTargets P).length) :
    Marks P k (((List.range k).filter bad).map (2 ^ holder P ·)).sum bad := by
  induction k with
  | zero => exact .zero
  | succ k ih =>
    have ih := ih (by omega)
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
    by_cases c : bad k
    · have lt : (((List.range k).filter bad).map (2 ^ holder P ·)).sum < 2 ^ holder P k := Nat.lt_pow_two_of_testBit _ fun b hb => by
        rw [← Bool.not_eq_true, ih b]
        rintro ⟨j, a, -, rfl⟩
        exact absurd (holder_lt (P := P) a hk) (by omega)
      have := Nat.two_pow_add_eq_or_of_lt lt 1
      rw [Nat.mul_one, Nat.add_comm, Nat.or_comm] at this
      simpa [c, this] using ih.add c
    · simpa [c] using ih.skip c
theorem naming_good {x next} (h : ∀ j ∈ ranks P, ¬ bad j) : Desk.naming P x bad next = next := if_neg fun ⟨j, a, b⟩ => h j a b
/-- The call named, for the marks of all ranks. -/
theorem named_spec {U : U32} (h : Marks P (allTargets P).length U.val bad) : relay.firm.named U ⦃ r =>
    (r = .Ok () ∧ ∀ j ∈ ranks P, ¬ bad j) ∨ r = .Err (.Named U) ∧ ∀ x next, Desk.naming P x bad next = (.error (.named U.val), x) ⦄ := by
  unfold relay.firm.named
  refine spec_ite (fun c => (spec_ok _).2 (.inl ⟨rfl, fun j hj => h.eq_zero.1 (by rw [c]; rfl) j (in_ranks.1 hj)⟩))
    fun c => (spec_ok _).2 (.inr ⟨rfl, fun x next => ?_⟩)
  have : ∃ j ∈ ranks P, bad j := by
    by_contra n
    exact c (UScalar.eq_of_val_eq (h.eq_zero.2 fun j a b => n ⟨j, in_ranks.2 a, b⟩))
  rw [Desk.naming, if_pos this, Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.2 ((h b).trans (marks_sum bad le_rfl b).symm)]
  rfl
theorem shl_flag (a t : ℕ) (ha : a ≤ 1) (ht : t < 32) : a <<< t % U32.size = a * 2 ^ t := by
  have : 2 ^ t < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) ht
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  simp only [U32.size, U32.numBits]
  interval_cases a <;> simp
  omega
/-- A flag is shifted to the bit of the holder with rank j. -/
theorem mark_spec (targets : alloc.vec.Vec Usize) (ht : nats targets.val = allTargets P) (j : Usize) (hj : j.val < (allTargets P).length)
    (a U : U32) (hU : Marks P j.val U.val bad) (ha : a.val = if bad j.val then 1 else 0) {β : Type} {f : U32 → Result β} {post : β → Prop}
    (hf : ∀ V : U32, Marks P (j.val + 1) V.val bad → f V ⦃ post ⦄) :
    (do let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) targets j
        let s ← a <<< i
        let v ← lift (U ||| s)
        f v) ⦃ post ⦄ := by
  have hj' : j.val < targets.val.length := by rwa [← nats_length, ht]
  obtain ⟨t1, t2⟩ := target_at ht hj'
  step as ⟨i, hi⟩
  have : i.val < 32 := hi ▸ t2
  step as ⟨s, hs, _⟩
  rw [shl_flag _ _ (by rw [ha]; split <;> omega) this, hi, t1, ha] at hs
  simp only [lift, bind_tc_ok]
  refine hf _ ?_
  rw [UScalar.val_or, hs]
  split
  · simpa using hU.add ‹_›
  · simpa using hU.skip ‹_›
theorem flag_val (b : Bool) {p : Prop} (h : b = true ↔ p) : (UScalar.cast_fromBool .U32 b).val = if p then 1 else 0 := by
  cases b
  · rw [if_neg (by simpa using h)]; rfl
  · rw [if_pos (by simpa using h)]; rfl
theorem mark_flag (targets : alloc.vec.Vec Usize) (ht : nats targets.val = allTargets P) (j : Usize) (hj : j.val < (allTargets P).length)
    (b : Bool) (U : U32) (hU : Marks P j.val U.val bad) (hb : b = true ↔ bad j.val) {β : Type} {f : U32 → Result β} {post : β → Prop}
    (hf : ∀ V : U32, Marks P (j.val + 1) V.val bad → f V ⦃ post ⦄) :
    (do let a ← lift (UScalar.cast_fromBool .U32 b)
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) targets j
        let s ← a <<< i
        let v ← lift (U ||| s)
        f v) ⦃ post ⦄ := by
  rw [lift, bind_tc_ok]
  exact mark_spec targets ht j hj _ U hU (flag_val b hb) hf
/-- The two ends of the operator for early returns. -/
@[simp] theorem fault_ok {T : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T firm.Fault) = ok (.Continue x) := rfl
@[simp] theorem fault_err {T : Type} (e : firm.Fault) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T firm.Fault) = ok (.Break (.Err e)) := rfl
@[simp] theorem fault_on (T : Type) (e : firm.Fault) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame firm.Fault) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-! ## Appending to replies -/
/-- Turn v appends A v to item v. -/
theorem extend_loop {σ : Type} (view : σ → List Bytes) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (n : Usize) (s : σ) {t : ℕ}
    {R : ℕ → Bytes} (A : ℕ → Bytes) (hn : n.val = t) (e : view s = (List.range t).map R)
    (hs : ∀ (v : Usize) it it' x R', v.val < t → nextOf it = ok (some v, it') → view x = (List.range t).map R' → R' v.val = R v.val →
      body (it, x) ⦃ r => ∃ y, r = .cont (it', y) ∧ view y = (List.range t).map (update R' v.val (R' v.val ++ A v.val)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => view r = (List.range t).map fun v => R v ++ A v ⦄ := by
  refine index_loop _ (fun k x => view x = (List.range t).map fun v => R v ++ if v < k then A v else []) _ _ _ _ (by simp)
    (by simpa using e) ?_ ?_
  · rintro v it it' x hv e I
    refine spec_mono (hs v it it' x _ (hn ▸ hv) e I (by simp)) ?_
    rintro _ ⟨y, rfl, hy⟩
    refine ⟨y, rfl, hy.trans (List.map_congr_left fun u _ => ?_)⟩
    by_cases d : u = v.val
    · subst d; simp
    · simp only [update_of_ne d, show u < v.val + 1 ↔ u < v.val by omega]
  · intro it it' x e I
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, I.trans (List.map_congr_left fun u hu => by rw [if_pos (hn ▸ List.mem_range.1 hu)])⟩
variable (W : Words64)
include W
theorem append_all (replies : Messages) (b : Slice U8) {t : ℕ} {R : ℕ → Bytes} (e : Rust.owned replies.val = (List.range t).map R)
    (hR : ∀ v < t, (R v).length < 2 ^ 62) (hb : b.val.length < 2 ^ 62) :
    relay.firm.append replies b ⦃ r => Rust.owned r.val = (List.range t).map fun v => R v ++ bytes b.val ⦄ := by
  unfold relay.firm.append relay.firm.append_loop
  refine extend_loop (fun x : Messages => Rust.owned x.val) _ _ _ (fun _ => bytes b.val) (by simpa using congrArg List.length e) e ?_ ?_
  · intro v it it' x R' hv e I q
    simp only [relay.firm.append_loop.body, e, bind_tc_ok]
    exact append_spec W x v b I hv (q ▸ hR _ hv) hb (f := fun y => ok (ControlFlow.cont (it', y))) fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩
  · intro it it' x e
    simp only [relay.firm.append_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
omit W in
theorem erase_flat (m : List Bytes) (v : ℕ) :
    (m.eraseIdx v).flatten = (List.range m.length).flatMap fun j => if j = v then [] else m[j]! := by
  induction m generalizing v with
  | nil => simp
  | cons a m ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases v with
    | zero =>
      have := (ih m.length).trans (List.flatMap_congr fun j hj => if_neg (List.mem_range.1 hj).ne)
      rw [List.eraseIdx_of_length_le le_rfl] at this
      exact this
    | succ v => simp [ih v]
omit W in
theorem part_le {m : List Bytes} {n : ℕ} (h : ∀ b ∈ m, b.length ≤ n) (v k : ℕ) :
    ((List.range k).flatMap fun j => if j = v then [] else m[j]!).length ≤ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (m[k]!).length ≤ n := by
      by_cases c : k < m.length
      · rw [getElem!_pos m k c]; exact h _ (List.getElem_mem c)
      · rw [getElem!_neg m k c]; exact Nat.zero_le _
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, Nat.succ_mul]
    split
    · rw [List.length_nil]; omega
    · omega
theorem others_spec (m : Messages) (hm : m.val.length ≤ 32) (hb : ∀ b ∈ Rust.owned m.val, b.length ≤ 2 ^ 40) :
    relay.firm.others m ⦃ r => Rust.owned r.val = Desk.others (Rust.owned m.val) ⦄ := by
  have M := umax W
  unfold relay.firm.others relay.firm.others_loop0
  dsimp only
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) (vec_clone _) as ⟨o, ho⟩
  refine spec_mono (extend_loop (fun x : alloc.vec.Vec (alloc.vec.Vec U8) => Rust.owned x.val) _ _ _ (t := m.val.length) (R := fun _ => [])
    (fun v => (List.range m.val.length).flatMap fun j => if j = v then [] else (Rust.owned m.val)[j]!) (by simp)
    (by simp [ho, Rust.owned, List.map_const']) ?_ ?_) fun r hr => by simpa [Desk.others, erase_flat] using hr
  · intro v it it' x R hv e I q
    simp only [relay.firm.others_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun y => Rust.owned y.val = _) ?_ fun y hy => (spec_ok _).2 ⟨_, rfl, hy⟩
    unfold relay.firm.others_loop0_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8)) => Rust.owned y.val = (List.range m.val.length).map (update R v.val
      (R v.val ++ (List.range k).flatMap fun j => if j = v.val then [] else (Rust.owned m.val)[j]!))) _ _ _ _ (by simp) (by simpa using I) ?_ ?_
    · intro j it it' y hj e J
      have hj : j.val < m.val.length := by simpa using hj
      simp only [relay.firm.others_loop0_loop0.body, e, bind_tc_ok]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by rw [if_pos (by simpa [nums] using c), List.append_nil, J]⟩
      have c : j.val ≠ v.val := by simpa [nums] using c
      have ly : v.val < y.val.length := by have := congrArg List.length J; simp at this; omega
      step as ⟨a, back, a1, a2⟩
      step as ⟨u, hu⟩
      have ea := map_at _ J v.val ly
      rw [update_self, ← a1] at ea
      have la := part_le hb v.val j.val
      have lu := hb _ (List.mem_map_of_mem (List.getElem_mem hj))
      have := congrArg List.length ea
      rw [q, List.nil_append, bytes_length] at this
      rw [← hu, bytes_length] at lu
      have : j.val * 2 ^ 40 ≤ 32 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      step with extend_spec a u.deref (by rw [deref_val]; omega) as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      have := map_set (fun s : alloc.vec.Vec U8 => bytes s.val) J v.val z
      rw [hz, bytes_append, ea, update_idem, deref_val] at this
      rw [if_neg c, owned_at hj, ← hu, ← List.append_assoc, ← this]
      simp only [a2, Rust.owned, alloc.vec.Vec.set_val_eq]
    · intro it it' y e J
      simp only [relay.firm.others_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
  · intro it it' x e
    simp only [relay.firm.others_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.SeedEngineFirm.Proof.Desk
