import Refine.Rime.Proof.Heard
import Refine.Rime.Proof.Coordinator.Bytes
import Refine.Rime.Proof.SessionGroup
import Refine.Rime.Proof.Arith
/-! # coordinator.rs: the state as a desk of the statement, and loops that stop at the first failure -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- The polynomials v hold the K parts of x, six to a part. -/
def AreWraps {K : ℕ} (v : List Poly) (x : Fin K → Wrap 1) : Prop :=
  v.length = 6 * K ∧ ∀ (k : Fin K) (i : Fin (6 * 256)), coef v (1536 * k + i) = (x k i).val
/-- The code's session holds the desk t. -/
structure IsDesk (O : Oracles φ κ) (g : Group (G φ κ)) (x : coordinator.Session) (t : Desk φ κ) : Prop where
  stage : x.stage.val = t.stage
  want : t.stage ≤ 3 → Form.mode ≠ .wanted → t.want = fun _ => true
  bound : x.bound = Form.bound
  gid : dig x.gid = g.gid
  set : IsSet x.s t.S.1
  members : AreParties x.members.val (listOf t.S.1)
  handles : x.handles.val.map (bytes ·.val) = (listOf t.S.1).map fun j => (t.hd j).bytes
  made : x.made.val = t.made ∧ (t.stage ≤ 2 ∨ t.stage = 6 → t.made = 0)
  passed : x.passed.val = t.passed ∧ (t.stage ≤ 3 ∨ t.stage = 6 → t.passed = 0)
  commits : 1 ≤ t.stage → bytes x.cms.val = Encoding.members t.S.1 (t.cm ·) ∧ bytes x.sum.val = wraps t.sum ∧
    x.sws.val.length = ρ.t ∧ ∀ m (h : m < (listOf t.S.1).length), AreWraps (x.sws.val[m]!).val (t.sw (listOf t.S.1)[m])
  text : 2 ≤ t.stage → bytes x.ctx.val = t.ctx ∧ bytes x.msg.val = t.msg ∧ t.ctx.length < 256 ∧ Room t.msg.length
  picks : (t.stage = 3 → ArePicks g x.picks.val (t.mu O g) t.opened (cut t.want (t.pick O g))) ∧
    (t.stage = 4 → ArePicks g x.picks.val (t.mu O g) t.opened (t.pick O g) ∧ (∀ k, t.want k → (t.pick O g k).isSome) ∧
      x.wanted.val.length = ρ.K ∧ ∀ k : Fin ρ.K, (x.wanted.val[k.val]!).val = (t.want k).toNat) ∧
    (t.stage = 6 → ∃ j ∈ t.S.1, Form.mode = .wanted ∧ t.near = j.val + 1 ∧ x.«local».val = rank t.S.1 j ∧
      owned x.waiting.val = (listOf t.S.1).map fun j => signBytes (t.hd j) t.S t.sd)
theorem IsDesk.free [Free] {O : Oracles φ κ} {g x t} (h : IsDesk O g x t) : x.bound = false := h.bound.trans Free.out

/-- What the coordinator reads of a group. -/
structure Serves (O : Oracles φ κ) (y : group.Group) (g : Group (G φ κ)) : Prop where
  keyed : Keyed O y g
  pk : bytes y.pk.val = g.pk.encode
  set : y.set = .MlDsa65
  expanded : ∃ k, y.«public» = some k ∧ k.set = .MlDsa65 ∧ ∃ tr, Refine.Mldsa.IsPublicOn k g.pk.encode (hat g.A) tr

namespace Coord
/-- All turns below n were good, or the first bad turn gave the reason. -/
def Verdict (n : ℕ) (good : ℕ → Prop) (blame : ℕ → Abort) (fine : Bool) (w : Abort) : Prop :=
  if fine then ∀ j < n, good j else ∃ j < n, ¬ good j ∧ (∀ k < j, good k) ∧ w = blame j
theorem try_loop {σ : Type} (n : Usize) (body : Span × σ × Bool × Abort → Result (ControlFlow (Span × σ × Bool × Abort) (σ × Bool × Abort)))
    (good : ℕ → Prop) (blame : ℕ → Abort) (I : ℕ → σ → Prop) (s : σ) (w : Abort) (h0 : I 0 s)
    (hs : ∀ (i : Usize) it it' s w, i.val < n.val → nextOf it = ok (some i, it') → I i.val s → body (it, s, true, w) ⦃ r =>
      (good i.val ∧ ∃ s', r = cont (it', s', true, w) ∧ I (i.val + 1) s') ∨ (¬ good i.val ∧ ∃ s', r = cont (it', s', false, blame i.val)) ⦄)
    (hf : ∀ (i : Usize) it it' s w, nextOf it = ok (some i, it') → body (it, s, false, w) = ok (cont (it', s, false, w)))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, n⟩, s, true, w) ⦃ r => Verdict n.val good blame r.2.1 r.2.2 ∧ (r.2.1 = true → I n.val r.1) ⦄ := by
  refine index_loop body (fun i x => Verdict i good blame x.2.1 x.2.2 ∧ (x.2.1 = true → I i x.1)) _ _ _ _ (by simp)
    ⟨by simp [Verdict], fun _ => h0⟩ ?_ ?_
  · rintro i it it' ⟨s, fine, w⟩ hi e ⟨h1, h2⟩
    cases fine
    · rw [hf i it it' s w e]
      rw [Verdict, if_neg (by simp)] at h1
      obtain ⟨j, hj, h⟩ := h1
      exact (spec_ok _).2 ⟨_, rfl, by rw [Verdict, if_neg (by simp)]; exact ⟨j, by omega, h⟩, by simp⟩
    · rw [Verdict, if_pos rfl] at h1
      refine spec_mono (hs i it it' s w hi e (h2 rfl)) ?_
      rintro _ (⟨a, s', rfl, b⟩ | ⟨a, s', rfl⟩)
      · refine ⟨_, rfl, ?_, fun _ => b⟩
        rw [Verdict, if_pos rfl]
        exact fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h1 j) fun c => c ▸ a
      · exact ⟨_, rfl, by rw [Verdict, if_neg (by simp)]; exact ⟨_, by omega, a, h1, rfl⟩, by simp⟩
  · rintro it it' x e h
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- A loop that pushes one value at each turn. -/
theorem push_loop {T : Type} [Inhabited T] (n : Usize) (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop)
    (hs : ∀ (i : Usize) it it' s, i.val < n.val → nextOf it = ok (some i, it') → s.val.length = i.val → body (it, s) ⦃ r =>
      ∃ s' x, r = cont (it', s') ∧ s'.val = s.val ++ [x] ∧ P i.val x ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new T) ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun i x => x.val.length = i ∧ ∀ j < i, P j x.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' s hi e h1) ?_
    rintro _ ⟨s', x, rfl, a, b⟩
    refine ⟨_, rfl, by simp [a, h1], fun j hj => ?_⟩
    rw [a]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
    · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact h2 j c
    · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_right (by omega)]; simpa [c, h1] using b
  · rintro it it' x e h
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The list holds i values, each as P says. -/
def Kept {T : Type} [Inhabited T] (P : ℕ → T → Prop) (i : ℕ) (l : List T) : Prop := l.length = i ∧ ∀ j < i, P j l[j]!
theorem Kept.push {T : Type} [Inhabited T] {P : ℕ → T → Prop} {i : ℕ} {l : List T} (h : Kept P i l) {x : T} (hx : P i x) :
    Kept P (i + 1) (l ++ [x]) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  have := h.1
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
  · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact h.2 j c
  · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_right (by omega)]; simpa [c, h.1] using hx

variable {S : SignerSet (G φ κ)}
theorem count (S : SignerSet (G φ κ)) : (listOf S.1).length = ρ.t := (listOf_length S.1).trans S.2
theorem party_at {l : List U16} (h : AreParties l (listOf S.1)) {m : ℕ} (hm : m < (listOf S.1).length) :
    IsParty l[m]! (listOf S.1)[m] := by
  rw [IsParty, ← nats_get, h, getElem!_pos _ m (by simpa using hm)]; simp
theorem parties_len {l : List U16} (h : AreParties l (listOf S.1)) : l.length = ρ.t := by
  rw [← count S]; simpa using congrArg List.length h
theorem entry_at {v : List (alloc.vec.Vec U8)} (h : v.length = ρ.t) {m : ℕ} (hm : m < (listOf S.1).length) :
    entry v (listOf S.1) (listOf S.1)[m] = bytes (v[m]!).val := by
  have : m < v.length := by rw [h, ← count S]; exact hm
  rw [entry, (listOf_nodup S.1).idxOf_getElem, getElem!_pos v m this]
  simp [owned, this]
theorem map_eq {T β : Type} [Inhabited T] {v : List T} {f : T → β} {g : Fin ρ.n → β} (h : v.length = ρ.t)
    (e : ∀ m (hm : m < (listOf S.1).length), f v[m]! = g (listOf S.1)[m]) : v.map f = (listOf S.1).map g :=
  List.ext_getElem (by simp [h, S.2]) fun m h1 h2 => by
    have := e m (by simpa using h2)
    rw [getElem!_pos v m (by simpa using h1)] at this
    simpa using this
theorem map_at {T β : Type} [Inhabited T] {v : List T} {f : T → β} {g : Fin ρ.n → β} (e : v.map f = (listOf S.1).map g)
    {m : ℕ} (hm : m < (listOf S.1).length) : f v[m]! = g (listOf S.1)[m] := by
  have hl : v.length = (listOf S.1).length := by simpa using congrArg List.length e
  have := List.getElem_of_eq e (i := m) (by simpa [hl] using hm)
  rw [getElem!_pos v m (hl ▸ hm)]
  simpa using this
theorem mem_at {m : ℕ} (hm : m < (listOf S.1).length) : (listOf S.1)[m] ∈ S.1 := (mem_listOf ..).1 (List.getElem_mem hm)
/-- The verdict of a loop over the members names the first member that fails. -/
theorem Verdict.naming {l : List U16} (hl : AreParties l (listOf S.1)) {fails : Fin ρ.n → Prop} {good : ℕ → Prop}
    (hg : ∀ m (hm : m < (listOf S.1).length), good m ↔ ¬ fails (listOf S.1)[m]) {fine : Bool} {w : Abort}
    (h : Verdict ρ.t good (fun m => .Party l[m]!) fine w) :
    naming (φ := φ) (κ := κ) (listOf S.1) fails = if fine then none else some (why w) := by
  unfold Verdict at h
  unfold Tie.naming
  split_ifs at h ⊢
  · rw [List.find?_eq_none.2, Option.map_none]
    intro j hj
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    simpa using (hg m hm).1 (h m (count S ▸ hm))
  · obtain ⟨m, hm, a, b, rfl⟩ := h
    have hm' : m < (listOf S.1).length := count S ▸ hm
    rw [List.find?_eq_some_iff_getElem.2 ⟨by simpa using (hg m hm').not.1 a, m, hm', rfl, fun k hk => by
      simpa using (hg k (by omega)).1 (b k hk)⟩, Option.map_some, why, party_at hl hm']
    rfl
/-- The same, with nobody named if a value is empty. -/
theorem Verdict.judging {l : List U16} (hl : AreParties l (listOf S.1)) {fails : Fin ρ.n → Prop} {good : ℕ → Prop}
    (hg : ∀ m (hm : m < (listOf S.1).length), good m ↔ ¬ fails (listOf S.1)[m]) {fine : Bool} {w : Abort}
    (h : Verdict ρ.t good (fun m => .Party l[m]!) fine w) {v} :
    Tie.judging (φ := φ) (κ := κ) (listOf S.1) v fails = if fine then none else some (why (Rime.Tie.Heard.quiet v w)) := by
  rw [Tie.judging, Verdict.naming hl hg h]
  cases fine
  · simp only [Bool.false_eq_true, if_false, Option.map_some, Rime.Tie.Heard.quiet]; split <;> rfl
  · rfl
theorem why_sent (j : U16) (b : Slice U8) : why (Rime.Tie.Heard.sent j b) = sender j.val b := by
  unfold Rime.Tie.Heard.sent sender; split <;> rfl
theorem sum_list {M : Type} [AddCommMonoid M] (f : Fin ρ.n → M) :
    ∑ m ∈ Finset.range ρ.t, (((listOf S.1)[m]?).map f).getD 0 = ∑ j ∈ S.1, f j := by
  rw [← count S, ← Fin.sum_univ_eq_sum_range fun m => (((listOf S.1)[m]?).map f).getD 0]
  simp only [Fin.is_lt, getElem?_pos, Option.map_some, Option.getD_some]
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map, ← List.sum_toFinset _ (listOf_nodup S.1)]
  congr 1; ext j; simp

theorem ready_spec (x : coordinator.Session) (k : U8) (n : Usize) : coordinator.Session.ready x k n =
    ok (if x.stage.val ≠ k.val ∨ n.val ≠ x.members.val.length then .Err .Refused else .Ok ()) := by
  unfold coordinator.Session.ready
  by_cases a : x.stage.val = k.val
  · by_cases b : n.val = x.members.val.length
    · rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by simp [a, b])]
    · rw [if_neg (by scalar_tac), if_pos (by scalar_tac), if_pos (.inr b)]
  · rw [if_pos (by scalar_tac), if_pos (.inl a)]
theorem ready_for_eq (x : coordinator.Session) (y : group.Group) (k : U8) (n : Usize) : coordinator.Session.ready_for x y k n =
    if dig x.gid = dig y.gid then coordinator.Session.ready x k n else ok (.Err .Refused) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (same_spec x.gid.to_slice y.gid.to_slice)
  have same : x.gid.to_slice.val = y.gid.to_slice.val ↔ dig x.gid = dig y.gid := by
    rw [to_slice_val, to_slice_val, ← inj_B, Sess.dig_bytes, Sess.dig_bytes, Rust.bytes_inj]
  unfold coordinator.Session.ready_for
  simp only [Std.lift, bind_tc_ok, e, hb, decide_eq_true_eq, same]
theorem addressed_spec (hs : Slice (Array U8 64#usize)) (tail : Slice U8) (h : 64 + tail.val.length ≤ Usize.max) :
    coordinator.addressed hs tail ⦃ r => owned r.val = hs.val.map fun a => bytes a.val ++ bytes tail.val ⦄ := by
  unfold coordinator.addressed coordinator.addressed_loop
  refine spec_mono (push_loop _ _ (fun j x => x.val = (hs.val[j]!).val ++ tail.val) ?_ ?_) fun r ⟨a, b⟩ => ?_
  · intro i it it' s hi e hl
    unfold coordinator.addressed_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index _ i (by simpa using hi)) fun a ha => spec_bind (pack_join_spec _ _ (by simpa using h)) fun v hv => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h', by rw [hv, ha]; simp⟩
  · intro it it' x e
    unfold coordinator.addressed_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · have a : r.val.length = hs.val.length := by simpa using a
    refine List.ext_getElem (by simp [owned, a]) fun j h1 h2 => ?_
    have hj : j < hs.val.length := by simpa using h2
    have := b j (by simpa using hj)
    rw [getElem!_pos r.val j (by omega), getElem!_pos hs.val j hj] at this
    simp [owned, this]

theorem zeros_spec (n : Usize) : arith.zeros n ⦃ v => v.val.length = n.val ∧ ∀ i < 256 * n.val, coef v.val i = 0 ⦄ := by
  unfold arith.zeros
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 (Array.repeat 256#usize 0#i32) fun _ _ => rfl)
  refine spec_mono (alloc.vec.from_elem_spec _ _ n e) fun v hv => ⟨by rw [hv.1, List.length_replicate], fun i hi => ?_⟩
  rw [coef, hv.1, getElem!_pos (List.replicate ..) _ (by simp; omega), List.getElem_replicate, co1, Steer.repeat_get _ _ (show i % 256 < 256 by omega)]
  rfl

/-! ## Packed cells -/
theorem take_wraps {K : ℕ} (b : Slice U8) (n : Usize) (hn : n.val = 6 * K) (x : Fin K → Wrap 1) (h : bytes b.val = wraps x) :
    pack.take b 10#u32 n ⦃ v => AreWraps v.val x ⦄ := by
  have hl : b.val.length = 1920 * K := by rw [← Rust.bytes_length, h, wraps_length]
  refine spec_mono (pack_take_spec b _ n (by simp) (by simp [hn, hl]; omega)) fun v ⟨a, c, _⟩ => ⟨a.trans hn, fun k i => ?_⟩
  have := k.isLt; have := i.isLt
  rw [c _ (by omega), h, ← field_wraps, show 1536 * k.val + i.val = 8 * (192 * k) + i by ring, field_shift]
  congr 2; simp; ring
theorem put_wraps {K : ℕ} (v : Slice Poly) {x : Fin K → Wrap 1} (hv : AreWraps v.val x) (h : K ≤ 256) :
    pack.put (alloc.vec.Vec.new U8) v 10#u32 ⦃ r => bytes r.val = wraps x ⦄ := by
  have := Sess.big
  refine spec_mono (pack_put_spec _ v _ (by simp) (by simp [hv.1]; omega)) fun r hr => ?_
  rw [hr, ← bitPack_wraps x (fun i => (coef v.val i % 2 ^ 10).toNat) (fun k i => ?_) (n := v.length * 256) (by simp [hv.1]; ring)]
  · rfl
  · have := wrap_lt (x k i)
    rw [hv.2]; omega
theorem add_wraps {K : ℕ} (v acc : Slice Poly) {x y : Fin K → Wrap 1} (hv : AreWraps v.val x) (ha : AreWraps acc.val y) :
    pack.add_wrapped 1#i32 v 10#u32 acc ⦃ r => AreWraps r.val (y + x) ⦄ := by
  refine spec_mono (pack_add_wrapped_spec _ v acc _ (by simp) (hv.1.trans ha.1.symm)) fun r ⟨a, c⟩ => ⟨a.trans ha.1, fun k i => ?_⟩
  have := k.isLt; have := i.isLt
  rw [c _ (by rw [show acc.length = 6 * K from ha.1]; omega), hv.2, ha.2, Pi.add_apply, Pi.add_apply, ZMod.val_add]
  simp [bits_one]
end Coord
end Rime.Tie
