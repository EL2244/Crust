import Refine.FrazilRobust.Proof.Ahead.Pass
/-! # All attempts at the pass -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (at_vec)

/-- The first k items of u and the later items of v. -/
def mix {α : Type} (k : ℕ) (u v : List α) : List α := u.take k ++ v.drop k
section
variable {α : Type} {k : ℕ} {u v : List α}
theorem mix_zero : mix 0 u v = v := by simp [mix]
theorem mix_all (h : u.length = v.length) : mix v.length u v = u := by simp [mix, ← h]
theorem mix_length (h : u.length = v.length) : (mix k u v).length = v.length := by simp [mix]; omega
theorem mix_at (h : u.length = v.length) (hk : k < v.length) : (mix k u v)[k]? = some v[k] := by
  rw [mix, List.getElem?_append_right (by simp)]; simp [show min k u.length = k by omega, hk]
theorem mix_set (h : u.length = v.length) (hk : k < v.length) : (mix k u v).set k u[k] = mix (k + 1) u v := by
  rw [mix, mix, List.set_append_right _ _ (by simp), List.drop_eq_getElem_cons hk, Batch.take_next u (h ▸ hk), List.length_take,
    show min k u.length = k by omega, Nat.sub_self, List.set_cons_zero, List.append_assoc]; rfl
theorem mix_same (h : u.length = v.length) (hk : k < v.length) (e : u[k] = v[k]) : mix k u v = mix (k + 1) u v := by
  rw [← mix_set h hk, e]
  obtain ⟨l, a⟩ := List.getElem?_eq_some_iff.1 (mix_at h hk)
  rw [← a, List.set_getElem_self]
end

/-- The reply and the state after a step in a batch or run. After a refusal the code has left its stage. -/
def After (h₀ : Holder) (r : Res (alloc.vec.Vec U8)) (A : Ahead) (h : Holder) (st : stock.Stock) (x : Except Abort Bytes × Bench) : Prop :=
  Matches (bytes ·.val = ·) r x.1 ∧ h = x.2.holder ∧ st.val = x.2.shelf ∧ h = { h₀ with signer := h.signer } ∧
    match x.1 with | .ok _ => A = x.2.work ∧ FitBench x.2 | .error _ => A = (off x.2).work ∧ Core x.2
theorem formed_list {b : Bench} (C : Core b) (F : b.AllFormed) (h : 0 < b.work.source.order.attempts.val) :
    ∃ l : List Nonce, b.work.nonces.val = l.map some ∧ l.length = b.work.source.order.attempts.val ∧ ∀ y (hy : y < l.length), b.Drew y l[y] ∧ b.Formed y l[y] := by
  have len : b.work.nonces.val.length = b.work.source.order.attempts.val := C.nonces.1.resolve_left fun c => by
    obtain ⟨n, hn, -⟩ := F 0 h
    rw [held_nil (A := b.work) c] at hn; cases hn
  have hl := all_some (l := b.work.nonces.val) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨n, hn, -⟩ := F y (len ▸ hy)
    rw [(List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 hn)).2]; rfl
  generalize b.work.nonces.val.reduceOption = l at hl
  refine ⟨_, hl, by rw [← len, hl]; simp, fun y hy => ?_⟩
  obtain ⟨n, hn, f⟩ := F y (by rw [← len, hl]; simpa using hy)
  obtain rfl : n = _ := Option.some.inj (hn.symm.trans ((held_at hl y).trans (List.getElem?_eq_getElem hy)))
  exact ⟨C.nonces.2 y _ hn, f⟩
theorem held_modify {m : Shelf} {first i} (h : m.batch first = some i) {f : stock.Held → stock.Held} (hf : ∀ x, (f x).digest = x.digest) :
    Shelf.held (m.modify i f) first = some (f (m[i]'(batch_lt h))) := by
  rw [Shelf.held, batch_modify m first i hf, h, Option.bind_some, List.getElem?_modify_eq, List.getElem?_eq_getElem (batch_lt h)]; rfl
theorem reduce_some {α : Type} (l : List α) : (l.map some).reduceOption = l := by simp [List.reduceOption]

variable [X : Ext] [L : Laws]
theorem pass_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (C : Core b) (F : b.AllFormed) (T : b.Tied) (pos : 0 < b.work.source.order.attempts.val)
    (st : stock.Stock) (hs : st.val = b.shelf) (shown : alloc.vec.Vec (alloc.vec.Vec U32)) {e} (he : shown.val.map (nats ·.val) = (List.range b.work.source.order.attempts.val).map e)
    (small : ∀ y < b.work.source.order.attempts.val, Bounded 256 (2 ^ 17) (e y)) :
    Follows (Ahead.pass (off b).work b.holder st shown) (fun y => After b.holder y.1 y.2.1 b.holder y.2.2) (passes e) b := by
  have R := holder_row H
  have I : IsSource b.group b.work.source := C.source.1
  have N := (counts_of W R.robust I).attempts
  obtain ⟨l, hl, ll, good⟩ := formed_list C F pos
  unfold passes Ahead.pass Ahead.pass_loop
  simp only [lift_eq, bind_tc_ok]
  refine .get (.step (batch_spec st _) fun o ho => ?_)
  rw [hs] at ho
  rcases o with _ | i
  · have ho : b.shelf.batch (bytes b.work.digest.val) = none := ho.symm
    refine .clear (fun _ c => by rw [ho] at c; cases c) fun _ c => ?_
    rw [ho] at c; cases c
    exact (spec_ok _).2 ⟨rfl, rfl, hs, rfl, rfl, C⟩
  have ho : b.shelf.batch (bytes b.work.digest.val) = some i.val := ho.symm
  refine .clear (fun _ c => ?_) fun _ c => by rw [ho] at c; cases c
  rw [ho] at c; cases c
  have hi := batch_lt ho
  have src := T _ (held_of ho)
  have fit := C.shelf.2.1 _ (List.getElem_mem hi)
  generalize eh : b.shelf[i.val] = held at src fit
  have la : held.attempts.val.length = l.length := by rw [fit.attempts.1, src, ll]
  have ls : shown.val.length = l.length := by simpa [ll] using congrArg List.length he
  refine .becomes (.pure (spec_bind (room_spec W H _ I (by simp [off, hl]; omega)) fun _ _ => ?_))
  rw [← bind_assoc, hl, reduce_some]
  refine spec_bind (modulus_spec W) fun x hx => ?_
  generalize eu : (l.zipIdx.map fun x => if x.2 ∈ nats b.work.audited.val then some x.1 else none) = u
  generalize ev : ((held.attempts.val.zip l.zipIdx).map fun x => if x.2.2 ∈ nats b.work.audited.val then x.1 else some (waitingOn x.2.1 (e x.2.2))) = v
  have lu : u.length = (l.map some).length := by simp [← eu]
  have lv : v.length = held.attempts.val.length := by simp [← ev, la]
  refine spec_bind (index_loop _ (fun k (s : Ahead × stock.Stock × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec U8 × Bool) => s.2.2.2.2 = true ∧
    s.1 = { (off b).work with nonces := s.1.nonces } ∧ s.1.nonces.val = mix k u (l.map some) ∧
    (∃ a, a.val = mix k v held.attempts.val ∧ s.2.1.val = b.shelf.set i.val { held with attempts := a }) ∧ s.2.2.1.val.length = l.length ∧
    (∀ j ≥ k, s.2.2.1.val[j]? = shown.val[j]?) ∧ bytes s.2.2.2.1.val = (l.zipIdx.take k).flatMap (fun x => sentAtPass b x.2 x.1) ∧
    s.2.2.2.1.val.length ≤ 2 ^ 14 * k ∧ ∀ j < k, ∀ n ∈ l[j]?, FitReady (waitingOn n (e j)))
    (fun s => s.2.2.2 = true ∧ s.1 = { (off b).work with nonces := vec u } ∧ s.2.1.val = b.shelf.set i.val { held with attempts := vec v } ∧
      bytes s.2.2.1.val = l.zipIdx.flatMap (fun x => sentAtPass b x.2 x.1) ∧ ∀ j < l.length, ∀ n ∈ l[j]?, FitReady (waitingOn n (e j))) _ _ _ (by simp)
    ⟨rfl, rfl, hl.trans mix_zero.symm, ⟨_, mix_zero.symm, by rw [← eh]; exact hs.trans (List.set_getElem_self hi).symm⟩, ls, fun _ _ => rfl, rfl, by simp, by simp⟩ ?_ ?_) ?_
  · rintro j it it' ⟨A, st', sh, out, _⟩ hj en ⟨rfl, eA, nA, ⟨a, ea, es⟩, lsh, hsh, eo, lo, ready⟩
    dsimp only at eA nA es lsh hsh eo lo
    have hj : j.val < l.length := by simpa [off, hl] using hj
    have li : i.val < st'.val.length := by rw [es]; simpa using hi
    have shj : sh.val[j.val] = shown.val[j.val] := Option.some.inj (by rw [← List.getElem?_eq_getElem, hsh _ le_rfl, List.getElem?_eq_getElem])
    have ej : nats shown.val[j.val].val = e j.val := by simpa [hj, ls, ← ll] using congrArg (·[j.val]?) he
    simp only [Ahead.pass_loop.body, en, bind_tc_ok, uncurry_apply_pair, if_true, at_mut sh j (by omega), take_vec, at_mut st' i li, shj,
      show st'.val[i.val] = { held with attempts := a } by simp [es]]
    refine spec_bind (pass_one_spec W H I hx A (by rw [eA]; exact ⟨rfl, rfl⟩) _ j (by omega) (by rw [ea, mix_length lv]; omega) (n := l[j.val])
      (by rw [nA, mix_at lu (by simpa using hj)]; simp) (good _ hj).1 (good _ hj).2 _ (sized_of (ej ▸ small _ (by omega))) out (by omega)) ?_
    rintro ⟨_, A', held', out'⟩ ⟨rfl, eo', lo', fit', h⟩
    rw [ej] at fit' h
    have u1 : u[j.val]'(by simpa [lu] using hj) = if j.val ∈ nats b.work.audited.val then some l[j.val] else none := by simp [← eu]
    have v1 : v[j.val]'(by omega) = if j.val ∈ nats b.work.audited.val then held.attempts.val[j.val] else some (waitingOn l[j.val] (e j.val)) := by simp [← ev]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_, ⟨held'.attempts, ?_, ?_⟩, by simpa using lsh, fun k hk => by simp [← hsh k (by omega), show j.val ≠ k by omega],
      by rw [eo', eo, Batch.take_next _ (by simpa using hj)]; simp, by dsimp only; omega, Nat.forall_lt_succ_right.2 ⟨ready, by simpa [hj] using fit'⟩⟩ <;>
      split at h <;> obtain ⟨rfl, rfl⟩ := h <;> rename_i c
    · exact eA
    · rw [eA]
    · rw [nA, mix_same lu (by simpa using hj) (by simp [u1, c])]
    · rw [← mix_set lu (by simpa using hj), u1, if_neg c, ← nA]; simp
    · rw [ea, mix_same lv (by omega) (by simp [v1, c])]
    · rw [← mix_set lv (by omega), v1, if_neg c, ← ea]; simp
    · simp [es]
    · simp [es]
  · rintro it it' ⟨A, st', sh, out, _⟩ en ⟨rfl, eA, nA, ⟨a, ea, es⟩, -, -, eo, -, ready⟩
    have len : (alloc.vec.Vec.len (off b).work.nonces).val = l.length := by simp [off, hl]
    rw [len] at nA ea eo ready
    simp only [Ahead.pass_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_, by rwa [List.take_of_length_le (by simp)] at eo, ready⟩
    · rw [← toVec_of (nA.trans (by simpa using mix_all lu))]; exact eA
    · rw [← toVec_of (ea.trans (la ▸ mix_all lv))]; exact es
  rintro ⟨_, st', out, _⟩ ⟨rfl, rfl, es, eo, ready⟩
  have li : i.val < st'.val.length := by rw [es]; simpa using hi
  simp only [uncurry_apply_pair, if_true, at_mut st' i li, bind_tc_ok, open_slice_eq, show st'.val[i.val] = { held with attempts := vec v } by simp [es]]
  have nu : (vec u).val = u := toVec_val (by simp [lu]; omega)
  have held' (y : ℕ) (n) (h : u[y]?.join = some n) : l[y]? = some n := by
    simp only [← eu, List.getElem?_map, Option.join_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    split at h <;> cases h
    simp only [List.getElem?_zipIdx, Option.map_eq_some_iff] at hz
    obtain ⟨_, h, rfl⟩ := hz; exact h
  refine (spec_ok _).2 ⟨eo, rfl, ?_, rfl, rfl, fit_modify C.shelf _ (fun _ => rfl) (fun _ => rfl) fun z hz => ?_, ⟨I, ?_⟩, ⟨.inr (by simp [nu, lu, ll]), fun y n hn => ?_⟩,
    C.kits, C.audited, fun z hz => ?_, by simp [nu, lu, ll], fun y hy => ?_⟩
  · rw [alloc.vec.Vec.set_val_eq, es, List.set_set, ← set_modify hi, eh, ev]
  · obtain rfl : held = z := by simpa [off, hi, eh] using hz
    refine ⟨fit.source, ?_, fit.kits, fit.coins⟩
    simp only [ev, toVec_val (l := v) (by omega)]
    refine ⟨lv.trans fit.attempts.1, fun a ha => ?_⟩
    obtain ⟨⟨x, n, j⟩, hx, h⟩ := List.mem_map.1 (ev ▸ ha)
    have := List.mk_mem_zipIdx_iff_getElem?.1 (List.of_mem_zip hx).2
    split at h
    · exact fit.attempts.2 a (h ▸ (List.of_mem_zip hx).1)
    · cases h; exact ready j (List.getElem?_eq_some_iff.1 this).1 n this
  · rintro _ ⟨⟩
    refine ⟨by simp [nu, lu]; omega, fun n hn => .inr ?_⟩
    obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 (nu ▸ hn)
    obtain ⟨hy', rfl⟩ := List.getElem?_eq_some_iff.1 (held' y n (by rw [hy]; rfl))
    exact ⟨(good y hy').2.2.1, (good y hy').2.1.1⟩
  · obtain ⟨hy, rfl⟩ := List.getElem?_eq_some_iff.1 (held' y n (nu ▸ hn))
    exact (good y hy).1
  · dsimp only at hz
    rw [held_modify ho (by exact fun _ => rfl), eh] at hz
    cases hz; exact src
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have lt : z.val < l.length := ll ▸ C.audited.2.2 z hz
    exact ⟨l[z.val], show (vec u).val[z.val]?.join = _ by rw [nu, ← eu]; simp [lt, show z.val ∈ nats b.work.audited.val from hy], (good _ lt).2⟩

end Refine.FrazilRobust.Proof.Ahead
