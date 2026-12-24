import Refine.GlazeKeygen.Proof.Setup
import Refine.GlazeKeygen.Proof.Draws
/-! # Short calls of a run -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen ControlFlow
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left run_bind run_need run_orElse run_pure run_done branch_ok branch_err residual_err)
open Refine.Pingo.Kg (Hx Has links padded take_at cut_slice nats_get hashed_length finish_spec digest32_spec digest64_spec)
open pingo (Abort)
open List (range)

/-! ## Seeds by blocks of 32 bytes -/
theorem block_get (b : Bytes) (m t : ℕ) : (slice b 32 m)[t]? = if t < 32 then b[32 * m + t]? else none := by
  simp [slice, List.getElem?_take]
theorem block_set (l w : List U8) (x m : ℕ) (hw : w.length = 32) (hx : 32 * x + 32 ≤ l.length) :
    slice (bytes (l.setSlice! (32 * x) w)) 32 m = if m = x then bytes w else slice (bytes l) 32 m := by
  refine List.ext_getElem? fun t => ?_
  by_cases c : t < 32
  · rw [block_get, if_pos c]
    split
    · subst m
      rw [bytes, bytes, List.getElem?_map, List.getElem?_map, List.setSlice!_getElem?_middle _ _ _ _ (by omega)]
      congr 2; omega
    · rw [block_get, if_pos c, bytes, bytes, List.getElem?_map, List.getElem?_map, List.setSlice!_getElem?_same _ _ _ _ (by omega)]
  · rw [block_get, if_neg c]
    split
    · rw [List.getElem?_eq_none (by simp; omega)]
    · rw [block_get, if_neg c]
theorem flat_of_blocks (l : List ℕ) (f : ℕ → Bytes) (v : Bytes) (h1 : v.length = 32 * l.length) (h : ∀ m < l.length, slice v 32 m = f l[m]!) :
    v = l.flatMap f ∧ ∀ H ∈ l, (f H).length = 32 := by
  have a : ∀ H ∈ l, (f H).length = 32 := fun H hH => by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hH
    rw [← getElem!_pos l m hm, ← h m hm]; simp [slice]; omega
  exact ⟨Pingo.Kg.flat_ext l f a v h1 fun m hm b hb => by rw [← h m hm, block_get, if_pos hb], a⟩
theorem seed_at (l : List ℕ) (f : ℕ → Bytes) (hf : ∀ H ∈ l, (f H).length = 32) (m : ℕ) (hm : m < l.length) : slice (l.flatMap f) 32 m = f l[m]! := by
  refine List.ext_getElem? fun b => ?_
  rw [block_get]
  split
  · exact Pingo.Kg.flat_get l f hf m b hm ‹_›
  · rw [List.getElem?_eq_none (by rw [hf _ (Pingo.Sto.bang_mem hm)]; omega)]
theorem padded_join (f : Flow) (a b : Bytes) : padded f (a ++ b) = padded f a ++ Pingo.xor b (read f a.length b.length) := by
  have e : read f 0 (a.length + b.length) = read f 0 a.length ++ read f a.length b.length := by
    simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, zero_add]
  rw [padded, List.length_append, e, Pingo.xor, List.zipWith_append (by simp [Mldsa.read])]; rfl
theorem block_padded (f : Flow) (a : Bytes) (t : ℕ) (h : 32 * t + 32 ≤ a.length) :
    slice (padded f a) 32 t = Pingo.xor (slice a 32 t) (read f (32 * t) 32) := by
  refine List.ext_getElem? fun b => ?_
  rw [block_get]
  split
  · rw [Pingo.Kg.padded_get _ _ _ (by omega)]
    simp [-List.ofFn_succ, Pingo.xor, List.getElem?_zipWith, block_get, *, Mldsa.read, List.getElem?_eq_getElem (show 32 * t + b < a.length by omega)]
  · rw [List.getElem?_eq_none (by simp [Pingo.xor, Mldsa.read]; omega)]
/-- The places of the seeds that j deals. -/
def Held.places (k : Held) (j : ℕ) : List ℕ := (range k.held.length).filter fun x => k.c.dealer k.held[x]! = j
theorem places_map (k : Held) (j : ℕ) : (k.places j).map (k.held[·]!) = k.held.filter (k.c.dealer · = j) := by
  conv_rhs => rw [show k.held = (range k.held.length).map (k.held[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h]]
  rw [List.filter_map]; rfl
theorem mem_places {k : Held} {j m : ℕ} : m ∈ k.places j ↔ m < k.held.length ∧ k.c.dealer k.held[m]! = j := by simp [Held.places]
theorem places_nodup (k : Held) (j : ℕ) : (k.places j).Nodup := List.nodup_range.filter _
theorem held_few {k : Held} (h : Facts k.c) (hi : k.i < k.c.N) : k.held.length ≤ 2 ^ 20 := by
  have := h.sizes; have m : k.c.m = k.c.N - k.c.T + 1 := rfl
  rw [held_eq (by omega) hi (by omega), List.length_map, Held.level, lex_length]
  exact h.counts.1 _ (by omega)
theorem others_count {k : Held} (h : Facts k.c) (hi : k.i < k.c.N) : k.others.length = k.c.N - 1 := by
  rw [others_eq h.sizes.2.2.1 hi]; simp
theorem other_at {k : Held} (h : Facts k.c) (hi : k.i < k.c.N) {a : ℕ} (ha : a < k.c.N - 1) : k.others[a]! = other k.i a := by
  rw [others_eq h.sizes.2.2.1 hi, Pingo.range_get _ _ _ ha]
theorem other_below {i a N : ℕ} (ha : a < N - 1) : other i a < N := by unfold other; split <;> omega

variable [pingo.Keys]

theorem keyed_spec (l : String) (s : Str) (hs : Pingo.Named s l) (nm : Digest) (ends : Std.Array Usize 2#usize) (a b : ℕ) (he : nats ends.val = [a, b])
    (more ct : Slice U8) (ss) : run.keyed s nm ends more ct ss ⦃ x => Hx x l (Run.keyed (bytes nm.val) a b (bytes more.val) (bytes ct.val, bytes ss.val)) ⦄ := by
  unfold run.keyed
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step with number_spec i as ⟨u, hu⟩
  step as ⟨j, hj⟩
  step with number_spec j as ⟨v, hv⟩
  have ei : i.val = a := by rw [hi, nats_get he]; rfl
  have ej : j.val = b := by rw [hj, nats_get he]; rfl
  refine spec_mono (hash_spec l s hs _) fun r hr => ?_
  simpa [Run.keyed, hu, hv, ei, ej] using hr
theorem draw_is (N : Usize) (x : run.KeyGen) (r : Run) (h : bytes x.run.val.val = r.run) (kind : U8) (n : Usize) :
    run.KeyGen.draw N x kind n ⦃ y => bytes y.val.val = r.draw kind.val n.val N.val ⦄ := by
  unfold run.KeyGen.draw
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Pingo.Nm.full_index]
  refine spec_bind (hash_spec "glaze/key-draw" _ (labels _ (by decide)) _) fun y hy => ?_
  refine spec_mono (secret_spec hy _) fun z hz => ?_
  rw [hz, Run.draw]; congr 1
  have e : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 n)).val = le 4 n.val := by
    rw [u32_to_le, UScalar.cast_val_eq, ← Pingo.Nm.le_mod 4 n.val]; rfl
  simp [e, h, le_one]
theorem other_spec (x : run.KeyGen) (a : Usize) (ha : a.val < 25) : x.other a ⦃ j => j.val = other x.i.val a.val ⦄ := by
  unfold run.KeyGen.other other
  simp only [lift, bind_tc_ok]
  by_cases c : a.val < x.i.val
  · rw [if_pos c, show decide (a ≥ x.i) = false by simpa using c, show core.convert.num.FromUsizeBool.from false = 0#usize from rfl]
    step*
  · rw [if_neg c, show decide (a ≥ x.i) = true by simpa using c, show core.convert.num.FromUsizeBool.from true = 1#usize from rfl]
    step*
theorem view_spec {x s} (h : IsSetup x s) (l : Slice U8) : run.view x l ⦃ r => bytes r.val = s.view (bytes l.val) ⦄ := by
  unfold run.view
  simp only [lift, bind_tc_ok]
  refine spec_bind (hash_spec "glaze/key-view" _ (labels _ (by decide)) _) fun y hy => ?_
  refine spec_mono (digest64_spec hy) fun r hr => ?_
  simpa [Setup.view, h.did] using hr
theorem toss_spec (sid : Digest) (c : Slice U8) : run.toss sid c ⦃ r => bytes r.1.val = (toss (bytes sid.val) (bytes c.val)).take 32 ∧
    bytes r.2.val = (toss (bytes sid.val) (bytes c.val)).drop 32 ⦄ := by
  unfold run.toss
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  refine spec_bind (hash_spec "glaze/key-toss" _ (labels _ (by decide)) _) fun y hy => ?_
  step with finish_spec hy as ⟨t, ht⟩
  step as ⟨t1, a, a1, a2, a3⟩
  step as ⟨t2, b, b1, b2, b3⟩
  obtain ⟨e1, e2⟩ := Pingo.Kg.read_split (cshake "glaze/key-toss" (bytes sid.val ++ bytes c.val)) 32 64
  rw [Pingo.back_val _ _ (by simpa using a1), Pingo.back_val _ _ (by simpa using b1), a2, b2, toss, hashed, e1, e2]
  simp
/-- list reads the values for all and changes the field listed alone. -/
theorem list_spec {x r} (h : Fixed x r) (ho : bytes x.own.val = r.own) {d m} (hd : Left d m) : Runs (x.list d) (r.list m).run fun a y => a.2.2.b = d.b ∧
    match a.1, y with
    | .Ok _, .ok v => Left a.2.2 v.2 ∧ ∃ l, a.2.1 = { x with listed := l } ∧ text l = v.1 ∧ v.1.length = 64 * r.k.c.N
    | .Err e, .error e' => e = e' | _, _ => False := by
  have F := h.setup.1.cls.facts.sizes; have hi := h.i; have hc := h.setup.2
  rw [← hc] at F
  unfold run.KeyGen.list Run.list
  refine Runs.step ?_; step with h.setup.1.cls.n as ⟨n0, h0⟩
  rw [← hc] at h0
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hd n _ (by omega)).bind (fun a r1 a' s1 hb ha h1 _ => ?_) fun e _ hb => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨hb, rfl⟩
  obtain ⟨rfl, la⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  rw [bytes_length] at la
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step ?_; step as ⟨b, hb'⟩
  refine Runs.step ?_; step as ⟨c, hc'⟩
  refine Runs.step ?_; step as ⟨e, he⟩
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  rw [Slice.Insts.CoreCmpPartialEqArray.eq, Pingo.Kg.same_list, bind_tc_ok, ht, cut_slice _ 64 r.k.i _ _ (by omega) (by omega), hv, ho]
  simp only [decide_eq_true_eq]
  split
  · exact Runs.ok ⟨hb, h1, v, rfl, by rw [text, hv], by simpa using la⟩
  · exact Runs.ok ⟨hb, rfl⟩
theorem same_of_spec {x : run.KeyGen} {r : Run} (hs : bytes x.sid.val = r.k.sid) (ends : Std.Array Usize 2#usize) (a b j : ℕ) (he : nats ends.val = [a, b]) (n : Usize)
    (hr : (strs x.roots.val.val)[n.val]? = some (r.pairRoot j)) (l) :
    x.same_of ends n l ⦃ y => Hx y "glaze/key-same" (Run.keyed r.k.sid a b [] (text l.1, bytes l.2.val.val) ++ r.pairRoot j) ⦄ := by
  obtain ⟨v, z⟩ := l
  unfold run.KeyGen.same_of
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (keyed_spec "glaze/key-same" _ (labels _ (by decide)) _ _ a b he ..) fun y hy => ?_
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.1 hr
  have hn' : n.val < x.roots.val.val.length := by simpa [strs] using hn
  step as ⟨w, ew⟩
  refine spec_mono (Pingo.Kg.with_spec hy _) fun u hu => ?_
  rw [← e]
  simpa [hs, text, strs, ew, Std.Array.empty] using hu
theorem cover_spec {pad f p} (hp : Gives pad f p) (a b : Slice U8) (ha : a.length = 32) (hb : b.length = 32) : run.cover pad a b ⦃ pad' y =>
    y.length = 32 ∧ bytes y.val = Pingo.xor (bytes a.val) (read f p 32) ∧ Gives pad' f (p + 32) ⦄ := by
  unfold run.cover
  step as ⟨t, y, h1, h2, h3⟩
  have l : b.val.length = 32 := hb
  have la : a.val.length = 32 := ha
  rw [l] at h1 h2 h3
  have : run.cover_loop ⟨0#usize, 32#usize⟩ a y ⦃ z => z.length = 32 ∧ bytes z.val = Pingo.xor (bytes a.val) (bytes y.val) ⦄ := by
    unfold run.cover_loop
    refine index_loop _ (fun n (z : Slice U8) => z.val.length = 32 ∧ ∀ t < 32, z.val[t]! = if t < n then y.val[t]! ^^^ a.val[t]! else y.val[t]!) _ _ _ _
      (by simp) ⟨h1, by simp⟩ ?_ ?_
    · rintro n it it' z hn e ⟨q1, q2⟩
      have hn : n.val < 32 := hn
      simp only [run.cover_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step with Pingo.Sto.sget a n (by omega) as ⟨u, hu⟩
      step with Pingo.Sto.sget z n (by omega) as ⟨v, hv⟩
      step as ⟨z', hz⟩
      refine ⟨_, rfl, by simp [hz, q1], fun t ht => ?_⟩
      rw [hz, Slice.set_val_eq, Pingo.Sto.bang_set _ _ _ _ (by omega)]
      split
      · subst t; rw [if_pos (by omega), hv, hu, q2 _ hn, if_neg (by omega)]
      · rw [q2 t ht]; exact if_congr (by omega) rfl rfl
    · rintro it it' z e ⟨q1, q2⟩
      simp only [run.cover_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, q1, List.ext_getElem (by simp [Pingo.xor, q1, la, h1]) fun t g1 g2 => ?_⟩
      have ht : t < 32 := by simpa [q1] using g1
      have := q2 t ht
      rw [if_pos (show t < (32#usize).val from ht), getElem!_pos _ t (by omega), getElem!_pos _ t (by omega), getElem!_pos _ t (by omega)] at this
      simp only [Pingo.xor, bytes, List.getElem_zipWith, List.getElem_map, this, Pingo.Kg.byte_xor]
      exact Fin.ext (by rw [Fin.xor_val_of_two_pow (w := 8), Fin.xor_val_of_two_pow (w := 8), Nat.xor_comm])
  step with this as ⟨z, e1, e2⟩
  exact ⟨e1, h2 ▸ e2, h3⟩
theorem held_at {v : List (U32 × U8)} {k : Held} (h : v.map (fun y => (y.1.val, y.2.val)) = k.held.map fun H => (H, k.c.dealer H)) :
    v.length = k.held.length ∧ ∀ m (hm : m < v.length), v[m].1.val = k.held[m]! ∧ v[m].2.val = k.c.dealer k.held[m]! := by
  have l : v.length = k.held.length := by simpa using congrArg List.length h
  refine ⟨l, fun m hm => ?_⟩
  have := congrArg (·[m]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (l ▸ hm), Option.map_some, Option.some_inj, Prod.mk.injEq] at this
  rwa [getElem!_pos k.held m (l ▸ hm)]
theorem dealt_by_spec {k : Held} (v : Slice (U32 × U8)) (h : v.val.map (fun y => (y.1.val, y.2.val)) = k.held.map fun H => (H, k.c.dealer H)) (j : Usize) :
    run.dealt_by v j ⦃ r => nats r.val = k.places j.val ⦄ := by
  obtain ⟨l, g⟩ := held_at h
  unfold run.dealt_by run.dealt_by_loop
  refine index_loop _ (fun n (o : Vec Usize) => nats o.val = (range n).filter fun x => k.c.dealer k.held[x]! = j.val) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro n it it' o hn e q
    have hn : n.val < v.val.length := by simpa using hn
    have lo : o.val.length ≤ n.val := by
      have := congrArg List.length q; simp only [nats, List.length_map] at this
      rw [this]; exact (List.length_filter_le ..).trans (by simp)
    simp only [run.dealt_by_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, b, hab⟩
    have eb : (UScalar.cast .Usize b).val = k.c.dealer k.held[n.val]! := by
      rw [← (g _ hn).2, ← hab]; exact Pingo.Sto.cast_small b (by scalar_tac) (.inl rfl)
    split
    · rename_i c
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      have : k.c.dealer k.held[n.val]! = j.val := by rw [← eb, c]
      rw [List.range_succ, List.filter_append, ← q]; simp [-List.getElem!_eq_getElem?_getD, hw, nats, this]
    · rename_i c
      have : k.c.dealer k.held[n.val]! ≠ j.val := fun x => c (by rw [UScalar.eq_equiv, eb, x])
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, ← q]; simp [-List.getElem!_eq_getElem?_getD, this]
  · rintro it it' o e q
    simp only [run.dealt_by_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [q, Held.places, ← l]; rfl⟩

end Refine.GlazeKeygen
