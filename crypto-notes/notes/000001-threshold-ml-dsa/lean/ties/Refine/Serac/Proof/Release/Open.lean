import Refine.Serac.Proof.Release.Base
/-! # The release at the coordinator -/
noncomputable section
namespace Refine.Serac.Proof.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes Cores)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]
open NunatakCores.Proof.Coord.Sums (is_ok_spec unpackQ_lt)
open NunatakCores.Proof.Sign (hold_get hold_of hold_length)

omit X in
theorem mapM_eq {α β : Type} (g : α → Option β) (d : β) (l : List α) :
    l.mapM g = if ∀ a ∈ l, (g a).isSome then some (l.map fun a => (g a).getD d) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons, ih]
    cases e : g a with
    | none => simp [e]
    | some b =>
      by_cases c : ∀ a ∈ l, (g a).isSome
      · rw [if_pos c, if_pos (by simpa [e] using c)]; simp [e]
      · rw [if_neg c, if_neg (by simpa [e] using c)]; simp
omit X in
theorem take_next {α : Type} (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem h

/-! ## The first three keys -/
theorem add_first_spec (W : Words64) (sums) (part : Slice U8) {x} (hs : IsThree sums x) (hp : part.val.length = 101) :
    release.add_first sums part ⦃ r s => (r = .Ok () ↔ (parseThree (bytes part.val)).isSome) ∧
      IsThree s (x + (parseThree (bytes part.val)).getD 0) ⦄ := by
  obtain ⟨s1, s2, s3⟩ := sums
  unfold release.add_first parseThree
  step as ⟨a, ea⟩
  step with take_f_spec W as ⟨r, hr⟩
  rw [show bytes a.val = ((bytes part.val).drop 32).take 32 by rw [ea]; simp [List.slice, bytes_take, bytes_drop]] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨y, l, rfl, e, hy⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e] using hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨c, ec⟩
  refine spec_bind (decode6 W c) fun r hr => ?_
  rw [ec, bytes_drop] at hr
  rcases Take.cases hr with ⟨rfl, e'⟩ | ⟨z, m, rfl, e', hz⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e, e'] using hs
  simp only [bind_tc_ok]
  have ry : Red y.val := fun w hw => unpackQ_lt e _ (hy ▸ List.mem_map.2 ⟨w, hw, rfl⟩)
  refine spec_bind (decodeK_spec part (by omega)) fun k1 h1 => spec_bind (plusK_spec s1 k1) fun k2 h2 => ?_
  refine spec_bind (plusF_spec s2 y hs.2.1.1 ry) fun f1 h3 => spec_bind (plusSix s3 z hs.2.2 (isSix_of_nats hz (unpackP_lt e'))) fun t h4 => ?_
  have e' : unpackP 6 ((bytes part.val).drop 64) = some m := e'
  refine (spec_ok _).2 ⟨by simp [e, e'], ?_⟩
  simp only [e, e', Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.getD_some]
  exact ⟨h2.trans (congrArg₂ (· + ·) hs.1 h1), ⟨h3.1, h3.2.trans (congrArg₂ (· + ·) hs.2.1.2 (congrArg fOf hy))⟩, h4⟩

/-- The values of a message toward keeper number i, and the bytes of their sums. -/
def toward (i : ℕ) (m : Bytes) : Option (K × F × Six) := parseThree ((m.drop (101 * i)).take 101)
def keyOf (all : List Bytes) (i : ℕ) : Option Bytes := (all.mapM (toward i)).map fun l => three l.sum
structure Summed (i : ℕ) (l : List Bytes) (s : (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six) × Bool) : Prop where
  sums : IsThree s.1 (l.map fun m => (toward i m).getD 0).sum
  good : s.2 = true ↔ ∀ m ∈ l, (toward i m).isSome

theorem first_loop_spec (W : Words64) (all : Slice (alloc.vec.Vec U8)) (count i : Usize) (s0) (hc : count.val = all.val.length) (hi : i.val < 32)
    (ha : ∀ m ∈ all.val, 101 * (i.val + 1) ≤ m.val.length) (h0 : Summed i.val [] (s0, true)) :
    release.first_loop ⟨0#usize, count⟩ all i s0 true ⦃ Summed i.val (strings all.val) ⦄ := by
  have M := Take.usize_max W
  have ln : (strings all.val).length = count.val := by simp [strings, hc]
  unfold release.first_loop
  refine index_loop _ (fun k => Summed i.val ((strings all.val).take k)) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro j it it' ⟨s, good⟩ hj e h
    simp only [release.first_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    have := ha v (ev ▸ List.getElem_mem _)
    refine spec_bind first_spec fun n1 e1 => ?_
    step as ⟨a, ea⟩
    step as ⟨i3, e3⟩
    refine spec_bind first_spec fun n2 e2 => ?_
    step as ⟨b, eb⟩
    rw [e1] at ea; rw [e2, e3] at eb
    step as ⟨p, ep⟩
    refine spec_bind (add_first_spec W s p h.sums (by rw [ep, List.slice, List.length_take, List.length_drop]; omega)) fun ⟨r, s'⟩ ⟨r1, r2⟩ => ?_
    have eg : parseThree (bytes p.val) = toward i.val (strings all.val)[j.val] := by
      rw [ep, List.slice, bytes_take, bytes_drop, ea, eb, show 101 * (i.val + 1) - 101 * i.val = 101 by omega, ev, toward]
      simp only [strings, List.getElem_map]
    rw [eg] at r1 r2
    refine spec_bind (is_ok_spec r) fun c hc' => (spec_ok _).2 ?_
    rw [take_next _ (show j.val < (strings all.val).length by omega)]
    refine ⟨_, rfl, by rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; exact r2, ?_⟩
    simp only [Bool.and_eq_true, List.forall_mem_append, List.forall_mem_singleton]
    exact and_congr h.good (hc'.trans r1)
  · rintro it it' ⟨s, good⟩ e h
    simp only [release.first_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le ln.le] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem firstKeys_spec (W : Words64) (all : Slice (alloc.vec.Vec U8)) (count i : Usize) (hc : count.val = all.val.length) (hi : i.val < 32)
    (ha : ∀ m ∈ all.val, 101 * (i.val + 1) ≤ m.val.length) :
    release.first all count i ⦃ r => Matches Sent r (orElse .Malformed (keyOf (strings all.val) i.val)) ⦄ := by
  have M := Take.usize_max W
  unfold release.first
  refine spec_bind defaultSix_spec fun s0 h0 => spec_bind (first_loop_spec W all count i _ hc hi ha ⟨⟨elK_zero, isF_zero, h0⟩, by simp⟩) ?_
  clear h0
  rintro ⟨⟨k, x, y⟩, good⟩ h
  dsimp only
  refine spec_bind first_spec fun n1 e1 => ?_
  step as ⟨n2, e2⟩
  obtain ⟨h1, h2⟩ := h
  refine spec_bind (encodeK_spec k _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun o1 g1 => ?_
  have l1 : o1.val.length = 32 := by rw [← bytes_length, g1]; simp [alloc.vec.Vec.with_capacity, kBytes_length]
  refine spec_bind (put_f_spec W o1 x (by omega) h1.2.1.1) fun o2 g2 => ?_
  have l2 : o2.val.length = 64 := by rw [← bytes_length, g2]; simp [l1, fBytes_length]
  refine spec_bind (encode6 W y o2 (by omega) h1.2.2) fun o3 g3 => ?_
  rw [keyOf, mapM_eq (toward i.val) 0]
  split
  · rename_i c
    refine (spec_ok _).2 (Take.accept (by rw [if_pos (h2.1 c)]; rfl) ?_)
    show _ = three _
    rw [g3, g2, g1, three, ← h1.1, ← h1.2.1.2]
    simp [alloc.vec.Vec.with_capacity]
  · rename_i c
    exact (spec_ok _).2 (Take.refuse (by rw [if_neg fun h => c (h2.2 h)]; rfl))

/-! ## Wraps -/
def wrapOn (vw : Bytes) (S : List ℕ) (b : Bytes) (x : Bytes × ℕ) : Bytes := underWrap vw S[x.2]! x.1 b
def keysTo (all : List Bytes) (k : ℕ) : List Bytes := (List.range k).map fun i => (keyOf all i).getD []
structure Wrapped (vw : Bytes) (S : List ℕ) (all : List Bytes) (n k : ℕ)
    (s : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8 × Bool) : Prop where
  last : s.2.1.val.length = 32 * n
  few : s.1.val.length ≤ k
  good : s.2.2 = true ↔ ∀ i ∈ List.range k, (keyOf all i).isSome
  keys : s.2.2 = true → strings s.1.val = keysTo all k ∧ bytes s.2.1.val = (keysTo all k).zipIdx.foldl (wrapOn vw S) (.replicate (32 * n) 0)

theorem wraps_spec (W : Words64) (L : view.Limits) (vw : Array U8 64#usize) (S : Slice Usize) (all : Slice (alloc.vec.Vec U8)) {n : ℕ}
    (hn : n = L.profile.cores.f.val + 1) (h1 : n ≤ S.val.length) (h2 : n ≤ 32) (hl : S.val.length = all.val.length)
    (hS : ∀ x ∈ S.val, x.val < 256) (ha : ∀ m ∈ all.val, 101 * n ≤ m.val.length) :
    release.wraps L vw S all ⦃ r => Matches (fun x keys => strings x.1.val = keys ∧ x.2.val.length = 32 * n ∧
      bytes x.2.val = keys.zipIdx.foldl (wrapOn (bytes vw.val) (nats S.val)) (.replicate (32 * n) 0)) r
      (orElse .Malformed ((List.range n).mapM (keyOf (strings all.val)))) ⦄ := by
  have M := Take.usize_max W
  unfold release.wraps release.wraps_loop
  step as ⟨c, ec⟩
  step as ⟨len, el⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨v, hv, _⟩
  have ec : c.val = n := by omega
  refine spec_bind (index_loop _ (Wrapped (bytes vw.val) (nats S.val) (strings all.val) n) (Wrapped (bytes vw.val) (nats S.val) (strings all.val) n n)
    _ _ _ (by simp) ⟨by simp [hv, el, ec], by simp, by simp, fun _ => ⟨rfl, by simp [hv, el, ec, bytes, byte, keysTo]⟩⟩ ?_ ?_) ?_
  · rintro i it it' ⟨keys, last, good⟩ hi e h
    simp only [release.wraps_loop.body, e, bind_tc_ok]
    refine spec_bind (firstKeys_spec W all _ i (by simpa using hl) (by omega) fun m hm => (by have := ha m hm; nlinarith)) fun r hr => ?_
    have few : keys.val.length ≤ i.val := h.few
    rcases Take.cases hr with ⟨rfl, e'⟩ | ⟨y, b, rfl, e', hy⟩
    · refine (spec_ok _).2 ⟨_, rfl, h.last, Nat.le_succ_of_le few, ⟨nofun, fun c => ?_⟩, nofun⟩
      have := c i.val (by simp)
      rw [e'] at this
      cases this
    · simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      step as ⟨l, el'⟩
      refine spec_bind (wrap_spec _ vw l _ _ (hS l (el' ▸ List.getElem_mem _))) fun w hw => ?_
      have lw : w.val.length = 32 * n := by rw [← bytes_length, hw, underWrap_length, bytes_length]; exact h.last
      refine spec_bind (alloc.vec.Vec.push_spec keys y (by omega)) fun keys' ek => (spec_ok _).2 ⟨_, rfl, lw, by simp [ek, few], ?_, fun g => ?_⟩
      · rw [List.range_succ, List.forall_mem_append, List.forall_mem_singleton, e']
        exact h.good.trans (by simp)
      · obtain ⟨k1, k2⟩ := h.keys g
        have kn : keysTo (strings all.val) (i.val + 1) = keysTo (strings all.val) i.val ++ [b] := by
          rw [keysTo, List.range_succ, List.map_append, List.map_singleton, e']; rfl
        refine ⟨by rw [kn, ← k1, ek, ← hy]; simp [strings], ?_⟩
        rw [kn, List.zipIdx_append, List.foldl_append, ← k2]
        refine hw.trans ?_
        have : (nats S.val)[i.val]! = l.val := by rw [Residue.nats_get, el', getElem!_pos S.val _ (by omega)]
        simp [wrapOn, keysTo, ← this, ← hy]
        rfl
  · rintro it it' ⟨keys, last, good⟩ e h
    simp only [release.wraps_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ec ▸ h⟩
  rintro ⟨keys, last, good⟩ h
  rw [mapM_eq _ []]
  cases good
  · exact (spec_ok _).2 (Take.refuse (if_neg fun g => nomatch h.good.2 g))
  · obtain ⟨k1, k2⟩ := h.keys rfl
    exact (spec_ok _).2 (Take.accept (if_pos (h.good.1 rfl)) ⟨k1, h.last, k2⟩)

/-! ## Last values and responses -/
def response' (n : ℕ) (m : Bytes) : Option (List ℕ) := unpackQ 1280 (m.drop (133 * n))
def lastOn (n : ℕ) (b m : Bytes) : Bytes := xorBytes b ((m.drop (101 * n)).take (32 * n))
def sumOf (l : List (List ℕ)) : List Fq := (List.range 1280).map fun i => (l.map fun z => ((z[i]! : ℕ) : Fq)).sum
omit X in
theorem sumOf_get (l : List (List ℕ)) {i : ℕ} (h : i < 1280) : (sumOf l)[i]! = (l.map fun z => ((z[i]! : ℕ) : Fq)).sum := by
  rw [getElem!_pos _ _ (by simpa [sumOf])]; simp [sumOf]

theorem add_last_spec (W : Words64) (last : Slice U8) (z : Slice U32) (m : Slice U8) (a : Usize) {n l} (hn : n ≤ 32) (hl : last.val.length = 32 * n)
    (hz : HoldQ z.val (sumOf l)) (ha : a.val = 101 * n) (hm : 133 * n ≤ m.val.length) :
    release.add_last last z m a ⦃ r last' z' => last'.val.length = 32 * n ∧ HoldQ z'.val (sumOf (l ++ [(response' n (bytes m.val)).getD []])) ∧
      (r = .Ok () ↔ (response' n (bytes m.val)).isSome) ∧ (r = .Ok () → bytes last'.val = lastOn n (bytes last.val) (bytes m.val)) ⦄ := by
  have M := Take.usize_max W
  have lz : z.val.length = 1280 := by rw [hold_length hz]; simp [sumOf]
  have zq : ∀ i < 1280, IsQ z.val[i]! (sumOf l)[i]! := fun i hi => hold_get hz (by simpa [sumOf])
  have none' : HoldQ z.val (sumOf (l ++ [[]])) := by simpa [sumOf] using hz
  clear hz
  unfold release.add_last response'
  step as ⟨i, ei⟩
  step as ⟨s, es⟩
  refine spec_bind (take_residues_spec W s _ (by rw [nonce_val]; norm_num)) fun r hr => ?_
  rw [nonce_val, es, bytes_drop, show i.val = 133 * n by scalar_tac] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, y, rfl, e, hv⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e, hl] using none'
  have hv : nats v.val = y := hv
  have lv : v.val.length = 1280 := by rw [← Take.unpackQ_length e, ← hv, nats_length]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  unfold release.add_last_loop0 release.add_last_loop1
  refine spec_bind (Gaps.slice_loop _ (fun j x => x.val = (last.val[j]!).val ^^^ (m.val[101 * n + j]!).val) last ?_ ?_) fun r ⟨r1, r2⟩ => ?_
  · intro j it it' x hj e hx hs
    simp only [release.add_last_loop0.body, e, bind_tc_ok]
    refine spec_bind (Usize.add_spec (x := a) (y := j) (by omega)) fun k ek => ?_
    refine spec_bind (Residue.slice_at_spec m k (by omega)) fun b eb => spec_bind (Residue.slice_at_spec x j (by omega)) fun c ec => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (Slice.update_spec x j _ (by simpa using (by omega : j.val < x.val.length))) fun w hw => (spec_ok _).2 ?_
    exact ⟨c ^^^ b, by rw [UScalar.val_xor, ec, hs, eb, ek, ha], by rw [hw]⟩
  · intro it it' x e
    simp [release.add_last_loop0.body, e]
  refine spec_bind (NunatakCores.Proof.Coord.Sums.map_loop (·.val) _ (fun j x => IsQ x ((sumOf l)[j]! + (y[j]! : ℕ))) _ z (by rw [lz, nonce_val]) ?_ ?_) fun z' ⟨z1, z2⟩ => ?_
  · intro j it it' x hj e' h0 h1
    rw [nonce_val] at hj h0
    simp only [release.add_last_loop1.body, e', bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec x j (by omega)) fun b eb => spec_bind (NunatakCores.Proof.Sign.vec_at v j (by omega)) fun c ec => ?_
    have qc : IsQ c (y[j.val]! : ℕ) := Residue.isQ_of_val (by rw [← hv, Residue.nats_get, ec, getElem!_pos v.val _ (by omega)])
      (by rw [getElem!_pos y _ (by rw [← hv, nats_length]; omega)]; exact unpackQ_lt e _ (List.getElem_mem _))
    refine spec_bind (addQ_spec b c (by rw [eb, h1]; exact zq _ hj) qc) fun d hd => ?_
    refine spec_bind (Slice.update_spec x j _ (by simpa using (by omega : j.val < x.val.length))) fun w hw => (spec_ok _).2 ?_
    exact ⟨_, d, rfl, by rw [hw]; simp, hd⟩
  · intro it it' x e'
    simp [release.add_last_loop1.body, e']
  rw [nonce_val] at z1 z2
  refine (spec_ok _).2 ⟨r1.trans hl, hold_of (by simpa [sumOf] using z1) fun j hj => ?_, by simp [e], fun _ => ?_⟩
  · have hj : j < 1280 := by simpa [sumOf] using hj
    have := z2 j hj
    rw [sumOf_get _ hj] at this ⊢
    simpa [e] using this
  · refine xor_bytes r1 (by simp; omega) fun j hj => ?_
    rw [r2 j hj, getElem!_pos m.val _ (by omega), getElem!_pos (List.take _ _) _ (by simp; omega)]
    simp [bytes]

structure Added (n : ℕ) (start : Bytes) (l : List Bytes) (s : Bool × alloc.vec.Vec U8 × alloc.vec.Vec U32) : Prop where
  last : s.2.1.val.length = 32 * n
  z : HoldQ s.2.2.val (sumOf (l.map fun m => (response' n m).getD []))
  good : s.1 = true ↔ ∀ m ∈ l, (response' n m).isSome
  sums : s.1 = true → bytes s.2.1.val = l.foldl (lastOn n) start

theorem sums_spec (W : Words64) (all : Slice (alloc.vec.Vec U8)) (t c : Usize) (last z) {start} (ht : t.val = all.val.length) (hn : c.val ≤ 32)
    (ha : ∀ m ∈ all.val, 133 * c.val ≤ m.val.length) (h0 : Added c.val start [] (true, last, z)) :
    release.open_loop0 ⟨0#usize, t⟩ all c true last z ⦃ Added c.val start (strings all.val) ⦄ := by
  have M := Take.usize_max W
  have ln : (strings all.val).length = t.val := by simp [strings, ht]
  unfold release.open_loop0
  refine index_loop _ (fun k => Added c.val start ((strings all.val).take k)) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro j it it' ⟨good, last, z⟩ hj e h
    simp only [release.open_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨v, ev⟩
    refine spec_bind first_spec fun n1 e1 => ?_
    step as ⟨a, ea⟩
    refine spec_bind (add_last_spec W _ _ _ a hn h.last h.z (by rw [ea, e1]) (by rw [deref_val]; exact ha v (ev ▸ List.getElem_mem _))) fun ⟨r, l', z'⟩ ⟨r1, r2, r3, r4⟩ => ?_
    have em : bytes v.deref.val = (strings all.val)[j.val] := by simp only [strings, List.getElem_map, ev, deref_val]
    rw [em] at r2 r3 r4
    refine spec_bind (is_ok_spec r) fun b hb => (spec_ok _).2 ?_
    rw [take_next _ (show j.val < (strings all.val).length by omega)]
    refine ⟨_, rfl, r1, by rw [List.map_append]; exact r2, ?_, fun g => ?_⟩
    · simp only [Bool.and_eq_true, List.forall_mem_append, List.forall_mem_singleton]
      exact and_congr h.good (hb.trans r3)
    · obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
      rw [List.foldl_append, ← h.sums g1]
      exact r4 (hb.1 g2)
  · rintro it it' ⟨good, last, z⟩ e h
    simp only [release.open_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le ln.le] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-! ## Locks -/
def lockOn (vw : Bytes) (S : List ℕ) (last : Bytes) (z : List Fq) (x : Bytes × ℕ) : Option (List Fq) :=
  underLock vw S[x.2]! (x.1 ++ (last.drop (32 * x.2)).take 32) (-1) z
structure Unlocked (vw : Bytes) (S : List ℕ) (last : Bytes) (keys : List Bytes) (y : List Fq) (k : ℕ)
    (s : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U32) : Prop where
  rest : (strings s.1.val).drop k = keys.drop k ∧ s.1.val.length = keys.length
  z : ∃ x, HoldQ s.2.val x ∧ (keys.zipIdx.drop k).foldlM (lockOn vw S last) x = some y

theorem locks_spec (W : Words64) (vw : Array U8 64#usize) (S : alloc.vec.Vec Usize) (keys) (last : alloc.vec.Vec U8) (z) (c : Usize) {all y}
    (hc : all.length = c.val) (h1 : c.val ≤ S.val.length) (hn : c.val ≤ 32) (hS : ∀ x ∈ S.val, x.val < 256) (hl : last.val.length = 32 * c.val)
    (hk : ∀ b ∈ all, b.length = 101) (h0 : Unlocked (bytes vw.val) (nats S.val) (bytes last.val) all y 0 (keys, z)) :
    release.open_loop1 ⟨0#usize, c⟩ vw S keys last z ⦃ r => HoldQ r.val y ⦄ := by
  have M := Take.usize_max W
  unfold release.open_loop1
  refine index_loop _ (Unlocked (bytes vw.val) (nats S.val) (bytes last.val) all y) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro i it it' ⟨keys, z⟩ hi e h
    have lk : keys.val.length = c.val := h.rest.2.trans hc
    have ek : bytes (keys.val[i.val]).val = all[i.val] := by
      have := congrArg (·[0]?) h.rest.1
      simpa [strings, show i.val < keys.val.length by omega, show i.val < all.length by omega] using this
    have l0 : (keys.val[i.val]).val.length = 101 := by rw [← bytes_length, ek]; exact hk _ (List.getElem_mem _)
    simp only [release.open_loop1.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨v, back, ev, eb⟩
    step as ⟨a, ea⟩
    step as ⟨i2, e2⟩
    step as ⟨b, eb'⟩
    step as ⟨p, ep⟩
    have lp : p.val.length = 32 := by rw [ep, List.slice, List.length_take, List.length_drop]; omega
    subst ev
    step as ⟨v1, e1⟩
    step as ⟨l, el⟩
    refine spec_bind (NunatakCores.Proof.Sign.vec_at (back v1) i (by simp [eb, lk, hi])) fun v2 ev2 => ?_
    obtain ⟨x, hx, ex⟩ := h.z
    rw [List.drop_eq_getElem_cons (by simp; omega), List.foldlM_cons] at ex
    obtain ⟨x', ex', ex⟩ := Option.bind_eq_some_iff.1 ex
    refine locked_spec vw l _ _ false _ (hS l (el ▸ List.getElem_mem _)) hx (x := x) (y := x') ?_ fun r s hr => (spec_ok _).2 ⟨_, rfl, ⟨?_, ?_⟩, x', hr, ex⟩
    · have : (nats S.val)[i.val]! = l.val := by rw [Residue.nats_get, el, getElem!_pos S.val _ (by omega)]
      rw [← ex', lockOn, List.getElem_zipIdx, ← ek]
      simp only [ev2, eb, deref_val, Nat.zero_add, this]
      simp [e1, ep, List.slice, ea, eb', e2, bytes_take, bytes_drop, Nat.mul_add]
    · have := congrArg (List.drop 1) h.rest.1
      simp only [List.drop_drop] at this
      rw [← this, eb]
      simp [strings, List.map_set, List.drop_set]
    · simp [eb, lk, hc]
  · rintro it it' ⟨keys, z⟩ e h
    simp only [release.open_loop1.body, e, bind_tc_ok]
    obtain ⟨x, hx, ex⟩ := h.z
    rw [List.drop_eq_nil_of_le (by simp; omega)] at ex
    cases ex
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

/-! ## Wraps and sums commute -/
omit X in
theorem xor_swap (b x y : Bytes) : xorBytes (xorBytes b x) y = xorBytes (xorBytes b y) x := by
  have v : ∀ a c : Fin 256, (Fin.ofNat 256 (a.val ^^^ c.val)).val = a.val ^^^ c.val := fun a c =>
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.isLt c.isLt)
  refine List.ext_getElem (by simp only [xorBytes, List.length_zipWith]; omega) fun k k1 k2 => Fin.ext ?_
  simp only [xorBytes, List.getElem_zipWith, v]
  rw [Nat.xor_assoc, Nat.xor_comm (x[k]'_).val, Nat.xor_assoc]
theorem wraps_last {vw S n m} (hm : 133 * n ≤ m.length) : ∀ (keys : List (Bytes × ℕ)) (b : Bytes), b.length = 32 * n →
    (keys.foldl (wrapOn vw S) b).length = 32 * n ∧ lastOn n (keys.foldl (wrapOn vw S) b) m = keys.foldl (wrapOn vw S) (lastOn n b m)
  | [], _, h => ⟨h, rfl⟩
  | x :: keys, b, h => by
    have := wraps_last (vw := vw) (S := S) hm keys (wrapOn vw S b x) ((underWrap_length ..).trans h)
    refine ⟨this.1, this.2.trans (congrArg (keys.foldl (wrapOn vw S)) ?_)⟩
    have l : (lastOn n b m).length = b.length := by simp [lastOn, xorBytes]; omega
    rw [wrapOn, wrapOn, underWrap, underWrap, l]
    exact xor_swap ..
theorem wraps_sums {vw S n} (keys : List (Bytes × ℕ)) : ∀ (all : List Bytes) (b : Bytes), (∀ m ∈ all, 133 * n ≤ m.length) → b.length = 32 * n →
    all.foldl (lastOn n) (keys.foldl (wrapOn vw S) b) = keys.foldl (wrapOn vw S) (all.foldl (lastOn n) b)
  | [], _, _, _ => rfl
  | m :: all, b, ha, h => by
    have hm := ha m (by simp)
    rw [List.foldl_cons, (wraps_last hm keys b h).2]
    exact wraps_sums keys all _ (fun x hx => ha x (by simp [hx])) (by simp [lastOn, xorBytes]; omega)

theorem keys_length {all n keys} (e : (List.range n).mapM (keyOf all) = some keys) : keys.length = n ∧ ∀ b ∈ keys, b.length = 101 := by
  rw [mapM_eq _ []] at e
  split at e
  · rename_i c
    cases e
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (c i hi)
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 ey
    rw [ey]; exact three_length _
  · cases e
theorem released_eq (n vw S all) : released n vw S all = match (List.range n).mapM (keyOf all), all.mapM (response' n) with
    | some keys, some sent => .ok <$> keys.zipIdx.foldlM
      (lockOn vw (listed S) (keys.zipIdx.foldl (wrapOn vw (listed S)) (all.foldl (lastOn n) (.replicate (32 * n) 0)))) (sumOf sent)
    | _, _ => some (.error .Malformed) := rfl

omit X in
theorem zero_sum {v : List U32} (h : v = List.replicate 1280 0#u32) : HoldQ v (sumOf []) := by
  rw [h, sumOf]
  generalize 1280 = n
  exact List.ext_getElem (by simp) fun i _ _ => by simp [nats]

theorem open_spec : Unlocks := by
  intro W L p vw S all x h hL hS hl ha e
  have M := Take.usize_max W
  have z := h.sizes
  have len := hS.length
  have ef : L.profile.cores.f.val = f p := by rw [hL.profile]
  rw [released_eq] at e
  unfold release.open
  refine spec_bind (Batch.Proof.members_spec S) fun those ht => ?_
  have lt : those.val.length = T p := by rw [← len, ← ht, nats_length]
  have small : ∀ y ∈ those.val, y.val < 256 := fun y hy => by
    have := NunatakCores.Proof.Sign.listed_lt hS.2 y.val (ht ▸ List.mem_map_of_mem hy)
    omega
  refine spec_bind (Usize.add_spec (x := L.profile.cores.f) (y := 1#usize) (by simp; omega)) fun c ec => ?_
  have ec : c.val = f p + 1 := by rw [ec, ef]; rfl
  refine spec_bind (wraps_spec W L vw those.deref all (n := f p + 1) (by rw [ef]) (by rw [deref_val]; omega) (by omega) (by rw [deref_val]; omega)
    (by rw [deref_val]; exact small) fun m hm => by have := ha m hm; omega) fun r hr => ?_
  rw [deref_val, ht] at hr
  rcases Take.cases hr with ⟨rfl, e1⟩ | ⟨⟨keys, last⟩, all', rfl, e1, k1, k2, k3⟩
  · rw [e1] at e
    cases e
    simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.NONCE rfl) fun z0 ⟨hz, _⟩ => ?_
  refine spec_bind (sums_spec W all those.len c last z0 (start := bytes last.val) (by simp [lt, hl]) (by omega) (by rw [ec]; exact ha)
    ⟨by rw [ec]; exact k2, zero_sum (hz.trans (by rw [nonce_val])), by simp, fun _ => rfl⟩) ?_
  rintro ⟨good, last', z'⟩ hs
  rw [ec] at hs
  rw [e1, mapM_eq (response' _) []] at e
  cases good
  · rw [if_neg fun g => nomatch hs.good.2 g] at e
    cases e
    exact (spec_ok _).2 rfl
  rw [if_pos (hs.good.1 rfl)] at e
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨n1, n2⟩ := keys_length e1
  have el : bytes last'.val = _ := (hs.sums rfl).trans (by
    rw [k3, wraps_sums _ _ _ (fun m hm => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm; rw [bytes_length]; exact ha v hv) (by simp)])
  refine spec_bind (locks_spec W vw those keys last' z' c (all := all') (y := y) (by omega) (by omega) (by omega) small (by rw [ec]; exact hs.last) n2
    ⟨⟨k1, by rw [← k1]; simp [strings]⟩, _, hs.z, by rw [ht, el]; exact ey⟩) fun r hr => (spec_ok _).2 (Sign.resQ_iff.2 hr)

end Refine.Serac.Proof.Release
