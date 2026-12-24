import Refine.GlazeLasting.Proof.Setup.Tests.Small
/-! # Step 6 at a verifier, and the tests of tags and columns -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Tested
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (F Runs text strs)
open GlazeJoined (cut)
open MoulinUnaided.Ring (big Mask)
open Trees (IsProver IsVerifier)

variable {s : setup.shape.Shape} {a : Ask}
theorem empty_spec : setup.rows.empty ⦃ t => IsTable t [] ⦄ := by
  unfold setup.rows.empty
  simp only [moulin_core.secret.Secret.new, bind_tc_ok, spec_ok]
  exact ⟨rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
local instance : Inhabited Trees.Verifier := ⟨⟨⟨[], [], [], []⟩, 0, [], [], []⟩⟩
/-- A list of strings of 32 bytes, once the first k are copied in. -/
theorem nodes_step {l : List (Std.Array U8 32#usize)} {n k} {f : ℕ → Common.Bytes} (h : l.length = n ∧ ∀ i < k, bytes l[i]!.val = f i) (hk : k < n)
    {x : Std.Array U8 32#usize} (hx : bytes x.val = f k) : (l.set k x).length = n ∧ ∀ i < k + 1, bytes (l.set k x)[i]!.val = f i := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  have := h.1
  rw [getElem!_pos _ i (by simp; omega), List.getElem_set]
  split
  · rename_i q; exact q ▸ hx
  · rw [← getElem!_pos l i (by omega)]; exact h.2 i (by omega)
theorem nodes_done {l : List (Std.Array U8 32#usize)} {n} {b : Common.Bytes} (h : l.length = n ∧ ∀ i < n, bytes l[i]!.val = (b.drop (32 * i)).take 32) :
    strs l = cut 32 n b := by
  have := h.1
  refine List.ext_getElem (by simp [strs, cut, h.1]) fun i h1 _ => ?_
  have hi : i < l.length := by simpa [strs] using h1
  have := h.2 i (by omega)
  rw [getElem!_pos l i hi] at this
  simpa [strs, cut] using this
theorem hold_loop_spec (b : Slice U8) {n : Usize} (hb : 32 * n.val ≤ b.length) (v : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) (hv : v.val.val.length = n.val) :
    setup.rows.hold_loop ⟨0#usize, n⟩ b v ⦃ r => strs r.val.val = cut 32 n.val (bytes b.val) ⦄ := by
  unfold setup.rows.hold_loop
  have := b.property
  refine index_loop _ (fun k (y : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) => y.val.val.length = n.val ∧
    ∀ i < k, bytes y.val.val[i]!.val = ((bytes b.val).drop (32 * i)).take 32) _ _ _ _ (by simp) ⟨hv, nofun⟩ ?_ ?_
  · intro x it it' y hx e hy
    have := hy.1
    simp only [setup.rows.hold_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨u, back, _, hback⟩; step as ⟨t, back1, ht, hback1⟩; step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨p, hp, hp'⟩
    have lt : t.val.length = 32 := by rw [ht]; simp
    have : t.length = p.length := by simp only [Slice.length] at *; omega
    step as ⟨q, hq⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine nodes_step hy hx ?_
    rw [hback1, Glaze.back_val _ _ (by rw [hq]; simp only [Slice.length] at hp'; rw [hp']; simp; omega), hq]
    exact slice_bytes hp hi (by omega)
  · intro it it' y e hy
    simp only [setup.rows.hold_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, nodes_done hy⟩

variable [Ext] [I : Arith.Laws] [T : Trees.Laws]
theorem hold_spec {G O} [E : Trees.Expands O] [W : Trees.Grows G] sid (ends : Std.Array Usize 2#usize) (choices strings m : Slice U8) (hs : ShapeIs s a)
    (h1 : choices.length = 341) (h2 : strings.length = 32 * 341) (h3 : m.length = 25792 + 350889) :
    setup.rows.hold s sid ends choices strings m ⦃ r => Alike (fun v V => IsVerifier v V ∧ V.keys.length = 686) r
      (hold G O (bytes sid.val) ends.val[0]!.val ends.val[1]!.val (bytes choices.val) (bytes strings.val) (bytes m.val)) ⦄ := by
  unfold setup.rows.hold hold
  have := columns_val
  step as ⟨j, hj⟩; step as ⟨own, ho⟩
  rw [show ends.val[0]! = j by simp [hj], show ends.val[1]! = own by simp [ho]]
  step with T.names _ _ _ _ as ⟨names, hn⟩; step as ⟨depth, hd⟩
  have hd : depth.val = 11 := by rw [hd, hs.1, late_eq]; rfl
  step with trees_spec hs as ⟨c, hc⟩; step as ⟨p, hp, hp'⟩; step with places_spec hs as ⟨i, hi⟩; step as ⟨i1, hi1⟩
  have hi1 : i1.val = 31 * 686 := by simp_all
  step with I.unpack_masked p i1 (by omega) as ⟨d, off, _, hoff, hd'⟩
  rw [hi1, show bytes p.val = (bytes m.val).drop 25792 by rw [hp, hc]; simp [bytes, List.map_drop]] at hoff hd'
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, check_eq, bind_tc_ok]
  generalize hu : unpackZ (31 * 686) ((bytes m.val).drop 25792) = u at *
  cases u with
  | none =>
    rw [decide_eq_false fun z => by simpa using hoff.1 (by scalar_tac)]
    simp only [Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, refused]; exact (spec_ok _).2 rfl
  | some D =>
  rw [decide_eq_true (UScalar.eq_of_val_eq (hoff.2 rfl))]
  simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with transfers_spec hs as ⟨i2, hi2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (by
    obtain ⟨a', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 (Array.repeat 32#usize 0#u8) fun _ _ => rfl)
    exact h ▸ e)) fun v hv => ?_
  have lv : v.len.val = 341 := by rw [← hi2, ← hv.2]; simp
  step with hold_loop_spec strings (n := v.len) (by omega) ⟨v⟩ (by simp) as ⟨nodes, hnodes⟩
  rw [lv] at hnodes
  have ln : nodes.val.val.length = 341 := by simpa [strs, cut] using congrArg List.length hnodes
  have : c.val ≤ m.length := by omega
  step as ⟨q, hq, hq'⟩
  step with W.puncture names _ depth q choices nodes.val.deref 31 hn (by omega) (by omega) le_rfl (by omega) (by omega) (by simp [ln, hd]) as ⟨held, off1, k1, k2, k3, k4, k5, k6⟩
  rw [hd, deref_val, hnodes, show bytes q.val = (bytes m.val).take 25792 by rw [hq, hc]; simp [bytes, List.slice, List.map_take]] at k4 k6
  rw [hd] at k1 k3 k5
  simp only [need, show (0#u8).val = 0 from rfl] at *
  by_cases pass : G.Passes (Trees.names (bytes sid.val) j.val own.val 0) 11 ((bytes m.val).take 25792) (bytes choices.val) (cut 32 341 (bytes strings.val))
  swap
  · rw [decide_eq_false fun z => pass (k6.1 (by scalar_tac)), if_neg pass]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, refused]; exact (spec_ok _).2 rfl
  rw [decide_eq_true (UScalar.eq_of_val_eq (k6.2 pass)), if_pos pass]
  simp only [if_true, bind_tc_ok]
  step with empty_spec as ⟨t, ht⟩; step with T.setup _ _ _ as ⟨x, hx⟩; step with places_spec hs as ⟨i4, hi4⟩
  rw [← k1, ← k4]
  have V : IsVerifier ⟨names, depth, held, t⟩ ⟨Trees.names (bytes sid.val) j.val own.val 0, 11, nats held.digits.val, bytes held.paths.val, []⟩ :=
    ⟨hn, ⟨hd, (by decide : 2 ≤ 11), le_rfl⟩, ⟨rfl, (List.length_map _).trans k2, fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact k3 z hz⟩,
      ⟨rfl, (bytes_length _).trans k5⟩, ht⟩
  step with E.keyed _ _ x _ i4 V hx (by omega) as ⟨keys, hk, hk'⟩
  have lD := (unpackZ_length hu).1
  step with T.takeRows _ _ keys _ 0#usize d.deref D V hk (by rw [deref_val]; exact hd' D rfl) (by rw [hk', lD, hi4]; simp) as ⟨keys1, hk1⟩
  rw [hi4] at hk1 hk'
  exact ⟨⟨V.names, V.depth, V.digits, V.paths, hk1⟩, by simpa using hk'⟩

@[local step] theorem hashed_spec : setup.shape.HASHED ⦃ r => r.val = 96 ⦄ := by unfold setup.shape.HASHED; have := tag_val; step*
theorem partner_lt {i k n : ℕ} (hk : k + 1 < n) : partner i k < n := by unfold partner; split <;> omega
theorem each_iff {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] {n} (f : ℕ → ℕ) {x : List α} {y : List β} {z : List γ} (hx : x.length = n) (hy : y.length = n)
    (hz : z.length = n) (p : ℕ × α × β × γ → Prop) : (∀ e ∈ ((List.range n).map f).zip (x.zip (y.zip z)), p e) ↔ ∀ k < n, p (f k, x[k]!, y[k]!, z[k]!) := by
  have l : (((List.range n).map f).zip (x.zip (y.zip z))).length = n := by simp [*]
  have g (k) (hk : k < n) : (((List.range n).map f).zip (x.zip (y.zip z)))[k]'(by omega) = (f k, x[k]!, y[k]!, z[k]!) := by simp [*]
  refine ⟨fun h k hk => g k hk ▸ h _ (List.getElem_mem _), fun h e he => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact g k (by omega) ▸ h k (by omega)
theorem test_spec [S : Streams.Laws] [C : Code.Laws] [B : Code.Row] {p π V R K} step dg (handed : Slice U8) (v : Slice columns.Verifier) (x : Slice (alloc.vec.Vec zq.Zq))
    (k : Slice (Std.Array zq.Zq 31#usize)) (ha : a.Fits) (hp : Seats p π a) (h1 : handed.length = 96 * (a.N - 1)) (hv : List.Forall₂ IsVerifier v.val V)
    (h2 : V.length = a.N - 1) (hx : List.Forall₂ (AreZ ·.val ·) x.val R) (h3 : R.length = a.N) (h4 : ∀ y ∈ R, 12 ≤ y.length) (hk : List.Forall₂ IsCols k.val K)
    (h5 : K.length = a.N - 1) : setup.rows.test p step dg handed v x k ⦃ r => outcome id r = test a π (bytes dg.val) step.val (bytes handed.val) V R K ⦄ := by
  unfold setup.rows.test test
  have e1 := hv.length_eq; have e2 := hx.length_eq; have e3 := hk.length_eq
  have ls : π.set.length = a.N := by simp [hp.2]
  have lp : π.place < a.N := ls ▸ hp.1.2.2.2.2.1
  have pl : p.place.val = π.place := by rw [hp.1.1]
  obtain ⟨-, -, n1, n2⟩ := ha
  have lv : v.len.val = a.N - 1 := by simp; omega
  dsimp only
  rw [others_eq lp, each_iff _ (by simp [cut]) h2 h5, each_iff _ (by simp [cut]) h2 h5]
  generalize hc : cut 96 (a.N - 1) (bytes handed.val) = ms
  have cget (i : ℕ) (hi : i < a.N - 1) : ms[i]! = ((bytes handed.val).drop (96 * i)).take 96 := by simp [← hc, cut, hi]
  refine spec_bind (Pₘ := fun y => y.1 = p ∧ (y.2 = true ↔ ∀ i < a.N - 1, (π.handed (partner π.place i) step.val (bytes dg.val) ms[i]!).isSome)) ?_ ?_
  · unfold setup.rows.test_loop0
    refine index_loop _ (fun n (y : Bool) => y = true ↔ ∀ i < n, (π.handed (partner π.place i) step.val (bytes dg.val) ms[i]!).isSome) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e hy
      simp only [setup.rows.test_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step as ⟨w, hw⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨w', hw'⟩; step as ⟨i4, hi4⟩; rw [hw] at hi1; rw [hw', hi2] at hi4
      step as ⟨b, hb, hb'⟩; step with partner_spec as ⟨j, hj⟩
      have := partner_lt (i := p.place.val) (show i.val + 1 < a.N by omega)
      step with S.handed j step dg.to_slice b hp.1 (by omega) (by simp) (by omega) as ⟨o, ho⟩
      rw [slice_bytes hb hi1 (by omega), ← cget _ (by omega), hj, pl, to_slice_val] at ho
      refine ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hy, Nat.forall_lt_succ_right, ← ho]; cases o <;> simp [core.option.Option.is_some]
    · intro it it' y e hy
      simp only [setup.rows.test_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, lv ▸ hy⟩
  rintro ⟨p', tagged⟩ ⟨ep, ht⟩
  dsimp only at ep ht
  rw [ep]
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok, need]
  cases tagged
  · rw [if_neg (c := ∀ k < a.N - 1, _) fun q => by simpa using ht.2 q]
    simp only [Bool.false_eq_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, refused]; exact (spec_ok _).2 rfl
  rw [if_pos (c := ∀ k < a.N - 1, _) (ht.1 rfl)]
  simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  generalize hq : (fun i => Trees.sums (bytes dg.val) (partner π.place i) π.place [V[i]!.expected (extended R[partner π.place i]!) K[i]!] = ms[i]!.take 64) = q
  refine spec_bind (Pₘ := fun y => y.val = 0 ↔ ∀ i < a.N - 1, q i) ?_ fun off hoff => ?_
  · unfold setup.rows.test_loop1
    refine index_loop _ (fun n (y : U64) => y.val = 0 ↔ ∀ i < n, q i) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e hy
      simp only [setup.rows.test_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        core.array.Array.index, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]
      step with partner_spec as ⟨j, hj⟩
      have := partner_lt (i := p.place.val) (show i.val + 1 < a.N by omega)
      step as ⟨u, hu⟩; step as ⟨o, ho⟩
      have hu' : AreZ u.deref.val R[j.val]! := by rw [deref_val, hu, getElem!_pos R _ (by omega)]; exact hx.get (by omega) (by omega)
      have lu := hu'.length
      have l12 : 12 ≤ R[j.val]!.length := by rw [getElem!_pos R _ (by omega)]; exact h4 _ (List.getElem_mem _)
      rw [deref_val] at lu
      refine spec_bind (Pₘ := fun r => IsCols r (extended R[j.val]!)) ?_ fun r hr => ?_
      · unfold extended
        split
        · rw [if_pos (by scalar_tac)]; exact C.extend _ _ hu' (by scalar_tac)
        · rw [if_neg (by scalar_tac)]; exact B.extend _ _ hu' l12
      step as ⟨w, hw⟩; step as ⟨kk, hkk⟩
      have hw' : IsVerifier w V[i.val]! := by rw [hw, getElem!_pos V _ (by omega)]; exact hv.get (by omega) (by omega)
      have hk' : IsCols kk K[i.val]! := by rw [hkk, getElem!_pos K _ (by omega)]; exact hk.get (by omega) (by omega)
      step with T.expected _ _ _ _ _ _ hw' hr hk' as ⟨d, hd⟩
      rw [show (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice (Std.Array zq.Zq 31#usize))).index (Array.make 1#usize [d]).to_slice () =
        ok (Array.make 1#usize [d]).to_slice from rfl, bind_tc_ok]
      step with T.hash dg.to_slice j p.place (Array.make 1#usize [d]).to_slice [_] (by simp) (by rw [to_slice_val]; exact .cons hd .nil) (by simp) as ⟨h, hh⟩
      step as ⟨w1, hw1⟩; step as ⟨i3, hi3⟩; step as ⟨w2, hw2⟩; step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; rw [hw1] at hi3; rw [hw2] at hi5
      step as ⟨b, hb, _⟩; step with T.differ _ _ as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      have eb : bytes b.val = ms[i.val]!.take 64 := by
        rw [cget _ (by omega), hb, hi6, hi5, hi3]; simp [List.slice, bytes, List.map_take, List.map_drop, List.take_take]
      rw [UScalar.val_or, Nat.or_eq_zero_iff, hy, hz, Nat.forall_lt_succ_right, hh, eb, hj, pl, to_slice_val, ← hq]
    · intro it it' y e hy
      simp only [setup.rows.test_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, lv ▸ hy⟩
  rw [← hq] at hoff
  split
  · rw [if_pos (hoff.1 (by scalar_tac))]; exact (spec_ok _).2 rfl
  · rw [if_neg fun z => by have := hoff.2 z; scalar_tac]; exact (spec_ok _).2 rfl

end Refine.GlazeLasting.Setup.Tested
