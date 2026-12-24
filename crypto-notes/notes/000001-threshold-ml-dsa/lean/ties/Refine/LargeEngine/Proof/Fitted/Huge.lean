import Refine.LargeEngine.Proof.Fitted.Columns
import Refine.LargeEngine.Proof.Fitted.Complete
/-! # A fit modulo 2^128 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {F : Frame} {x : supply.Frame}

/-- n words with the values f modulo 2^128. -/
def Bigs (n : ℕ) (l : List U128) (f : ℕ → ℤ) : Prop := l.length = n ∧ ∀ p < n, ((l[p]!.val : ℤ) : ZMod (pub .Huge)) = f p
theorem Bigs.add {n l f p} (h : Bigs n l f) (hp : p < n) {v : U128} {y : ℤ} (hv : (v.val : ℤ) = y) :
    Bigs n (l.set p (core.num.U128.wrapping_add l[p]! v)) (f + Pi.single p y) := by
  refine ⟨by simpa using h.1, fun c hc => ?_⟩
  rw [bang_set _ (h.1 ▸ hp), Pi.add_apply, Pi.single_apply]
  split
  · rename_i e
    rw [e, Int.cast_add, ← h.2 p hp, ← hv]
    exact_mod_cast OnWords.mod_add (N := pub .Huge) rfl l[p]! v
  · rw [add_zero]; exact h.2 c hc
theorem inverse_congr {M M' : Mat} {N : ℕ} (hr : M.rows = M'.rows) (e : ∀ r < M.rows, ∀ c < M.rows, (M.val r c : ZMod N) = M'.val r c) :
    (IsUnit (M'.modulo N) → IsUnit (M.modulo N)) ∧ (M.inverse N).val = (M'.inverse N).val := by
  obtain ⟨r, c, f⟩ := M
  obtain ⟨r', c', f'⟩ := M'
  cases hr
  have : Mat.modulo ⟨r, c, f⟩ N = Mat.modulo ⟨r, c', f'⟩ N := funext fun i => funext fun k => e i i.2 k k.2
  exact ⟨fun h => this ▸ h, by simp only [Mat.inverse, this]⟩

variable [Fact Words64]
theorem map_spec {all : alloc.vec.Vec (Array U128 8#usize)} {A : List (Pt .Huge)} (hA : List.Forall₂ IsBig all.val A)
    (nodes : alloc.vec.Vec Element) {rest : ℕ} (lA : A.length = rest * nodes.len.val) (hr : rest ≤ 256) (hn : nodes.len.val ≤ 512)
    {l : alloc.vec.Vec (alloc.vec.Vec (Usize × Element))} {U : List (Unknown .Huge)} (hu : AreUnknowns .Huge l.val U) (cap : U.length ≤ 2048)
    (lt : ∀ u ∈ U, ∀ e ∈ u, e.1 < nodes.len.val) {n : Usize} (en : n.val = rest * U.length) {m : alloc.vec.Vec U128}
    (hm : Bigs (rest * 8 * U.length) m.val 0) : supply.Fit.huge_loop1 ⟨0#usize, n⟩ nodes all l l.len m ⦃ r =>
      Bigs (rest * 8 * U.length) r.val fun p => (columnsOf .Huge A rest nodes.len.val U).val (p / U.length) (p % U.length) ⦄ := by
  have big := @usize_big
  have lu : l.len.val = U.length := by simpa using hu.length_eq
  have lu' : l.val.length = U.length := hu.length_eq
  have b3 : rest * 8 * U.length ≤ 256 * 8 * 2048 := Nat.mul_le_mul (by omega) cap
  have b4 : rest * nodes.len.val ≤ 256 * 512 := Nat.mul_le_mul hr hn
  unfold supply.Fit.huge_loop1
  refine spec_mono (add_loop (fun m : alloc.vec.Vec U128 => Bigs (rest * 8 * U.length) m.val)
    (fun i => ∑ j ∈ range (U.getD (i % U.length) []).length, ∑ c ∈ range 8, Pi.single ((i / U.length * 8 + c) * U.length + i % U.length)
      (let e := (U.getD (i % U.length) []).getD j (0, 0); coord .Huge (A.getD (i / U.length * nodes.len.val + e.1) 0 * e.2) c)) _ _ _ 0
    hm (fun i it it' m g hi nx hm => ?_) fun it it' x nx => ?_) ?_
  · rw [en] at hi
    have pos : 0 < U.length := Nat.pos_of_mul_pos_left (by omega : 0 < rest * U.length)
    simp only [supply.Fit.huge_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Usize.div_spec _ (by omega)) fun r er => spec_bind (Usize.rem_spec _ (by omega)) fun u eu => ?_
    rw [lu] at er eu
    have l1 : r.val < rest := er ▸ Nat.div_lt_of_lt_mul (mul_comm rest _ ▸ hi)
    have l2 : u.val < U.length := eu ▸ Nat.mod_lt _ pos
    simp only [vget l u (by omega), bind_tc_ok, ← er, ← eu]
    refine spec_bind ?_ fun _ h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold supply.Fit.huge_loop1_loop0
    rw [← (forall₂_at hu l2 []).length_eq]
    refine add_loop (fun m : alloc.vec.Vec U128 => Bigs _ m.val) _ _ l.val[u.val]!.len _ _ hm (fun k it it' m g hk nx hm => ?_)
      fun it it' x nx => ?_
    all_goals simp only [supply.Fit.huge_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    have hk : k.val < l.val[u.val]!.val.length := by simpa using hk
    obtain ⟨e1, e2, e3⟩ := entry_at hu lt l2 hk
    have l3 := index_lt l1 e3
    simp only [vget l u (by omega), vget _ k hk, bind_tc_ok, unc]
    refine spec_bind (Usize.mul_spec (by omega)) fun i1 h1 => spec_bind (Usize.add_spec (by omega)) fun i2 h2 => ?_
    rw [h1, e1] at h2
    simp only [vget all i2 (by rw [hA.length_eq]; omega), bind_tc_ok]
    refine spec_bind (huge.big_spec _ _ e2) fun b hb => spec_bind (huge.mul_spec _ _ _ _ (forall₂_at hA (by omega) 0) hb) fun term ht =>
      spec_bind ?_ fun _ h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold supply.Fit.huge_loop1_loop0_loop0
    rw [h2] at ht
    refine add_loop (fun m : alloc.vec.Vec U128 => Bigs _ m.val) _ _ 8#usize _ _ hm (fun c it it' m g hc nx hm => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.Fit.huge_loop1_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    have hc : c.val < 8 := hc
    have l5 := index_lt (index_lt l1 hc) l2
    obtain ⟨j1, f1, h1⟩ := spec_imp_exists (Usize.mul_spec (x := r) (y := 8#usize) (by simp; omega))
    have h1 : j1.val = r.val * 8 := h1
    obtain ⟨j2, f2, h2⟩ := spec_imp_exists (Usize.add_spec (x := j1) (y := c) (by omega))
    obtain ⟨j3, f3, h3⟩ := spec_imp_exists (Usize.mul_spec (x := j2) (y := l.len) (by rw [h2, h1, lu]; omega))
    rw [h2, h1, lu] at h3
    obtain ⟨p, f4, ep⟩ := spec_imp_exists (Usize.add_spec (x := j3) (y := u) (by omega))
    rw [h3] at ep
    simp only [f1, f2, f3, f4, vget m p (by rw [hm.1]; omega), vmut m p (by rw [hm.1]; omega), aget term c hc, bind_tc_ok,
      Std.uncurry_apply_pair, lift]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← ep, alloc.vec.Vec.set_val_eq]
    exact hm.add (by omega) (nats_getD! term.val _ ▸ ht c.val hc)
  · simp only [supply.Fit.huge_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · refine fun m hm => ⟨hm.1, fun p hp => (hm.2 p hp).trans (congrArg _ ?_)⟩
    obtain ⟨k, hk, u, hu, rfl⟩ := split_index hp
    beta_reduce
    rw [zero_add, en, block_div _ hu, block_mod _ hu]
    exact cells_sum (fun u => (U.getD u []).length) (fun r u j c => let e := (U.getD u []).getD j (0, 0)
      coord .Huge (A.getD (r * nodes.len.val + e.1) 0 * e.2) c) hk hu
omit [Fact Words64] in
theorem square_spec (h : IsFrame .Huge x F) (v : Valid F.t) (d : Usize) (hd : d.val ≤ 2048) (he : (F.extra .Huge).length ≤ 2048)
    {m : alloc.vec.Vec U128} (hm : m.val.length = F.others * 8 * d.val) {s : alloc.vec.Vec U128} (hs : s.val = []) :
    supply.Fit.huge_loop2 ⟨0#usize, x.extra.len⟩ x.extra d m s ⦃ r => r.val.length = (F.extra .Huge).length * d.val ∧
      ∀ i < (F.extra .Huge).length, ∀ k < d.val, let y := (F.extra .Huge).getD i (0, 0)
        r.val[i * d.val + k]! = m.val[(y.1 * 8 + y.2) * d.val + k]! ⦄ := by
  have big := @usize_big
  have := sizes v
  have le : x.extra.len.val = (F.extra .Huge).length := by simp [← h.extra]
  have b3 : F.others * 8 * d.val ≤ 256 * 8 * 2048 := Nat.mul_le_mul (by omega) hd
  unfold supply.Fit.huge_loop2
  refine index_loop _ (fun n (r : alloc.vec.Vec U128) => r.val.length = n * d.val ∧ ∀ i < n, ∀ k < d.val,
    let y := (F.extra .Huge).getD i (0, 0); r.val[i * d.val + k]! = m.val[(y.1 * 8 + y.2) * d.val + k]!) _ _ _ _ (by simp) (by simp [hs]) ?_ ?_
  · rintro i it it' s hi nx ⟨p1, p2⟩
    obtain ⟨l, e, l1, l2⟩ := extra_at h (le ▸ hi)
    have l3 := succ_mul_le (n := d.val) (index_lt l1 (show _ < 8 from l2))
    have b4 : i.val * d.val ≤ 2048 * 2048 := Nat.mul_le_mul (by omega) hd
    simp only [supply.Fit.huge_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget x.extra i l, unc]
    refine spec_bind (Usize.mul_spec (by show 8 * _ ≤ _; omega)) fun i2 e2 => ?_
    have e2 : i2.val = x.extra.val[i.val]!.1.val * 8 := by rw [e2, mul_comm]; rfl
    refine spec_bind (Usize.add_spec (by have : _ < 8 := l2; omega)) fun i4 e4 => spec_bind (Usize.mul_spec (by rw [e4, e2]; omega)) fun i5 e5 => ?_
    rw [e4, e2] at e5
    refine spec_bind (alloc.vec.Vec.index_RangeFrom_spec m ⟨i5⟩ (by show i5.val ≤ m.val.length; omega)) fun a ⟨a1, a2⟩ =>
      spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨d⟩ a (by rw [a2]; show d.val ≤ m.val.length - i5.val; omega))
      fun b ⟨b1, b2⟩ => ?_
    have b2 : b.val.length = d.val := b2
    refine spec_bind (extend_spec' _ (fun _ => rfl) s b (by omega)) fun s' e' => (spec_ok _).2 ⟨_, rfl, ?_, fun j hj k hk => ?_⟩
    · simp [e', p1, b2, Nat.succ_mul]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [e', List.getElem!_append_left _ _ _ (p1 ▸ index_lt c hk)]; exact p2 j c k hk
      · rw [e, e', ← p1, List.getElem!_append_right _ _ _ (by omega), Nat.add_sub_cancel_left, b1, a1, List.slice, List.drop_zero, Nat.sub_zero,
          Turns.chunk_get _ _ _ _ hk, e5]
  · rintro it it' s nx p
    simp only [supply.Fit.huge_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, le ▸ p⟩
theorem huge_spec (h : IsFrame .Huge x F) (ok : F.Ok .Huge) (inf : F.Informed .Huge) : supply.Fit.huge F.t x ⦃ r => IsFit .Huge r F ⦄ := by
  have big := @usize_big
  have v := ok.1
  have := sizes v
  have ln := Informs.nodes_length (σ := .Huge) (F := F)
  obtain ⟨k, hk, hκ⟩ := (tame_of ok.2.1).1 rfl
  have tame : Tame F.t .Huge (.Wire k) := ⟨fun _ => ⟨k, hk, .inl rfl⟩, by rcases hk with rfl | rfl <;> simp⟩
  have slots : slotsOf F.t F.κ = F.t.slots.val ∧ slotsOf F.t (.Wire k) = F.t.slots.val := by
    rcases hκ with e | e <;> rcases hk with rfl | rfl <;> simp [e, slotsOf, Single]
  have cap := unknowns_le v tame []
  have lt := unknowns_slot tame ([] : List (Pt .Huge))
  have pos : 0 < (unknowns F.t .Huge (.Wire k) []).length := by
    rcases hk with rfl | rfl <;> simp [unknowns, basis, coords, Informs.length_blocks]; omega
  obtain ⟨given, e1, e2⟩ : ∃ given : Bool, F.κ = (if given then .Aimed k else .Wire k) ∧
      (F.given .Huge, F.unknown .Huge) = if given then (unknowns F.t .Huge (.Wire k) [], []) else ([], unknowns F.t .Huge (.Wire k) []) := by
    rcases hκ with e | e
    · exact ⟨false, e, by simp [Frame.given, Frame.unknown, Frame.last, e]⟩
    · exact ⟨true, e, by simp [Frame.given, Frame.unknown, e, unknowns]⟩
  generalize eU : unknowns F.t .Huge (.Wire k) [] = U at cap lt pos e2
  have ex : (F.extra .Huge).length = if given then 0 else U.length := by
    rw [inf.length, show F.unknown .Huge = _ from congrArg Prod.snd e2]; cases given <;> rfl
  have le : x.extra.len.val = (F.extra .Huge).length := by simp [← h.extra]
  have ex' : (F.extra .Huge).length ≤ U.length := by rw [ex]; split <;> omega
  have b1 : F.others * 8 * U.length ≤ 256 * 8 * 2048 := Nat.mul_le_mul (by omega) cap
  have b2 : F.others * U.length ≤ 256 * 2048 := Nat.mul_le_mul (by omega) cap
  have b3 : U.length * (F.extra .Huge).length ≤ 2048 * 2048 := Nat.mul_le_mul cap (by omega)
  unfold supply.Fit.huge
  refine spec_bind (nodes_huge h.head v ok.2.2) ?_
  rintro ⟨nodes, rest⟩ ⟨hl, hr⟩
  have lr : rest.len.val = F.others := by simpa using (elems_length hr).trans rest_length
  have ll : nodes.len.val = (F.nodes .Huge).length := by simpa using elems_length hl
  refine spec_bind (huge.lagrange_spec _ _ _ _ (by simpa using hl) (by simpa using hr) (by omega) (by rw [rest_length]; omega)) fun all hA => ?_
  refine spec_bind (Pₘ := fun r => List.Forall₂ IsBig r.val ([] ++ (List.range rest.len.val).flatMap fun r =>
    (List.range F.free).map fun i => F.weight .Huge r (slotsOf F.t F.κ + i))) ?_ fun free hfree => ?_
  · unfold supply.Fit.huge_loop0
    refine flat_loop _ _ _ _ _ _ .nil (fun i it it' y hi nx hy => ?_) fun it it' y nx => ?_
    all_goals simp only [supply.Fit.huge_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    · refine free_turn _ (fun a => ?_) v hA ll slots.1.symm (lr ▸ hi) hy
      obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU128 a fun _ _ => rfl)
      exact e
    · exact (spec_ok _).2 rfl
  rw [lr, List.nil_append] at hfree
  refine spec_bind (Pₘ := fun r => r = (x.kind, given, k)) (by rw [h.head.1, e1]; cases given <;> simp) ?_
  rintro _ rfl
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (unknowns_huge v hk _) fun l hu => ?_
  rw [eU] at hu
  have lu : l.len.val = U.length := by simpa using hu.length_eq
  refine spec_bind (Usize.mul_spec (by show 8 * _ ≤ _; omega)) fun i2 f2 => ?_
  have f2 : i2.val = F.others * 8 := by rw [f2, lr, mul_comm]; rfl
  refine spec_bind (Usize.mul_spec (by rw [f2, lu]; omega)) fun i4 f4 => ?_
  rw [f2, lu] at f4
  refine spec_bind (alloc.vec.from_elem_spec _ _ i4 rfl) fun m0 ⟨h0, _⟩ => spec_bind (Usize.mul_spec (by rw [lr, lu]; omega)) fun i6 f6 =>
    spec_bind (map_spec (rest := F.others) hA nodes (by rw [weightTable_length, rest_length, ll]) (by omega) (by omega) hu cap
      (fun u hu e he => by have := lt u hu e he; omega) (by rw [f6, lr, lu])
      ⟨by simp [h0, f4], fun p hp => by rw [h0, Gauss.bang_replicate _ (by omega)]; simp⟩) fun m hm =>
    spec_bind (Usize.mul_spec (by rw [lu, le]; omega)) fun i8 _ =>
    spec_bind (square_spec h v l.len (by omega) (by omega) (by rw [hm.1, lu]) rfl) fun s ⟨s1, s2⟩ => ?_
  rw [lu] at s1 s2
  have val {r c : ℕ} (hr : r < F.others * 8) (hc : c < U.length) :
      ((m.val[r * U.length + c]!.val : ℤ) : ZMod (pub .Huge)) = (F.onColumns .Huge U).val r c := by
    simp only [hm.2 _ (index_lt hr hc), block_div _ hc, block_mod _ hc, ll]
    exact columnsOf_val (fun u hu e he => by have := lt u hu e he; omega) hr hc
  have rows : m.deref.val.length / l.len.val = F.others * 8 := by rw [deref_val, hm.1, lu, Nat.mul_div_cancel _ pos]
  refine spec_bind (huge.matrix_spec _ _ (by rw [rows, deref_val, hm.1, lu]) (by omega) (by omega)) fun map ⟨hmap, _⟩ => ?_
  rw [rows, lu] at hmap
  have hmap : IsMat .Huge map (F.onColumns .Huge U) := hmap.congr rfl rfl fun r hr c hc => by
    rw [← val hr hc, ← nats_getD!, ← deref_val]; rfl
  refine spec_bind (Usize.mul_spec (by show 8 * _ ≤ _; omega)) fun i11 f11 => spec_bind (Matrix.new_spec i11 0#usize
    (by rw [f11]; show 8 * _ < _; omega) (by simp))
    fun none ⟨hnone, _⟩ => ?_
  have hnone : IsMat .Huge none (F.onColumns .Huge []) := (hnone .Huge).congr (by rw [matZero_rows, f11, lr, mul_comm]; rfl) rfl
    fun r _ c hc => absurd hc (Nat.not_lt_zero _)
  have sq : s.deref.val.length = x.extra.len.val * x.extra.len.val := by rw [deref_val, s1, le, ex]; split <;> simp
  refine spec_bind (huge.invert_spec _ _ (by omega) sq) fun w ⟨w1, w2⟩ => ?_
  have same := inverse_congr (M := matOf (nats s.deref.val) x.extra.len.val x.extra.len.val) (M' := F.square .Huge) (N := 2 ^ 128) le
    fun i hi c hc => by
      have hi : i < (F.extra .Huge).length := le ▸ hi
      have full : (F.extra .Huge).length = U.length ∧ F.unknown .Huge = U ∧ F.κ ≠ .Gate := by
        cases given
        · exact ⟨ex, congrArg Prod.snd e2, by simp [e1]⟩
        · simp [ex] at hi
      have hc : c < U.length := full.1 ▸ le ▸ hc
      obtain ⟨y1, y2⟩ := mem_extra (List.getD_eq_getElem _ (0, 0) hi ▸ List.getElem_mem hi)
      simp only [matOf, Frame.square, Frame.row, if_neg fun c : F.Cover _ => full.2.2 c.1, full.2.1, nats_getD!, deref_val, le, full.1,
        s2 i hi c hc]
      exact val (index_lt y1 y2) hc
  have rows : w.deref.val.length / x.extra.len.val = x.extra.len.val := by
    rw [deref_val, w1]
    rcases Nat.eq_zero_or_pos x.extra.len.val with z | z
    exacts [by simp [z], Nat.mul_div_cancel _ z]
  refine spec_bind (huge.matrix_spec _ _ (by rw [rows, deref_val, w1]) (by omega) (by omega)) fun solve ⟨hsolve, _⟩ => ?_
  rw [rows] at hsolve
  refine spec_bind (Pₘ := fun r => IsMat .Huge r.1 (F.onColumns .Huge (F.given .Huge)) ∧ IsMat .Huge r.2 (F.onColumns .Huge (F.unknown .Huge)))
    ?_ fun ⟨a, b⟩ ⟨ha, hb⟩ => spec_bind (huge.expand_spec _ _ _ (by simpa using hfree) (by rw [h.head.2.2]; omega) (by rw [h.head.2.2]; omega)
      (by rw [fromFree_list, h.head.2.2]; simp) (by rw [fromFree_list, h.head.2.2, Nat.mul_div_cancel _ (by omega)]; omega)) fun f hf =>
      (spec_ok _).2 ⟨h, by rwa [h.head.2.2] at hf, ha, hb, hsolve.congr le.symm le.symm fun r hr c hc => ?_⟩
  · rw [show F.given .Huge = _ from congrArg Prod.fst e2, show F.unknown .Huge = _ from congrArg Prod.snd e2]
    cases given
    exacts [(spec_ok _).2 ⟨hnone, hmap⟩, (spec_ok _).2 ⟨hmap, hnone⟩]
  · rw [deref_val, w2 (same.1 inf.unit) r hr c hc, same.2]; rfl

end Refine.LargeEngine.Proof.Frames
