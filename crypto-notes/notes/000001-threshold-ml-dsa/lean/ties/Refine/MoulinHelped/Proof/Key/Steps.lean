import Refine.MoulinHelped.Proof.Compare
import Refine.MoulinHelped.Proof.Key.Writer
open Refine.Moulin Moulin MoulinHelped
/-! # The key's own relations: the trits, the ties and the autocorrelation -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Key
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {a : S → Fp} {W : engine.Engine → List (Relation S) → List (S × S) → Prop} {np nk : ℕ}
  {kept e : ℕ → S}

/-- The points of the key, from the points of the values, of their squares and the opened cubes. -/
theorem key_spec (E : Evals a) (pr : key.Program) (x cubes : Slice U64) {sq : ℕ → S} {y : ℕ → Fp} {n : ℕ}
    (hx : Fps x.val 5632 fun i => a (base kept i)) (hs : Fps pr.squares.val 5632 fun i => a (sq i)) (hy : Fps cubes.val n y) (hn : 5632 ≤ n) :
    key.Program.key pr x cubes ⦃ r => Fps r.val 2816 fun i => a (keyOf kept sq y i) ⦄ := by
  have co := coords
  have om : key.OMEGA ⦃ r => Fp1 r omega ⦄ := by unfold key.OMEGA; exact from_p _ (k := 15615747618011) rfl
  have cr : key.CUBE_ROOT.val = 3661460056747 := by unfold key.CUBE_ROOT; rfl
  let t (j : ℕ) := a (trit kept sq y j)
  unfold key.Program.key key.Program.key_loop
  refine spec_bind (zeros_p _) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind om fun f hf => spec_bind om fun f1 hf1 => spec_bind (mul_spec _ _ _ _ hf hf1) fun f2 hf2 => spec_bind om fun f3 hf3 =>
    spec_bind (sub_spec _ _ _ _ hf3 hf2) fun f4 hf4 => spec_bind (inv_spec _ _ hf4) fun sc hsc => spec_bind trits_spec fun m hm => ?_
  refine span_loop _ (fun j (s : alloc.vec.Vec U64) => Fps s.val 2816 fun i => (if 2 * i < j then 3 * t (2 * i) else 0) + if 2 * i + 1 < j then t (2 * i + 1) else 0)
    _ _ _ _ (by simp) ((hv.cast co).congr fun i _ => by simp) (fun j it it' s _ hj q I => ?_) fun it it' s q I => ?_
  · unfold key.Program.key_loop.body
    simp only [q, bind_tc_ok, secret_deref, secret_deref_mut, alloc.vec.Vec.index_mut_slice_index, Std.uncurry_apply_pair]
    refine spec_bind (fps_slice hy j (by omega)) fun c hc => spec_bind (pow_p _ _ hc) fun c1 hc1 => spec_bind (inv_spec _ _ hc1) fun o ho =>
      spec_bind (fps_slice hx j (by omega)) fun g hg => spec_bind (mul_spec _ _ _ _ hg ho) fun g1 hg1 =>
      spec_bind (fps_vec hs j (by omega)) fun u hu => spec_bind (mul_spec _ _ _ _ hu ho) fun u1 hu1 =>
      spec_bind (mul_spec _ _ _ _ hu1 ho) fun u2 hu2 => spec_bind (sub_spec _ _ _ _ hg1 hu2) fun d hd =>
      spec_bind (mul_spec _ _ _ _ hsc hd) fun tr htr => ?_
    have ht : Fp1 tr (t j.val) := fp1_congr htr (by
      simp only [t, trit, below, if_pos (show j.val < 5632 by omega), E.smul, E.sub, cubeRoot, cr]; ring)
    step as ⟨i, hi⟩
    refine spec_bind (fps_vec I i (by omega)) fun w hw => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (Pₘ := fun z => Fp1 z (if j.val % 2 = 0 then 3 * t j.val else t j.val)) ?_ fun z hz =>
      spec_bind (add_spec _ _ _ _ hw hz) fun z1 hz1 => ?_
    · split
      · have : j.val % 2 = 0 := by scalar_tac
        exact spec_bind (add_spec _ _ _ _ ht ht) fun z hz => spec_mono (add_spec _ _ _ _ hz ht) fun z1 hz1 =>
          fp1_congr hz1 (by rw [if_pos this]; ring)
      · have : j.val % 2 ≠ 0 := by scalar_tac
        exact (spec_ok _).2 (by rw [if_neg this]; exact ht)
    step as ⟨i2, hi2⟩
    refine spec_bind (vec_put s i2 (by rw [I.1]; omega)) fun ⟨_, bk⟩ hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at hb ⊢
    rw [hb]
    refine I.put (fp1_congr hz1 ?_) fun k _ hk => ?_
    · rw [show i2.val = i.val by omega]
      by_cases p : j.val % 2 = 0
      · rw [if_neg (by omega), if_neg (by omega), if_pos p, if_pos (by omega), if_neg (by omega), show 2 * i.val = j.val by omega]; ring
      · rw [if_pos (by omega), if_neg (by omega), if_neg p, if_pos (by omega), if_pos (by omega), show 2 * i.val + 1 = j.val by omega]; ring
    · congr 1 <;> refine if_congr (by omega) rfl rfl
  · unfold key.Program.key_loop.body
    simp only [q, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, I.congr fun i hi => ?_⟩
    rw [if_pos (by omega), if_pos (by omega), keyOf, E.add, E.smul]

theorem claimList_add (m : Option Bool) (n k : ℕ) (p : Pairs S) (v : ℕ → S) : claimList m (n + k) p v =
    claimList m n p v ++ (List.range k).map fun i => ⟨p.map fun x => (x.1 (n + i), x.2 (n + i)), v (n + i), m⟩ := by
  simp [claimList, List.range_add, Function.comp_def]
/-- The ties of the key and of the multiples of q, and the slots of the autocorrelation. -/
theorem tie_spec (E : Evals a) (T : Writer a W np nk) (hk : 4480 ≤ nk) (pr : key.Program) {g : engine.Engine} (h : W g [] [])
    (s : alloc.vec.Vec U64) {x : ℕ → S} (hs : Fps s.val 2816 fun i => a (x i)) (hb : Fps pr.bits.val 30984 fun i => a (bitAt e i)) :
    key.Program.tie pr g s ⦃ g' => W g' (claimList true 4352 [] (tiedVal e x) ++ claimList true 128 (gramPairs Class.c32.row x) 0) [] ⦄ := by
  have co := coords; have qu := quotient_val; have nv := n_val'; have po := polys_val
  have room : ∀ l : List (Relation S), l.length < 4480 → l.length < 2 ^ 13 ∧ masksIn true l < nk := fun l hl =>
    ⟨by omega, by have := masksIn_le true l; omega⟩
  unfold key.Program.tie key.Program.tie_loop0 key.Program.tie_loop1 key.Program.tie_loop2
  refine spec_bind (span_loop _ (fun i g' => W g' (claimList true i [] (tiedVal e x)) []) (fun g' => W g' (claimList true 2816 [] (tiedVal e x)) [])
    _ _ _ (by simp) h (fun i it it' g' _ hi q I => ?_) fun it it' g' q I => ?_) fun g2 h2 => spec_bind len_k fun m hm => ?_
  · unfold key.Program.tie_loop0.body
    simp only [q, bind_tc_ok, secret_deref]
    have r := room (claimList true i.val [] (tiedVal e x)) (by simp; omega)
    refine spec_bind (fps_vec hs i (by omega)) fun f hf => spec_bind (T.tie _ _ _ f (tiedVal e x i.val) I r.1 r.2
      (by rw [tiedVal, if_pos (by omega)]; exact hf)) fun g1 h1 => (spec_ok _).2 ⟨g1, rfl, by rw [claimList_succ]; exact h1⟩
  · unfold key.Program.tie_loop0.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨g', rfl, co ▸ I⟩
  refine spec_bind (span_loop _ (fun i g' => W g' (claimList true (2816 + i) [] (tiedVal e x)) []) (fun g' => W g' (claimList true 4352 [] (tiedVal e x)) [])
    _ _ _ (by simp) h2 (fun i it it' g' _ hi q I => ?_) fun it it' g' q I => ?_) fun g3 h3 => ?_
  · unfold key.Program.tie_loop1.body
    simp only [q, bind_tc_ok, secret_deref]
    have r := room (claimList true (2816 + i.val) [] (tiedVal e x)) (by simp; omega)
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
    rw [qu] at e1 e3
    refine spec_bind (fps_vec_range hb i1 i3 20 (by omega) (by omega)) fun z hz => spec_bind (number_spec z _ hz (by omega) (by omega)) fun f hf =>
      spec_bind (T.tie _ _ _ f (tiedVal e x (2816 + i.val)) I r.1 r.2 (fp1_congr hf ?_)) fun g1 h1 =>
        (spec_ok _).2 ⟨g1, rfl, by rw [← Nat.add_assoc, claimList_succ]; exact h1⟩
    rw [tiedVal, if_neg (by omega), E.sum, qu]
    exact sum_congr rfl fun j hj => by rw [E.smul, Nat.mod_eq_of_lt (mem_range.1 hj), e1, Nat.add_sub_cancel_left]
  · unfold key.Program.tie_loop1.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨g', rfl, by rw [hm] at I; exact I⟩
  simp only [secret_deref_mut, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (forward_each_spec _ 2816 _ hs) fun z hz => spec_bind gram_len fun m1 hm1 => ?_
  have hz' : Fps (⟨z⟩ : alloc.vec.Vec U64).val 2816 fun i => a (slot x (i / 256) (i % 256)) := hz.congr fun i hi => by
    rw [E.slot]
    simp only [Mapping.apply, Mapping.size, Mapping.whole, show (2816 : ℕ) % 256 = 0 from rfl, Nat.sub_zero, if_pos hi, slot, mul_zero, zero_add]
  refine span_loop _ (fun k g' => W g' (claimList true 4352 [] (tiedVal e x) ++ claimList true k (gramPairs Class.c32.row x) 0) []) _
    _ _ _ (by simp) (by simpa [claimList] using h3) (fun k it it' g' _ hk q I => ?_) fun it it' g' q I => ?_
  · unfold key.Program.tie_loop2.body key.Program.tie_loop2_loop0
    simp only [q, bind_tc_ok]
    have r := room (claimList true 4352 [] (tiedVal e x) ++ claimList true k.val (gramPairs Class.c32.row x) 0) (by simp; omega)
    refine spec_bind (span_loop _ (fun b g' => W g' (claimList true 4352 [] (tiedVal e x) ++ claimList true k.val (gramPairs Class.c32.row x) 0)
        ((List.range b).map fun b => (scaleOf Class.c32.row b ^ 2 • slot x b k.val, slot x b (255 - k.val))))
      (fun g' => W g' (claimList true 4352 [] (tiedVal e x) ++ claimList true k.val (gramPairs Class.c32.row x) 0)
        ((gramPairs Class.c32.row x).map fun p => (p.1 k.val, p.2 k.val))) _ _ _ (by simp) I (fun b jt jt' g1 _ hb' q' J => ?_) fun jt jt' g1 q' J => ?_)
      fun g4 h4 => spec_bind (T.tie _ _ _ _ 0 h4 r.1 r.2 (E.zero ▸ zero_fp)) fun g5 h5 =>
        (spec_ok _).2 ⟨g5, rfl, by rw [claimList_succ _ k.val, ← List.append_assoc]; exact h5⟩
    · unfold key.Program.tie_loop2_loop0.body
      simp only [q', bind_tc_ok, secret_deref]
      refine scale_sq b _ fun sc hsc => ?_
      step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
      rw [nv] at e3
      refine spec_bind (fps_vec hz' i4 (by omega)) fun f hf => spec_bind (mul_spec _ _ _ _ hsc hf) fun f1 hf1 => ?_
      step as ⟨i5, e5⟩; step as ⟨i6, e6⟩; step as ⟨i7, e7⟩; step as ⟨i8, e8⟩
      rw [nv] at e5 e6
      refine spec_bind (fps_vec hz' i8 (by omega)) fun f2 hf2 => ?_
      rw [show i4.val / 256 = b.val by omega, show i4.val % 256 = k.val by omega, ← E.smul] at hf1
      rw [show i8.val / 256 = b.val by omega, show i8.val % 256 = 255 - k.val by omega] at hf2
      exact spec_bind (T.product _ _ _ f1 f2 _ _ J r.1 (by simp; omega) hf1 hf2) fun u hu =>
        (spec_ok _).2 ⟨_, rfl, by rw [List.range_succ, List.map_append]; exact hu⟩
    · unfold key.Program.tie_loop2_loop0.body
      simp only [q', bind_tc_ok]
      exact (spec_ok _).2 ⟨g1, rfl, by rw [po] at J; simpa only [gramPairs, List.map_map, Function.comp_def] using J⟩
  · unfold key.Program.tie_loop2.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨g', rfl, hm1 ▸ I⟩

/-- The sum of squares of the autocorrelation, and its first coefficient as a tested value. -/
theorem sum_squares_spec (E : Evals a) (T : Writer a W np nk) (hp : 1 ≤ np) (pr : key.Program) (ht : pr.tested.val = []) {g : engine.Engine}
    (h : W g [] []) (s : Slice U64) {half : ℕ → S} (hs : Fps s.val 128 fun i => a (half i)) :
    key.Program.sum_squares pr g s ⦃ r => W r.2 (claimList false 1 (squarePairs Class.c32.row (gramOf half)) 0) [] ∧
      ∃ t : alloc.vec.Vec U64, r.1 = { pr with tested := t } ∧ Fps t.val 1 fun _ => a (low Class.c32.row (gramOf half) 0) ⦄ := by
  unfold key.Program.sum_squares key.Program.sum_squares_loop
  refine spec_bind (gram_spec s hs) fun gm hg => scale_sq 0#usize _ fun sc hsc => spec_bind (inv_spec _ _ hsc) fun o ho =>
    spec_bind gram_len fun m hm => ?_
  have lo : ∀ i, (scaleOf Class.c32.row (0#usize : Usize).val ^ 2)⁻¹ * gramOf (fun i => a (half i)) i = a (low Class.c32.row (gramOf half) i) :=
    fun i => by rw [low, E.smul, gramOf_ev E]; rfl
  refine spec_bind (span_loop _ (fun i g' => W g' [] ((List.range (i - 1)).map fun j =>
      (low Class.c32.row (gramOf half) (j + 1), low Class.c32.row (gramOf half) (j + 1))))
    (fun g' => W g' [] ((squarePairs Class.c32.row (gramOf half)).map fun p => (p.1 0, p.2 0))) _ _ _ (by simp; omega) h
    (fun i it it' g' h1 hi q I => ?_) fun it it' g' q I => ?_) fun g2 h2 => ?_
  · unfold key.Program.sum_squares_loop.body
    simp only [q, bind_tc_ok, secret_deref]
    have h1 : 1 ≤ i.val := h1
    refine spec_bind (fps_vec hg i (by omega)) fun f hf => spec_bind (mul_spec _ _ _ _ ho hf) fun f1 hf1 =>
      spec_bind (fps_vec hg i (by omega)) fun f2 hf2 => spec_bind (mul_spec _ _ _ _ ho hf2) fun f3 hf3 => ?_
    rw [lo] at hf1 hf3
    refine spec_bind (T.product _ _ _ f1 f3 _ _ I (by simp) (by simp; omega) hf1 hf3) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Nat.add_sub_cancel, show i.val = i.val - 1 + 1 by omega, List.range_succ, List.map_append, List.map_singleton,
      show i.val - 1 + 1 = i.val by omega]
    exact hu
  · unfold key.Program.sum_squares_loop.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨g', rfl, by rw [hm] at I; simpa only [squarePairs, List.map_map, Function.comp_def] using I⟩
  refine spec_bind (T.masked _ _ _ _ 0 h2 (by simp) (by simp [masksIn]; omega) (E.zero ▸ zero_fp)) fun w hw => ?_
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (fps_vec hg 0#usize (by simp)) fun f hf => spec_bind (mul_spec _ _ _ _ ho hf) fun f1 hf1 => ?_
  rw [lo] at hf1
  exact spec_bind (push_p pr.tested f1 (n := 0) (f := fun _ => a (low Class.c32.row (gramOf half) 0)) (ht ▸ Fps.nil _) hf1 (by omega))
    fun t e => (spec_ok _).2 ⟨hw, t, rfl, e⟩

/-- The values whose cubes open, as key_step reads them first. -/
theorem base_spec {β : Type} (g : engine.Engine) {n : ℕ} (hn : 5665 ≤ n) (hk : Fps g.kept.1.val n fun i => a (kept i))
    (f : alloc.vec.Vec U64 → Result β) {post : β → Prop} (h : ∀ v : alloc.vec.Vec U64, (Fps v.val 5632 fun i => a (base kept i)) → f v ⦃ post ⦄) :
    (do let i ← key.ROWS + key.SEEDS; let i1 ← key.FIRST_MASK
        let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) g.kept.1 { start := i, «end» := i1 }
        let v1 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s1; f v1) ⦃ post ⦄ := by
  have := rows_val; have := seeds_val
  step as ⟨i, hi⟩
  have hi : i.val = 33 := by omega
  exact spec_bind first_spec fun j hj => spec_bind (fps_vec_range hk i j 5632 (by omega) (by omega)) fun s hs =>
    spec_bind (fp_to_vec s) fun v hv => h v (by rw [hv]; simpa only [hi, base, after] using hs)
theorem squares_loop (E : Evals a) (T : Writer a W np nk) (hp : 5632 ≤ np) {g : engine.Engine} (h : W g [] []) (m : Usize) (hm : m.val = 5632)
    (v : alloc.vec.Vec U64) (hv : Fps v.val 5632 fun i => a (base kept i)) : key.Program.key_step_loop0 ⟨0#usize, m⟩ g.work v ⦃ w =>
      W { g with work := w } (claimList (some false) 5632 [(base kept, base kept)] 0) [] ⦄ := by
  have T' := T.timing E g [] (cap := 5632) (by simp) (by simpa [masksIn] using hp)
  unfold key.Program.key_step_loop0
  refine span_loop _ (fun i w => W { g with work := w } (claimList (some false) i [(base kept, base kept)] 0) []) _ _ _ _ (by simp) h
    (fun i it it' w _ hi q I => ?_) fun it it' w q I => ?_
  · unfold key.Program.key_step_loop0.body
    simp only [q, bind_tc_ok, secret_deref]
    exact spec_bind (fps_vec hv i (by omega)) fun f hf => spec_bind (fps_vec hv i (by omega)) fun f1 hf1 =>
      spec_bind (T'.times w _ f f1 _ _ I (by simp; omega) hf hf1) fun w1 h1 => (spec_ok _).2 ⟨w1, rfl, by rw [claimList_succ]; exact h1⟩
  · unfold key.Program.key_step_loop0.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hm ▸ I⟩
theorem cubes_loop (E : Evals a) (T : Writer a W np nk) {g : engine.Engine} (h : W g [] []) (m : Usize) (hm : m.val = 5632)
    (v : alloc.vec.Vec U64) (hv : Fps v.val 5632 fun i => a (base kept i)) (out : Slice U64) {sq : ℕ → S} {n : ℕ} {f : ℕ → Fp}
    (ho : Fps out.val n f) (hn : 5632 ≤ n) (hf : ∀ i < 5632, f i = a (sq i)) : key.Program.key_step_loop1 ⟨0#usize, m⟩ g.work out v ⦃ w =>
      W { g with work := w } (claimList none 5632 [(base kept, sq)] 0) [] ⦄ := by
  unfold key.Program.key_step_loop1
  refine span_loop _ (fun i w => W { g with work := w } (claimList none i [(base kept, sq)] 0) []) _ _ _ _ (by simp) h
    (fun i it it' w _ hi q I => ?_) fun it it' w q I => ?_
  · unfold key.Program.key_step_loop1.body
    simp only [q, bind_tc_ok, secret_deref]
    exact spec_bind (fps_vec hv i (by omega)) fun x hx => spec_bind (fps_slice ho i (by omega)) fun y hy =>
      spec_bind (T.product _ _ _ x y _ _ I (by simp; omega) (by simp) hx (hf i.val (by omega) ▸ hy)) fun r hr =>
      spec_bind (T.close _ _ _ _ 0 hr (by simp; omega) (E.zero ▸ zero_fp)) fun r1 h1 => (spec_ok _).2 ⟨_, rfl, by rw [claimList_succ]; exact h1⟩
  · unfold key.Program.key_step_loop1.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hm ▸ I⟩
end Refine.Helped.Key
