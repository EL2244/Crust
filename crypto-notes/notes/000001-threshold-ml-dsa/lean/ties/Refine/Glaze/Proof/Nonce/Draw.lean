import Refine.Glaze.Proof.Nonce.Centres
import Refine.Glaze.Proof.Normal
import Refine.Glaze.Proof.Link.Wipe
import Refine.Gauss.Proof.Shape
import Refine.Gauss.Proof.Words
import Rust.Std.SpecIter
/-! # The integer draw -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

open Mldsa (read)
open Rime.Lemmas.Sampler (bound)
variable {l k : ℕ} {t : Rest}

/-- The samplers hold the tables of the key's variances. -/
structure Ready (s : nonce.Samplers) (l k : ℕ) (t : Rest) : Prop where
  shape : Gauss.IsShape s.shape t.v₁ t.v₂ l k
  rounder : Normal.IsRounder s.rounder
  wide : if t.v₀ = t.v₂ then s.wide = none else 1 ≤ k ∧ ∃ p, s.wide = some p ∧ Gauss.IsPlanes p t.v₀ 1
  l : s.l.val = l
  k : s.k.val = k

theorem rows_spec {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Std.Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) a n ⦃ v => v.val.length = n.val ⦄ := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact spec_mono (alloc.vec.from_elem_spec _ _ n e) fun _ h => h.2
theorem wipe_rows {Z : Type} {N : Usize} (inst : zeroize.DefaultIsZeroes Z) (z : Z) (h : inst.coredefaultDefaultInst.default = ok z)
    (v : Vec (Std.Array Z N)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket inst)) v = ok (alloc.vec.Vec.new _) :=
  vec_zeroize _ (Array.repeat N z) (fun a => array_zeroize _ z (fun _ => h) a) v
theorem read_get (f : Flow) (i n x : ℕ) (h : x < n) : (read f i n)[x]! = f (i + x) := by
  rw [getElem!_pos _ x (by simpa [Mldsa.read] using h)]; simp [Mldsa.read]

theorem fill_blocks {f i} (d) (h : Gives d f i) (s : Slice Gauss.Block) :
    nonce.Samplers.draw_two_loop0_loop0 ⟨s, 0⟩ (fun im => im) d ⦃ d' im back => Gives d' f (i + s.val.length * 136) ∧
      (back im).slice.val.length = s.val.length ∧
      ∀ j < s.val.length, bytes ((back im).slice.val[j]!).val = read f (i + 136 * j) 136 ⦄ := by
  unfold nonce.Samplers.draw_two_loop0_loop0
  refine loop.spec_decr_nat (fun x => s.val.length - x.1.i) (fun x => x.1.slice = s ∧ x.1.i ≤ s.val.length ∧
    Gives x.2.2 f (i + x.1.i * 136) ∧
    Wrote s.val.length x.1.i (fun j (b : Gauss.Block) => bytes b.val = read f (i + 136 * j) 136) x.2.1) _ _ _ ?_
    ⟨rfl, by simp, by simpa using h, Wrote.start _ _⟩
  rintro ⟨it, back, d⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [nonce.Samplers.draw_two_loop0_loop0.body]
  by_cases c : it.i < it.slice.val.length
  · obtain ⟨nb, e, hnb⟩ := iterMut_next_some it c
    simp only [e, bind_tc_ok]
    step as ⟨u, ub, hu, hb⟩
    have lu : u.length = 136 := by rw [Slice.length, hu]; simp
    step with fill_spec d u h3 as ⟨d', y, y1, y2, y3⟩
    rw [lu] at y1 y2 y3
    rw [h1] at c
    refine ⟨h1, c, by rwa [Nat.add_mul, ← add_assoc], h4.next c ?_ hnb, by omega⟩
    rw [hb, back_val _ _ y1, y2, mul_comm]
  · simp only [iterMut_next_none it (not_lt.1 c), bind_tc_ok]
    have e : it.i = s.val.length := by rw [h1] at c; omega
    rw [e] at h3 h4
    obtain ⟨a, b, -⟩ := h4 it (by rw [h1])
    exact (spec_ok _).2 ⟨h3, a, b⟩
theorem bit_eq {f : Flow} {i per : ℕ} {blocks : List Gauss.Block} (hb : ∀ j < 64 * per, bytes (blocks[j]!).val = read f (i + 136 * j) 136) :
    Gauss.bit per blocks = bit per (read f i (64 * per * 136)) := by
  funext a p
  unfold Gauss.bit bit
  by_cases c : a < 64 ∧ p < 1088 * per
  · have h1 : per * a + per ≤ 64 * per := by nlinarith [c.1]
    have h2 : (bytes (blocks[per * a + p / 1088]!).val)[p / 8 % 136]! = (read f (i + 136 * (per * a + p / 1088)) 136)[p / 8 % 136]! := by
      rw [hb _ (by omega)]
    have h3 : p / 8 % 136 < (blocks[per * a + p / 1088]!).val.length := by simp; omega
    rw [read_get _ _ _ _ (by omega), getElem!_pos (bytes _) (p / 8 % 136) (by simpa [bytes] using h3)] at h2
    rw [read_get _ _ _ _ (by rw [mul_assoc]; omega), getElem!_pos _ (p / 8 % 136) h3,
      show i + (136 * per * a + p / 8) = i + 136 * (per * a + p / 1088) + p / 8 % 136 by rw [mul_assoc]; omega, ← h2]
    simp [bytes, byte]
  · simp [c]

theorem join_spec (hw : Words64) (L e : Usize) (one two : Vec Gauss.Poly) (out : Vec Ints) (hl : L.val = l) (he : e.val = l + k)
    (h15 : l + k ≤ 15) (h1 : one.val.length = l) (h2 : two.val.length = k) (h0 : out.val = []) :
    nonce.Samplers.draw_two_loop0_loop1 ⟨0#usize, e⟩ L one two out ⦃ r => r.val.map ip = (List.range (l + k)).map fun j =>
      Vector.ofFn fun c : Fin 256 => if j < l then Gauss.coeff one.val j c else Gauss.coeff two.val (j - l) c ⦄ := by
  have hN := N_val
  have big := hw.max
  unfold nonce.Samplers.draw_two_loop0_loop1
  refine index_loop _ (fun u (r : Vec Ints) => r.val.map ip = (List.range u).map fun j =>
    Vector.ofFn fun c : Fin 256 => if j < l then Gauss.coeff one.val j c else Gauss.coeff two.val (j - l) c) _ _ _ _ (by simp)
    (by simp [h0]) ?_ ?_
  · intro j it it' r hj e' hr
    have hj : j.val < l + k := he ▸ hj
    have lr : r.val.length = j.val := by simpa using congrArg List.length hr
    simp only [nonce.Samplers.draw_two_loop0_loop1.body, e', bind_tc_ok]
    have row : nonce.Samplers.draw_two_loop0_loop1_loop0 ⟨0#usize, ring.N⟩ L one two j (Array.repeat 256#usize 0#i64) ⦃ a =>
        ip a = Vector.ofFn fun c : Fin 256 => if j.val < l then Gauss.coeff one.val j c else Gauss.coeff two.val (j - l) c ⦄ := by
      unfold nonce.Samplers.draw_two_loop0_loop1_loop0
      refine spec_mono (fill_loop _ (fun c (v : I64) => v.val = if j.val < l then Gauss.coeff one.val j c else
        Gauss.coeff two.val (j - l) c) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
        fun r hr => ip_ext fun i hi => by rw [hr.1 i (by simp) (by omega), Vector.getElem_ofFn]
      · intro i it it' x _ hi e _ _
        have hi : i.val < 256 := hN ▸ hi
        simp only [nonce.Samplers.draw_two_loop0_loop1_loop0.body, e, bind_tc_ok]
        have pick : (if j < L then (do
            let a ← alloc.vec.Vec.index_usize one j
            a.index_usize i) else do
            let i3 ← j - L
            let a ← alloc.vec.Vec.index_usize two i3
            a.index_usize i) ⦃ u => u.val = if j.val < l then Gauss.coeff one.val j i else Gauss.coeff two.val (j - l) i ⦄ := by
          by_cases c : j.val < l
          · rw [if_pos (show j < L by scalar_tac), if_pos c]
            step as ⟨a, ea⟩
            step with read_spec a i (by simpa using hi) as ⟨u, eu⟩
            rw [Gauss.coeff, getElem!_pos one.val _ (by omega), ← ea, ← eu]
          · rw [if_neg (show ¬ j < L by scalar_tac), if_neg c]
            step as ⟨m, em, _⟩
            step as ⟨a, ea⟩
            step with read_spec a i (by simpa using hi) as ⟨u, eu⟩
            have em : j.val - l = m.val := by omega
            rw [Gauss.coeff, em, getElem!_pos two.val _ (by omega), ← ea, ← eu]
        step with pick as ⟨u, eu⟩
        step as ⟨v, ev⟩
        step as ⟨z, ez⟩
        exact ⟨v, by rw [ev, ← eu]; simp, by rw [ez]⟩
      · intro it it' x e; simp [nonce.Samplers.draw_two_loop0_loop1_loop0.body, e]
    step with row as ⟨a, ea⟩
    step as ⟨r', er⟩
    exact ⟨r', rfl, by rw [er, List.map_append, hr, List.range_succ, List.map_append, List.map_singleton, ea]; rfl⟩
  · intro it it' r e' hr
    simp only [nonce.Samplers.draw_two_loop0_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, he ▸ hr⟩

theorem draw₂_runs (hw : Words64) {s} (hs : Ready s l k t) {f i} (d) (h : Gives d f i) :
    Runs (nonce.Samplers.draw_two s d) (draw₂ l k t f i) fun r y => r.1.val.map ip = y.1 ∧ Gives r.2 f y.2 := by
  have big := hw.max
  have h15 := hs.shape.fits.2.2.2.1
  have hl := hs.l
  have hk := hs.k
  unfold nonce.Samplers.draw_two nonce.Samplers.draw_two_loop0 draw₂
  refine Runs.firstKept _ _ _ f (fun d j => Gives d f j) _ d i h fun d j h => ?_
  simp only [nonce.Samplers.draw_two_loop0.body]
  step with Gauss.blocks_spec hs.shape as ⟨n, en⟩
  step with rows_spec core.clone.CloneU8 (fun _ => rfl) as ⟨blocks, lb⟩
  simp only [lift, alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut, ct.open, bind_tc_ok]
  step with fill_blocks d h blocks.slice as ⟨d', im, back, g1, g2, g3⟩
  have lb : blocks.slice.val.length = 64 * ((l + k) / 2) := lb.trans en
  rw [lb] at g1 g2 g3
  step with rows_spec core.clone.CloneI32 (fun _ => rfl) as ⟨one, l1⟩
  step with rows_spec core.clone.CloneI32 (fun _ => rfl) as ⟨two, l2⟩
  have d1 : (alloc.vec.Vec.deref ⟨(back im).slice⟩).val = (back im).slice.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  step with Gauss.sample_spec hs.shape (alloc.vec.Vec.deref ⟨(back im).slice⟩) one.slice two.slice (d1 ▸ g2) (l1.trans hl)
    (l2.trans hk) as ⟨b, u, w, got⟩
  step as ⟨m, em⟩
  step as ⟨e, ee⟩
  step with join_spec (l := l) (k := k) hw s.l e ⟨u⟩ ⟨w⟩ (alloc.vec.Vec.with_capacity _ m) hl (by omega) h15 got.lengths.1
    got.lengths.2 rfl as ⟨out, eo⟩
  rw [wipe_rows _ 0#u8 rfl, wipe_rows _ 0#i32 rfl, wipe_rows _ 0#i32 rfl, wipe_rows _ 0#i64 rfl]
  have bits := bit_eq g3
  have flag := got.flag
  have e1 := got.one_eq
  have e2 := got.two_eq
  rw [d1, bits] at flag e1 e2
  simp only [bind_tc_ok]
  generalize Gauss.fails _ _ _ _ _ = bad at flag ⊢
  subst flag
  cases bad
  swap
  · exact (spec_ok _).2 ⟨d', rfl, g1⟩
  · refine (spec_ok _).2 ⟨_, rfl, eo.trans (List.map_congr_left fun j hj => congrArg Vector.ofFn (funext fun c => ?_)), g1⟩
    have hj := List.mem_range.1 hj
    split_ifs with c'
    · exact e1 j c' c c.isLt
    · exact e2 (j - l) (by omega) c c.isLt
theorem draw₂_mem (h : Gauss.Fits t.v₁ t.v₂ l k) {f i y} (e : draw₂ l k t f i = some y) : y.1.length = l + k ∧
    ∀ j < l + k, ∀ v ∈ y.1[j]!, |v| ≤ if j < l then bound t.v₁.1 t.v₁.2 else bound t.v₂.1 t.v₂.2 := by
  obtain ⟨j, e, -⟩ := firstKept_mem e
  dsimp only at e
  split_ifs at e
  rw [← Option.some.inj e]
  refine ⟨by simp, fun j hj v hv => ?_⟩
  rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range, Vector.mem_ofFn] at hv
  obtain ⟨c, rfl⟩ := hv
  split_ifs
  · exact Gauss.lane_le h.1 _ _ _ _
  · exact Gauss.lane_le h.2.1 _ _ _ _
theorem kept_on {α : Type} {w} {keep : Bytes → Option α} {f i y} (e : firstKept w keep f i = some y) : i ≤ y.2 := by
  unfold firstKept at e
  split at e
  · cases e; exact Nat.le_add_right _ _
  · cases e
theorem draw_drawn (h : KeyIn l k t) {f i y} (e : draw l k t f i = some y) : Drawn l k t y.1 ∧ i ≤ y.2 := by
  obtain ⟨⟨n, j⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨a, b⟩ := draw₂_mem h.fits e1
  have o := kept_on e1
  dsimp only at e2 a b o
  split_ifs at e2 with c
  · cases e2
    refine ⟨⟨a, fun j hj v hv => ?_⟩, o⟩
    have := b j hj v hv
    unfold Rest.var
    split_ifs at this ⊢ <;> first | exact this | exact c ▸ this
  · obtain ⟨z, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    unfold sample1 at e3
    have o2 := kept_on e3
    refine ⟨⟨(List.length_set ..).trans a, fun j hj v hv => ?_⟩, o.trans o2⟩
    obtain ⟨_, e4, -⟩ := firstKept_mem e3
    dsimp only at e4 hv
    split_ifs at e4
    unfold Rest.var
    by_cases d : j = l
    · have ez := (Option.some.inj e4).symm
      generalize z.1 = u at ez hv
      rw [d, getElem!_pos _ l (by rw [List.length_set]; omega), List.getElem_set_self, ez, Vector.mem_ofFn] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [if_neg (by omega), if_pos d]
      exact Gauss.lane_le h.allowed _ _ _ _
    · rw [getElem!_pos _ j (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm d), ← getElem!_pos n j (by omega)] at hv
      have := b j hj v hv
      split_ifs at this ⊢ <;> exact this

/-- A loop that sees a kept try one turn late. -/
theorem kept_late {σ γ α : Type} (body : σ → Result (ControlFlow σ γ)) (w : ℕ) (keep : Bytes → Option α) (f : Flow)
    (At : σ → ℕ → Prop) (post : γ → α × ℕ → Prop) (s : σ) (i : ℕ) (h0 : At s i)
    (hs : ∀ s j, At s j → body s ⦃ r => ∃ s', r = cont s' ∧ match keep (read f j w) with
      | some v => ∃ y, body s' = ok (done y) ∧ post y (v, j + w)
      | none => At s' (j + w) ⦄) : Runs (loop body s) (firstKept w keep f i) post := by
  unfold firstKept
  split
  · rename_i h
    have key : ∀ t j s v, At s j → keep (read f (j + w * t) w) = some v → (∀ u < t, ¬ (keep (read f (j + w * u) w)).isSome) →
        loop body s ⦃ r => post r (v, j + w * (t + 1)) ⦄ := by
      intro t
      induction t with
      | zero =>
        intro j s v a e _
        have := hs s j a
        rw [Nat.mul_zero, Nat.add_zero] at e
        simp only [e] at this
        obtain ⟨_, e', s', rfl, y, e2, p⟩ := spec_imp_exists this
        rw [loop_turn, e', bind_tc_ok]
        dsimp only
        rw [loop_turn, e2]
        simpa using p
      | succ t ih =>
        intro j s v a e m
        have := hs s j a
        have n : keep (read f j w) = none := by simpa using m 0 (by omega)
        simp only [n] at this
        obtain ⟨_, e', s', rfl, p⟩ := spec_imp_exists this
        rw [loop_turn, e', bind_tc_ok]
        have := ih (j + w) s' v p (by rw [← e]; congr 2; ring) fun u hu => by
          have := m (u + 1) (by omega)
          rwa [show j + w * (u + 1) = j + w + w * u by ring] at this
        rwa [show j + w + w * (t + 1) = j + w * (t + 1 + 1) by ring] at this
    exact key _ i s _ h0 (Option.some_get _).symm fun u hu => Nat.find_min h hu
  · rename_i h
    refine loop_div body (fun s => ∃ t, At s (i + w * t)) ?_ s ⟨0, by simpa using h0⟩
    rintro s ⟨t, a⟩
    have := hs s _ a
    have n : keep (read f (i + w * t) w) = none := by
      by_contra c
      exact h ⟨t, Option.isSome_iff_ne_none.2 c⟩
    simp only [n] at this
    exact spec_mono this fun _ ⟨s', e, p⟩ => ⟨s', e, t + 1, by rwa [Nat.mul_succ, ← Nat.add_assoc]⟩
theorem fill_words {f i} (d) (h : Gives d f i) (x : Vec U64) :
    nonce.draw_wide_loop0_loop0 ⟨0#usize, x.len⟩ d x ⦃ d' y => Gives d' f (i + x.val.length * 8) ∧ y.val.length = x.val.length ∧
      ∀ p < x.val.length, (y.val[p]!).val = number (read f (i + 8 * p) 8) ⦄ := by
  unfold nonce.draw_wide_loop0_loop0
  refine index_loop _ (fun u (s : draw.Draw × Vec U64) => Gives s.1 f (i + u * 8) ∧ s.2.val.length = x.val.length ∧
    ∀ p < u, (s.2.val[p]!).val = number (read f (i + 8 * p) 8)) _ _ _ _ (Nat.zero_le _) ⟨by simpa using h, rfl, by simp⟩ ?_ ?_
  · rintro j it it' ⟨d, y⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < y.val.length := by simpa [h2] using hj
    simp only [nonce.draw_wide_loop0_loop0.body, e, bind_tc_ok]
    step with u64_spec d h1 as ⟨u, d', eu, g⟩
    step as ⟨z, back, ez, eb⟩
    refine ⟨_, rfl, by rwa [Nat.succ_mul, ← Nat.add_assoc], by simp [eb, h2], fun p hp => ?_⟩
    dsimp only
    rw [eb, alloc.vec.Vec.set_val_eq]
    by_cases c : p = j.val
    · rw [c, getElem!_pos _ _ (by simpa using hj), List.getElem_set_self, eu, Nat.mul_comm]
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (Ne.symm c), ← getElem!_pos y.val p (by omega)]
      exact h3 p (by omega)
  · rintro it it' ⟨d, y⟩ e ⟨h1, h2, h3⟩
    simp only [nonce.draw_wide_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2, by simpa using h3⟩
theorem wide_runs {p v} (hp : Gauss.IsPlanes p v 1) {f i} (d) (h : Gives d f i) (out) :
    Runs (nonce.draw_wide p d out) (sample1 v f i) fun r y => ip r.2 = y.1 ∧ Gives r.1 f y.2 := by
  have hN := N_val
  unfold nonce.draw_wide
  refine Runs.step ?_; step with Gauss.planes_words_spec hp as ⟨n, en⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun x ⟨_, lx⟩ => ?_)
  have key : Runs (nonce.draw_wide_loop0 p d x (Array.repeat 1#usize (Array.repeat 256#usize 0#i32)) false) (sample1 v f i)
      fun r y => (∀ c : Fin 256, Gauss.coeff r.2.2.val 0 c = y.1[c]) ∧ Gives r.1 f y.2 := by
    unfold nonce.draw_wide_loop0 sample1
    refine kept_late _ _ _ f (fun s j => Gives s.1 f j ∧ s.2.1.val.length = Gauss.words v 1 ∧ s.2.2.2 = false) _ _ i
      ⟨h, lx.trans en, rfl⟩ ?_
    rintro ⟨d, x, one, good⟩ j ⟨h1, h2, rfl⟩
    dsimp only at h1 h2
    simp only [nonce.draw_wide_loop0.body, Bool.false_eq_true, if_false, ct.open]
    step with fill_words d h1 x as ⟨d', y, g1, g2, g3⟩
    rw [h2] at g1 g2 g3
    step as ⟨u, ub, hu, hb⟩
    step with Gauss.planes_sample_spec hp y.deref u (by simp [g2]) (by rw [hu]; simp) as ⟨b, w, w1, w2, w3⟩
    have col : Gauss.column (Gauss.words v 1) y.deref.val = plane (Gauss.words v 1) (read f j (Gauss.words v 1 * 8)) := by
      funext a q
      unfold Gauss.column plane
      by_cases c : q < Gauss.words v 1
      · rw [deref_val, g3 q c]
        have : ((read f j (Gauss.words v 1 * 8)).drop (8 * q)).take 8 = read f (j + 8 * q) 8 :=
          List.ext_getElem (by simp [Mldsa.read]; omega) fun _ _ _ => by
            simp only [Mldsa.read, List.getElem_take, List.getElem_drop, List.getElem_ofFn, add_assoc]
        rw [this]
      · simp [c]
    rw [col] at w2 w3
    refine ⟨_, rfl, ?_⟩
    generalize Gauss.fails _ _ _ _ _ = bad at w2 ⊢
    subst w2
    cases bad
    · refine ⟨_, rfl, fun c => ?_, g1⟩
      rw [Fin.getElem_fin, Vector.getElem_ofFn, hb]
      dsimp only
      rw [show (one.from_slice w).val = w.val by simp [Array.from_slice, w1]]
      exact (w3 0 (by omega) c c.isLt).1
    · exact ⟨g1, g2, rfl⟩
  rw [← bind_pure (sample1 v f i)]
  refine Runs.bind key ?_
  rintro ⟨d1, x1, one⟩ y - ⟨e1, g⟩
  refine Runs.some ?_
  simp only [uncurry_apply_pair]
  have row : nonce.draw_wide_loop1 ⟨0#usize, ring.N⟩ out one ⦃ a => ip a = y.1 ⦄ := by
    unfold nonce.draw_wide_loop1
    refine spec_mono (fill_loop _ (fun c (u : I64) => u.val = Gauss.coeff one.val 0 c) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
      fun r hr => ip_ext fun i hi => by rw [hr.1 i (by simp) (by omega)]; exact e1 ⟨i, hi⟩
    · intro i it it' x _ hi e _ _
      have hi : i.val < 256 := hN ▸ hi
      simp only [nonce.draw_wide_loop1.body, e, bind_tc_ok]
      step with read_spec one 0#usize (by simp) as ⟨a, ea⟩
      step with read_spec a i (by simpa using hi) as ⟨u, eu⟩
      step as ⟨z, ez⟩
      step as ⟨o, eo⟩
      exact ⟨z, by rw [ez, Gauss.coeff, ← show a = one.val[0]! from ea, ← eu]; simp, by rw [eo]⟩
    · intro it it' x e; simp [nonce.draw_wide_loop1.body, e]
  step with row as ⟨a, ea⟩
  rw [vec_zeroize _ 0#u64 fun _ => rfl, array_zeroize _ (Array.repeat 256#usize 0#i32) fun a => array_zeroize _ 0#i32 (fun _ => rfl) a]
  simp only [bind_tc_ok, spec_ok]
  exact ⟨ea, g⟩
theorem draw_runs (hw : Words64) {s} (hs : Ready s l k t) {f i} (d) (h : Gives d f i) :
    Runs (nonce.Samplers.draw s d) (draw l k t f i) fun r y => r.1.val.map ip = y.1 ∧ Gives r.2 f y.2 := by
  unfold nonce.Samplers.draw draw
  refine Runs.bind (draw₂_runs hw hs d h) ?_
  rintro ⟨n0, d1⟩ ⟨n, j⟩ en ⟨e1, g1⟩
  have ln := (draw₂_mem hs.shape.fits en).1
  have w := hs.wide
  dsimp only at e1 g1 ln ⊢
  rw [uncurry_apply_pair]
  split_ifs at w ⊢
  · rw [w]; exact Runs.ok ⟨e1, g1⟩
  · obtain ⟨k1, p, ep, hp⟩ := w
    have : s.l.val < n0.val.length := by rw [hs.l, ← List.length_map ip, e1]; omega
    simp only [ep, alloc.vec.Vec.index_mut_slice_index]
    refine Runs.step (spec_mono (alloc.vec.Vec.index_mut_usize_spec n0 s.l this) ?_)
    rintro ⟨a, back⟩ ⟨ea, eb⟩
    rw [uncurry_apply_pair]
    replace eb : back = n0.set s.l := eb
    refine Runs.map (wide_runs hp d1 g1 a) ?_
    rintro ⟨d2, a1⟩ y - ⟨e2, g2⟩
    exact (spec_ok _).2 ⟨by rw [eb, alloc.vec.Vec.set_val_eq, List.map_set, e1, hs.l, show ip a1 = y.1 from e2], g2⟩

end Refine.Glaze.Nonce
