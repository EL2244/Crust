import Refine.GlazeSamples.Proof.Weigh.Masks
import Refine.GlazeProof.Proof.Field
import Refine.GlazeJoined.Proof.Prove.Trials
/-! # What the weights and the statement fix -/
noncomputable section
namespace Refine.GlazeSamples.Score.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_from_i64 fp_reduce fp_value fp_zero fp_one)
open _root_.Refine.GlazeSamples.Tags (All all_replicate sec_new sec_deref sec_mut room)
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
open GlazeJoined (low high Words)
open GlazeJoined.Prover (ints_get cast64 cast64' add64 mul64 shl64 signed_loop signed32 hcast32)
open Glaze (fp Canon fourOf)

/-- The factor of T t in entry u after i rounds. -/
def co (i u t : ℕ) : ℤ := if t &&& u = t ∧ t >>> i = u >>> i then (-1) ^ ((List.range 5).countP (u ^^^ t).testBit) else 0
def stage (T : ℕ → Kq) (i u : ℕ) : Kq := ∑ t ∈ range 32, co i u t * T t
theorem co_zero : ∀ u < 32, ∀ t < 32, co 0 u t = if t = u then 1 else 0 := by decide +kernel
theorem co_next : ∀ i < 5, ∀ u < 32, ∀ t < 32, co (i + 1) u t = co i u t - if u >>> i &&& 1 = 1 then co i (u ^^^ 2 ^ i) t else 0 := by decide +kernel
theorem flip_bit : ∀ i < 5, ∀ u < 32, u >>> i &&& 1 = 1 → u ^^^ 2 ^ i < 32 ∧ ¬ (u ^^^ 2 ^ i) >>> i &&& 1 = 1 := by decide +kernel
theorem co_five : ∀ u < 32, ∀ t < 32, co 5 u t = if t &&& u = t then (-1) ^ ((List.range 5).countP (u ^^^ t).testBit) else 0 := by decide +kernel
theorem stage_next (T) {i u} (hi : i < 5) (hu : u < 32) : stage T (i + 1) u = stage T i u - if u >>> i &&& 1 = 1 then stage T i (u ^^^ 2 ^ i) else 0 := by
  unfold stage; split <;> rename_i h
  · rw [← sum_sub_distrib]; exact sum_congr rfl fun t ht => by rw [co_next i hi u hu t (mem_range.1 ht), if_pos h]; push_cast; ring
  · rw [sub_zero]; exact sum_congr rfl fun t ht => by rw [co_next i hi u hu t (mem_range.1 ht), if_neg h, sub_zero]
theorem stage_five (a : Kq) (T : ℕ → ℤ) {u} (hu : u < 32) : stage (fun t => a * T t) 5 u = a * onBits T u := by
  rw [stage, onBits, sum_filter, Int.cast_sum, mul_sum]
  exact sum_congr rfl fun t ht => by rw [co_five u hu t (mem_range.1 ht)]; split <;> push_cast <;> ring
theorem stage_add (T U : ℕ → Kq) (i u) : stage (fun t => T t + U t) i u = stage T i u + stage U i u := by simp only [stage, mul_add, sum_add_distrib]

variable [Quintic.Laws]
theorem products_spec (c : Std.Array field.K 32#usize) {T} (h : AreE c.val 32 T) : relation.weigh.on_products c ⦃ r => AreE r.val 32 (stage T 5) ⦄ := by
  unfold relation.weigh.on_products relation.weigh.on_products_loop0
  refine signed_loop signed32 _ (fun i (c : Std.Array field.K 32#usize) => AreE c.val 32 (stage T i)) _ _ _ 5 rfl rfl _ (h.congr fun u hu => ?_) ?_ ?_
  · rw [stage, sum_eq_single u (fun t ht ne => by rw [co_zero u hu t (mem_range.1 ht), if_neg ne]; simp) (fun q => absurd (mem_range.2 hu) q), co_zero u hu u hu]; simp
  · intro i k it it' c ei hk en h
    simp only [relation.weigh.on_products_loop0.body, en, bind_tc_ok]
    refine spec_bind (?_ : _ ⦃ (r : Std.Array field.K 32#usize) => AreE r.val 32 (stage T (k + 1)) ⦄) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    unfold relation.weigh.on_products_loop0_loop0
    refine index_loop _ (fun j (c : Std.Array field.K 32#usize) => AreE c.val 32 fun u => if u < j then stage T (k + 1) u else stage T k u) _ _ _ _ (by simp) (h.congr (by simp)) ?_ ?_
    · intro t it it' c ht en h
      have ht : t.val < 32 := ht
      have bits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
      simp only [relation.weigh.on_products_loop0_loop0.body, en, bind_tc_ok, Std.lift]
      step as ⟨a, ea⟩
      have va : (a &&& 1#usize).val = t.val >>> k &&& 1 := by rw [UScalar.val_and, ea, ei]; rfl
      split <;> rename_i q
      · have q : t.val >>> k &&& 1 = 1 := by rw [← va, q]; rfl
        have fb := flip_bit k hk _ ht q
        refine spec_bind (aidx h t _ rfl ht) fun x hx => ?_
        step as ⟨b, eb⟩
        have vb : b.val = 2 ^ k := by
          have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hk.le
          rw [eb, ei, Int.toNat_natCast, Nat.shiftLeft_eq]; simp only [one_mul]; exact Nat.mod_eq_of_lt (by scalar_tac)
        refine spec_bind (aidx h _ (t.val ^^^ 2 ^ k) (by rw [UScalar.val_xor, vb]) fb.1) fun y hy => spec_bind (e_sub hx hy) fun z hz =>
          spec_bind (upd h t _ rfl ht hz) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.congr fun u hu => ?_⟩
        by_cases e : u = t.val
        · subst e
          rw [Function.update_self, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), stage_next T hk ht, if_pos q]; congr 1
          split
          · rw [stage_next T hk fb.1, if_neg fb.2, sub_zero]
          · rfl
        · rw [Function.update_of_ne e]; exact if_congr (by omega) rfl rfl
      · have q : ¬ t.val >>> k &&& 1 = 1 := fun x => q (UScalar.eq_of_val_eq (va.trans x))
        refine (spec_ok _).2 ⟨_, rfl, h.congr fun u hu => ?_⟩
        by_cases e : u = t.val
        · subst e; rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), stage_next T hk ht, if_neg q, sub_zero]
        · exact if_congr (by omega) rfl rfl
    · intro it it' c en h
      simp only [relation.weigh.on_products_loop0_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.congr fun u hu => if_pos hu⟩
  · intro it it' c en h
    simp only [relation.weigh.on_products_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit [Quintic.Laws] in
theorem table_at (t : Std.Array U32 63#usize) (s : Usize) (hs : s.val < 63) : Array.index_usize t s ⦃ r => (UScalar.hcast .I64 r).val = ((nats t.val)[s.val]! : ℕ) ⦄ := by
  step as ⟨r, hr⟩
  rw [hcast32, hr, getElem!_pos _ _ (by simpa [nats] using hs)]; simp [nats]
theorem ends_spec (rules : Slice field.K) {ρ} (h : AreE rules.val 87 ρ) (s : Usize) (hs : s.val < 63) :
    relation.weigh.ends rules s ⦃ r => IsE r (ρ 17 * (high[s.val]! : ℤ) - ρ 16 * (low[s.val]! : ℤ)) ⦄ := by
  unfold relation.weigh.ends
  simp only [relation.weigh.rule.HIGH, relation.weigh.rule.LOW, Std.lift, bind_tc_ok]
  exact spec_bind (idx h _ 17 rfl (by omega)) fun a ha => spec_bind (table_at _ s hs) fun i hi => spec_bind (e_times ha _ _ hi) fun b hb =>
    spec_bind (idx h _ 16 rfl (by omega)) fun c hc => spec_bind (table_at _ s hs) fun j hj => spec_bind (e_times hc _ _ hj) fun d hd => e_sub hb hd
omit [Quintic.Laws] in
/-- A residue of glaze-proof as one of moulin-core. -/
theorem four_at (a : Std.Array glaze_proof.field.Fp 4#usize) (h : Words a.val) (j : Usize) (hj : j.val < 4) {β} {k : U64 → Result β} {Q}
    (hk : ∀ f, Word f (fourOf a ⟨j.val, hj⟩) → k f ⦃ Q ⦄) :
    (do let f ← Array.index_usize a j; let i ← glaze_proof.field.Fp.to_u64 f; let g ← moulin_core.field.Fp.reduce i; k g) ⦃ Q ⦄ := by
  step as ⟨f, ef⟩
  refine spec_bind (Glaze.to_u64_spec f (h _ (ef ▸ List.getElem_mem _))) fun i hi => spec_bind (fp_reduce i) fun g hg => hk g ?_
  rw [hi, ZMod.natCast_zmod_val, ef] at hg
  rw [fourOf, Glaze.four, getElem!_pos _ _ (by simpa using hj), List.getElem_map]; exact hg

omit [Quintic.Laws]
theorem eq_ok {α} {x : Result α} {a} (h : x ⦃ r => r = a ⦄) : x = ok a := by obtain ⟨_, e, rfl⟩ := spec_imp_exists h; exact e
theorem cast8 (y : U8) : (UScalar.cast .Usize y).val < 256 := by simp; scalar_tac
theorem tested : relation.values.TESTED = ok 391#usize := by
  refine eq_ok ?_
  simp only [relation.values.TESTED, dim]
  step as ⟨a, ea⟩; step as ⟨b, eb⟩; scalar_tac
theorem add_row_spec (s : Std.Array I64 391#usize) (half : I32) (row : Slice I16) {v r : ℕ → ℤ} {N : ℤ} (hs : All s.val 391 fun i a => a.val = v i ∧ |v i| ≤ N) (hN : N ≤ 2 ^ 40)
    (hh : |half.val| ≤ 2 ^ 22) (hr : All row.val 391 fun i a => a.val = r i ∧ |r i| ≤ 190) :
    relation.weigh.add_row s half row ⦃ o => All o.val 391 fun i a => a.val = v i + half.val * r i ∧ |v i + half.val * r i| ≤ N + 2 ^ 30 ⦄ := by
  have lr := hr.1
  unfold relation.weigh.add_row relation.weigh.add_row_loop
  simp only [tested, bind_tc_ok]
  refine index_loop _ (fun j (o : Std.Array I64 391#usize) => All o.val 391 fun i a => if i < j then a.val = v i + half.val * r i ∧ |v i + half.val * r i| ≤ N + 2 ^ 30 else
    a.val = v i ∧ |v i| ≤ N) _ _ _ _ (by simp) (hs.mono fun i _ y hy => by simpa using hy) ?_ ?_
  · intro j it it' o hj en h
    have hj : j.val < 391 := hj
    have lo := h.1
    simp only [relation.weigh.add_row_loop.body, en, bind_tc_ok, Std.lift]
    step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨z, ez⟩
    have ha := h.2 j.val (by omega); have hb := hr.2 j.val (by omega)
    rw [← ea, if_neg (lt_irrefl _)] at ha; rw [← eb] at hb
    have p : |half.val * r j.val| ≤ 2 ^ 30 := by rw [abs_mul]; exact (mul_le_mul hh hb.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q := abs_add_le (v j.val) (half.val * r j.val)
    refine ⟨_, rfl, ?_⟩
    rw [ez, Array.set_val_eq]
    refine h.set ?_ fun i _ ne y hy => by rwa [if_congr (show i < j.val + 1 ↔ i < j.val by omega) rfl rfl]
    have m : (core.num.I64.wrapping_mul (IScalar.cast .I64 half) (IScalar.cast .I64 b)).val = half.val * r j.val := by
      rw [mul64 _ _ (by rw [cast64, cast64', hb.1]; omega), cast64, cast64', hb.1]
    rw [if_pos (Nat.lt_succ_self _), add64 _ _ (by rw [m, ha.1]; omega), m, ha.1]; exact ⟨rfl, by omega⟩
  · intro it it' o en h
    simp only [relation.weigh.add_row_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.mono fun i hi y hy => by rwa [if_pos (by simpa using hi)] at hy⟩
theorem all_zero {n : ℕ} (hn : n = 0) (F : ℕ → ℕ → ℤ) (b : ℤ) :
    All (Std.Array.repeat 391#usize 0#i64).val 391 fun i y => y.val = ∑ j ∈ range n, F j i ∧ |∑ j ∈ range n, F j i| ≤ n * b :=
  ⟨by simp, fun _ _ => by simp [hn, -List.reduceReplicate]⟩
theorem turned_spec [V : Values] (g : Slice I16) (rules : alloc.vec.Vec field.K) {ρ} (h : AreE rules.val 87 ρ) (lg : g.length = 59 * 391) (hg : ∀ a ∈ g.val, |a.val| ≤ 190)
    (t : alloc.vec.Vec field.K) (ht : Cols t.val 391 fun _ _ => 0) : relation.weigh.Weights.new_loop0 ⟨0#usize, 5#usize⟩ g rules t ⦃ r =>
      AreE r.val 391 fun i => ∑ j ∈ range 59, ((ints g.val)[391 * j + i]! : Kq) * ρ (28 + j) ⦄ := by
  have := room
  let G (j i : ℕ) : ℤ := (ints g.val)[391 * j + i]!
  unfold relation.weigh.Weights.new_loop0
  refine index_loop _ (fun c (t : alloc.vec.Vec field.K) => Cols t.val 391 fun i d => if d.val < c then (∑ j ∈ range 59, (G j i : Kq) * ρ (28 + j)).coords d else 0) _ _ _ _
    (by simp) (All.mono ht fun _ _ _ hy => isK_congr hy fun d => by simp) ?_ ?_
  · intro c it it' t hc en ht
    have hc : c.val < 5 := hc
    let x (j : ℕ) : ℕ := ((ρ (28 + j)).coords ⟨c.val, hc⟩).val
    have xl (j) : x j < 2 ^ 44 := (ZMod.val_lt _).trans (by decide)
    let A (f : ℕ → ℕ) (n : ℕ) (a : Std.Array I64 391#usize) := All a.val 391 fun i y => y.val = ∑ j ∈ range n, (f j : ℤ) * G j i ∧ |∑ j ∈ range n, (f j : ℤ) * G j i| ≤ n * 2 ^ 30
    simp only [relation.weigh.Weights.new_loop0.body, en, bind_tc_ok, tested, relation.values.ROWS]
    refine spec_bind (?_ : _ ⦃ (r : Std.Array I64 391#usize × Std.Array I64 391#usize) => A (x · % 2 ^ 22) 59 r.1 ∧ A (x · / 2 ^ 22) 59 r.2 ⦄) ?_
    · unfold relation.weigh.Weights.new_loop0_loop0
      refine index_loop _ (fun n (r : Std.Array I64 391#usize × Std.Array I64 391#usize) => A (x · % 2 ^ 22) n r.1 ∧ A (x · / 2 ^ 22) n r.2) _ _ _ _ (by simp)
        ⟨all_zero rfl _ _, all_zero rfl _ _⟩ ?_ ?_
      · rintro j it it' ⟨lo, hi⟩ hj en ⟨h1, h2⟩
        have hj : j.val < 59 := hj
        have := xl j.val
        simp only [relation.weigh.Weights.new_loop0_loop0.body, en, bind_tc_ok, tested, relation.weigh.rule.TEST, fp_value, Std.lift]
        step as ⟨i, ei⟩
        refine spec_bind (vidx h i (28 + j.val) ei (by omega)) fun k hk => spec_bind (cell hk c hc) fun f hf => ?_
        have vf : f.val = x j.val := hf
        step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i5, e5⟩; step as ⟨row, er, lr⟩
        have hr : All row.val 391 fun i a => a.val = G j.val i ∧ |G j.val i| ≤ 190 := ⟨by scalar_tac, fun i hi => by
          have : i < 391 := by scalar_tac
          simp only [G]; rw [ints_get _ _ (by scalar_tac)]
          exact ⟨by simp only [er, List.slice, List.getElem_take, List.getElem_drop]; congr 2; scalar_tac, hg _ (List.getElem_mem _)⟩⟩
        have v1 : (UScalar.hcast .I32 (f &&& 4194303#u64)).val = (x j.val % 2 ^ 22 : ℕ) := by
          have m : (f &&& 4194303#u64).val = x j.val % 2 ^ 22 := by rw [UScalar.val_and, show (4194303#u64).val = 2 ^ 22 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, vf]
          rw [UScalar.hcast_val_eq, m, Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]
        refine spec_bind (add_row_spec lo _ row h1 (by omega) (by rw [v1, abs_le]; omega) hr) fun lo1 g1 => ?_
        step as ⟨u, eu⟩
        have v2 : (UScalar.hcast .I32 u).val = (x j.val / 2 ^ 22 : ℕ) := by
          rw [UScalar.hcast_val_eq, eu, Nat.shiftRight_eq_div_pow, vf, Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]
        refine spec_bind (add_row_spec hi _ row h2 (by omega) (by rw [v2, abs_le]; omega) hr) fun hi1 g2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
        · exact g1.mono fun i _ y hy => by rw [sum_range_succ, ← v1]; exact ⟨hy.1, hy.2.trans_eq (by push_cast; ring)⟩
        · exact g2.mono fun i _ y hy => by rw [sum_range_succ, ← v2]; exact ⟨hy.1, hy.2.trans_eq (by push_cast; ring)⟩
      · rintro it it' ⟨lo, hi⟩ en h
        simp only [relation.weigh.Weights.new_loop0_loop0.body, en, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
    rintro ⟨lo, hi⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    have l1 := h1.1; have l2 := h2.1
    simp only [uncurry_apply_pair]
    refine spec_bind (col_loop _ 0 391 c hc (fun i => (∑ j ∈ range 59, (G j i : Kq) * ρ (28 + j)).coords ⟨c.val, hc⟩) 391#usize t ht ?_ ?_) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · intro i it it' s hi en ls
      have hi : i.val < 391 := hi
      simp only [relation.weigh.Weights.new_loop0_loop1.body, en, bind_tc_ok, Std.lift]
      step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨d, ed⟩
      have ha := h1.2 i.val (by omega); have hb := h2.2 i.val (by omega); rw [← ea] at ha; rw [← eb] at hb
      have a1 := abs_le.1 (ha.1 ▸ ha.2); have b1 := abs_le.1 (hb.1 ▸ hb.2)
      have vd : d.val = b.val * 2 ^ 22 := by rw [ed]; exact shl64 _ 22 (by rw [abs_lt]; omega)
      have w : (core.num.I64.wrapping_add a d).val = a.val + b.val * 2 ^ 22 := by rw [add64 _ _ (by rw [vd, abs_lt]; omega), vd]
      refine spec_bind (V.residue _ (by rw [w, abs_lt]; omega)) fun f hf => ?_
      step as ⟨y, back, ey, eb'⟩; step as ⟨y1, e1⟩
      refine ⟨f, _, ?_, rfl, by omega, by simp [eb', e1, ey]⟩
      have all : a.val + b.val * 2 ^ 22 = ∑ j ∈ range 59, G j i.val * x j := by
        rw [ha.1, hb.1, sum_mul, ← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
        rw [mul_right_comm, ← add_mul, mul_comm]; congr 1; beta_reduce; omega
      rw [w, all] at hf
      simpa only [coords_sum, coords_int, x, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hf
    · intro it it' s en; simp only [relation.weigh.Weights.new_loop0_loop1.body, en, bind_tc_ok]; exact (spec_ok _).2 rfl
    · refine All.mono ho fun i hi y hy => isK_congr hy fun d => ?_
      beta_reduce
      by_cases q : d.val = c.val
      · obtain rfl : d = ⟨c.val, hc⟩ := Fin.ext q
        rw [if_pos (by simp), if_pos ⟨rfl, by omega, by simpa using hi⟩]; rfl
      · rw [if_neg (show ¬ (d.val = c.val ∧ _) from fun x => q x.1)]; exact if_congr (by omega) rfl rfl
  · intro it it' t en ht
    simp only [relation.weigh.Weights.new_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.1, fun i hi => isK_congr (ht.2 i hi) fun d => (if_pos d.2).symm⟩

/-- The tables on j and on j' under their weights. -/
def tableJ (s : Input) (ρ : ℕ → Kq) (j : ℕ) : Kq := let x := (j + s.shifts.1) % 32; if x = 31 then -ρ 15 else ρ 17 * (high[x]! : ℤ) - ρ 16 * (low[x]! : ℤ)
def tableJ' (s : Input) (ρ : ℕ → Kq) (j : ℕ) : Kq := let x := 31 + (j + s.shifts.2) % 32; ρ 17 * (high[x]! : ℤ) - ρ 16 * (low[x]! : ℤ)
/-- The value holds the weights lim on limbs and ρ on the other constraints. -/
structure Has (W : relation.weigh.Weights) (s : Input) (G z : List ℤ) (lim ρ : ℕ → Kq) : Prop where
  ranges : RangesAre W.ranges.val s.row.slack
  limbs : AreE W.limbs.val (count s.row.slack - 472) lim
  rules : AreE W.rules.val 87 ρ
  turned : AreE W.turned.val 391 fun i => ∑ j ∈ range 59, (G[391 * j + i]! : Kq) * ρ (28 + j)
  tables : ∃ a b, W.tables.val = [a, b] ∧ AreE a.val 32 (stage (tableJ s ρ) 5) ∧ AreE b.val 32 (stage (tableJ' s ρ) 5)
  constant : IsE W.constant (-∑ j : Fin 4, ρ (24 + j) * inK (s.link j) - ∑ j ∈ range 59, ρ (28 + j) * z[j]!)
theorem tables_spec [Quintic.Laws] (st : relation.Statement) (rules : alloc.vec.Vec field.K) {ρ} (h : AreE rules.val 87 ρ) :
    relation.weigh.Weights.new_loop3 ⟨0#usize, 32#usize⟩ st rules (Array.repeat 2#usize (Array.repeat 32#usize field.K.ZERO)) ⦃ r => r.1 = st ∧
      ∃ a b, r.2.val = [a, b] ∧ AreE a.val 32 (tableJ (input st) ρ) ∧ AreE b.val 32 (tableJ' (input st) ρ) ⦄ := by
  have := room
  have z0 (T : ℕ → Kq) : AreE (Array.repeat 32#usize field.K.ZERO).val 32 fun j => if j < 0 then T j else 0 := (zeros 32).congr (by simp)
  unfold relation.weigh.Weights.new_loop3
  refine index_loop _ (fun n (t : Std.Array (Std.Array field.K 32#usize) 2#usize) => ∃ a b, t.val = [a, b] ∧ AreE a.val 32 (fun j => if j < n then tableJ (input st) ρ j else 0) ∧
    AreE b.val 32 fun j => if j < n then tableJ' (input st) ρ j else 0) _ _ _ _ (by simp) ⟨_, _, rfl, z0 _, z0 _⟩ ?_ ?_
  · rintro j it it' t hj en ⟨a, b, e, ha, hb⟩
    have hj : j.val < 32 := hj
    simp only [relation.weigh.Weights.new_loop3.body, en, bind_tc_ok, Std.lift, relation.weigh.rule.TOP]
    step as ⟨x, ex⟩
    have vx : (UScalar.cast .Usize x).val = (input st).shifts.1 := by rw [ex]; simp [input]
    have bx : (UScalar.cast .Usize x).val < 256 := cast8 _
    step as ⟨i2, e2⟩; step as ⟨s, es⟩
    have vs : s.val = (j.val + (input st).shifts.1) % 32 := by rw [es, e2, vx]
    refine spec_bind (?_ : _ ⦃ k => IsE k (tableJ (input st) ρ j.val) ⦄) fun k hk => ?_
    · unfold tableJ; dsimp only; rw [← vs]; split <;> rename_i q
      · rw [if_pos (by rw [q]; rfl)]; exact spec_bind (vidx h _ 15 rfl (by omega)) fun k hk => e_neg hk
      · rw [if_neg (show ¬ s.val = 31 from fun x => q (UScalar.eq_of_val_eq x))]; exact ends_spec _ (dv rules ▸ h) s (by omega)
    step as ⟨a0, back, ea, eb⟩
    obtain rfl : a0 = a := by simp [ea, e]
    refine spec_bind (upd ha j _ rfl hj hk) fun a1 h1 => ?_
    step as ⟨y, ey⟩
    have vy : (UScalar.cast .Usize y).val = (input st).shifts.2 := by
      rw [ey]; show _ = st.shifts.val[1]!.val; rw [getElem!_pos st.shifts.val 1 (by simp)]; simp
    have bx : (UScalar.cast .Usize y).val < 256 := cast8 _
    step as ⟨i5, e5⟩; step as ⟨i6, e6⟩; step as ⟨i7, e7⟩
    have v7 : i7.val = 31 + (j.val + (input st).shifts.2) % 32 := by rw [e7, e6, e5, vy]
    refine spec_bind (ends_spec _ (dv rules ▸ h) i7 (by omega)) fun k1 hk1 => ?_
    rw [v7] at hk1
    step as ⟨b0, back1, ec, ed⟩
    obtain rfl : b0 = b := by simp [ec, eb, e]
    refine spec_bind (upd hb j _ rfl hj hk1) fun b1 h2 => (spec_ok _).2 ⟨_, rfl, a1, b1, by simp [ed, eb, e], h1.congr fun i _ => ?_, h2.congr fun i _ => ?_⟩
    all_goals
      by_cases q : i = j.val
      · subst q; rw [Function.update_self, if_pos (Nat.lt_succ_self _)]; try rfl
      · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · rintro it it' t en ⟨a, b, e, ha, hb⟩
    simp only [relation.weigh.Weights.new_loop3.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, a, b, e, ha.congr fun i hi => if_pos hi, hb.congr fun i hi => if_pos hi⟩
theorem new_spec [Quintic.Laws] [V : Values] (st : relation.Statement) (x : alloc.vec.Vec field.K) (g : Slice I16) (z : Slice I64) {c} (ok' : InputOk st) (hf : (input st).Formed)
    (big : 472 ≤ count st.numbers.slack.val) (hx : AreE x.val (count st.numbers.slack.val - 385) c) (lg : g.length = 59 * 391) (hg : ∀ a ∈ g.val, |a.val| ≤ 190) (lz : z.length = 59) :
    relation.weigh.Weights.new st x g z ⦃ W => Has W (input st) (ints g.val) (ints z.val) c fun i => c (count st.numbers.slack.val - 472 + i) ⦄ := by
  have lx := hx.1
  have e87 : relation.weigh.rule.END = ok 87#usize := by
    simp only [relation.weigh.rule.END, relation.weigh.rule.TEST, relation.values.ROWS]
    exact eq_ok (by step as ⟨a, ea⟩; scalar_tac)
  unfold relation.weigh.Weights.new
  simp only [e87, tested, bind_tc_ok, relation.values.ROWS]
  step as ⟨i2, e2⟩
  refine spec_bind (vback hx i2 (count st.numbers.slack.val - 472) 87 (by scalar_tac) (by omega)) fun s hs =>
    spec_bind (GlazeJoined.Prover.to_vec_any _ (fun _ => rfl) s) fun rules er => ?_
  rw [← er] at hs
  generalize hρ : (fun i => c (count st.numbers.slack.val - 472 + i)) = ρ at hs ⊢
  step as ⟨i5, e5⟩
  have v5 : i5.val = count st.numbers.slack.val - 472 := by scalar_tac
  refine spec_bind (?_ : _ ⦃ (r : alloc.vec.Vec field.K) => AreE r.val (count st.numbers.slack.val - 472) c ⦄) fun lim hl => ?_
  · have := hx.part (a := 0) (b := count st.numbers.slack.val - 472) (by omega)
    simpa [alloc.vec.Vec.truncate, v5, List.slice] using this
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun t ⟨ht, _⟩ => spec_bind (turned_spec g rules hs lg hg t
    (by rw [ht]; exact all_replicate (P := fun _ a => IsK a fun _ => 0) fun _ _ => Quintic.Laws.zero)) fun t1 h1 => ?_
  refine spec_bind (?_ : _ ⦃ (r : relation.Statement × field.K) => r.1 = st ∧ IsE r.2 (-∑ j : Fin 4, ρ (24 + j) * inK ((input st).link j)) ⦄) ?_
  · unfold relation.weigh.Weights.new_loop1
    refine index_loop _ (fun n k => IsE k (-∑ j : Fin 4, if j.val < n then ρ (24 + j) * inK ((input st).link j) else 0)) _ _ _ _ (by simp) (e_zero.to (by simp)) ?_ ?_
    · intro j it it' k hj en hk
      have hj : j.val < 4 := hj
      simp only [relation.weigh.Weights.new_loop1.body, en, bind_tc_ok, relation.weigh.rule.LINK]
      step as ⟨i, ei⟩
      refine spec_bind (vidx hs i (24 + j.val) ei (by omega)) fun a ha => four_at st.link (fun w hw => ok' w (by simp [hw])) j hj fun f hf =>
        spec_bind (e_scale ha hf) fun b hb => spec_bind (e_sub hk hb) fun d hd => (spec_ok _).2 ⟨_, rfl, hd.to ?_⟩
      generalize j.val = n at hj ⊢
      interval_cases n <;> simp [Fin.sum_univ_four, input] <;> ring
    · intro it it' k en hk
      simp only [relation.weigh.Weights.new_loop1.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hk.to (by simp)⟩
  rintro ⟨st1, k⟩ ⟨q, hk⟩
  obtain rfl : st = st1 := q.symm
  simp only [uncurry_apply_pair]
  refine spec_bind (?_ : _ ⦃ r => IsE r (-∑ j : Fin 4, ρ (24 + j) * inK ((input st).link j) - ∑ j ∈ range 59, ρ (28 + j) * (ints z.val)[j]!) ⦄) fun k1 hk1 => ?_
  · unfold relation.weigh.Weights.new_loop2
    refine index_loop _ (fun n k => IsE k (-∑ j : Fin 4, ρ (24 + j) * inK ((input st).link j) - ∑ j ∈ range n, ρ (28 + j) * (ints z.val)[j]!)) _ _ _ _ (by simp)
      (hk.to (by simp)) ?_ ?_
    · intro j it it' k hj en hk
      have hj : j.val < 59 := hj
      simp only [relation.weigh.Weights.new_loop2.body, en, bind_tc_ok, relation.weigh.rule.TEST]
      step as ⟨i, ei⟩
      refine spec_bind (vidx hs i (28 + j.val) ei (by omega)) fun a ha => ?_
      step as ⟨y, ey⟩
      exact spec_bind (e_times ha y (ints z.val)[j.val]! (by rw [ints_get _ _ (by scalar_tac), ey])) fun b hb => spec_bind (e_sub hk hb) fun d hd =>
        (spec_ok _).2 ⟨_, rfl, hd.to (by rw [sum_range_succ, sub_sub])⟩
    · intro it it' k en hk
      simp only [relation.weigh.Weights.new_loop2.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hk⟩
  refine spec_bind (tables_spec st rules hs) ?_
  rintro ⟨st2, tb⟩ ⟨q, a, b, e, ha, hb⟩
  obtain rfl : st = st2 := q.symm
  simp only [uncurry_apply_pair]
  step as ⟨a1, e1⟩
  obtain rfl : a1 = a := by simp at e; simp [e1, e]
  refine spec_bind (products_spec _ ha) fun a2 h2 => ?_
  step as ⟨a3, e3⟩
  obtain rfl : a3 = b := by simp at e; simp [e3, e]
  exact spec_bind (products_spec _ hb) fun a4 h4 => spec_bind (V.ranges _ hf.2.2.2.1) fun v hv => (spec_ok _).2 ⟨hv, hl, hs, h1, ⟨a2, a4, by simp, h2, h4⟩, hk1⟩

end Refine.GlazeSamples.Score.Weighing
