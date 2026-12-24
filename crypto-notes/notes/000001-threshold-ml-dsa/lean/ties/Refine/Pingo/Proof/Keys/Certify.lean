import Refine.Pingo.Proof.Keys.Commit
/-! # Round 5 -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace Kg
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
variable {ρ : Row} {k : keygen.KeyGen} {s : Run ρ}

theorem rows_loop (op : Fq → Fq → Fq) (f : Mldsa.Poly → Mldsa.Poly → Result Mldsa.Poly)
    (hf : ∀ a b, Mldsa.Red a → Mldsa.Red b → f a b ⦃ r => Mldsa.Red r ∧ Mldsa.rq r = Vector.zipWith op (Mldsa.rq a) (Mldsa.rq b) ⦄)
    (body : Span × alloc.vec.Vec Mldsa.Poly → Result (ControlFlow (Span × alloc.vec.Vec Mldsa.Poly) (alloc.vec.Vec Mldsa.Poly))) (u t : alloc.vec.Vec Mldsa.Poly) {g g'}
    (ht : Has t.val 6 g) (hu : Has u.val 6 g') (hs : ∀ l it it' v, nextOf it = ok (some l, it') → body (it, v) = do
      let (a, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Mldsa.Poly) v l
      let a1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Mldsa.Poly) u l
      let a2 ← f a a1
      ok (cont (it', back a2))) (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done v)) :
    loop body (⟨0#usize, 6#usize⟩, t) ⦃ r => Has r.val 6 fun c => op (g c) (g' c) ⦄ := by
  refine index_loop _ (fun l (v : alloc.vec.Vec Mldsa.Poly) => Has v.val 6 fun c => if c / 256 < l then op (g c) (g' c) else g c)
    _ _ _ _ (by simp) (ht.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · rintro l it it' v hl e q
    have hl : l.val < 6 := hl
    rw [hs l it it' v e]
    refine spec_bind (vmut v l (by rw [q.1]; exact hl)) ?_
    rintro ⟨a, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (vget u l (by rw [hu.1]; exact hl)) ?_
    rintro _ rfl
    exact spec_bind (hf _ _ (q.red hl) (hu.red hl)) fun r ⟨u1, u2⟩ => (spec_ok _).2 ⟨_, rfl, hb r ▸ q.row op _ hl _ r (fun i hi => (hu.at hl hi).2) u1 u2⟩
  · rintro it it' v e q
    rw [hd it it' v e]
    exact (spec_ok _).2 ⟨_, rfl, Has.rows q⟩
theorem smut {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos], fun y => by rw [hb]; simp⟩
theorem add_rows (t u : Slice Mldsa.Poly) {g g'} (ht : Has t.val 6 g) (hu : Has u.val 6 g') :
    keygen.add_rows t u ⦃ r => Has r.val 6 fun c => g c + g' c ⦄ := by
  unfold keygen.add_rows keygen.add_rows_loop
  simp only [k_eq, bind_tc_ok]
  refine index_loop _ (fun l (v : Slice Mldsa.Poly) => Has v.val 6 fun c => if c / 256 < l then g c + g' c else g c)
    _ _ _ _ (by simp) (ht.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · rintro l it it' v hl e q
    have hl : l.val < 6 := hl
    simp only [keygen.add_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (smut v l (by rw [q.1]; exact hl)) ?_
    rintro ⟨a, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (sget u l (by rw [hu.1]; exact hl)) ?_
    rintro _ rfl
    exact spec_bind (Mldsa.add_assign_spec _ _ (q.red hl) (hu.red hl)) fun r ⟨u1, u2⟩ =>
      (spec_ok _).2 ⟨_, rfl, hb r ▸ q.row (· + ·) _ hl _ r (fun i hi => (hu.at hl hi).2) u1 u2⟩
  · rintro it it' v e q
    simp only [keygen.add_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, Has.rows (op := (· + ·)) q⟩
theorem sub_rows (t u : alloc.vec.Vec Mldsa.Poly) {g g'} (ht : Has t.val 6 g) (hu : Has u.val 6 g') :
    keygen.KeyGen.summed_loop0_loop1 ⟨0#usize, 6#usize⟩ t u ⦃ r => Has r.val 6 fun c => g c - g' c ⦄ :=
  rows_loop (· - ·) _ Mldsa.sub_assign_spec _ u t ht hu (fun _ _ _ _ e => by simp only [keygen.KeyGen.summed_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair])
    fun _ _ _ e => by simp only [keygen.KeyGen.summed_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
def Steps (v : List U32) (F : ℕ → ℕ) : Prop := v.length = 2816 ∧ ∀ c < 2816, (v[c]!).val = F c ∧ F c < 1024
theorem steps_loop (v p : Slice U32) {F G} (hv : Steps v.val F) (hp : Steps p.val G) :
    keygen.add_steps v p ⦃ y => Steps y.val fun c => (F c + G c) % 1024 ⦄ := by
  unfold keygen.add_steps keygen.add_steps_loop
  simp only [size_eq, bind_tc_ok]
  refine index_loop _ (fun n (v : Slice U32) => Steps v.val fun c => if c < n then (F c + G c) % 1024 else F c) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · rintro c it it' v hc e q
    have hc : c.val < 2816 := hc
    simp only [keygen.add_steps_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, step_spec.1]
    refine spec_bind (sget v c (by rw [q.1]; exact hc)) fun x ex => spec_bind (sget p c (by rw [hp.1]; exact hc)) fun y ey => ?_
    have h1 := q.2 _ hc; have h2 := hp.2 _ hc
    dsimp only at h1
    rw [if_neg (lt_irrefl _), ← ex] at h1
    rw [← ey] at h2
    step as ⟨z, hz⟩
    step as ⟨m, hm⟩
    have lv := q.1
    step as ⟨w, hb⟩
    refine ⟨_, rfl, by simp [hb, q.1], fun d hd => ?_⟩
    rw [hb, Slice.set_val_eq, Sto.bang_set _ _ _ _ (by rw [q.1]; exact hc)]
    dsimp only
    split
    · rename_i g
      rw [g, if_pos (Nat.lt_succ_self _), UScalar.val_and, show m.val = 2 ^ 10 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]; omega
    · have := q.2 d hd; dsimp only at this; rwa [if_congr (show d < c.val ↔ d < c.val + 1 by omega) rfl rfl] at this
  · rintro it it' v e q
    simp only [keygen.add_steps_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q.1, fun c hc => by have := q.2 c hc; dsimp only at this; rwa [if_pos (by exact hc)] at this⟩
theorem phi_loop (v : alloc.vec.Vec U32) {F} (hv : Steps v.val F) (st : U32) (hs : st.val < Common.q ∧ (st.val : Fq) = (1024 : Fq)⁻¹) (b) (hb : Has b.val 11 0) :
    keygen.KeyGen.summed_loop0_loop0 ⟨0#usize, 2816#usize⟩ v st b ⦃ r => Has r.val 11 fun c => (F c : Fq) * (1024 : Fq)⁻¹ ⦄ := by
  unfold keygen.KeyGen.summed_loop0_loop0
  generalize (1024 : Fq)⁻¹ = u at *
  refine index_loop _ (fun n (y : alloc.vec.Vec Mldsa.Poly) => Has y.val 11 fun c => if c < n then (F c : Fq) * u else 0) _ _ _ _ (by simp) (hb.congr (by simp)) ?_ ?_
  · rintro c it it' b hc e q
    have hc : c.val < 2816 := hc
    simp only [keygen.KeyGen.summed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vget v c (by rw [hv.1]; exact hc)) fun x ex => ?_
    have h1 := hv.2 _ hc
    rw [← ex] at h1
    step with Mldsa.mul_spec x st (by have : (1024 : ℕ) < Fips204.q := by decide
                                      omega) hs.1 as ⟨w, w1, w2⟩
    step as ⟨j, hj⟩
    refine spec_bind (umut b j (by rw [q.1]; omega)) ?_
    rintro ⟨_, back⟩ ⟨rfl, h2⟩
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨p, hp⟩
    refine ⟨_, rfl, ?_⟩
    simp only [h2, hp]
    refine (q.set c j i (by omega) hj hi w w1).congr fun d _ => ?_
    by_cases g : d = c.val
    · rw [g, Function.update_self, if_pos (by omega), w2, hs.2, h1.1]
    · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' b e q
    simp only [keygen.KeyGen.summed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q.congr fun c hc => if_pos hc⟩
theorem record_spec (hw : Words64) (a b c d : Digest) (rho : Std.Array U8 32#usize) (v : Slice U32) {F} (hv : Steps v.val F) (t : Slice Mldsa.Poly) {g} (ht : Has t.val 6 g)
    (l : List ℕ) (hl : ∀ i < 1536, l[i]! = (g i).val) : key.record (Array.make 4#usize [a, b, c, d]) rho v t ⦃ r => bytes r.val =
      Record.bytes ⟨bytes a.val, bytes b.val, bytes c.val, bytes d.val, bytes rho.val, (range 2816).map F, l⟩ ⦄ := by
  have := hw.max
  unfold key.record key.rest_of_record key.rest_of_record_loop
  simp only [fraction_eq, image_eq, k_eq, bind_tc_ok, lift]
  step as ⟨n1, _⟩
  step as ⟨n2, _⟩
  step as ⟨x0, e0⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o0 h0 => ?_
  step as ⟨x1, e1⟩
  refine spec_bind (extend_spec _ _ (by simp [h0]; omega)) fun o1 h1 => ?_
  step as ⟨x2, e2⟩
  refine spec_bind (extend_spec _ _ (by simp [h1, h0]; omega)) fun o2 h2 => ?_
  step as ⟨x3, e3⟩
  refine spec_bind (extend_spec _ _ (by simp [h2, h1, h0]; omega)) fun o3 h3 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h3, h2, h1, h0]; omega)) fun o4 h4 => ?_
  have G : ramp.GRID.val = 10 := by simp [ramp.GRID]
  have l4 : o4.val.length = 288 := by simp [h4, h3, h2, h1, h0]
  refine spec_bind (pack_spec hw ramp.GRID (by omega) v o4 (fun u c => ?_) (by simp [l4, hv.1])) fun o5 h5 => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem c
    have := hv.2 i (hv.1 ▸ hi)
    rw [← getElem!_pos v.val i hi, G]; omega
  have ev : nats v.val = (range 2816).map F := List.ext_getElem (by rw [nats, List.length_map, List.length_map, List.length_range, hv.1]) fun i i1 _ => by
    rw [nats, List.length_map] at i1
    simp only [nats, List.getElem_map, List.getElem_range]
    rw [← getElem!_pos v.val i i1, (hv.2 i (hv.1 ▸ i1)).1]
  rw [ev, G, show v.length = 2816 from hv.1] at h5
  have l5 : (bytes o5.val).length ≤ 2 ^ 20 := by rw [h5, List.length_append, bytes_length, l4, putBits_length, List.sum_replicate, smul_eq_mul]; decide
  refine index_loop _ (fun n (y : alloc.vec.Vec U8) => bytes y.val = bytes o5.val ++ le (736 * n) (An.packed (fun c => (g c).val) (256 * n))) _ _ _ _ (by simp) (by simp [le]) ?_ ?_
  · rintro j it it' y hj e q
    simp only [key.rest_of_record_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (sget t j (by rw [ht.1]; exact hj)) ?_
    rintro _ rfl
    exact spec_bind (pack_row hw ht _ hj _ l5 _ q) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
  · rintro it it' y e q
    simp only [key.rest_of_record_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q.trans ?_⟩
    rw [show 736 * (6#usize).val = 736 * 6 from rfl, show 256 * (6#usize).val = 256 * 6 from rfl, packed_all g l hl, h5, h4, h3, h2, h1, h0, e0, e1, e2, e3, Record.bytes]
    simp only [bytes_append, to_slice_val]; rfl

def inner (w1 w2 : List ℕ) : P (List ℕ × List ℕ) := do
  pure (← orElse .Malformed (getBits w1 (← take 3520)), ← (do
    let t ← orElse .Malformed (getBits w2 (← take 4416)); need (∀ v ∈ t, v < Common.q) .Malformed; pure t : P _))
def opened (s : Run ρ) (j : ℕ) : P (List ℕ × List ℕ) := do
  let sd ← take 64
  need (read (s.sealing j sd) 0 64 = (slice s.listed 8000 j).take 64) .Test
  within (xor ((slice s.listed 8000 j).drop 64) (read (s.sealing j sd) 64 7936)) (inner (.replicate 2816 10) (.replicate 1536 23))
def recordOf (s : Run ρ) (y : List (List ℕ × List ℕ)) : Record :=
  let steps := (range 2816).map fun c => (y.map (·.1[c]!)).sum % 1024
  let less := Run.imageOf s.rho (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ))
  ⟨didOf s.desc, s.k.sid, hashed "pingo/key-list" (s.k.sid ++ s.listed) 64, s.k.salt, s.rho, steps, ofFn fun c => (((y.map (·.2[c.val]!)).sum : ℕ) - less c).val⟩
theorem within_run (b m : Bytes) (hb : b.length = 7936) (w1 w2 : List ℕ) : (within b (inner w1 w2) m).run =
    some ((getBits w1 (b.take 3520)).elim (.error .Malformed) fun u => (getBits w2 ((b.drop 3520).take 4416)).elim (.error .Malformed) fun t =>
      if ∀ v ∈ t, v < Common.q then .ok ((u, t), m) else .error .Malformed) := by
  rw [Pingo.run_within, inner, run_bind, run_take, if_pos (by simp [hb]), Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [run_bind, run_orElse]
  cases getBits w1 (b.take 3520) with
  | none => rfl
  | some u =>
    simp only [Option.elim, Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_bind, run_take, if_pos (by simp [hb])]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_orElse]
    cases getBits w2 ((b.drop 3520).take 4416) with
    | none => rfl
    | some t =>
      simp only [Option.elim, Option.bind_eq_bind, Option.bind_some, run_bind, run_need]
      split_ifs
      · simp [run_pure, hb]
      · rfl
theorem unpadded_spec (h : Fixed k s) (ll : bytes k.listed.val = s.listed ∧ s.listed.length = 8000 * ρ.N ∧ bytes k.sid.val = s.k.sid)
    (j : Usize) (hj : j.val < ρ.N) (sd : Slice U8) : keygen.KeyGen.unpadded k j sd ⦃ r => let f := s.sealing j.val (bytes sd.val)
      if read f 0 64 = (slice s.listed 8000 j.val).take 64 then
        ∃ o, r = .Ok o ∧ bytes o.val = xor ((slice s.listed 8000 j.val).drop 64) (read f 64 7936) ∧ o.val.length = 7936
      else r = .Err .Test ⦄ := by
  have n := h.n
  have l : k.listed.val.length = 8000 * ρ.N := by rw [← bytes_length, ll.1, ll.2.1]
  unfold keygen.KeyGen.unpadded
  simp only [entry_eq, bind_tc_ok, lift, Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (sealing_spec k.sid j sd) fun p hp => ?_
  rw [ll.2.2] at hp
  step as ⟨b, hb⟩
  refine spec_bind (Mldsa.squeeze_spec p (Array.repeat 64#usize 0#u8).to_slice hp) ?_
  rintro ⟨p1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair]
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at u1 u2 g1
  step as ⟨c, hc⟩
  step as ⟨t, ht, _⟩
  obtain ⟨e1, e2⟩ := entry_cut k.listed.val j.val b.val (b.val + 64) (b.val + 8000) (by omega) rfl rfl
  rw [Array.Insts.CoreCmpPartialEqSlice.ne, same_list, back_val _ _ u1, u2, ht, hc, e1, ll.1]
  unfold Run.sealing
  by_cases q : read (cshake "pingo/key-commit" (s.k.sid ++ two j.val ++ bytes sd.val)) 0 64 = (slice s.listed 8000 j.val).take 64
  swap
  · rw [decide_eq_false q]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_false, if_true]
    exact (spec_ok _).2 ((if_neg q).mpr rfl)
  rw [decide_eq_true q]
  simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
  step as ⟨c2, hc2⟩
  step as ⟨c3, hc3⟩
  step as ⟨w, hw, lw⟩
  step as ⟨v, hv⟩
  step with cover_spec p1 _ _ g1 v.slice as ⟨_, y, ew⟩
  have lv : v.val.length = 7936 := by rw [hv]; simp at lw; omega
  rw [show v.slice.val = v.val from rfl, lv, hv, hw, hc2, hc3, e2, ll.1] at ew
  refine (if_pos q).mpr ⟨_, rfl, ew, ?_⟩
  have := congrArg List.length ew
  rw [bytes_length] at this
  refine this.trans ?_
  have : ((slice s.listed 8000 j.val).drop 64).length = 7936 := by rw [← ll.1, ← e2, bytes_length, ← hc2, ← hc3, ← hw, ← hv, lv]
  rw [Pingo.xor, List.length_zipWith, Mldsa.read, List.length_ofFn, this]; rfl
set_option maxRecDepth 40000 in
theorem summed_runs (hw : Words64) (h : Fixed k s) (ll : bytes k.listed.val = s.listed ∧ s.listed.length = 8000 * ρ.N ∧ bytes k.sid.val = s.k.sid)
    (ht : bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho) (x : Slice U8) :
    Runs (keygen.KeyGen.summed k x) ((range ρ.N).mapM (opened s) (bytes x.val)).run fun r y => match y with
      | .ok v => if v.2 = [] then ∃ o, r = .Ok o ∧ bytes o.val = (recordOf s v.1).bytes else r = .Err .Malformed
      | .error e => r = .Err e := by
  have n := h.n
  unfold keygen.KeyGen.summed keygen.KeyGen.summed_loop0
  simp only [size_eq, k_eq, bind_tc_ok]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step ?_; step as ⟨v, hv, _⟩
  refine Runs.step (spec_mono (grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 6#usize) fun g ⟨g1, g2⟩ => ?_)
  rw [← n.1]
  refine mapM_loop _ _ (fun ys m (z : wire.Reader × alloc.vec.Vec U32 × alloc.vec.Vec Mldsa.Poly) => Left z.1 m ∧
    Steps z.2.1.val (fun c => (ys.map (·.1[c]!)).sum % 1024) ∧ Has z.2.2.val 6 fun c => ((ys.map (·.2[c]!)).sum : ℕ)) _ k.s.row.n _ _
    ⟨hr, ⟨by rw [hv]; exact List.length_replicate, fun c hc => by
      rw [hv, getElem!_pos _ c (by rw [List.length_replicate]; exact hc), List.getElem_replicate]; exact ⟨rfl, show 0 % 1024 < 1024 by decide⟩⟩,
      g1, fun c hc => by rw [g2 _ (by simp; omega) _ (by omega)]; exact ⟨by decide, rfl⟩⟩ ?_ ?_
  · rintro j it it' ⟨b, st, t⟩ ys m hj e - ⟨q1, q2, q3⟩
    rw [n.1] at hj
    simp only [keygen.KeyGen.summed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, fraction_eq, size_eq, image_eq, alloc.vec.Vec.deref_mut]
    unfold opened
    rw [run_bind]
    refine (take_at q1 _ 64 (by simp)).bind (fun sd r1 _ m1 _ hop h1 _ => ?_) fun e _ _ => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    obtain ⟨rfl, -⟩ := hop
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Runs.step (spec_mono (unpadded_spec h ll j hj sd) fun r4 h4 => ?_)
    rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
    dsimp only at h4
    split_ifs at h4 ⊢ with q
    swap
    · rw [h4]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    obtain ⟨op, rfl, eop, lo'⟩ := h4
    dsimp only
    rw [← eop, within_run _ _ (by rw [bytes_length, lo'])]
    simp only [branch_ok, bind_tc_ok]
    refine Runs.some ?_
    step as ⟨p, hp, _⟩
    step with unpack_spec hw ramp.GRID (by simp [ramp.GRID]) p 2816#usize (by simp) as ⟨r2, h2⟩
    rw [hp, show op.val.slice 0 3520 = op.val.take 3520 from rfl, bytes_take, show ramp.GRID.val = 10 by simp [ramp.GRID]] at h2
    rcases g : getBits (.replicate 2816 10) ((bytes op.val).take 3520) with _ | fr <;> rw [g] at h2 <;> rcases r2 with pt | e <;> first | exact h2.elim | skip
    · cases (show e = _ from h2); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    obtain ⟨-, f1, f2⟩ := getBits_some g
    rw [List.length_replicate] at f1 f2
    have hpt : Steps pt.val (fr[·]!) := by
      have lp : pt.val.length = 2816 := by rw [← f1, ← show nats pt.val = fr from h2, nats, List.length_map]
      refine ⟨lp, fun c hc => ⟨by rw [getElem!_pos pt.val c (by omega)]; exact nats_get h2 c _, ?_⟩⟩
      have := f2 c hc; rwa [getElem!_pos (List.replicate 2816 10) c (by rw [List.length_replicate]; exact hc), List.getElem_replicate] at this
    simp only [branch_ok, bind_tc_ok, Option.elim]
    refine spec_bind (steps_loop st.slice pt.deref q2 (by rw [deref_val]; exact hpt)) fun st' q4 => ?_
    step as ⟨i4, e4⟩
    step as ⟨p2, hp2, _⟩
    step with Sto.image_spec hw p2 as ⟨r3, h3⟩
    rw [hp2, List.slice, bytes_take, bytes_drop, show i4.val - 3520 = 4416 by omega] at h3
    rcases g2 : getBits (.replicate 1536 23) (((bytes op.val).drop 3520).take 4416) with _ | tt <;> rw [g2] at h3 <;> simp only [Option.elim] at h3 ⊢
    · rcases r3 with _ | e; exact h3.elim
      cases (show e = _ from h3); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    split_ifs at h3 ⊢ with c
    swap
    · rcases r3 with _ | e; exact h3.elim
      cases (show e = _ from h3); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    rcases r3 with im | e; swap; exact h3.elim
    obtain ⟨i1, i2, -⟩ := h3
    simp only [branch_ok, bind_tc_ok]
    step with add_rows t.slice im.deref q3 (g' := fun c => (tt[c]! : ℕ)) (by
      rw [deref_val]; exact ⟨i1.1, fun d hd => by
        rw [i1.2 d hd]; exact ⟨by beta_reduce; rw [getElem!_pos tt d (by omega)]; exact c _ (List.getElem_mem _), rfl⟩⟩) as ⟨t', q5⟩
    refine ⟨_, rfl, h1, ⟨q4.1, fun c hc => ?_⟩, q5.congr fun c _ => by simp⟩
    have := q4.2 c hc
    show (st'.val[c]!).val = _ ∧ _
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this ⊢; omega
  · rintro it it' ⟨b, st, t⟩ ys m e - ⟨q1, q2, q3⟩
    simp only [keygen.KeyGen.summed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, size_eq, k_eq, l_eq, step_spec.1, keygen.KeyGen.lst, bind_assoc]
    step with done_spec q1 as ⟨d, hd⟩
    rw [hd]
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (by first | exact ⟨_, rfl, rfl⟩ | rfl)
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind step_spec.2 fun sp hsp => ?_
    step as ⟨n, hn⟩
    refine spec_bind (grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 n) fun g ⟨g1, g2⟩ => ?_
    have n11 : n.val = 11 := by simpa using hn
    refine spec_bind (phi_loop st q2 sp hsp g ⟨g1.trans n11, fun c hc => by rw [g2 _ (by omega) _ (by omega)]; exact ⟨by decide, rfl⟩⟩) fun ph hph => ?_
    let steps := (range 2816).map fun c => (ys.map (·.1[c]!)).sum % 1024
    refine spec_bind (image_of_spec k.rho ph.deref (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ)) (by
      rw [deref_val]
      refine hph.congr fun c hc => congrArg (· * _) ?_
      have : (Run.coeffs (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ)))[c]! = (steps[c]! : ℕ) := by
        rw [Run.coeffs, getElem!_pos _ c (by simp only [List.length_append, List.length_ofFn]; omega)]
        by_cases g : c < 1280
        · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using g), List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
          simp only [List.length_ofFn]; congr 2; omega
      rw [this, range_get _ _ _ hc, Int.cast_natCast])) fun less hl => ?_
    step with sub_rows t less q3 hl as ⟨t', ht'⟩
    refine spec_bind (hash_spec "pingo/key-list" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
    step with digest64_spec hy as ⟨lst, el⟩
    refine spec_bind (record_spec hw _ _ _ _ k.rho st.deref (by rw [deref_val]; exact q2) t'.deref (by rw [deref_val]; exact ht') (recordOf s ys).t fun i hi => ?_) fun o ho =>
      (spec_ok _).2 ⟨_, rfl, o, rfl, ?_⟩
    · simp only [recordOf]
      rw [getElem!_pos _ i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn, spread, dif_pos hi, ht.2]
    · rw [ho, h.setup.1.did, ll.2.2, ht.1, ht.2, show bytes lst.val = hashed "pingo/key-list" (s.k.sid ++ s.listed) 64 by rw [el]; simp [ll.1, ll.2.2]]; rfl
set_option maxRecDepth 40000 in
theorem record_fits (s : Run ρ) (h : s.k.sid.length = 64 ∧ s.k.salt.length = 64 ∧ s.rho.length = 32) (y) :
    (record' (recordOf s y).bytes).run = some (.ok (recordOf s y, [])) := by
  refine record_reads _ ⟨hashed_length .., h.1, hashed_length .., h.2.1, h.2.2⟩ ⟨by simp only [recordOf, List.length_map, List.length_range], fun v m => ?_⟩
    ⟨by simp only [recordOf, List.length_ofFn], fun v m => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 m; omega
  · obtain ⟨c, rfl⟩ := List.mem_ofFn.1 m; exact ZMod.val_lt _
variable [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64) (tab : Tabulates)
include hC hw tab
set_option maxRecDepth 40000 in
theorem certify_runs (h : Fixed k s) (ll : bytes k.listed.val = s.listed ∧ s.listed.length = 8000 * ρ.N ∧ bytes k.sid.val = s.k.sid)
    (ht : bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho) (x : Slice U8) :
    Runs (keygen.KeyGen.certify k x) (s.certify C (bytes x.val)).run (Res fun r y => bytes r.2.1.val = y.1.1 ∧ bytes r.2.2.val = y.1.2.2 ∧ r.2.1.val.length = 8224 ∧
      y.1.2.1 = two s.k.i ++ y.1.1 ++ s.k.held.flatMap s.k.seed ++ tagOf (bytes r.1.val) s.k.i (s.k.held.flatMap s.k.seed)) := by
  unfold keygen.KeyGen.certify Run.certify
  rw [run_bind]
  refine Runs.bind (summed_runs hw h ll ht x) ?_
  rintro r (e | ⟨ys, m⟩) - q
  · cases (show r = _ from q); simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  dsimp only at q ⊢
  rw [run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split_ifs at q ⊢
  swap
  · rw [q]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨o, rfl, ho⟩ := q
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨m1, -, -, d, -, e, hd⟩ := h.setup.1.row
  have := records hw tab d ρ hd (e ▸ m1) k.s.did o.deref
  rw [e, deref_val, ho, record_fits s ⟨by rw [← ll.2.2]; simp, by rw [← ht.1]; simp, by rw [← ht.2]; simp⟩] at this
  dsimp only at this
  simp only [if_pos (show (recordOf s ys).did = bytes k.s.did.val from h.setup.1.did.symm)] at this
  refine Runs.step (spec_mono this ?_)
  rintro _ ⟨g, rfl, hg⟩
  simp only [branch_ok, bind_tc_ok, keygen.KeyGen.signed, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, bind_assoc]
  refine Runs.step (spec_mono (hash_spec "pingo/enrol-identity" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with secret_spec hy 32#usize as ⟨id, hi⟩
  refine Runs.step ?_; step with certifies_spec g.kid k.i as ⟨v, hv⟩
  refine Runs.step ?_; step with h.draw_on 32#usize 4#u8 g.kid as ⟨z, hz⟩
  refine Runs.step (spec_mono (hC.sign id.val keygen.CONTEXT v.deref z.val) fun sg hs => ?_)
  rw [hi, deref_val, hv, hz, hg.names.2.2, h.i, show bytes keygen.CONTEXT.val = context by unfold keygen.CONTEXT; decide +kernel,
    show (List.map (bytes ·.val) (Array.make 1#usize [k.lasting.val.to_slice]).to_slice.val).flatten = s.lasting by simp [h.lasting.1]] at hs
  rw [run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  erw [← hs]
  rcases sg with _ | sg
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  refine Runs.ok ⟨ho, rfl, ?_, by rw [hg.names.2.2]; rfl⟩
  rw [← bytes_length, ho, Record.bytes]
  simp only [List.length_append, putBits_length, List.sum_replicate, smul_eq_mul, recordOf, didOf, hashed_length, ← ll.2.2, ← ht.1, ← ht.2, bytes_length]
  simp
set_option maxRecDepth 40000 in
theorem reply_runs (h : Stands ρ k s) (x : Slice U8) : Runs (keygen.KeyGen.reply k x) (s.reply C (bytes x.val)).run (Res fun
    | .Send k' out, (.inl y, _) => Stands ρ k' y.1 ∧ bytes out.val = y.2
    | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
    | _, _ => False) := by
  obtain ⟨r1, r2, r3⟩ := h.round
  have := hw.max
  have send (p : P (Run ρ × Bytes)) (c : Result (core.result.Result (alloc.vec.Vec U8) Abort × keygen.KeyGen)) (hr : s.round < 4)
      (hp : Runs c (p (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧ r.2.round = k.round ∧
        ∀ i : U8, i.val = s.round + 1 → Stands ρ { r.2 with round := i } { y.1.1 with round := s.round + 1 }) r.1 y) :
      Runs (do
        let (r, self1) ← c
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => do
          let i ← self1.round + 1#u8
          ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i } val))
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual keygen.Next (core.convert.FromSame Abort) residual)
      (((fun y => Sum.inl ({ y.1 with round := s.round + 1 }, y.2)) <$> p : P (Run ρ × Bytes ⊕ Bytes × Bytes × Bytes)) (bytes x.val)).run (Res fun
        | .Send k' out, (.inl y, _) => Stands ρ k' y.1 ∧ bytes out.val = y.2
        | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
        | _, _ => False) := by
    rw [run_map]
    refine Runs.map hp ?_
    rintro ⟨o | e, k'⟩ (e' | y) - q
    · exact q.elim
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      obtain ⟨q1, q2, q3⟩ := q
      dsimp only at q2
      step as ⟨i, hi⟩
      exact ⟨q3 i (by rw [hi, q2, r1]), q1⟩
    · cases (show e = e' from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    · exact q.elim
  unfold keygen.KeyGen.reply Run.reply
  split
  · rename_i c
    have c : s.round = 1 := by rw [← r1, c]; rfl
    rw [if_pos (by omega), if_pos c]
    refine send _ _ (by omega) ((compare_runs hC hw h.toFixed h.own x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, f, v, z, a, g, rfl, lv, e⟩ := q
    have t := h.tossed
    rw [if_pos (by omega)] at t
    rw [e] at f
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨f.setup, f.i, f.lasting, f.held, f.seeds⟩, h.sent, h.own, ⟨hi, by simp, by simp [c]⟩,
      fun _ => ⟨rfl, by simpa [c] using lv, rfl⟩, by rw [if_pos (by simp [c])]; exact t⟩⟩
  · rename_i c
    have c : s.round = 2 := by rw [← r1, c]; rfl
    rw [if_pos (by omega), if_neg (by omega), if_pos c]
    refine send _ _ (by omega) ((commit_runs hw h c x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, a, b, z, d, w, rfl, e⟩ := q
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, rfl, ⟨hi, by simp, by simp [c]⟩,
      fun _ => by simpa [c] using h.listed c.ge, by rw [if_neg (by simp [c])]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩⟩
  · rename_i c
    have c : s.round = 3 := by rw [← r1, c]; rfl
    have t := h.tossed
    rw [if_neg (by omega)] at t
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    refine send _ _ (by omega) ((open_runs h.toFixed h.own t.1 x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, v, rfl, e, lv⟩ := q
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, h.own, ⟨hi, by simp, by simp [c]⟩,
      fun _ => ⟨rfl, by simpa [c] using lv, (h.listed (by omega)).2.2⟩, by rw [if_neg (by simp [c])]; exact t⟩⟩
  · rename_i c1 c2 c3
    have c : s.round = 4 := by
      have u (n : U8) (e : k.round.val = n.val) : k.round = n := UScalar.eq_equiv .. |>.2 e
      by_contra g
      rcases (by omega : s.round = 1 ∨ s.round = 2 ∨ s.round = 3) with e | e | e
      exacts [c1 (u _ (r1.trans e)), c2 (u _ (r1.trans e)), c3 (u _ (r1.trans e))]
    have t := h.tossed
    rw [if_neg (by omega)] at t
    rw [if_neg (by omega), run_map]
    refine Runs.map (certify_runs hC hw tab h.toFixed (by simpa [c] using h.listed (by omega)) t.2 x) ?_
    rintro (⟨kid, rec, sig⟩ | e) (e' | y) - q
    · exact q.elim
    · obtain ⟨q1, q2, q3, q4⟩ := q
      obtain ⟨-, -, l3, l4⟩ := h.toFixed.lens
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, record_eq, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Nm.full_index]
      dsimp only at q1 q2 q3 q4
      step with tag_spec kid k.i k.seeds.val.deref as ⟨tg, ht⟩
      step as ⟨a, _⟩
      step as ⟨b, _⟩
      step as ⟨c, _⟩
      simp only [Mem.space_eq, branch_ok, bind_tc_ok, uncurry_apply_pair]
      step with number_spec k.i as ⟨w, ew⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => ?_
      refine spec_bind (extend_spec _ _ (by simp [h1, q3]; omega)) fun o2 h2 => ?_
      refine spec_bind (extend_spec _ _ (by simp [h2, h1, q3, l3]; omega)) fun o3 h3 => ?_
      refine spec_bind (extend_spec _ _ (by simp [h3, h2, h1, q3, l3]; omega)) fun o4 h4 => (spec_ok _).2 ?_
      refine Prod.ext q1 (Prod.ext ?_ q2)
      rw [deref_val, h.seeds.1, h.i] at ht
      rw [q4, ← q1, ← ht, ← h.seeds.1, ← h.i, ← ew]
      simp [h4, h3, h2, h1]
    · cases (show e = e' from q); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    · exact q.elim

end Kg

end Refine.Pingo
