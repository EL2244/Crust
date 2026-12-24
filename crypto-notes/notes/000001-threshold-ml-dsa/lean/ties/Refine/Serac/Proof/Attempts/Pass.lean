import Refine.Serac.Proof.Attempts.Fill
import Refine.Serac.Proof.Attempts.Lower
/-! # What a party keeps at its pass, and what the coordinator reads -/
noncomputable section
namespace Refine.Serac.Proof.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.SeedEngine.Batch.Build (word vec word_val word_eq word_of_val)
open Refine.NunatakCores (lists keeps runs placesIn groupsIn block deg pairs spread Cores)
open Refine.NunatakCores.Proof (mem_listed listed_length inSlot_length inSlot_nodup mem_inSlot)
open Refine.NunatakCores.Prep (toSlot fromSlot placed originsOf HoldsQ HoldsN HoldPlanes chunk rankOf Void)
open nunatak_cores.layout (Origin Fresh Slot)
open serac.attempts (Layout)
open Refine.Serac.Attempts
open Refine.NunatakCores (slotOf)
open Refine.NunatakCores.Proof (small_spec' block_spec')
variable {p : profile.Profile} {l : List Bool} {L : Layout} {r r' : run.Run} {sh : key.Share} {b : attempts.Batch} {y : State}

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : List α} {d : List β} {k : ℕ} {x} (h : List.Forall₂ R a (d.take k)) (hk : k < d.length)
    (hx : R x d[k]) : List.Forall₂ R (a ++ [x]) (d.take (k + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  exact List.rel_append h (.cons hx .nil)
theorem range_reads {β : Type} [Inhabited β] {f : ℕ → Turn β} (c : ∀ a, Reads (f a)) {n out} (h : (List.range n).mapM f r = some (.ok out, r')) :
    out.length = n ∧ ∀ i < n, f i r = some (.ok out[i]!, r) := by
  have a := mapM_reads (fun a _ => c a) h
  have e : out.length = n := by simpa using a.length_eq.symm
  refine ⟨e, fun i hi => ?_⟩
  have := List.forall₂_iff_get.1 a |>.2 i (by simpa) (by omega)
  rw [getElem!_pos out i (by omega)]; simpa using this
theorem run_of {T : Type} (v : List T) {a e : Usize} {n k : ℕ} (ha : a.val = n * k) (he : e.val = n * (k + 1)) : List.slice a.val e.val v = chunk v n k := by
  rw [List.slice, chunk, ha, he, Nat.mul_succ, Nat.add_sub_cancel_left]
theorem map_chunk {α β : Type} (g : α → β) (v : List α) (n k : ℕ) : (chunk v n k).map g = chunk (v.map g) n k := by
  simp [chunk, List.map_take, List.map_drop]
theorem mem_chunk {α : Type} {v : List α} {n k : ℕ} {x} (h : x ∈ chunk v n k) : x ∈ v := List.mem_of_mem_drop (List.mem_of_mem_take h)

/-! ## Void attempts -/
theorem void_spec (w : Slice U64) (t n k : Usize) (hw : w.val.length = (n.val * t.val + 63) / 64) (ht : 1 ≤ t.val ∧ t.val ≤ 32) (hn : n.val ≤ 128)
    (hk : k.val < n.val) : nunatak_cores.batch.void w t n k ⦃ r => (r = true ↔ ∃ s < t.val, bit w.val (s * n.val + k.val)) ⦄ := by
  have last : ∀ y : U64, decide (y &&& 1#u64 = 1#u64) = true ↔ y.val.testBit 0 = true := fun y => by
    rw [decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_zero,
      decide_eq_true_iff]
  have pos : 0 < n.val * t.val := Nat.mul_pos (by omega) ht.1
  unfold nunatak_cores.batch.void nunatak_cores.batch.void_loop
  step as ⟨b, hb⟩
  have : b = false := by
    rw [Bool.eq_false_iff, ne_eq, hb]
    intro z
    have : w.val.length = 0 := by simpa using z
    omega
  simp only [this, Bool.false_eq_true, if_false, bind_tc_ok]
  refine spec_bind (index_loop _ (fun i (r : U64) => (r.val.testBit 0 = true ↔ ∃ s < i, bit w.val (s * n.val + k.val)))
    (fun r => (r.val.testBit 0 = true ↔ ∃ s < t.val, bit w.val (s * n.val + k.val))) _ _ _ (by simp) (by simp) ?_ ?_) fun y hy => by
      simp only [lift, bind_tc_ok, spec_ok, last, hy]
  · rintro s it it' y hi en hy
    have b1 : (s.val + 1) * n.val ≤ n.val * t.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hi
    have b2 : n.val * t.val ≤ 128 * 32 := Nat.mul_le_mul hn ht.2
    have b3 : (s.val + 1) * n.val = s.val * n.val + n.val := by ring
    simp only [nunatak_cores.batch.void_loop.body, en, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have e8 : i7.val.testBit 0 = bit w.val (s.val * n.val + k.val) := by
      rw [e7, Nat.testBit_shiftRight, bit_eq, getElem!_pos w.val _ (by omega), e3, e6, e5, e4]
      simp only [e2, e1, e0, Nat.add_zero]
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hy, e8, Nat.exists_lt_succ_right]
  · rintro it it' y en hy
    simp only [nunatak_cores.batch.void_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem void_iff (w : List U64) {t n k : ℕ} (hk : k < n) : Void (((List.range (n * t)).map (bit w)).map Bool.toNat) t n k ↔ ∃ s < t, bit w (s * n + k) := by
  have lt {s} (hs : s < t) : s * n + k < n * t := by nlinarith
  have at' {s} (hs : s < t) : (((List.range (n * t)).map (bit w)).map Bool.toNat)[s * n + k]! = 1 ↔ bit w (s * n + k) := by
    rw [getElem!_pos _ _ (by simpa using lt hs)]; simp [Bool.toNat_eq_one]
  refine ⟨fun ⟨_, s, hs, e⟩ => ⟨s, hs, (at' hs).1 e⟩, fun ⟨s, hs, e⟩ => ⟨?_, s, hs, (at' hs).2 e⟩⟩
  exact List.ne_nil_of_length_pos (by have := lt hs; simp; omega)
theorem sees [X : serac.Ext] : Sees := fun W p l L x J listed h S => by
  intro n e1 e2 hJ hl
  obtain ⟨lf, n1, n2, -⟩ := Shaped.count h S
  have z := h.fields; have C := core_val
  have ln : L.from.len.val = n := by simpa using lf
  obtain ⟨sg, fr, nw, sl, ⟨d0, d1, d2⟩, tg⟩ := L
  dsimp only at e1 e2 ln
  simp only [attempts.seen, attempts.seen_loop, e1, bind_tc_ok, Std.uncurry_apply_pair]
  refine index_loop _ (fun i (r : alloc.vec.Vec (Bool × alloc.vec.Vec U32)) => r.val.length = i ∧ ∀ k (h : k < r.val.length),
    (r.val[k].1 = true ↔ ∃ s < T p, bit listed.val (s * n + k)) ∧ r.val[k].2.val = chunk J.val 1536 k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' v hk en ⟨h1, h2⟩
    simp only [attempts.seen_loop.body, en, e2, bind_tc_ok]
    step with void_spec listed p.t fr.len k (ln ▸ hl) (by omega) (by omega) hk as ⟨vo, hvo⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [C] at hi hi2
    step as ⟨s, hs⟩
    step as ⟨u, hu⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', h1], fun j hj => ?_⟩
    simp only [hv', List.getElem_append]
    split
    · exact h2 j _
    · obtain rfl : j = k.val := by simp [hv'] at hj; omega
      simp only [List.getElem_singleton, hvo, ln]
      exact ⟨trivial, by rw [← run_of J.val hi (hi1 ▸ hi2), ← hs, hu]; rfl⟩
  · rintro it it' v en hv
    simp only [attempts.seen_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ hv⟩

/-! ## Blocks -/
theorem block_spec (W : Words64) (F : FitShare sh) (P : Prepares sh b y) (i x : Usize) (hi : i.val < y.carried.length) (hx : x.val < y.carried.count false)
    {bits} (e : (List.range (keeps sh.group.profile.cores)).mapM (fun e => byPlaces sh b.layout 1 x.val (y.carried.count false)
      fun s => (s.blocks.elim [] (·.kept.val))[e]!) b.run = some (.ok bits, r')) :
    attempts.Batch.block b sh.group.profile.cores i x ⦃ z => IsBlock (deg sh.group.profile.cores) z ⟨b.layout.signers.val,
      i.val % stages sh.group.profile, chunk y.core (block sh.group.profile.cores) i.val, bits⟩ ∧ FitBlock sh.group.profile z ⦄ := by
  have hp := F.group.row
  have S := P.layout.1
  obtain ⟨lb, eb⟩ := range_reads (fun _ => reads_byPlaces _ _ _ _) e
  have eb' := fun e (he : e < keeps sh.group.profile.cores) => byPlaces_some hp S.slots.1 (eb e he)
  obtain ⟨⟨c1, c2⟩, c3⟩ := P.core
  rw [State.count] at c3
  generalize sh.group.profile = p at *
  have bl := block_facts hp; have dg := deg_facts hp; have z := hp.fields; have kp := keeps_facts hp
  obtain ⟨-, -, n128, ln, -⟩ := Shaped.count hp S
  have σ : stages p = p.cores.stages.val := rfl
  unfold attempts.Batch.block attempts.Batch.block_loop
  step with small_spec' hp.cores as ⟨sm, hsm⟩
  step with block_spec' hp.cores as ⟨n, hn⟩
  have hm := hsm.2.1
  have : sm.m.val * n.val ≤ 8 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl i2) fun zero hzero => ?_
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ (Batch.Proof.vecClone_eq _ (fun _ => rfl) zero) i5) fun all hall => ?_
  have w : i2.val = sm.m.val * (block p.cores / 64) := by rw [h2, h1, hn, Nat.mul_div_assoc _ bl.2.1]
  have k5 : i5.val = keeps p.cores := by rw [h5, h3, h4, keeps]
  refine spec_bind (index_loop _ (fun s (z : alloc.vec.Vec _) => AllFilled sm.m.val (block p.cores / 64) (keeps p.cores) bits
    (fun _ k => slotOf p.cores (block p.cores) k < s) z.val) (fun z => z.1 = b ∧ AllFilled sm.m.val (block p.cores / 64) (keeps p.cores) bits
    (fun _ k => slotOf p.cores (block p.cores) k < slots p) z.2.val) _ _ _ (by simp) ⟨by simp [hall, k5], fun e he => ?_⟩ ?_ ?_) ?_
  · rw [hall, k5, getElem!_pos (List.replicate _ zero) e (by simpa), List.getElem_replicate]
    exact (Filled.zero _ _ _ (hzero.trans (by rw [w]))).congr fun k _ => by simp
  · intro s it it' z hs en hz
    simp only [attempts.Batch.block_loop.body, en, bind_tc_ok]
    refine spec_bind (read_vec _ _ (S.slots.1 ▸ hs)) fun sl hsl => ?_
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, hsl]
    refine spec_bind (kept_spec (bits := bits) W hp S x sm.m hm hx hs (fun e he => ?_) z.slice hz) fun z' hz' => (spec_ok _).2 ⟨_, rfl, hz'⟩
    obtain ⟨u, u1, u2⟩ := (eb' e he).2 s.val hs
    exact ⟨u, u1, fun a ha => by simpa using u2 0 (by omega) a ha⟩
  · intro it it' z en hz
    simp only [attempts.Batch.block_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hz⟩
  rintro ⟨b', z⟩ ⟨eb, hz⟩
  obtain rfl : b = b' := eb.symm
  have lc : b.core.val.val.length = y.carried.length * block p.cores := by
    rw [← List.length_map res, c2, c3, ← bl.1, ← Nat.mul_assoc, ← ln]
  have top : (i.val + 1) * block p.cores ≤ y.carried.length * block p.cores := Nat.mul_le_mul_right _ hi
  have : y.carried.length * block p.cores ≤ 384 * 1536 := Nat.mul_le_mul (Shaped.short hp S) (by omega)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.uncurry_apply_pair]
  rw [← hn, Nat.succ_mul] at top
  rw [← hn] at lc this
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have : i7.val * n.val = i.val * n.val + n.val := by rw [h7, Nat.succ_mul]
  step as ⟨i8, h8⟩
  have : i6.val ≤ i8.val := by omega
  have : i8.val ≤ b.core.val.val.length := by omega
  step as ⟨s, hs⟩
  step as ⟨u, hu⟩
  step as ⟨i9, h9⟩
  have eu : u.val = chunk b.core.val.val (block p.cores) i.val := by
    rw [← run_of _ (show i6.val = _ by rw [h6, hn, Nat.mul_comm]) (show i8.val = _ by rw [h8, h7, hn, Nat.mul_comm]), ← hs, hu]; rfl
  have pl (e) (h1 : e < z.val.length) (h2 : e < bits.length) : bits[e].length = block p.cores ∧
      Planes (deg p.cores) (deg p.cores) bits[e].length z.val[e].val bits[e] := by
    have f := hz.2 e (lb ▸ h2)
    have g := (eb' e (lb ▸ h2)).1
    rw [getElem!_pos z.val e h1, getElem!_pos bits e h2, hm] at f
    rw [getElem!_pos bits e h2] at g
    exact ⟨by omega, f.planes (by omega) fun k _ => hp.cores.slotOf_lt (sized_block _) k⟩
  have red : Red u.val := fun a ha => c1 a (mem_chunk (eu ▸ ha))
  refine ⟨⟨rfl, h9, ⟨red, by rw [eu, map_chunk, c2]⟩, List.forall₂_of_length_eq_of_get (hz.1.trans lb.symm) fun e h1 h2 => (pl e h1 h2).2⟩,
    S.order.1, by rw [h9]; exact Nat.mod_lt _ (by omega), ⟨by rw [eu, chunk_length (by rw [← hn, Nat.mul_comm]; omega)], red⟩, hz.1.trans kp.1, fun v hv => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hv
  have := (hz.2 e (hz.1 ▸ he)).1
  rwa [getElem!_pos z.val e he, hm] at this
theorem news_get {i : ℕ} (h : i < l.length) (e : l[i] = false) : (l.zipIdx.filter (!·.1))[(l.take i).count false]? = some (false, i) := by
  have len (v : List Bool) (k) : ((v.zipIdx k).filter (!·.1)).length = v.count false := by
    induction v generalizing k with
    | nil => rfl
    | cons a v ih => cases a <;> simp [ih]
  conv_lhs => arg 1; rw [← List.take_append_drop i l, List.drop_eq_getElem_cons h, e, List.zipIdx_append, List.filter_append]
  rw [List.getElem?_append_right (len ..).le, len]
  simp [min_eq_left h.le]
def IsNew (p : profile.Profile) (x : Usize × attempts.Block) (z : ℕ × Block) : Prop :=
  x.1.val = z.1 ∧ IsBlock (deg p.cores) x.2 z.2 ∧ FitBlock p x.2
theorem blocks_spec (W : Words64) (F : FitShare sh) (P : Prepares sh b y) {out}
    (e : (y.carried.zipIdx.filter (!·.1)).zipIdx.mapM (fun x => (do
      let bits ← (List.range (keeps sh.group.profile.cores)).mapM fun e => byPlaces sh b.layout 1 x.2 (y.carried.count false)
        fun s => (s.blocks.elim [] (·.kept.val))[e]!
      pure (x.1.2, (⟨b.layout.signers.val, x.1.2 % stages sh.group.profile, chunk y.core (block sh.group.profile.cores) x.1.2, bits⟩ : Block)) : Turn _))
      b.run = some (.ok out, r')) :
    attempts.Batch.blocks b sh.group.profile.cores ⦃ v => List.Forall₂ (IsNew sh.group.profile) v.val out ⦄ := by
  have hp := F.group.row
  have S := P.layout.1
  have all := mapM_reads (fun _ _ => (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).then fun _ => reads_pure _) e
  obtain ⟨lf, -, -, ln, -⟩ := Shaped.count hp S
  have sm := Shaped.short hp S; have z := hp.fields
  have σ : stages sh.group.profile = sh.group.profile.cores.stages.val := rfl
  unfold attempts.Batch.blocks attempts.Batch.blocks_loop
  have : b.layout.from.len.val * sh.group.profile.cores.stages.val = y.carried.length := by rw [ln, ← lf]; simp
  step as ⟨n, hn⟩
  refine index_loop _ (fun i (v : alloc.vec.Vec _) => List.Forall₂ (IsNew sh.group.profile) v.val (out.take ((y.carried.take i).count false))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv
    have hi' : i.val < y.carried.length := by omega
    obtain ⟨g1, g2, g3⟩ := Shaped.from_get hp S hi'
    have lv := hv.length_eq
    have ct := count_take_lt hi'
    have := counts_add y.carried
    rw [count_succ hi']
    simp only [attempts.Batch.blocks_loop.body, en, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    obtain rfl : a = b.layout.from.val[i.val / stages sh.group.profile] := by simp only [ha, h1]
    refine spec_bind (read_vec _ _ (by rw [h3, h2]; exact g2)) fun o ho => ?_
    rw [h3, h2, ← σ, g3, origins_get hi'] at ho
    subst ho
    cases c : y.carried[i.val]
    · rw [c] at ct
      have n1 := news_get hi' c
      obtain ⟨n2, n3⟩ := List.getElem?_eq_some_iff.1 n1
      have lo : (y.carried.take i.val).count false < out.length := by rw [← all.length_eq]; simpa using n2
      have one := List.forall₂_iff_get.1 all |>.2 _ (by simpa using n2) lo
      simp only [List.get_eq_getElem, List.getElem_zipIdx, n3, Nat.zero_add] at one
      obtain ⟨bits, f1, f2⟩ := (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).bind one
      have wv : (word ((y.carried.take i.val).count false)).val = _ := word_val (by omega)
      simp only [Bool.false_eq_true, if_false, if_true]
      refine spec_bind (block_spec W F P i _ hi' (by omega) (wv.symm ▸ f1)) fun x hx => ?_
      have : v.val.length < 400 := by rw [lv, List.length_take]; omega
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, hv' ▸ forall₂_snoc hv lo ?_⟩
      obtain ⟨f3, -⟩ := Prod.mk.inj (pure_some f2)
      rw [Except.ok.inj f3]
      exact ⟨rfl, hx⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
  · intro it it' v en hv
    simp only [attempts.Batch.blocks_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show n.val = y.carried.length by omega, List.take_length, List.take_of_length_le] at hv
    rw [← all.length_eq, List.length_zipIdx, ← List.countP_eq_length_filter]
    conv_rhs => rw [← List.zipIdx_map_fst 0 y.carried, List.count, List.countP_map]
    exact (List.countP_congr fun x _ => by simp).le

end Refine.Serac.Proof.Att
