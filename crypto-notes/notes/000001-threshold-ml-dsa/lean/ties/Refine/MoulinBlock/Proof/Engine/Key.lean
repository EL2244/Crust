import Refine.MoulinBlock.Proof.Engine.Upload
/-! # src/engine/lattice.rs: the key step, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
set_option maxRecDepth 4000
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
/-- A summed field of residues in a reply. -/
theorem came_read {s L a l} (h : Came P D s L a l) (hW : Wire.Wide) {k m d n} (hd : Stride d) (hf : (shape D P.opened P.held s)[k]? =
    some (field .summed (forms m (16384 / d * n)))) (i len : Usize) (hi : i.val = a.val + k) (hl : len.val = 16384 / d * n)
    (hn : 8 ∣ len.val ∧ len.val < 2 ^ 24) {β} {g : _ → Result β} {post}
    (next : ∀ r, Holds r m d n (elem d (residuesIn m (16384 / d * n) (l.common.getD (a + k) []))) → g r ⦃ post ⦄) :
    (do let y ← channel.Landed.impl.common L i; let r ← ring.residues.Residues.read m len y; g r) ⦃ post ⦄ := by
  obtain ⟨e, fit⟩ := h.fits k _ hf
  have same : (field .summed (forms m (16384 / d * n))).common l.parties = forms m (16384 / d * n) := by
    simp only [field, Wire.Field.common, forms, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    have := @prime_range (first m + g)
    simp [Wire.Form.summed, show prime (first m + g) ≠ 0 by omega]
  rw [same] at fit
  refine spec_bind (Wire.common_spec hW h.landed (hi ▸ (List.getElem?_eq_some_iff.1 e).1)) fun y hy => ?_
  rw [hi] at hy
  exact spec_bind (holds_read hd len hl hn y (by rwa [hl, hy])) fun r hr => next r (by rwa [hl, hy] at hr)
theorem came_few {s L a l} (h : Came P D s L a l) {k} (hk : k < (shape D P.opened P.held s).length) : a.val + k < 1024 :=
  (List.getElem?_eq_some_iff.1 (h.fits k _ (List.getElem?_eq_getElem hk)).1).1.trans_le h.landed.fields.few
theorem one_elem {r m x} (h : Holds r m 1 1 (elem 1 x)) : Holds r m 1 1 fun _ => elem 1 x 0 :=
  h.eq (.inl rfl) fun _ hk => congrArg _ (Nat.lt_one_iff.1 hk)
theorem nth_elem {r m d n x} (hd : Stride d) (h : Holds r m d n (elem d x)) : Holds r m d n (nth fun g : Fin n => elem d x g) :=
  h.eq hd fun k hk => by rw [nth, dif_pos hk]
/-- A ciphertext from its residues modulo the last three primes. -/
theorem times_first {o x} (h : Holds o .Rest 1 1 fun _ => x) {z} (hz : Residues z .Q1 ring.N.val 0) {β} {g : _ → Result β} {post}
    (next : ∀ r, Holds r .Q1 1 1 (fun _ => (π0 : ℤ) • x) → g r ⦃ post ⦄) :
    (do let c ← joint_key_loop0_loop0 { start := 1#usize, «end» := 4#usize } z o
        let a ← ring.prime.PRIMES
        let p ← Array.index_usize a 0#usize
        let i2 ← Std.lift (UScalar.hcast .I64 p.value)
        let i3 ← ring.int192.I192.from_i64 i2
        let r ← ring.residues.Residues.scale c i3
        g r) ⦃ post ⦄ := by
  rw [n_val] at hz
  refine spec_bind (Pₘ := fun c => ∃ F, RowsAre c .Q1 16384 F ∧ F 0 = (fun _ => 0) ∧ ∀ g, 1 ≤ g → g < 4 → F g = fun i => co x i % prime g) ?_
    fun c ⟨F, hF, f0, f1⟩ => prime_at (g := 0#usize) (by decide) fun p hp => ?_
  · unfold joint_key_loop0_loop0
    refine index_loop _ (fun k c => 1 ≤ k ∧ ∃ F, RowsAre c .Q1 16384 F ∧ F 0 = (fun _ => 0) ∧ ∀ g, 1 ≤ g → g < k → F g = fun i => co x i % prime g)
      _ _ _ _ (by decide) ⟨le_rfl, _, residues_iff.1 hz, by simp, fun g a b => absurd b (not_lt.2 a)⟩ ?_ ?_
    · rintro g it it' c hg e ⟨one, F, hF, f0, f1⟩
      have hg : g.val < 4 := hg
      simp only [joint_key_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (row_mut_spec hF g ⟨Nat.zero_le _, hg⟩) fun ⟨row, back⟩ ⟨r1, r2⟩ => ?_
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (row_spec (residues_iff.1 (holds_one.1 h)) g ⟨one, hg⟩) fun u hu =>
        spec_bind (core.slice.Slice.copy_from_slice.step_spec _ row u (r1.1.trans hu.1.symm)) fun u' e' =>
        (spec_ok _).2 ⟨_, rfl, by omega, _, r2 u' _ (e' ▸ hu), ?_, fun k a b => ?_⟩
      · rw [Function.update_of_ne (by show 0 ≠ g.val - 0; omega), f0]
      · by_cases c : k = g.val
        · subst c; exact (Function.update_self ..).trans (by simp [first, Nat.add_sub_cancel' one])
        · rw [Function.update_of_ne (by show k ≠ g.val - 0; omega)]; exact f1 k a (by omega)
    · intro it it' c e h
      simp only [joint_key_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, h.2⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (from_i64_spec _) fun v hv => ?_
  have hv : big v = π0 := by rw [hv, signed_hcast, signed_small (by rw [hp.value]; decide), hp.value]; rfl
  obtain ⟨y, hy⟩ := hF.exists fun g hg i hi => by
    by_cases c : g = 0
    · subst c; rw [f0]; exact prime_pos _
    · rw [f1 g (by omega) hg]; simpa [first] using Int.emod_lt_of_pos _ (prime_pos g)
  refine spec_bind (residues_scale hy v) fun r hr => next r (Holds.one (hr.congr fun i hi => crt _ fun g hg => ?_))
  have e := (hF.holds g hg i hi).symm.trans (hy.holds g hg i hi)
  rw [hv, co_smul, mul_comm (π0 : ℤ)]
  by_cases c : g = 0
  · subst c; exact (Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)).trans (Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)).symm
  · rw [f1 g (by omega) hg] at e
    exact Int.ModEq.mul_right _ (show _ % _ = _ % _ by simpa [first] using e.symm)
include hH in
theorem key_draw (d : engine.sample.Draws) {s} (hs : bytes (Rust.toStr s).val = ascii s) {β} {g : _ → Result β} {post}
    (next : ∀ r : alloc.vec.Vec I64, Short r.val 1 1 (fun _ => elem 1 (chain H (bytes d.val) 13 28143753123 s 0) 0) (2 ^ 43) → g r ⦃ post ⦄) :
    (do let c ← engine.params.KEY; let r ← engine.sample.narrow d (Rust.toStr s) 0#usize c ring.N; g r) ⦃ post ⦄ := by
  have tp := tops.2.2.2.1
  refine spec_bind chains.2.2.2.1 fun c hc => spec_bind (narrow_spec hH hs 0#usize ring.N (by decide) (by rw [n_val]; decide) hc
    (tp.trans (by norm_num))) fun r hr => next r ((short_of (d := 1) (n := 1) (.inl rfl) (by rw [n_val] at hr; exact hr) fun i => ?_).eq
      (.inl rfl) fun k hk => congrArg _ (Nat.lt_one_iff.1 hk))
  exact (chain_le ..).trans (by exact_mod_cast tp.le)
/-- The fields of the reply to the upload. -/
theorem took_upload (E : Scene G) (l : Landed) (a : ℕ) : let V := (took E l a 1 .upload).V; let y (i : ℕ) := l.common.getD (a + (E.L.cts + 1 + i)) []
    (∀ i e, V (.line (.ua i e)) = linesIn E l a (a + E.L.cts + 3) (.ua i e)) ∧ V (.ka 0) = elem 1 (residuesIn .Q2 16384 (y 0)) 0 ∧
    V (.kb 0) = elem 1 (residuesIn .Q2 16384 (y 1)) 0 ∧ (∀ g, V (.line (.ub g)) = elem 16 (residuesIn .Q3 32768 (y 2)) g) ∧
    V (.line .ca) = elem 1 (residuesIn .Q3 16384 (y 3)) 0 ∧ (∀ g, V (.line (.cb g)) = elem 128 (residuesIn .Q3 5376 (y 4)) g) ∧
    (∀ g, V (.cm g) = elem 128 (residuesIn .Q1 5376 (y 5)) g) ∧
    ∀ k ∈ E.cts, V (.ct k) = elem 1 (residuesIn .Rest 16384 (l.common.getD (a + (1 + k)) [])) 0 := by
  refine ⟨fun _ _ => ?_, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, fun _ => ?_, fun k hk => ?_⟩ <;>
    simp only [took, _root_.MoulinBlock.Engine.Field.step, if_true, got, linesIn, add_assoc, Nat.reduceAdd]
  rw [if_pos hk]
attribute [local irreducible] elem chain residuesIn
include hH hP in
set_option maxHeartbeats 800000 in
theorem key_step_meets : ∀ e s L a l d f pad z, Is H P D 1 e s → Came P D .upload L a l → KeyOf d f → Residues pad .Q2 16384 z →
    joint_key e L a d pad ⦃ r => let o := s.jointKey H P.j l a f z; Is H P D 2 r.2 o.1 ∧ owned r.1.val = o.2 ⦄ := by
  rintro e s L a l d f pad z ⟨hb, ct0, hm, hph, hym, ymb⟩ hc hk hz
  have nv := n_val; have big := usize_big; have caps := hP.laid.caps; have hW := hP.wide
  obtain ⟨sS, sT, sL⟩ := hb.scene
  have few := came_few hc (k := D.L.cts + 6) (by simp [shape])
  have st16 : Stride 16 := by simp [Stride]
  have st128 : Stride 128 := by simp [Stride]
  have sg : signers s.D = signers D := by unfold signers; rw [sT]
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := took_upload s.D l a
  rw [sL] at t1 t2 t3 t4 t5 t6 t7
  unfold KeyOf at hk
  unfold Held.jointKey; rw [← hk]
  unfold joint_key
  rw [hb.setting]
  refine spec_bind hP.laid.sizes.1 fun n hn => ?_
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec _ => CtsAre v.val (took s.D l a 1 .upload)) ?_ fun ct hct => ?_
  · unfold joint_key_loop0
    refine push_loop (fun v : alloc.vec.Vec _ => v.val) (fun k r => Holds r .Q1 1 1 fun _ =>
      (π0 : ℤ) • elem 1 (residuesIn .Rest 16384 (l.common.getD (a + (1 + k)) [])) 0) (fun _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · intro k it it' t _ lt e' _ len
      simp only [joint_key_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
      obtain ⟨e2, fit⟩ := hc.fits (1 + k) (field .summed (forms .Rest 16384)) (by
        simp [shape, add_comm 1, List.getElem?_append_left, show k.val < D.L.cts by omega])
      obtain ⟨z0, ez, hz0⟩ := spec_imp_exists (residues_zero .Q1 ring.N (by omega))
      simp only [ez, bind_tc_ok]
      refine came_read hc hW (k := 1 + k) (d := 1) (n := 1) (.inl rfl) (by
        simp [shape, add_comm 1, List.getElem?_append_left, show k.val < D.L.cts by omega]) i1 _ (by omega) nv (by omega) fun o ho =>
        times_first (one_elem ho) hz0 fun r hr => spec_bind (push_val _ _ (by simp [ct0] at len; omega)) fun w hw =>
          (spec_ok _).2 ⟨_, r, rfl, hw, hr⟩
    · intro it it' t k e' _ h1 h2 h3
      simp only [joint_key_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
      simp only [ct0, List.nil_append, hn] at h1 h2 h3
      refine (spec_ok _).2 ⟨_, rfl, by rw [h1, h2]; exact sL ▸ rfl, fun j hj => ?_⟩
      have lt : j.val < D.L.cts := sL ▸ (mem_filter.1 hj).2
      have := h3 j lt
      rw [show (0#usize : Usize).val + j.val = j.val from zero_add _, ← t8 j hj, ← h1] at this
      exact this
  obtain ⟨e0, f0⟩ := hc.fits 0 (field .listed (forms .Q3 6144)) (by simp [shape])
  refine spec_bind (read_listed_spec hc.landed hc.signers hW a e0 f0 (a + D.L.cts + 3)) fun ua hua => ?_
  have at' (k : ℕ) (hk : k < 6) : (shape D P.opened P.held .upload)[D.L.cts + 1 + k]? = [field .summed (forms .Q2 16384),
      field .summed (forms .Q2 16384), field .summed (forms .Q3 32768), field .summed (forms .Q3 16384), field .summed (forms .Q3 5376),
      field .summed (forms .Q1 5376)][k]? := by
    simp [shape, add_right_comm _ 1, List.getElem?_append_right]
  step; step as ⟨j1, h1⟩
  refine came_read hc hW (d := 1) (n := 1) (.inl rfl) (at' 0 (by omega)) j1 _ (by omega) nv (by omega) fun ka hka => ?_
  step; step as ⟨j2, h2⟩
  refine came_read hc hW (d := 1) (n := 1) (.inl rfl) (at' 1 (by omega)) j2 _ (by omega) nv (by omega) fun kb hkb => ?_
  simp only [lengths_eq, bind_tc_ok, low_base.1, low_base.2, secret_deref]
  step as ⟨n3, g3⟩; step; step as ⟨j3, h3⟩
  refine came_read hc hW (d := 16) (n := 32) st16 (at' 2 (by omega)) j3 _ (by omega) (by simp [g3]) (by simp [g3]) fun ub hub => ?_
  step as ⟨n4, g4⟩; step; step as ⟨j4, h4⟩
  refine came_read hc hW (d := 1) (n := 1) (.inl rfl) (at' 3 (by omega)) j4 _ (by omega) (by simp [g4]) (by simp [g4]) fun ca hca => ?_
  step as ⟨n5, g5⟩; step; step as ⟨j5, h5⟩
  refine came_read hc hW (d := 128) (n := 42) st128 (at' 4 (by omega)) j5 _ (by omega) (by simp [g5]) (by simp [g5]) fun cb hcb => ?_
  step; step as ⟨j6, h6⟩
  refine came_read hc hW (d := 128) (n := 42) st128 (at' 5 (by omega)) j6 _ (by omega) rfl (by decide) fun cm hcm => ?_
  have sums : FieldsAre D D.t.old ⟨ua, ka, kb, ub, ca, cb, cm⟩ (took s.D l a 1 .upload).V := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.forall₂_iff_get.2 ⟨hua.length_eq, fun p p1 p2 => ?_⟩
      rw [if_pos ((signers_facts D).2.2 _ |>.1 (List.get_mem ..))]
      simp only [t1, linesIn, sg]; exact List.forall₂_iff_get.1 hua |>.2 p p1 p2
    · rw [t2]; exact one_elem hka
    · rw [t3]; exact one_elem hkb
    · simp only [t4]; exact nth_elem st16 hub
    · rw [t5]; exact one_elem hca
    · simp only [t6]; exact nth_elem st128 hcb
    · simp only [t7]; exact nth_elem st128 hcm
  refine spec_bind (own_terms_spec hb.gap hb.bits (l0 := e.e0.deref) (l1 := e.e1.deref) (deref_val _ ▸ hb.e0) (deref_val _ ▸ hb.e1))
    fun ⟨os, on⟩ ⟨hos, hon⟩ => ?_
  simp only [Std.uncurry_apply_pair] at hos hon ⊢
  refine key_draw hH d (names "lk" (by simp)) fun lk hlk => spec_bind (less_short hlk (y := os.deref) (deref_val _ ▸ hos) (by norm_num)) fun lk' hlk' =>
    key_draw hH d (names "fk" (by simp)) fun fk hfk => spec_bind (less_short hfk (y := on.deref) (deref_val _ ▸ hon) (by norm_num)) fun fk' hfk' => ?_
  refine spec_bind (key_step_spec sums (x := { e.own with lk := lk' }) ⟨hb.gap.1, hb.gap.2, hb.gap.3, hb.gap.4⟩ hlk' (l := fk'.deref)
    (deref_val _ ▸ hfk')) fun ko hko => ?_
  have hpad : Holds pad .Q2 1 1 fun _ => poly 1 z := Holds.one (Residues.eq hz fun i hi => by rw [co_poly]; simp [hi])
  refine spec_bind (holds_add (.inl rfl) hko hpad (within_refl _)) fun ko1 hko1 =>
    spec_bind (cut_spec hko1 _ (.inl (by simp [engine.params.KEY_CUT]))) fun b hb' => ?_
  simp only [Std.lift, bind_tc_ok, spec_ok]
  refine ⟨⟨⟨rfl, ⟨sS, sT, sL⟩, hb.bits, ⟨hb.opened.1, hb.opened.2, hb.opened.3⟩, ⟨hb.gap.1, hb.gap.2, hb.gap.3, hb.gap.4⟩, hb.errors,
    hb.e0, hb.e1, hb.committed, hb.iv⟩, ⟨fun y hy => ?_, ⟨hlk'.ints, hlk'.inside, fun k hk => (hlk'.small k hk).trans (by norm_num)⟩,
    hos, hon, sums, hct⟩, ?_, hph, hym, ymb⟩, ?_⟩
  · cases y <;> first | rfl | exact absurd rfl (hy _)
  · rw [hm]; funext y; rcases y with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · simp [owned, alloc.slice.Slice.into_vec, hb', Engine.sent, engine.params.KEY_CUT, Scene.plain, Held.os, Held.on, add_sub_assoc]
end Refine.MoulinBlock.Engine
