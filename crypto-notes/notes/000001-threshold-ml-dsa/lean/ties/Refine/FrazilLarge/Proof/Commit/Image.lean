import Refine.FrazilLarge.Proof.Commit.Pads
import Refine.Frazil.Proof.View.Times
import Refine.FrazilLarge.Proof.Profile.Seats
/-! # The image, the weights and the streams of a batch -/
noncomputable section
namespace Refine.FrazilLarge.Commit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof
open Refine.Frazil.Proof.Commit (Pads Low low_of q_pos)
open Refine.Mldsa (Poly)

/-- The product with A, on polynomials that hold x. -/
theorem times_flat (g : Group) (hg : FitGroup g) (y out : Slice Poly) (x : Vec 5 Common.Fq) (ly : y.val.length = 5) (lo : out.val.length = 6)
    (ey : ∀ k : Fin (5 * 256), ((y.val[k.val / 256]!).val[k.val % 256]!).val < q ∧ (((y.val[k.val / 256]!).val[k.val % 256]!).val : Fq) = x k) :
    mldsa.ring.Matrix.times g.a y out ⦃ s => s.val.length = 6 ∧ ∀ k : Fin (6 * 256), ((s.val[k.val / 256]!).val[k.val % 256]!).val < q ∧
      (((s.val[k.val / 256]!).val[k.val % 256]!).val : Fq) = (matrix g).app x k ⦄ := by
  have ex : Fips204.flat (Refine.Mldsa.vq y.val 5) = x := funext fun n => by
    simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    exact (ey n).2
  have red : Refine.Mldsa.AllRed y.val 5 := ⟨ly.ge, fun i hi k hk => by
    have := (ey ⟨256 * i + k, by omega⟩).1
    rwa [show (256 * i + k) / 256 = i by omega, show (256 * i + k) % 256 = k by omega] at this⟩
  refine spec_mono (Refine.Mldsa.times_spec g.a (hat g) y _ hg.matrix.2 red lo.ge) fun s ⟨hr, hs, same⟩ => ⟨same.1.trans lo, fun n => ?_⟩
  have := n.isLt
  have e := congrFun (congrArg Fips204.flat hs) n
  rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, ex] at e
  refine ⟨hr.2 _ (by omega) _ (by omega), Eq.trans ?_ (e.trans ?_)⟩
  · simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  · simp only [Common.Mat.app, matrix]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
    simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
theorem wipe_spec {N : Usize} (a : Array Poly N) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ := by
  have one {Z : Type} {n : Usize} (I : zeroize.Zeroize Z) (h : ∀ x, ∃ y, I.zeroize x = ok y) (a : Array Z n) :
      ∃ y, Array.Insts.ZeroizeZeroize.zeroize I a = ok y := by
    obtain ⟨m, e⟩ := LargeEngine.Calls.each_ok _ h a.val
    exact ⟨_, by rw [Array.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok]⟩
  obtain ⟨y, e⟩ := one (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
    (one _ fun _ => ⟨_, rfl⟩) a
  rw [e]; simp

theorem spread_bundles {g p x attempt} (T : Usize) (mu : Slice U32) (hp : Seated p) (hT : T.val = turnsOf p) (h : IsWire g p x attempt 0 mu.val) :
    commit.image_loop0 ⟨0#usize, mu.len⟩ T mu (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)) ⦃ r => ∀ k < 1280,
      ((r.val[k / 256]!).val[k % 256]!).val < q ∧
      (((r.val[k / 256]!).val[k % 256]!).val : Fq) = if k % turnsOf p = 0 then bundle p x attempt (k / turnsOf p) else 0 ⦄ := by
  obtain ⟨low, lm, em⟩ : _ ∧ _ ∧ _ := h
  have B := hp.bundles_mul
  have pos := hp.turns_le.1
  have big := usize_big
  unfold commit.image_loop0
  refine index_loop _ (fun n (r : Array Poly 5#usize) => ∀ k < 1280, ((r.val[k / 256]!).val[k % 256]!).val < q ∧
    (((r.val[k / 256]!).val[k % 256]!).val : Fq) = if k % turnsOf p = 0 ∧ k / turnsOf p < n then bundle p x attempt (k / turnsOf p) else 0)
    _ _ _ _ (by simp) (fun k hk => ?_) ?_ ?_
  · have : ((Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).val[k / 256]!).val[k % 256]! = 0#u32 := by
      rw [Array.repeat_val, List.getElem!_replicate _ (by simp; omega), Array.repeat_val, List.getElem!_replicate _ (by simp; omega)]
    rw [this]; simp [q]
  · intro i it it' r hi nx hr
    have hi : i.val < bundles p := lm ▸ hi
    have far : T.val * i.val < 1280 := by rw [hT, ← B, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right hi pos
    simp only [commit.image_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨c, hc⟩
    step as ⟨z', hz'⟩
    step as ⟨d, hd⟩
    step as ⟨y, back, hy, hb⟩
    step as ⟨y', hy'⟩
    rw [hz, hT] at hc
    rw [hz', hT] at hd
    rw [hT] at far
    have eu : u = mu.val[i.val]! := by rw [hu, getElem!_pos]
    have ey : y = r.val[c.val]! := by rw [hy, getElem!_pos]
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [hb, Array.set_val_eq]
    by_cases e : k = turnsOf p * i.val
    · have : ((r.val.set c.val y')[k / 256]!).val[k % 256]! = u := by
        rw [e, ← hc, ← hd, show (r.val.set c.val y')[c.val]! = y' by simp_lists, hy']; simp_lists
      rw [this, e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ pos, if_pos ⟨rfl, by omega⟩, eu]
      exact ⟨low _, em _ hi⟩
    · have : ((r.val.set c.val y')[k / 256]!).val[k % 256]! = (r.val[k / 256]!).val[k % 256]! := by
        by_cases e' : k / 256 = c.val
        · have : k % 256 ≠ d.val := by omega
          rw [e', show (r.val.set c.val y')[c.val]! = y' by simp_lists, hy', ← ey]; simp_lists
        · rw [show (r.val.set c.val y')[k / 256]! = r.val[k / 256]! by simp_lists]
      rw [this]
      refine ⟨(hr k hk).1, (hr k hk).2.trans (if_congr (and_congr_right fun m => ?_) rfl rfl)⟩
      have := Nat.div_add_mod k (turnsOf p)
      have : k / turnsOf p ≠ i.val := fun c => e (by rw [← c]; omega)
      omega
  · intro it it' r nx hr
    simp only [commit.image_loop0.body, nx, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun k hk => ⟨(hr k hk).1, (hr k hk).2.trans (if_congr (and_iff_left ?_) rfl rfl)⟩⟩
    exact (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, B]; exact hk)).trans_eq lm.symm
theorem twice_spec (F : ℕ → Fq) (l : Slice U32) (y : Array Poly 6#usize) (ll : l.val.length = 3072) (low : Low l.val)
    (hy : ∀ k < 1536, ((y.val[k / 256]!).val[k % 256]!).val < q ∧ (((y.val[k / 256]!).val[k % 256]!).val : Fq) = F k) :
    commit.image_loop1 ⟨0#usize, 1536#usize⟩ l y ⦃ r => Low r.val ∧ r.val.length = 3072 ∧ ∀ i < 6, ∀ c < 256,
      ((r.val[512 * i + c]!).val : Fq) = -F (256 * i + c) ∧ ((r.val[512 * i + 256 + c]!).val : Fq) = F (256 * i + c) ⦄ := by
  have big := usize_big
  unfold commit.image_loop1
  refine index_loop _ (fun n (r : Slice U32) => Low r.val ∧ r.val.length = 3072 ∧ ∀ i < 6, ∀ c < 256, 256 * i + c < n →
    ((r.val[512 * i + c]!).val : Fq) = -F (256 * i + c) ∧ ((r.val[512 * i + 256 + c]!).val : Fq) = F (256 * i + c))
    _ _ _ _ (by simp) ⟨low, ll, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro k it it' r hk nx ⟨h1, h2, h3⟩
    have hk : k.val < 1536 := hk
    simp only [commit.image_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [Gr.aget _ a (by simp; omega), bind_tc_ok, Gr.aget _ b (by simp; omega), bind_tc_ok, ha, hb]
    obtain ⟨u1, u2⟩ := hy _ hk
    generalize (y.val[k.val / 256]!).val[k.val % 256]! = u at *
    step as ⟨a', ha'⟩
    step as ⟨c, hc⟩
    step as ⟨b', hb'⟩
    step as ⟨d, hd⟩
    refine spec_bind (Refine.Mldsa.sub_spec 0#u32 u (by decide) u1) fun m ⟨m1, m2⟩ => ?_
    step as ⟨r1, e1⟩
    step as ⟨d', hd'⟩
    step as ⟨r2, e2⟩
    have get (n : ℕ) : r2.val[n]! = if n = d.val + 256 then u else if n = d.val then m else r.val[n]! := by
      rw [e2, e1]
      split_ifs <;> simp_lists
    refine ⟨_, rfl, fun n => ?_, by simp [e2, e1, h2], fun i hi c hc lt => ?_⟩
    · rw [get]; split_ifs
      exacts [u1, m1, h1 n]
    · rw [get, get]
      by_cases e : 256 * i + c = k.val
      · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), e, ← u2]
        exact ⟨m2.trans (zero_sub _), rfl⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact h3 i hi c hc (by omega)
  · intro it it' r nx ⟨h1, h2, h3⟩
    simp only [commit.image_loop1.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h2, fun i hi c hc => h3 i hi c hc (by show _ < 1536; omega)⟩
theorem image_spec {p x attempt} (g : Group) (T : Usize) (mu l : Slice U32) (hg : FitGroup g) (hp : Seated p) (hT : T.val = turnsOf p)
    (h : IsWire g p x attempt 0 mu.val) (ll : l.val.length = 3072) (low : Low l.val) :
    commit.image g T mu l ⦃ r => IsWire g p x attempt 1 r.val ⦄ := by
  unfold commit.image
  refine spec_bind (spread_bundles T mu hp hT h) fun y hy => ?_
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair,
    show Array.index_usize profile.PLACES 1#usize = ok 1536#usize by unfold profile.PLACES; rfl]
  refine spec_bind (times_flat g hg _ _ (fun k => if k.val % turnsOf p = 0 then bundle p x attempt (k.val / turnsOf p) else 0) (by simp) (by simp)
    fun k => by rw [to_slice_val]; exact hy k.val k.isLt) fun s ⟨ls, es⟩ => ?_
  refine spec_bind (twice_spec (image g p x attempt) l _ ll low fun k hk => ?_) fun r hr =>
    spec_bind (wipe_spec _) fun _ _ => spec_bind (wipe_spec _) fun _ _ => (spec_ok _).2 hr
  rw [Array.from_slice_val _ _ (by simpa using ls), image, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
  exact es ⟨k, hk⟩

variable [W : Fact Words64]
theorem weights_spec (p : Profile) (a j : Usize) (hp : Seated p) (ha : a.val < 2) (hj : j.val < p.terms.n.val) :
    commit.Weights.new p a j ⦃ w => HasWeights p a.val j.val p.terms.n.val w.ring.val w.residues.val ⦄ := by
  have big := LargeEngine.Calls.wide
  have sz := hp.sizes
  have pn := hp.panels ha
  have tl := hp.turns_le
  have inner (s n : Usize) (v : alloc.vec.Vec Usize) (hs : s.val < p.terms.n.val) (hn : n.val ≤ 100) (hv : v.val = []) :
      commit.Weights.new_loop0_loop0 p ⟨0#usize, n⟩ s v ⦃ r => nats r.val = (List.range n.val).map fun i => (s.val + i) % p.terms.n.val ⦄ := by
    unfold commit.Weights.new_loop0_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).map fun i => (s.val + i) % p.terms.n.val) _ _ _ _ (by simp)
      (by rw [hv]; rfl) ?_ ?_
    · intro i it it' r hi nx hr
      have lr : r.val.length = i.val := by simpa using congrArg List.length hr
      simp only [commit.Weights.new_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      step as ⟨z, hz⟩
      step as ⟨r', hr'⟩
      exact ⟨_, rfl, by rw [hr', nats_append, hr, List.range_succ, List.map_append, List.map_singleton, ← hu, ← hz]; rfl⟩
    · intro it it' r nx hr
      simp only [commit.Weights.new_loop0_loop0.body, nx, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hr⟩
  have more {n u v y z} (h : HasWeights p a.val j.val n u v) (e : j.val ∈ panel p a.val n →
      AreElems .Small (y : alloc.vec.Vec Element).val ((List.range p.terms.slots.val).map (weightOver .Small p.terms (panel p a.val n) j.val)) ∧
      AreElems .Q (z : alloc.vec.Vec Element).val ((List.range (turnsOf p)).map (weightOver .Q p.terms (panel p a.val n) j.val))) :
      HasWeights p a.val j.val (n + 1) (u ++ [y]) (v ++ [z]) := by
    obtain ⟨lu, lv, h⟩ := h
    refine ⟨by simp [lu], by simp [lv], fun s hs m => ?_⟩
    by_cases c : s = n
    · subst c
      rw [show (u ++ [y])[s]! = y by simp [← lu], show (v ++ [z])[s]! = z by simp [← lv]]; exact e m
    · rw [show (u ++ [y])[s]! = u[s]! by simp_lists, show (v ++ [z])[s]! = v[s]! by simp_lists]; exact h s (by omega) m
  unfold commit.Weights.new commit.Weights.new_loop0
  refine spec_bind (index_loop _ (fun n (w : alloc.vec.Vec (alloc.vec.Vec Element) × alloc.vec.Vec (alloc.vec.Vec Element)) =>
    HasWeights p a.val j.val n w.1.val w.2.val) (fun w => HasWeights p a.val j.val p.terms.n.val w.1.val w.2.val) _ _ _ (by simp)
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) fun ⟨_, _⟩ h => (spec_ok _).2 h
  · rintro s it it' ⟨u, v⟩ hs nx h
    have lu : u.val.length = s.val := h.1
    have lv : v.val.length = s.val := h.2.1
    simp only [commit.Weights.new_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, Gr.aget p.panels a ha]
    have en : (p.panels.val[a.val]!).val = panelSize p a.val := (nats_getD! ..).symm
    refine spec_bind (sends_spec p a s j hp ha hj) fun b hb => ?_
    by_cases m : j.val ∈ panel p a.val s.val <;> simp only [hb, m, decide_true, decide_false, if_true, if_false, bind_tc_ok, Bool.false_eq_true]
    · refine spec_bind (inner s _ _ hs (by omega) rfl) fun P hP => ?_
      have eP : nats P.deref.val = panel p a.val s.val := by rw [deref_val, hP, en]; rfl
      have lt : ∀ l ∈ P.deref.val, l.val < p.terms.n.val := fun l hl => 
        hp.panel_lt (a := a.val) (first := s.val) (by rw [← eP]; exact List.mem_map_of_mem hl)
      refine spec_bind ((weights_holds _ .Small nofun p hp _ lt).2 j p.terms.slots hj (by omega)) fun y hy => ?_
      step as ⟨u', hu'⟩
      refine spec_bind (turns_spec p hp) fun T hT => ?_
      refine spec_bind ((weights_holds _ .Q nofun p hp _ lt).2 j T hj (by omega)) fun z hz => ?_
      step as ⟨v', hv'⟩
      rw [eP] at hy hz
      exact ⟨_, rfl, by rw [hu', hv']; exact more h fun _ => ⟨hy, hT ▸ hz⟩⟩
    · refine spec_bind (inner s _ _ hs (by simp) rfl) fun P hP => ?_
      have lt : ∀ l ∈ P.deref.val, l.val < p.terms.n.val := fun l hl => by
        have : l.val ∈ nats P.val := List.mem_map_of_mem (deref_val P ▸ hl)
        simp [hP] at this
      refine spec_bind ((weights_holds _ .Small nofun p hp _ lt).2 j 0#usize hj (by simp)) fun y hy => ?_
      step as ⟨u', hu'⟩
      refine spec_bind ((weights_holds _ .Q nofun p hp _ lt).2 j 0#usize hj (by simp)) fun z hz => ?_
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by rw [hu', hv']; exact more h fun c => absurd c m⟩
  · rintro it it' ⟨u, v⟩ nx h
    simp only [commit.Weights.new_loop0.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

theorem streams_spec (sh : Share) (p : Profile) (layer : Slice (Array U8 32#usize)) (γ : Digest) (hn : p.terms.n.val ≤ 100)
    (hl : ∀ i < p.terms.n.val, numberAt p.terms i < layer.val.length) :
    commit.streams sh p layer γ ⦃ s => Pads s.val p.terms.n.val (commitTape sh p (layer.val.map (bytes ·.val)) (bytes γ.val)) fun _ => 0 ⦄ := by
  have big := usize_big
  unfold commit.streams commit.streams_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec mldsa.keccak.Stream) =>
    Pads s.val k (commitTape sh p (layer.val.map (bytes ·.val)) (bytes γ.val)) fun _ => 0) _ _ _ _ (by simp) ⟨rfl, fun _ h => by simp at h⟩ ?_ ?_
  · intro i it it' s hi nx hs
    simp only [commit.streams_loop.body, nx, bind_tc_ok, lift, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Terms.number_spec p.terms i) fun l el => ?_
    have lt := el ▸ hl _ hi
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have he : bytes [UScalar.cast .U8 u, UScalar.cast .U8 v] = le 1 (min sh.me.val l.val) ++ le 1 (max sh.me.val l.val) := by
      rw [show min sh.me.val l.val = u.val by simp [hu], show max sh.me.val l.val = v.val by simp [hv], ← Frazil.Proof.cast8, ← Frazil.Proof.cast8]; rfl
    step as ⟨key, hkey⟩
    refine spec_bind (prf_spec key "frazil-large/commit" _ ⟨by decide +kernel, by decide +kernel⟩) fun st hst => ?_
    have ls := hs.1
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', ls], fun k hk => ?_⟩
    simp only [hs', List.getElem_append]
    split
    · exact hs.2 k _
    · obtain rfl : k = i.val := by simp [hs'] at hk; omega
      simp only [List.getElem_singleton, commitTape, ← el]
      rw [getElem!_pos _ _ (by simpa using lt), List.getElem_map, ← hkey, List.append_assoc _ (le 1 _), ← he]
      simpa [joined, parts, Array.make] using hst
  · intro it it' s nx hs
    simp only [commit.streams_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨s, rfl, hs⟩

end Refine.FrazilLarge.Commit
