import Refine.Serac.Proof.Dealer.Calls
/-! # The string of a holder -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)

theorem words_val : key.WORDS.val = 24 := by unfold key.WORDS; rfl
theorem tagged_le {p : Profile} (h : Row p) : tagged p ≤ 25 ∧ (tagged p = 0 ∨ tagged p = N p) := by
  have := h.sizes
  unfold tagged; split <;> omega

theorem string_spec (W : Words64) (g : Group) (j : Usize) (tag : alloc.vec.Vec seed_engine.fq.F × alloc.vec.Vec seed_engine.k.K)
    (points : Slice U32) (bits : alloc.vec.Vec seed_engine.k.K) (gamma : alloc.vec.Vec U64) (ring : alloc.vec.Vec (alloc.vec.Vec U64))
    (h : FitGroup g) (hj : j.val < N g.profile)
    (h1 : tag.1.val.length = min 1 (tagged g.profile) * 256 ∧ RedF tag.1.val ∧ tag.2.val.length = min 1 (tagged g.profile) * 24)
    (h3 : points.val.length = 2816 * (1 + 2 * tagged g.profile) ∧ Red points.val) (h4 : bits.val.length = tagged g.profile * 24)
    (h5 : gamma.val.length = 128 ∧ RedP gamma.val)
    (h6 : ring.val.length = slots g.profile ∧ ∀ v ∈ ring.val, v.val.length = deg g.profile.cores * 1280 ∧ Under 17 v.val) :
    dealer.string g j tag points bits gamma ring ⦃ r => ∃ sh : Share, FitShare sh ∧ sh.group = g ∧ sh.me = j ∧ sh.tag = tag ∧ sh.tags.2 = bits ∧
      sh.gamma = gamma ∧ sh.ring = ring ∧ residuesOf sh = nats points.val ∧ bytes r.val.val = sentString g sh ⦄ := by
  unfold dealer.string
  have := umax W
  have sv := slots_val
  have nv := nonce_val
  have := h.row.sizes
  have := (tagged_le h.row).1
  obtain ⟨l3, r3⟩ := h3
  step with tagged_spec h.row as ⟨n, hn⟩
  step as ⟨g', hg⟩
  subst hg
  rw [polys_eq, elements_eq]
  step with polys_spec points 0#usize 5#usize (by simp; omega) as ⟨a, ha⟩
  step with polys_spec points profile.NONCE 6#usize (by simp; omega) as ⟨b, hb⟩
  step as ⟨n1, e1⟩
  rw [sv] at e1
  step with elements_spec points 2816#usize n1 (by simp; omega) as ⟨e, he⟩
  step as ⟨i1, e2⟩
  step as ⟨i2, e3⟩
  step as ⟨n2, e4⟩
  rw [sv] at e4
  step with elements_spec points i2 n2 (by omega) as ⟨u, hu⟩
  have fit : FitShare ⟨g', j, Array.repeat 32#usize 0#u8, a, b, ring, gamma, tag, (e, bits), u, .Run, Array.repeat 64#usize 0#u8⟩ :=
    ⟨h, hj, ⟨ha.1, allRed ha.1 (ha.red r3)⟩, ⟨hb.1, allRed hb.1 (hb.red r3)⟩, h6, h5, h1, ⟨he.1.trans (by rw [e1, hn]), he.red r3, h4⟩,
      ⟨hu.1.trans (by rw [e4, hn]), hu.red r3⟩⟩
  step with stored_bytes_spec W _ fit as ⟨i7, e7⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with group_encode_spec W _ h as ⟨x, hx⟩
  have lx : x.val.length = 4645 := by rw [← bytes_length, hx, groupBytes_length h]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i7) x.deref (by simp) as ⟨y1, hy1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at hy1
  step with alloc.vec.Vec.push_spec y1 _ (by rw [hy1]; omega) as ⟨y2, hy2⟩
  step with put_vectors_spec W _ y2 fit (by simp [hy2, hy1]; omega) as ⟨y4, hy4⟩
  have l4 := NunatakCores.Proof.Keys.grown hy4
  have := vectorBytes_le h.row
  rw [vectors_length fit] at l4
  step with end_spec "serac/string" (by constructor <;> decide) y4 (by simp [hy2, hy1] at l4; omega) as ⟨y5, hy5⟩
  refine ⟨_, fit, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [residuesOf, List.flatMap_append]
    rw [ha.flat (by simp; omega), hb.flat (by simp; omega), he.flat (by simp; omega), hu.flat (by simp; omega), ← nats_append, ← nats_append,
      ← nats_append, nv]
    congr 1
    have q1 : i2.val = 2816 + 11 * n1.val := by omega
    have q2 : (points.val.drop i2.val).take (11 * n2.val) = points.val.drop i2.val := List.take_of_length_le (by simp; omega)
    show (points.val.drop 0).take 1280 ++ (points.val.drop 1280).take 1536 ++ ((points.val.drop 2816).take (11 * n1.val) ++
      (points.val.drop i2.val).take (11 * n2.val)) = _
    rw [q2, q1, ← List.drop_drop, List.take_append_drop, List.append_assoc, show 2816 = 1280 + 1536 by rfl, ← List.drop_drop,
      List.take_append_drop, List.drop_zero, List.take_append_drop]
  · have me : le 1 j.val = [byte (UScalar.cast .U8 j)] := by
      rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show j.val < 2 ^ UScalarTy.U8.numBits from (by omega : _ < 2 ^ 8))]
    rw [hy5, sentString, hy4, dealtString, hy2, hy1, me, ← hx]
    simp

/-- w has the length of v, and equals it from place k on. -/
def Kept {T : Type} [Inhabited T] (k : ℕ) (w v : List T) : Prop := w.length = v.length ∧ ∀ i, k ≤ i → w[i]! = v[i]!
theorem Kept.set {T : Type} [Inhabited T] {k : ℕ} {w v : List T} (h : Kept k w v) (hk : k < v.length) (x : T) : Kept (k + 1) (w.set k x) v :=
  ⟨by rw [List.length_set, h.1], fun i hi => by rw [get_set _ _ _ _ (h.1 ▸ hk), if_neg (by omega), h.2 i (by omega)]⟩

theorem ring_of_spec (rings : Slice (alloc.vec.Vec (alloc.vec.Vec U64))) (all : List (alloc.vec.Vec (alloc.vec.Vec U64))) (j : Usize)
    (hl : rings.val.length = all.length) (_ : all.length ≤ 9)
    (h : ∀ a < all.length, j.val < (all[a]!).val.length ∧ Kept j.val (rings.val[a]!).val (all[a]!).val) :
    dealer.ring_of rings j ⦃ out rings' => out.val = all.map (·.val[j.val]!) ∧ rings'.val.length = all.length ∧
      ∀ a < all.length, Kept (j.val + 1) (rings'.val[a]!).val (all[a]!).val ⦄ := by
  unfold dealer.ring_of dealer.ring_of_loop
  refine index_loop _ (fun k (x : Slice (alloc.vec.Vec (alloc.vec.Vec U64)) × alloc.vec.Vec (alloc.vec.Vec U64)) =>
    x.2.val = (all.take k).map (·.val[j.val]!) ∧ x.1.val.length = all.length ∧
      ∀ a < all.length, Kept (if a < k then j.val + 1 else j.val) (x.1.val[a]!).val (all[a]!).val) _ _ _ _ (by simp)
    ⟨by simp, hl, fun a ha => by simpa using (h a ha).2⟩ ?_ ?_
  · rintro k it it' ⟨r, out⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < all.length := by simpa [hl] using hk
    have a3 := h3 _ hk
    rw [if_neg (lt_irrefl _)] at a3
    have a4 := (h _ hk).1
    simp only [dealer.ring_of_loop.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    rw [← getElem!_pos r.val k.val] at hv
    rw [← hv] at a3
    have := a3.1
    step as ⟨u, back', hu, hb'⟩
    rw [← getElem!_pos v.val j.val, a3.2 _ le_rfl] at hu
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
    step with alloc.vec.Vec.push_spec out u (by rw [h1]; simp; scalar_tac) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, by simp [hb, h2], fun a ha => ?_⟩
    · dsimp only
      rw [hy, h1, List.take_add_one, List.getElem?_eq_getElem hk, List.map_append, hu, getElem!_pos all k.val hk]; rfl
    · dsimp only
      rw [hb, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      by_cases c : a = k.val
      · rw [if_pos c, c, if_pos (by omega), hb', alloc.vec.Vec.set_val_eq]
        exact a3.set a4 _
      · have := h3 a ha
        rw [if_neg c]
        simp only [show a < k.val + 1 ↔ a < k.val by omega]
        exact this
  · rintro it it' ⟨r, out⟩ e ⟨h1, h2, h3⟩
    simp only [dealer.ring_of_loop.body, e, bind_tc_ok]
    have hn : (Slice.len rings).val = all.length := by simp [hl]
    rw [hn] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2, fun a ha => by simpa only [ha, if_true] using h3 a ha⟩

end Refine.Serac.Proof.Dealer
