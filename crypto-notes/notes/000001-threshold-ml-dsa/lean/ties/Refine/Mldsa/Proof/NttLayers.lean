import Refine.Mldsa.Proof.Scalar
import Refine.Mldsa.Proof.Wipe
import Refine.Mldsa.Proof.Basic
import Fips204.Proof.Ring
/-! # The butterflies and the layers of ntt and intt

A layer of the code reads one array and writes all 256 places of another. It is shown to compute the layer of
Fips204.Ntt, entry by entry. -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Rust
open Fips204.Ntt (lens mem_lens blockEval blockEval_congr blockEval_one blockEval_all blockEval_fwd blockEval_inv)

/-- The table holds 1753 to the power BitRev8(m), mod q. -/
theorem zetas_val : ∀ m < 256, (ring.ZETAS.val[m]!).val = 1753 ^ Ntt.brv m % 8380417 := by
  unfold ring.ZETAS; decide +kernel
theorem zetas_fq (m : ℕ) (h : m < 256) : ((ring.ZETAS.val[m]!).val : Fq) = Ntt.zetas m := by
  rw [zetas_val m h, Ntt.zetas, ZMod.natCast_mod]; simp
theorem zetas_range (m : ℕ) (h : m < 256) : 0 < (ring.ZETAS.val[m]!).val ∧ (ring.ZETAS.val[m]!).val < q := by
  rw [zetas_val m h]; revert m; decide +kernel

theorem lens_facts {len : ℕ} (h : len ∈ lens) : 2 * len * (128 / len) = 256 ∧ 256 / len = 2 * (128 / len) ∧ 128 / len ≤ 128 ∧
    1 ≤ 128 / len ∧ 1 ≤ len ∧ len ≤ 128 := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem block_facts {len : ℕ} (h : len ∈ lens) (c : ℕ) (hc : c < 128 / len) : 2 * len * c + 2 * len ≤ 256 ∧
    ∀ y, 2 * len * c ≤ y → y < 2 * len * c + 2 * len → y % (2 * len) = y - 2 * len * c ∧ y / (2 * len) = c := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, fun y => by omega⟩
theorem half_facts {len : ℕ} (h : len ∈ lens) : 256 / (2 * len) = 128 / len ∧ 2 * len ∈ 256 :: lens ∧
    (len = 1 ∨ len / 2 ∈ lens ∧ 2 * (len / 2) = len ∧ 256 / len = 128 / (len / 2)) := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- At the places where P holds, the word of x is below q and equals F. -/
def HoldsAt (F : ℕ → Fq) (P : ℕ → Prop) (x : Poly) : Prop := ∀ y < 256, P y → (x.val[y]!).val < q ∧ fv x y = F y
theorem HoldsAt.mono {F P P' x} (h : HoldsAt F P x) (e : ∀ y < 256, P' y → P y) : HoldsAt F P' x :=
  fun y hy p => h y hy (e y hy p)
theorem HoldsAt.set {F P x} (h : HoldsAt F P x) (i : Usize) (v : U32) (hi : i.val < 256) (hv : v.val < q)
    (hf : (v.val : Fq) = F i.val) : HoldsAt F (fun y => P y ∨ y = i.val) (x.set i v) := by
  intro y hy p
  rw [set_get x i v y hi, fv_set x i v y hi]
  split_ifs with c
  · exact ⟨hv, c ▸ hf⟩
  · exact h y hy (p.resolve_right c)

/-- Block b of a forward layer. -/
theorem ntt_inner (a x : Poly) (len b : Usize) (z : U32) (hl : len.val ∈ lens) (hb : b.val < 128 / len.val)
    (ha : Red a) (hz : z.val < q) (ez : (z.val : Fq) = Ntt.zetas (128 / len.val + b.val))
    (hx : HoldsAt (Ntt.fwd len.val (fv a)) (· < 2 * len.val * b.val) x) :
    ring.forward_layer_loop0_loop0 { start := 0#usize, «end» := len } a len x b z ⦃ r =>
      HoldsAt (Ntt.fwd len.val (fv a)) (· < 2 * len.val * (b.val + 1)) r ⦄ := by
  obtain ⟨hs, hi⟩ := block_facts hl b.val hb
  unfold ring.forward_layer_loop0_loop0
  refine index_loop _ (fun j => HoldsAt (Ntt.fwd len.val (fv a)) fun y => y < 2 * len.val * b.val + j ∨
    2 * len.val * b.val + len.val ≤ y ∧ y < 2 * len.val * b.val + len.val + j) _ _ _ _ (by simp)
    (hx.mono fun y _ p => by have : (0#usize).val = 0 := rfl; omega) ?_ ?_
  · intro j it it' x hj en h
    unfold ring.forward_layer_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨d, ed⟩
    have hd : d.val * b.val = 2 * len.val * b.val := by rw [ed]
    step as ⟨s, es⟩
    step as ⟨i, ei⟩
    step as ⟨k, ek⟩
    step with read_spec as ⟨u, eu⟩
    have bu : u.val < q := eu ▸ ha _ (by omega)
    step as ⟨t, t0, t1⟩
    step with read_spec as ⟨v, ev⟩
    have bv : v.val < q := ev ▸ ha _ (by omega)
    step as ⟨lo, lo0, lo1⟩
    step as ⟨x1, e1⟩
    step with read_spec as ⟨v', ev'⟩
    obtain rfl : v' = v := ev'.trans ev.symm
    step as ⟨up, up0, up1⟩
    step as ⟨k', ek'⟩
    step as ⟨x2, e2⟩
    obtain ⟨g1, g2⟩ := hi i.val (by omega) (by omega)
    obtain ⟨g3, g4⟩ := hi k'.val (by omega) (by omega)
    rw [e2, e1]
    refine ⟨_, rfl, ((h.set i lo (by omega) lo0 ?_).set k' up (by omega) up0 ?_).mono fun y _ p => by omega⟩
    · rw [Ntt.fwd, g1, g2, if_pos (by omega), lo1, t1, ez, eu, ev, ek]; rfl
    · rw [Ntt.fwd, g3, g4, if_neg (by omega), up1, t1, ez, eu, ev, ek, ek', Nat.add_sub_cancel]; rfl
  · intro it it' x en h
    unfold ring.forward_layer_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, h.mono fun y _ p => by rw [mul_add_one] at p; omega⟩

/-- Block b of an inverse layer. -/
theorem intt_inner (a x : Poly) (len b : Usize) (z : U32) (hl : len.val ∈ lens) (hb : b.val < 128 / len.val)
    (ha : Red a) (hz : z.val < q) (ez : (z.val : Fq) = -Ntt.zetas (256 / len.val - 1 - b.val))
    (hx : HoldsAt (Ntt.inv len.val (fv a)) (· < 2 * len.val * b.val) x) :
    ring.inverse_layer_loop0_loop0 { start := 0#usize, «end» := len } a len x b z ⦃ r =>
      HoldsAt (Ntt.inv len.val (fv a)) (· < 2 * len.val * (b.val + 1)) r ⦄ := by
  obtain ⟨hs, hi⟩ := block_facts hl b.val hb
  unfold ring.inverse_layer_loop0_loop0
  refine index_loop _ (fun j => HoldsAt (Ntt.inv len.val (fv a)) fun y => y < 2 * len.val * b.val + j ∨
    2 * len.val * b.val + len.val ≤ y ∧ y < 2 * len.val * b.val + len.val + j) _ _ _ _ (by simp)
    (hx.mono fun y _ p => by have : (0#usize).val = 0 := rfl; omega) ?_ ?_
  · intro j it it' x hj en h
    unfold ring.inverse_layer_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨d, ed⟩
    have hd : d.val * b.val = 2 * len.val * b.val := by rw [ed]
    step as ⟨s, es⟩
    step as ⟨i, ei⟩
    step with read_spec as ⟨v, ev⟩
    have bv : v.val < q := ev ▸ ha _ (by omega)
    step as ⟨k, ek⟩
    step with read_spec as ⟨u, eu⟩
    have bu : u.val < q := eu ▸ ha _ (by omega)
    step as ⟨lo, lo0, lo1⟩
    step as ⟨x1, e1⟩
    step with read_spec as ⟨v', ev'⟩
    obtain rfl : v' = v := ev'.trans ev.symm
    step as ⟨k1, ek1⟩
    step with read_spec as ⟨u', eu'⟩
    obtain rfl : u' = u := by rw [eu', eu, ek1, ek]
    step as ⟨t, t0, t1⟩
    step as ⟨up, up0, up1⟩
    step as ⟨k', ek'⟩
    step as ⟨x2, e2⟩
    obtain ⟨g1, g2⟩ := hi i.val (by omega) (by omega)
    obtain ⟨g3, g4⟩ := hi k'.val (by omega) (by omega)
    rw [e2, e1]
    refine ⟨_, rfl, ((h.set i lo (by omega) lo0 ?_).set k' up (by omega) up0 ?_).mono fun y _ p => by omega⟩
    · rw [Ntt.inv, g1, if_pos (by omega), lo1, eu, ev, ek]; rfl
    · rw [Ntt.inv, g3, g4, if_neg (by omega), up1, t1, ez, eu, ev, ek, ek', Nat.add_sub_cancel]; rfl
  · intro it it' x en h
    unfold ring.inverse_layer_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, h.mono fun y _ p => by rw [mul_add_one] at p; omega⟩

/-- A forward layer writes Ntt.fwd at all places of out, whatever out held. -/
theorem forward_layer_spec (a out : Poly) (len : Usize) (hl : len.val ∈ lens) (ha : Red a) :
    ring.forward_layer a len out ⦃ r => Red r ∧ ∀ y < 256, fv r y = Ntt.fwd len.val (fv a) y ⦄ := by
  obtain ⟨d0, d1, d2, -, d4, -⟩ := lens_facts hl
  unfold ring.forward_layer ring.forward_layer_loop0
  step as ⟨n, hn⟩
  refine index_loop _ (fun c => HoldsAt (Ntt.fwd len.val (fv a)) (· < 2 * len.val * c)) _ _ _ _ (by simp)
    (fun y _ p => by simp at p) ?_ ?_
  · intro b it it' x hb en h
    unfold ring.forward_layer_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨k, ek⟩
    step as ⟨m, em⟩
    step with read_spec as ⟨z, ez⟩
    apply spec_bind (ntt_inner a x len b z hl (hn ▸ hb) ha (ez ▸ (zetas_range _ (by omega)).2)
      (by rw [ez, zetas_fq _ (by omega), em, ek]) h)
    exact fun r hr => ⟨_, rfl, hr⟩
  · intro it it' x en h
    unfold ring.forward_layer_loop0.body
    simp only [en, bind_tc_ok]
    rw [hn, d0] at h
    exact ⟨_, rfl, fun y hy => (h y hy hy).1, fun y hy => (h y hy hy).2⟩

/-- An inverse layer writes Ntt.inv at all places of out, whatever out held. -/
theorem inverse_layer_spec (a out : Poly) (len : Usize) (hl : len.val ∈ lens) (ha : Red a) :
    ring.inverse_layer a len out ⦃ r => Red r ∧ ∀ y < 256, fv r y = Ntt.inv len.val (fv a) y ⦄ := by
  obtain ⟨d0, d1, d2, -, d4, -⟩ := lens_facts hl
  have hq := Q_val
  unfold ring.inverse_layer ring.inverse_layer_loop0
  step as ⟨n, hn⟩
  refine index_loop _ (fun c => HoldsAt (Ntt.inv len.val (fv a)) (· < 2 * len.val * c)) _ _ _ _ (by simp)
    (fun y _ p => by simp at p) ?_ ?_
  · intro b it it' x hb en h
    unfold ring.inverse_layer_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨k, ek⟩
    step as ⟨k1, ek1⟩
    step as ⟨m, em⟩
    step with read_spec as ⟨z0, ez⟩
    have zp := zetas_range m.val (by omega)
    rw [← ez, q_val] at zp
    step as ⟨z, ez'⟩
    have hz : (z.val : Fq) = -Ntt.zetas (256 / len.val - 1 - b.val) := by
      have h0 : ((z.val + z0.val : ℕ) : Fq) = 0 := by rw [show z.val + z0.val = 8380417 by omega]; decide
      rw [Nat.cast_add, ez, zetas_fq _ (by omega), show m.val = 256 / len.val - 1 - b.val by omega] at h0
      exact eq_neg_of_add_eq_zero_left h0
    apply spec_bind (intt_inner a x len b z hl (hn ▸ hb) ha (show z.val < 8380417 by omega) hz h)
    exact fun r hr => ⟨_, rfl, hr⟩
  · intro it it' x en h
    unfold ring.inverse_layer_loop0.body
    simp only [en, bind_tc_ok]
    rw [hn, d0] at h
    exact ⟨_, rfl, fun y hy => (h y hy hy).1, fun y hy => (h y hy hy).2⟩

/-- A forward layer halves the blocks and keeps their values v. -/
theorem ntt_layer (a out : Poly) (len : Usize) (hl : len.val ∈ lens) {v : Fin 256 → Fq}
    (ha : Red a ∧ ∀ i : Fin 256, blockEval (2 * len.val) (fv a) i = v i) :
    ring.forward_layer a len out ⦃ r => Red r ∧ ∀ i : Fin 256, blockEval len.val (fv r) i = v i ⦄ :=
  spec_mono (forward_layer_spec a out len hl ha.1) fun _ ⟨r0, r1⟩ => ⟨r0, fun i => by
    rw [blockEval_congr (List.mem_cons_of_mem _ hl) r1 i.isLt, blockEval_fwd hl _ i.isLt, ha.2]⟩
/-- An inverse layer doubles the blocks and their values. -/
theorem intt_layer (a out : Poly) (len : Usize) (hl : len.val ∈ lens) {v : Fin 256 → Fq}
    (ha : Red a ∧ ∀ i : Fin 256, blockEval len.val (fv a) i = len.val * v i) :
    ring.inverse_layer a len out ⦃ r => Red r ∧ ∀ i : Fin 256, blockEval (2 * len.val) (fv r) i = (2 * len.val : ℕ) * v i ⦄ :=
  spec_mono (inverse_layer_spec a out len hl ha.1) fun _ ⟨r0, r1⟩ => ⟨r0, fun i => by
    rw [blockEval_congr (half_facts hl).2.1 r1 i.isLt, blockEval_inv hl _ i.isLt, ha.2]; push_cast; ring⟩

theorem ntt_layers (w : Poly) (hr : Red w) : ring.ntt w ⦃ r => Red r ∧ ∀ i : Fin 256, fv r i = Ntt.ntt (fun k => fv w k) i ⦄ := by
  unfold ring.ntt
  refine spec_bind (ntt_layer w _ _ (by decide) ⟨hr, blockEval_all _⟩) fun _ h => ?_
  iterate 6 refine spec_bind (ntt_layer _ _ _ (by decide) h) fun _ h => ?_
  refine spec_bind (ntt_layer _ _ _ (by decide) h) fun _ h => ?_
  refine spec_bind (zeroize_u32_spec _) fun _ _ => ?_
  exact (spec_ok _).2 ⟨h.1, fun i => (blockEval_one _ _).symm.trans (h.2 i)⟩

end Refine.Mldsa
