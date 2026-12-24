import Refine.Nilas.Proof.Challenge
import Refine.Mldsa.Proof.Ring
import Common.Ladder.Proof.Ring
/-! # A party's response, and its test that a nonce is its own (party.rs) -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Refine.Flurry

@[step] theorem owns_spec (x : party.Signer) (kid : Std.Array U8 64#usize) (place : Usize) :
    party.Signer.owns x kid place ⦃ r => r = true ↔ kid = x.share.kid ∧ place = x.share.place ⦄ := by
  unfold party.Signer.owns
  simp only [lift, bind_tc_ok]
  apply spec_bind (digest_at_spec _ _ _ (by simp))
  intro b hb
  have e : b = true ↔ kid = x.share.kid := by
    rw [hb, to_slice_val, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
    exact (fixed_inj (by simp) (by simp)).trans (by simp [Array.eq_iff])
  split
  · rename_i h; simp [e.1 h]
  · rename_i h; simp only [spec_ok]; exact ⟨fun c => (by cases c), fun c => absurd (e.2 c.1) h⟩

/-- A turn keeps the size of the coefficients. -/
theorem turn_keeps_size {m : ℕ} {p : Ints} (hp : Small m 1 [p]) {g : ℕ} (hg : g < 512) (k : Fin (1 * 256)) :
    (rot (g : ZMod 512) (intVec 1 [p]) k).natAbs < m := by
  rw [small_one] at hp
  have hk : k.val < 256 := k.isLt
  rw [rot_one g hg _ (fun j => (p.val[j]!).val) (intVec_one p) k]
  split_ifs <;> (try rw [Int.natAbs_neg]) <;> exact hp _ (by omega)

/-- The words of a challenge, centred, are its coefficients. -/
theorem centred_ball {c : Words} {o : Out} (hc : Within q 1 [c]) (h : ∀ k, (coeffs c k : ℤ) = sampleInBall o k % q)
    (k : Fin 256) : (Refine.Mldsa.centre1 (Refine.Mldsa.rq c))[k] = sampleInBall o k := by
  have h1 := Refine.Mldsa.centre1_get c (within_one.1 hc) k.val k.isLt
  have h2 := h k
  have h3 := Ladder.natAbs_sampleInBall_le o k
  rw [Fin.getElem_fin, h1]
  simp only [coeffs] at h2
  rw [h2]
  simp only [modpm, q_val]
  omega

theorem times_ball (c : Words) (s : Ints) (o : Out) (hc : Within q 1 [c])
    (h : ∀ k, (coeffs c k : ℤ) = sampleInBall o k % q) (hs : Small (2 ^ 24) 1 [s]) :
    mldsa.ring.challenge_times c s ⦃ r => intVec 1 [r] = scale (sampleInBall o) (intVec 1 [s]) ⦄ := by
  have hb := centred_ball hc h
  have hn : Refine.Mldsa.norm1 (Refine.Mldsa.si s) < 2 ^ 24 := by
    rw [Refine.Mldsa.norm1_lt _ (by norm_num)]
    intro j
    simpa [Refine.Mldsa.si] using small_one.1 hs j.val j.isLt
  refine spec_mono (Refine.Mldsa.challenge_times_spec c s (within_one.1 hc) ?_ ?_) fun r hr => funext fun k => ?_
  · rw [Refine.Mldsa.norm1_le]
    intro j
    rw [hb]
    exact Ladder.natAbs_sampleInBall_le o j
  · simp only [hb]
    have := Ladder.sum_natAbs_sampleInBall o
    calc _ ≤ 49 * 2 ^ 24 := Nat.mul_le_mul this hn.le
      _ < 2 ^ 31 := by norm_num
  · have hk : k.val < 256 := k.isLt
    have hm : k.modNat = ⟨k.val, hk⟩ := Fin.ext (by rw [Fin.coe_modNat]; exact Nat.mod_eq_of_lt hk)
    have hd : k.divNat.val = 0 := by have := k.divNat.isLt; omega
    have e := congrArg (fun v : Fips204.R => v[(⟨k.val, hk⟩ : Fin 256)]) hr
    simp only [Refine.Mldsa.intProduct, hb] at e
    simp only [Refine.Mldsa.si, Fin.getElem_fin, Vector.getElem_ofFn] at e
    rw [intVec_one, e]
    simp only [scale, ringMul, hm, intVec_one, finProdFinEquiv_apply_val, hd, mul_zero, add_zero, Int.cast_id]

@[step] theorem response_spec (y : Ints) (g : U16) (c : Words) (s : Ints) (o : Out) (hy : Small (2 ^ 24) 1 [y])
    (hg : g.val < 512) (hc : Within q 1 [c]) (h : ∀ k, (coeffs c k : ℤ) = sampleInBall o k % q)
    (hs : Small (2 ^ 24) 1 [s]) : party.response y g c s ⦃ z =>
      intVec 1 [z] = rot (g.val : ZMod 512) (intVec 1 [y]) + scale (sampleInBall o) (intVec 1 [s]) ⦄ := by
  unfold party.response party.response_loop
  apply spec_bind (rotate_short_spec y g (fun i hi => (hy i hi).trans (by norm_num)) hg)
  rintro u ⟨-, hu⟩
  apply spec_bind (times_ball c s o hc h hs)
  intro v hv
  have bu (j : ℕ) (hj : j < 256) : (u.val[j]!).val.natAbs < 2 ^ 24 := by
    have := turn_keeps_size hy hg ⟨j, hj⟩
    rwa [← hu, intVec_one] at this
  have bv (j : ℕ) (hj : j < 256) : (v.val[j]!).val.natAbs ≤ 49 * 2 ^ 24 := by
    have h1 := Ladder.size_scale_int o (intVec 1 [s])
    have h2 : size (intVec 1 [s]) ≤ 2 ^ 24 := Finset.sup_le fun i _ => (hs i i.isLt).le
    have h3 : (intVec 1 [v] ⟨j, hj⟩).natAbs ≤ size (intVec 1 [v]) :=
      Finset.le_sup (f := fun i => (intVec 1 [v] i).natAbs) (Finset.mem_univ _)
    rw [intVec_one] at h3
    rw [← hv] at h1
    exact h3.trans (h1.trans (Nat.mul_le_mul_left _ h2))
  apply spec_bind (fill_loop _ (fun j (w : I32) => w.val = (u.val[j]!).val + (v.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_)
  · rintro z ⟨hz, -⟩
    apply spec_bind (wipe_array _ (fun _ => ⟨_, rfl⟩) v)
    intro _ _
    simp only [spec_ok]
    funext k
    rw [Pi.add_apply, ← hu, ← hv, intVec_one, intVec_one, intVec_one]
    exact hz k (by simp) k.isLt
  · intro j it it' x _ hj e _ hx
    simp only [party.response_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    apply spec_bind (read_spec x j hj')
    intro a ea
    apply spec_bind (read_spec v j hj')
    intro b eb
    rw [hx j.val (Or.inr le_rfl)] at ea
    simp only [lift, bind_tc_ok]
    step as ⟨w, ew⟩
    refine ⟨_, ?_, by rw [ew]⟩
    have h1 := bu _ hj'
    have h2 := bv _ hj'
    rw [← ea] at h1 ⊢
    rw [← eb] at h2 ⊢
    simp only [core.num.I32.wrapping_add, IScalar.wrapping_add_val_eq]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  · intro it it' x e
    simp [party.response_loop.body, e]

theorem answer_loop_spec (i : Usize) (s : party.Secret) (m : party.Mask) (g : alloc.vec.Vec U16) (c : Words) (z : IntsL)
    (o : Out) (hi : i.val < g.val.length) (hg : (g.val[i.val]!).val < 512) (hm : Small (2 ^ 24) 5 m.val)
    (hc : Within q 1 [c]) (h : ∀ k, (coeffs c k : ℤ) = sampleInBall o k % q) (hs : Small (2 ^ 24) 5 s.s1.val) :
    party.Signer.answer_loop ⟨0#usize, suite.L⟩ i s m g c z ⦃ r => r.1 = s ∧ intVec 5 r.2.val =
      rot ((g.val[i.val]!).val : ZMod 512) (intVec 5 m.val) + scale (sampleInBall o) (intVec 5 s.s1.val) ⦄ := by
  unfold party.Signer.answer_loop
  rw [L_val]
  refine index_loop _ (fun k (x : party.Mask × IntsL) => x.1 = m ∧ ∀ j < k, intVec 1 [x.2.val[j]!] =
    rot ((g.val[i.val]!).val : ZMod 512) (intVec 1 [m.val[j]!]) + scale (sampleInBall o) (intVec 1 [s.s1.val[j]!]))
    _ _ _ _ (by simp) ⟨rfl, fun j hj => by simp at hj⟩ ?_ ?_
  · rintro j it it' ⟨m', x⟩ hj e ⟨rfl, hx⟩
    have hj' : j.val < 5 := by simpa using hj
    simp only [party.Signer.answer_loop.body, e, bind_tc_ok]
    apply spec_bind (read_spec m' j hj')
    intro a ea
    step as ⟨u, eu⟩
    have eu' : u = g.val[i.val]! := by rw [eu, getElem!_pos]
    apply spec_bind (read_spec s.s1 j hj')
    intro b eb
    apply spec_bind (response_spec a u c b o (ea ▸ small_iff.1 hm _ hj') (eu' ▸ hg) hc h (eb ▸ small_iff.1 hs _ hj'))
    intro w hw
    step as ⟨y, ey⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    dsimp only
    rw [ey, set_get _ _ _ _ hj']
    split_ifs with c'
    · rw [hw, c', ea, eb, eu']
    · exact hx k (by omega)
  · rintro it it' ⟨m', x⟩ e ⟨rfl, hx⟩
    simp only [party.Signer.answer_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, rfl, polyOf_ext fun r => ?_⟩
    rw [polyOf_add, polyOf_rot, polyOf_scale, polyOf_intVec, polyOf_intVec, polyOf_intVec]
    exact hx r r.isLt

end Refine.Nilas
