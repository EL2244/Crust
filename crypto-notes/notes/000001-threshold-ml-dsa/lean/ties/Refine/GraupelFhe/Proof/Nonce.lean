import Refine.GraupelFhe.Proof.Public
import Refine.GraupelFhe.Proof.MainSlots
/-! # A party's shares of the nonces -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

theorem main_eq : plaintext.DEGREE = .ok 61440#usize := by
  unfold plaintext.DEGREE plaintext.ROWS; rw [row_eq]
  obtain ⟨x, e, h⟩ := spec_imp_exists (Usize.mul_spec (x := 240#usize) (y := 256#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem part_eq : plaintext.PART = .ok 15360#usize := by
  unfold plaintext.PART; rw [main_eq, bind_tc_ok]
  obtain ⟨x, e, h⟩ := spec_imp_exists (Usize.div_spec (x := 61440#usize) (y := 4#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem count_eq : nonce.COUNT = .ok 77#usize := by
  obtain ⟨x, e, h⟩ := spec_imp_exists count_spec
  rw [e]; congr 1; scalar_tac

variable {p : ℕ}

theorem phase_share_spec (L : opening.public.PublicLimb) (hK : IsModulus (inner L.row) p) (i : Usize) (halves share out : Slice U32)
    (first : Bool) (f0 f1 g : ℕ → ZMod p) (hi : i.val < 6) (hl : halves.val.length = 12 * 61440)
    (h0 : Res (chunk 61440 i.val halves.val) 61440 f0) (h1 : Res (chunk 61440 (6 + i.val) halves.val) 61440 f1)
    (hs : Res share.val 15360 g) (ho : out.val.length = 61440) : nonce.phase_share L i halves share first out ⦃ r =>
      Res r.val 61440 fun m => f1 m * g (m % 15360) * (2 ^ 32)⁻¹ + if first then f0 m else 0 ⦄ := by
  unfold nonce.phase_share
  have l : nonce.phase_share_loop { start := 0#usize, «end» := 4#usize } L i halves share out ⦃ x => x.1 = L ∧
      Res x.2.val 61440 fun m => f1 m * g (m % 15360) * (2 ^ 32)⁻¹ ⦄ := by
    unfold nonce.phase_share_loop
    refine index_loop _ (fun k (x : Slice U32) => Chunks 15360 k (fun a t => Res t 15360 fun s =>
      f1 (15360 * a + s) * g s * (2 ^ 32)⁻¹) x.val out.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
    · rintro a it it' y ha e hy
      have ha' : a.val < 4 := by simpa using ha
      have hyl : y.val.length = 61440 := hy.1.trans ho
      simp only [nonce.phase_share_loop.body, e, bind_tc_ok, main_eq, part_eq, limbs_eq]
      step as ⟨i1, e1⟩
      step as ⟨i3, e3⟩
      step as ⟨i5, e5⟩
      step as ⟨at', ea⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨i10, e10⟩
      step with chunk_mut (w := 15360) (j := a.val) as ⟨s, bk, hs', hbk⟩
      step as ⟨i12, e12⟩
      step with chunk_read (w := 15360) (j := 4 * (6 + i.val) + a.val) as ⟨s1, q1⟩
      have l1 : s.val.length = 15360 := by rw [hs']; exact chunk_length (by omega)
      have p1 : Pre s1.val s.val.length fun s => f1 (15360 * a.val + s) := by
        rw [q1, l1]
        refine (res_chunk (by omega) fun k hk => ?_).pre
        rw [← h1.of_chunk _ (by omega)]
        congr 2
        omega
      step with Kernel.mul_spec hK s s1 share _ g (by rw [l1]; norm_num) p1 (l1 ▸ hs.pre) as ⟨s2, h2⟩
      rw [l1] at h2
      exact ⟨_, rfl, hy.step (hbk s2 h2.1) h2⟩
    · rintro it it' y e hy
      simp only [nonce.phase_share_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, rfl, hy.1.trans ho, fun m hm => ?_⟩
      have := (hy.2.1 (m / 15360) (by simp; omega)).of_chunk (m % 15360) (by omega)
      rwa [Nat.div_add_mod] at this
  step with l as ⟨L', y, eL, hy⟩
  subst eL
  cases first
  · simpa using hy
  · simp only [main_eq, bind_tc_ok, if_true]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step with chunk_read (w := 61440) (j := i.val) as ⟨s, q⟩
    exact Kernel.add_spec hK y s _ _ f0 (by norm_num) hy (q ▸ h0.pre)

theorem read_out_spec {i : ℕ} {L : opening.public.PublicLimb} {ψ z u ψ₀ : ZMod (prime i)} (hL : IsPublicLimb i L ψ z u ψ₀)
    (phase : Slice U32) (k : Slice U64) (out : Slice U32) (F c : ℕ → ZMod (prime i)) (hp : Res phase.val 61440 F)
    (hk : k.val.length = 240) (ho : out.val.length = 256)
    (h : ∀ j < 256, ∑ s ∈ range 240, (k.val[s]!.val : ZMod (prime i)) * F (s * 256 + j) = 2 ^ 32 * rowValue (root i ^ 385) c j) :
    nonce.read_out L phase k out ⦃ r => Res r.val 256 c ⦄ := by
  have hK := hL.row.toIsModulus
  have := hK.neZero
  unfold nonce.read_out
  simp only [row_eq, zz_ref, zz_mut, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
  step as ⟨o, eo⟩
  have lo : o.val.slice.val.length = 256 := by
    show o.val.val.length = 256
    rw [eo, List.length_replicate]
  step with Kernel.lincomb_strided_spec hK o.val.slice phase 256#usize k (by rw [lo]) (fun j hj => by
    rw [lo, hp.1]; simp; omega) (fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
      have := hp.2 n (hp.1 ▸ hn)
      rw [getElem!_pos phase.val n hn] at this
      rw [this]
      exact (ZMod.val_lt _).trans hK.small) as ⟨s1, h1⟩
  rw [lo] at h1
  step with scatter_spec out _ L.row_order ho (by rw [deref_val]; exact h1.1) hL.rowOrder.2 as ⟨y, y1, y2⟩
  step with Kernel.r_spec hK as ⟨r, hr⟩
  step with Kernel.p_spec hK as ⟨q, hq⟩
  step with invm_spec r q (hq ▸ hK.prime) (by have := hK.large; omega) as ⟨v, hv⟩
  have hy : Res y.val 256 (rowValue ψ₀ fun j => 2 ^ 32 * c j) := ⟨y1, fun m hm => by
    obtain ⟨j, hj, rfl⟩ := onto_of_inj (n := 256) (f := fun j => L.row_order.val[j]!.val) (fun j _ => by scalar_tac)
      (fun j hj j' hj' e => hL.rowOrder.2 j hj j' hj' (UScalar.eq_of_val_eq e)) m hm
    rw [y2 j hj, deref_val]
    refine (h1.2 j hj).trans (congrArg ZMod.val ?_)
    simp only [rowValue, hL.rowOrder.1 j hj, mul_assoc]
    rw [← mul_sum, ← rowValue, ← h j hj, hk]
    refine sum_congr rfl fun s hs => ?_
    have := mem_range.1 hs
    rw [hp.2 _ (by omega), ZMod.natCast_zmod_val]⟩
  refine spec_mono (Kernel.intt_row hL.row y v _ hy) fun w hw => hw.congr fun j _ => ?_
  rw [hv, inv_cast hq, val_two32 hr, ← mul_assoc, mul_comm _ (2 ^ 32), hK.unit, one_mul]

theorem limb_spec (n : nonce.NonceReader) (hn : ReaderInv n) (i : Usize) (v share out : Slice U32) (first : Bool)
    (ct : Fin 8 → Graupel.Ciphertext) (σ : RQ) (hi : i.val < 6) (hv : HoldsNonces v.val ct)
    (hs : Res share.val 15360 fun s => 2 ^ 32 * slotOf i.val s (limbOf i.val σ)) (ho : out.val.length = 19712) :
    nonce.NonceReader.limb n i v share first out ⦃ r => Res (p := prime i.val) r.val (19712) fun m =>
      ((nonceAt (fun j => (ct j).2 * σ + if first then (ct j).1 else 0) m).val : ℕ) ⦄ := by
  set Y : Fin 8 → RQ := fun j => (ct j).2 * σ + if first then (ct j).1 else 0
  obtain ⟨⟨l8, hr⟩, lw, hw⟩ := hn
  unfold nonce.NonceReader.limb
  simp only [main_eq, count_eq, limbs_eq, bind_tc_ok]
  step as ⟨L, eL⟩
  obtain ⟨ψ, z, u, ψ₀, hL⟩ := hr i.val (by omega)
  rw [← eL] at hL
  have hK := hL.row.toIsModulus
  step as ⟨i2, e2⟩
  step as ⟨o, eo⟩
  have lo : o.val.val.length = 2 * 61440 := by rw [eo, List.length_replicate]; omega
  step as ⟨i3, e3⟩
  step as ⟨size, es⟩
  have l0 : nonce.NonceReader.limb_loop0 { start := 0#usize, «end» := 2#usize } i v share first L o size ⦃ x =>
      x.val.val.length = 2 * 61440 ∧ ∀ c < 2, Res (chunk 61440 c x.val.val) 61440 fun m =>
        2 ^ 32 * mainSlot i.val (fun b => Y (Fin.ofNat 8 (4 * c + b.val))) m ⦄ := by
    unfold nonce.NonceReader.limb_loop0
    refine index_loop _ (fun k (x : Words) => Chunks 61440 k (fun c t => Res t 61440 fun m =>
      2 ^ 32 * mainSlot i.val (fun b => Y (Fin.ofNat 8 (4 * c + b.val))) m) x.val.val o.val.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
    · rintro c it it' y hc e hy
      have hc' : c.val < 2 := by simpa using hc
      have hyl : y.val.val.length = 2 * 61440 := hy.1.trans lo
      have lv := hv.1
      have : size.val = 737280 := by omega
      simp only [nonce.NonceReader.limb_loop0.body, e, bind_tc_ok, main_eq, zz_mut]
      have : c.val * size.val ≤ 737280 := by rw [this]; omega
      step as ⟨i1, f1⟩
      step as ⟨i2, f2⟩
      have : i2.val * size.val ≤ 2 * 737280 := by rw [‹size.val = 737280›]; omega
      step as ⟨i3, f3⟩
      rw [‹size.val = 737280›] at f1 f3
      step with chunk_read (w := 737280) (j := c.val) as ⟨halves, hh⟩
      step as ⟨i5, f5⟩
      step as ⟨i6, f6⟩
      step as ⟨i8, f8⟩
      step with vec_chunk_mut (w := 61440) (j := c.val) as ⟨s, bk, hs', hbk⟩
      obtain ⟨m0, m1⟩ := hv.2 ⟨c.val, hc'⟩
      have a0 : chunk 61440 i.val halves.val = chunk 61440 i.val ((v.val.drop (2 * c.val * (6 * 61440))).take (6 * 61440)) :=
        chunk_congr fun k hk => by
          simp only [hh, chunk, List.getElem?_take, List.getElem?_drop]
          rw [if_pos (by omega), if_pos (by omega)]
          congr 1; omega
      have a1 : chunk 61440 (6 + i.val) halves.val =
          chunk 61440 i.val ((v.val.drop ((2 * c.val + 1) * (6 * 61440))).take (6 * 61440)) := by
        refine List.ext_getElem? fun k => ?_
        simp only [hh, chunk, List.getElem?_take, List.getElem?_drop]
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      step with phase_share_spec L hK i halves share s first _ _ _ hi (by rw [hh]; exact chunk_length (by omega))
        (a0 ▸ m0.res hi) (a1 ▸ m1.res hi) hs (by rw [hs']; exact chunk_length (by omega)) as ⟨s1, h1⟩
      refine ⟨_, rfl, hy.step (hbk s1 h1.1) (h1.congr fun m _ => ?_)⟩
      rw [mainSlot_phase hi hK.unit]
      congr 2
      funext b
      have : Fin.ofNat 8 (4 * c.val + b.val) = ⟨4 * c.val + b.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [this]
    · rintro it it' y e hy
      simp only [nonce.NonceReader.limb_loop0.body, e, bind_tc_ok]
      exact ⟨y, rfl, hy.1.trans lo, hy.2.1⟩
  step with l0 as ⟨ph, lp, hp⟩
  unfold nonce.NonceReader.limb_loop1
  refine index_loop _ (fun k (x : Slice U32) => Chunks 256 k (fun a t => Res (p := prime i.val) t 256 fun k =>
    ((nonceAt Y (256 * a + k)).val : ℕ)) x.val out.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · rintro a it it' y ha e hy
    have ha' : a.val < 77 := by simpa using ha
    have hyl : y.val.length = 19712 := hy.1.trans ho
    simp only [nonce.NonceReader.limb_loop1.body, nonce.NonceReader.impl.weights, e, bind_tc_ok, main_eq, count_eq, row_eq, zz_ref]
    unfold generator.POLYS plaintext.ROWS
    step as ⟨k, ek⟩
    step as ⟨j, ej⟩
    step with nonce_place_spec k j (by omega) (by omega) as ⟨np, n1, _, _⟩
    have ec : np.ciphertext.val = sourceOf a.val := by
      rw [n1, sourceOf, show a.val / 11 % 7 = k.val by omega]
      congr 2
      exact Fin.ext ej
    have bc : np.ciphertext.val < 2 := n1 ▸ (place_facts k.val (by omega) _).2.1
    step as ⟨i4, f4⟩
    step as ⟨i5, f5⟩
    step as ⟨i7, f7⟩
    step with vec_chunk_read (w := 61440) (j := np.ciphertext.val) as ⟨s, hs'⟩
    step as ⟨j2, g2⟩
    step as ⟨j3, g3⟩
    step as ⟨j4, g4⟩
    step as ⟨j6, g6⟩
    step as ⟨j7, g7⟩
    step as ⟨j8, g8⟩
    step as ⟨j9, g9⟩
    step with vec_chunk_read (w := 240) (j := i.val * 77 + a.val) as ⟨s1, h1⟩
    step as ⟨i8, f8⟩
    step as ⟨i9, f9⟩
    step as ⟨i10, f10⟩
    step with chunk_mut (w := 256) (j := a.val) as ⟨s2, bk, h2, hbk⟩
    have hd : Dual i.val (fun s => (s1.val[s]!.val : ℕ)) (weightAt a.val) := (hw i.val hi a.val ha').congr fun s hs => by
      rw [h1, chunk_get _ hs, Nat.mul_comm]
    have hF := hp _ bc
    rw [← hs', ec] at hF
    have call := read_out_spec hL s s1 s2
      (fun m => 2 ^ 32 * mainSlot i.val (fun b => Y (Fin.ofNat 8 (4 * sourceOf a.val + b.val))) m)
      (fun k => ∑ r ∈ range 240, (weightAt a.val r : ZMod (prime i.val)) *
        mainRow i.val (fun b => Y (Fin.ofNat 8 (4 * sourceOf a.val + b.val))) r k) hF
      (by rw [h1]; exact chunk_length (by omega)) (by rw [h2]; exact chunk_length (by omega))
      (dual_read hd fun b => Y (Fin.ofNat 8 (4 * sourceOf a.val + b.val)))
    step with call as ⟨s3, h3⟩
    exact ⟨_, rfl, hy.step (hbk s3 h3.1) (h3.congr fun k hk => (nonceAt_limb hi Y a.val k hk).symm)⟩
  · rintro it it' y e hy
    simp only [nonce.NonceReader.limb_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, hy.1.trans ho, fun m hm => ?_⟩
    have := (hy.2.1 (m / 256) (by simp; omega)).of_chunk (m % 256) (by omega)
    rwa [Nat.div_add_mod] at this

theorem IsReader.inv {n : nonce.NonceReader} (h : IsReader n) : ReaderInv n := by
  have := NonceReader.new_spec
  rwa [h, spec_ok] at this

@[step] theorem NonceReader.shares_spec (n : nonce.NonceReader) (v share : Slice U32) (first : Bool)
    (ct : Fin 8 → Graupel.Ciphertext) (σ : RQ) (hn : IsReader n) (hv : HoldsNonces v.val ct) (hs : Slots share.val σ) :
    nonce.NonceReader.shares n v share first ⦃ out =>
      Limbs (7 * 2816) out.val.val (nonceAt fun j => (ct j).2 * σ + if first then (ct j).1 else 0) ⦄ := by
  have hs := slots_iff.1 hs
  have ls := hs.1
  unfold nonce.NonceReader.shares nonce.NonceReader.shares_loop
  simp only [count_eq, limbs_eq, row_eq, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨o, eo⟩
  have lo : o.val.val.length = 6 * 19712 := by rewrite [eo, List.length_replicate, e2, e1]; rfl
  refine index_loop _ (fun k (x : Words) => Chunks 19712 k (fun i t => Res (p := prime i) t 19712 fun m =>
    ((nonceAt (fun j => (ct j).2 * σ + if first then (ct j).1 else 0) m).val : ℕ)) x.val.val o.val.val) _ _ _ _ (by simp) Chunks.zero ?_ ?_
  · rintro i it it' y hi e hy
    have hi' : i.val < 6 := by simpa using hi
    have hyl : y.val.val.length = 6 * 19712 := hy.1.trans lo
    simp only [nonce.NonceReader.shares_loop.body, e, bind_tc_ok, part_eq, count_eq, row_eq, zz_mut]
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨j5, f5⟩
    step with chunk_read (w := 15360) (j := i.val) as ⟨own, ho⟩
    step as ⟨j7, f7⟩
    step as ⟨j8, f8⟩
    step as ⟨j9, f9⟩
    step as ⟨j11, f11⟩
    step as ⟨j12, f12⟩
    step with vec_chunk_mut (w := 19712) (j := i.val) as ⟨s, bk, h2, hbk⟩
    have l1 : s.val.length = 19712 := by rw [h2]; exact chunk_length (by omega)
    step with limb_spec n hn.inv i v own s first ct σ hi' hv (ho ▸ hs.2 _ hi') l1 as ⟨s1, h1⟩
    exact ⟨_, rfl, hy.step (hbk s1 h1.1) h1⟩
  · rintro it it' y e hy
    simp only [nonce.NonceReader.shares_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, limbs_iff.2 ⟨hy.1.trans lo, hy.2.1⟩⟩

end Refine.GraupelFhe
