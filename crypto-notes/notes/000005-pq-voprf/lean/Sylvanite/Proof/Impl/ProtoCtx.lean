import Meta.Num
import Sylvanite.Proof.Impl.ProtoLinalg
/-! The methods of Ctx. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem embed_spec {r : ring.Ring} {logn : ℕ} {ψ : ZMod P.q} (h : Ring.WF r P.q P.N logn ψ)
    (s : Usize) (a : Slice I64) (hs : s.val = P.s) (hl : a.length = P.d) :
    params_ctx.embed r s a ⦃ o => Vals h o.val fun _ : Fin 1 => P.red (P.incl (zpoly P.d a.val)) ⦄ :=
  by
  have s0 : 0 < P.s := Neg.s_pos P.hN
  have hn := h.n_eq
  unfold params_ctx.embed
  step as ⟨z, z1, z2⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have zl : z.slice.length = P.s * P.d := by rw [← P.hN, ← hn]; exact z2
  have := pscatter_spec a 0#usize s z.slice (by omega) fun c hc => by
    rw [zl, hs]; simpa using Nat.mul_lt_mul_of_pos_left (hl ▸ hc) s0
  step with this as ⟨o, c1, c2, c3⟩
  simp only [zero_add, hs, hl] at c2 c3
  apply to_ntt_spec h _ (v := fun _ : Fin 1 => P.incl (zpoly P.d a.val))
  rw [deref_val]
  refine ⟨by rw [one_mul, P.hN, ← zl]; exact c1, fun i => Neg.ext_slot P.hN fun j => ?_⟩
  rw [Params.incl, Neg.slot_incl]
  ext u
  rw [Neg.coeff_slot, Neg.coeff_ofCoeff, Fin.val_eq_zero i, zero_mul, zero_add]
  show gi o.val (j + P.s * u) = _
  split_ifs with e
  · rw [e, zero_add, c2 u u.2, coeff_zpoly]
  · rw [c3 _ fun c _ e' => e (by
      have := congrArg (· % P.s) e'
      simpa [Nat.mod_eq_of_lt j.2] using this)]
    show gi z.val _ = _
    rw [z1, gi_replicate]; simp

theorem Ctx.WF.s_le (_ : Ctx.WF cx C) : P.s ≤ P.N := by
  rw [P.hN]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))

theorem len_n_spec (h : Ctx.WF cx C) : cx.len_n ⦃ r => r.val = P.n * P.N ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.num.small
  have := Nat.mul_le_mul h2 h1
  unfold params_ctx.Ctx.len_n
  have e1 := h.num.n
  have e2 := h.num.deg
  have : cx.s.n.val * cx.s.deg.val ≤ Usize.max := by rw [e1, e2]; scalar_tac
  step as ⟨r, hr⟩
  rw [hr, e1, e2]
theorem len_m_spec (h : Ctx.WF cx C) : cx.len_m ⦃ r => r.val = P.m * P.N ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.num.small
  have := Nat.mul_le_mul h3 h1
  unfold params_ctx.Ctx.len_m
  have e1 := h.num.m
  have e2 := h.num.deg
  have : cx.s.m.val * cx.s.deg.val ≤ Usize.max := by rw [e1, e2]; scalar_tac
  step as ⟨r, hr⟩
  rw [hr, e1, e2]
theorem len_beta_spec (h : Ctx.WF cx C) : cx.len_beta ⦃ r => r.val = (P.e + 1) * P.m * P.N ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.num.small
  have b1 := Nat.mul_le_mul (Nat.succ_le_succ h5) h3
  have b2 := Nat.mul_le_mul b1 h1
  simp only [Nat.succ_eq_add_one] at b1 b2
  unfold params_ctx.Ctx.len_beta
  have : cx.s.tau.val * cx.s.m.val ≤ Usize.max := by rw [h.num.tau, h.num.m]; scalar_tac
  step as ⟨i, hi⟩
  rw [h.num.tau, h.num.m] at hi
  have : i.val * cx.s.deg.val ≤ Usize.max := by rw [hi, h.num.deg]; scalar_tac
  step as ⟨r, hr⟩
  rw [hr, hi, h.num.deg]
theorem slots_per_ct_spec (h : Ctx.WF cx C) : cx.slots_per_ct ⦃ r => r.val = P.m * P.s ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.num.small
  have := Nat.mul_le_mul h3 (h.s_le.trans h1)
  unfold params_ctx.Ctx.slots_per_ct
  have e1 := h.num.m
  have e2 := h.num.s'
  have : cx.s.m.val * cx.s.s.val ≤ Usize.max := by rw [e1, e2]; scalar_tac
  step as ⟨r, hr⟩
  rw [hr, e1, e2]
theorem a_entries_spec (h : Ctx.WF cx C) : cx.a_entries ⦃ r => r.val = P.n * P.n ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.num.small
  have := Nat.mul_le_mul h2 h2
  unfold params_ctx.Ctx.a_entries
  have e1 := h.num.n
  have e2 := h.num.n
  have : cx.s.n.val * cx.s.n.val ≤ Usize.max := by rw [e1]; scalar_tac
  step as ⟨r, hr⟩
  rw [hr, e1]
theorem chunks_spec (h : Ctx.WF cx C) : cx.chunks ⦃ r => r.val = P.nGrp ⦄ := by
  obtain ⟨-, -, -, -, -, h6, -, h8, -⟩ := h.num.small
  have e1 := h.num.slots
  have e2 := h.num.nMain
  have e3 := h.num.fold
  have := P.hf
  unfold params_ctx.Ctx.chunks
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨r, hr⟩
  rw [hr, h.num.nGrp, e3]; congr 1; omega

theorem chi_spec (h : Ctx.WF cx C) {a} {x : P.F} (ha : Fp.Rep P.p a x) :
    cx.chi a ⦃ r => Fp.Rep P.p r (P.chi x) ⦄ := by
  unfold params_ctx.Ctx.chi
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (pow_pub_spec h.fc ha _)
  intro r hr
  rwa [Array.val_to_slice, h.g, h.num.g] at hr

theorem slotPos_div (j : P.Slot) :
    j.val / P.s = (P.slotPos j).1.1.val * P.m + (P.slotPos j).1.2.val := by
  simp [Params.slotPos, Fin.divNat, Fin.modNat, Nat.div_add_mod']

theorem slotPos_mod (j : P.Slot) : j.val % P.s = (P.slotPos j).2.val := by
  simp [Params.slotPos, Fin.modNat]

theorem ctx_slots_spec (h : Ctx.WF cx C) (a : Slice I64) {v : Fin P.G → Fin P.m → P.Rz}
    (ha : ICoefs2 P.N a.val v) (hb : ∀ x ∈ a.val, |x.val| < 2 ^ 47) :
    cx.slots a ⦃ r => Fps P.p r.val (P.slots v) ⦄ := by
  have d0 : 0 < P.d := Nat.pos_of_ne_zero (NeZero.ne _)
  have s0 : 0 < P.s := Neg.s_pos P.hN
  have hM := a.property
  have hl := ha.len
  have e1 := h.num.d
  have e2 := h.num.s'
  have e3 := h.num.deg
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := h.num.small
  unfold params_ctx.Ctx.slots
  step as ⟨n, hn⟩
  have en : n.val = P.nMain + P.nChk := by
    rw [hn, e1, ← P.hslots]; simp only [Slice.len_val, Slice.length, hl]
    rw [P.hN, ← mul_assoc, Nat.mul_div_cancel _ d0, mul_assoc]
  unfold params_ctx.Ctx.slots_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec (fp.Fp num(limbs)#usize) × Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val.length = p.2.val ∧
      ∀ (j : P.Slot) (hj : j.val < p.1.val.length), Fp.Rep P.p p.1.val[j.val] (P.slots v j))
  · rintro ⟨o, j⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold params_ctx.Ctx.slots_loop.body
    split
    · have hj : j.val < P.nMain + P.nChk := by scalar_tac
      obtain ⟨J, hJ⟩ : ∃ J : P.Slot, J.val = j.val := ⟨⟨_, hj⟩, rfl⟩
      have q1 := slotPos_div J
      have q2 := slotPos_mod J
      have b1 : j.val / P.s < P.G * P.m := by
        rw [← hJ, q1]; exact idx_lt _ _
      have b2 := blk_le (N := P.N) b1
      have b3 := (P.slotPos J).2.2
      have b4 := h.s_le
      rw [hJ] at q1 q2
      have := slot_base_spec cx.s.deg cx.s.s j (by omega) (by rw [e2, e3]; omega)
      step with this as ⟨off, ho⟩
      rw [e2, e3, q2] at ho
      have := pi_slot_spec h.fc h.sl a (j.val / P.s * P.N) (P.slotPos J).2 off cx.s.s ho e2
        (by omega) fun t ht => by
          have : j.val / P.s * P.N + t < a.val.length := by omega
          rw [← gi_get _ this]; exact hb _ (List.getElem_mem _)
      step with this as ⟨f, hf⟩
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by simp [ho1, a2, hj1], fun u hu => ?_, by omega⟩
      simp only [ho1, List.length_append, List.length_singleton] at hu
      simp only [ho1]
      by_cases c : u.val < o.val.length
      · rw [List.getElem_append_left c]; exact a3 u c
      · obtain rfl : u = J := Fin.ext (by omega)
        rw [List.getElem_append_right (by omega), List.getElem_singleton, Params.slots, ← ha.eq, ← q1]
        exact hf
    · have e : j.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, a3⟩
  · exact ⟨by simp, by simp, fun i hi => by simp at hi⟩

theorem ctx_fold_spec (h : Ctx.WF cx C) (z : Slice _) (u : Usize) {f : P.Slot → P.F}
    (hz : Fps P.p z.val f) (γ : Fin P.nGrp) (hu : u.val = γ) :
    cx.fold z u ⦃ r => Fp.Rep P.p r (P.fold (fun j => f (P.chk j)) γ) ⦄ := by
  obtain ⟨-, -, -, -, -, h6, -, h8, -⟩ := h.num.small
  have e1 := h.num.slots
  have e2 := h.num.nMain
  have e3 := h.num.fold
  have f0 := P.hf
  have hl := hz.len
  have g1 : γ.val * P.f < P.nChk := by
    have := γ.2.trans_eq h.num.nGrp
    have := (Nat.le_div_iff_mul_le f0).1 (Nat.succ_le_of_lt this)
    rw [Nat.succ_mul] at this
    omega
  unfold params_ctx.Ctx.fold
  have : u.val * cx.s.fold.val ≤ Usize.max := by rw [hu, e3]; scalar_tac
  step as ⟨i, hi⟩
  rw [hu, e3] at hi
  step as ⟨lo, hlo⟩
  step as ⟨en, hen⟩
  obtain ⟨hi', k1, k2⟩ : ∃ hi' : Usize, (if en < cx.s.slots then Result.ok en else .ok cx.s.slots) =
      .ok hi' ∧ hi'.val = min (lo.val + P.f) (P.nMain + P.nChk) := by
    split
    · exact ⟨_, rfl, by scalar_tac⟩
    · exact ⟨_, rfl, by scalar_tac⟩
  rw [k1, bind_tc_ok]
  have : lo.val ≤ hi'.val ∧ hi'.val ≤ z.length := by scalar_tac
  step as ⟨s, s1, s2⟩
  let F : ℕ → P.F := fun j => if hj : j < P.nChk then f (P.chk ⟨j, hj⟩) else 1
  have := fold_spec h.fc s (fun t => F (γ * P.f + t)) fun t ht => by
    have ht' : t < s.length := ht
    have b : γ * P.f + t < P.nChk := by omega
    have := hz.rep (P.chk ⟨_, b⟩) (by simp; omega)
    simp only [F, dif_pos b]
    convert this using 1
    simp only [s1, List.slice, List.getElem_take, List.getElem_drop, Fin.val_natAdd]
    congr 1; omega
  apply WP.spec_mono this
  intro r hr
  convert hr using 1
  rw [Params.fold, show s.val.length = _ from s2]
  symm
  refine Finset.prod_bij (fun t ht => ⟨γ * P.f + t, by simp at ht; omega⟩) (fun t ht => ?_)
    (fun a _ b _ e => by simpa using e) (fun j hj => ?_) fun t ht => ?_
  · have : t < P.f := by simp at ht; omega
    simp [mul_comm γ.val, Nat.mul_add_div f0, Nat.div_eq_of_lt this]
  · have e : j.val / P.f = γ := by simpa using hj
    have := Nat.div_add_mod' j.val P.f
    have := Nat.mod_lt j.val f0
    have := j.2
    rw [e] at *
    exact ⟨j % P.f, by simp; omega, Fin.ext (by simp; omega)⟩
  · have : t < P.f := by simp at ht; omega
    have b : γ * P.f + t < P.nChk := by simp at ht; omega
    simp only [F, dif_pos b]
    rw [Nat.mul_add_mod_of_lt this]

end Sylvanite.Impl
