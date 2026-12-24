import Sylvanite.Proof.Impl.ProtoCtx
import Sylvanite.Proof.Impl.Compress
/-! client.rs: encryption. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Blind
open Params

theorem list_eq_blocks {α : Type} [Inhabited α] {k N : ℕ} {l : List α} (hl : l.length = k * N) :
    l = (List.finRange k).flatMap fun a => List.ofFn fun i : Fin N => l[a.val * N + i.val]! := by
  have e : l = List.ofFn fun u : Fin (k * N) => l[u.val]! := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [h1]
  conv_lhs => rw [e, List.ofFn_mul]
  rw [List.flatMap_def, ← List.ofFn_eq_map]

theorem compress_blocks {P : Params} {k : ℕ} {l : List U64} {v : Fin k → P.Rq} (D : ℕ)
    (h : Coefs P.q P.N l v) : (nats l).map (Sylvanite.compress P.q D) =
      (List.finRange k).flatMap fun a => List.ofFn fun i => (P.compressR D (v a) i).val := by
  conv_lhs => rw [list_eq_blocks h.len]
  simp only [nats, List.map_flatMap, List.map_ofFn]
  congr 1; funext a; congr 1; funext i
  have b := h.red _ (h.len ▸ idx_lt a i)
  simp only [Function.comp, compressR, Params.compress, h.coeff, vw, ZMod.val_natCast,
    Nat.mod_eq_of_lt b, Sylvanite.compress]

theorem cols_mulVec {P : Params} {ι : Type} (M : Matrix ι P.Col P.Rq) (β : P.Col → P.Rq) :
    Matrix.mulVec (cols M) (fun j => β (finProdFinEquiv.symm j)) = M *ᵥ β := by
  funext i
  exact Equiv.sum_comp finProdFinEquiv.symm fun c => M i c * β c

theorem umax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem mul_ok (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    a * b ⦃ r => r.val = a.val * b.val ⦄ := by step*

theorem deref_mut_ok {α : Type} (v : alloc.vec.Vec α) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := by
  simp only [lift, alloc.vec.Vec.deref_mut, WP.spec_ok]
  exact ⟨rfl, fun _ => rfl⟩

theorem pcast32 (x : Usize) (h : x.val ≤ 32) : lift (UScalar.cast .U32 x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

structure KeyMats (h : Ctx.WF cx C) (key : keygen.Key) (K : P.FullKey) : Prop where
  a : MatVals h.rg key.a.val K.A
  b : MatVals h.rg key.body.b.val K.B
  u : MatVals h.rg key.body.u.val (cols K.U)
  v : MatVals h.rg key.body.v.val (cols K.V)

theorem encrypt_u_spec (h : Ctx.WF cx C) {key K} (hk : KeyMats h key K) (r beta : Slice U64) (e : Slice I64)
    {rq : Fin P.n → P.Rq} {β : P.Col → P.Rq} {ez : Fin P.n → P.Rz}
    (hr : Vals h.rg r.val rq) (hb : Vals h.rg beta.val fun j => β (finProdFinEquiv.symm j))
    (he : ICoefs P.N e.val ez) :
    client.encrypt_u cx key r beta e ⦃ o => nats o.val = (List.finRange P.n).flatMap fun a =>
      List.ofFn fun i => (P.compressR P.du
        ((K.Aᵀ *ᵥ rq + K.U *ᵥ β + P.red ∘ ez) a) i).val ⦄ := by
  have A := h.num
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := A.small
  have m1 := Nat.mul_le_mul a2 a1; have m2 := Nat.mul_le_mul a3 a1
  have m3 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (Nat.succ_le_succ a5) a3
  have := umax; have := A.tau; have := A.m; have := A.du; have := A.comp
  have hz := h.rg.zq
  unfold client.encrypt_u
  have b1 : P.n * P.N ≤ Usize.max := by omega
  step with matvec_t_spec' h.rg _ _ _ _ A.n A.n (deref_val _ ▸ hk.a) hr (by omega) b1 as ⟨x, hx⟩
  step with deref_mut_ok as ⟨s1, k1, e1, f1⟩
  step as ⟨i, hi⟩
  have hi' : i.val = (P.e + 1) * P.m := by rw [hi, A.tau, A.m]
  step with matvec_spec' h.rg _ _ _ _ A.n hi' (deref_val _ ▸ hk.u) hb (by omega) b1 as ⟨v, hv⟩
  rw [cols_mulVec] at hv
  rw [← e1] at hx; rw [← deref_val] at hv
  step with vadd_spec hz _ _ (by simp [hx.len, hv.len]) hx.red hv.red as ⟨s4, p1, p2, p3⟩
  have h4 := hx.add hv p1 p2 p3
  step with deref_mut_ok as ⟨s5, k2, e2, f2⟩
  rw [← f1, ← e2] at h4
  step with intt_vec_spec h.rg _ h4 as ⟨s6, h6⟩
  step with deref_mut_ok as ⟨s7, k3, e3, f3⟩
  rw [← f2, ← e3] at h6
  step with vfrom_i64_spec hz as ⟨v1, q1, q2, q3⟩
  have h8 := he.cast q1 q2 q3
  rw [← deref_val] at h8
  step with vadd_spec hz _ _ (by simp [h6.len, h8.len]) h6.red h8.red as ⟨s9, t1, t2, t3⟩
  have h9 := h6.add h8 t1 t2 t3
  rw [← f3, ← deref_val] at h9
  step with pcast32 as ⟨d, hd⟩
  step with Pack.compress_vec_spec hz _ _ h9.red as ⟨o, ho⟩
  rw [ho, hd, A.du]
  exact compress_blocks _ h9

theorem encrypt_v_spec (h : Ctx.WF cx C) {key K} (hk : KeyMats h key K) (r beta : Slice U64) (w : Slice I64)
    {rq : Fin P.n → P.Rq} {β : P.Col → P.Rq} {wz : Fin P.m → P.Rz}
    (hr : Vals h.rg r.val rq) (hb : Vals h.rg beta.val fun j => β (finProdFinEquiv.symm j))
    (hw : ICoefs P.N w.val wz) :
    client.encrypt_v cx key r beta w ⦃ o => nats o.val = (List.finRange P.m).flatMap fun a =>
      List.ofFn fun i => (P.compressR P.dv
        ((K.Bᵀ *ᵥ rq + K.V *ᵥ β + P.tinv • (P.red ∘ wz)) a) i).val ⦄ := by
  have A := h.num
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := A.small
  have m1 := Nat.mul_le_mul a2 a1; have m2 := Nat.mul_le_mul a3 a1
  have m3 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (Nat.succ_le_succ a5) a3
  have := umax; have := A.tau; have := A.m; have := A.dv; have := A.comp
  have hz := h.rg.zq
  unfold client.encrypt_v
  have b1 : P.m * P.N ≤ Usize.max := by omega
  step with matvec_t_spec' h.rg _ _ _ _ A.n A.m (deref_val _ ▸ hk.b) hr (by omega) b1 as ⟨x, hx⟩
  step with deref_mut_ok as ⟨s1, k1, e1, f1⟩
  step as ⟨i, hi⟩
  have hi' : i.val = (P.e + 1) * P.m := by rw [hi, A.tau, A.m]
  step with matvec_spec' h.rg _ _ _ _ A.m hi' (deref_val _ ▸ hk.v) hb (by omega) b1 as ⟨v, hv⟩
  rw [cols_mulVec] at hv
  rw [← e1] at hx; rw [← deref_val] at hv
  step with vadd_spec hz _ _ (by simp [hx.len, hv.len]) hx.red hv.red as ⟨s4, p1, p2, p3⟩
  have h4 := hx.add hv p1 p2 p3
  step with deref_mut_ok as ⟨s5, k2, e2, f2⟩
  rw [← f1, ← e2] at h4
  step with to_ntt_spec h.rg _ hw as ⟨v1, h1⟩
  step with scale_spec h.rg _ _ (deref_val _ ▸ h.tinv) (deref_val _ ▸ h1) as ⟨v2, h2⟩
  rw [← deref_val] at h2
  step with vadd_spec hz _ _ (by simp [h4.len, h2.len]) h4.red h2.red as ⟨s9, t1, t2, t3⟩
  have h9 := h4.add h2 t1 t2 t3
  step with deref_mut_ok as ⟨s10, k3, e3, f3⟩
  rw [← f2, ← e3] at h9
  step with intt_vec_spec h.rg _ h9 as ⟨s11, h11⟩
  rw [← f3, ← deref_val] at h11
  step with pcast32 as ⟨d, hd⟩
  step with Pack.compress_vec_spec hz _ _ h11.red as ⟨o, ho⟩
  rw [ho, hd, A.dv]
  exact compress_blocks _ h11

theorem flat3_succ {α : Type} {a b c : ℕ} (f : Fin a → Fin b → Fin c → α) (g : ℕ) (hg : g < a) :
    ((List.finRange a).take (g + 1)).flatMap (fun i => (List.finRange b).flatMap fun j => List.ofFn (f i j)) =
    ((List.finRange a).take g).flatMap (fun i => (List.finRange b).flatMap fun j => List.ofFn (f i j)) ++
      (List.finRange b).flatMap fun j => List.ofFn (f ⟨g, hg⟩ j) := by
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem (by simpa)]
  simp

theorem length_blocks {α : Type} {b c : ℕ} (f : Fin b → Fin c → α) :
    ((List.finRange b).flatMap fun j => List.ofFn (f j)).length = b * c := by
  simp [List.length_flatMap]

theorem encrypt_spec (h : Ctx.WF cx C) {key K} (hk : KeyMats h key K) (r beta : Slice U64)
    (e w : Slice I64) {rz ez : Fin P.G → Fin P.n → P.Rz} {β : Fin P.G → P.Col → P.Rz}
    {wz : Fin P.G → Fin P.m → P.Rz} (hr : MatVals h.rg r.val fun γ a => P.red (rz γ a))
    (hb : MatVals h.rg beta.val (cols fun γ c => P.red (β γ c))) (he : ICoefs2 P.N e.val ez)
    (hw : ICoefs2 P.N w.val wz) :
    client.encrypt cx key r beta e w ⦃ cu cv =>
      nats cu.val = flat3 (fun γ a i => ((Params.encrypt K rz ez β wz).cu γ a i).val) ∧
      nats cv.val = flat3 fun γ a i => ((Params.encrypt K rz ez β wz).cv γ a i).val ⦄ := by
  have A := h.num
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := A.small
  have m1 := Nat.mul_le_mul a2 a1; have m2 := Nat.mul_le_mul a3 a1
  have m3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ a5) a3) a1
  have := umax; have hG := A.cts
  unfold client.encrypt
  step with len_n_spec h as ⟨ln, hln⟩
  step with len_m_spec h as ⟨lm, hlm⟩
  step with len_beta_spec h as ⟨lb, hlb⟩
  unfold client.encrypt_loop
  set ct := Params.encrypt K rz ez β wz with hct
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec U64 × alloc.vec.Vec U64 × Usize) => P.G - p.2.2.val)
    (fun p => p.2.2.val ≤ P.G ∧ p.1.val.length = p.2.2.val * ln.val ∧
      p.2.1.val.length = p.2.2.val * lm.val ∧
      nats p.1.val = ((List.finRange P.G).take p.2.2.val).flatMap
        (fun γ => (List.finRange P.n).flatMap fun a => List.ofFn fun i => (ct.cu γ a i).val) ∧
      nats p.2.1.val = ((List.finRange P.G).take p.2.2.val).flatMap
        (fun γ => (List.finRange P.m).flatMap fun a => List.ofFn fun i => (ct.cv γ a i).val))
  · rintro ⟨cu, cv, g⟩ ⟨h1, l1, l2, h2, h3⟩
    dsimp only at h1 l1 l2 h2 h3 ⊢
    unfold client.encrypt_loop.body
    split
    · have hg : g.val < P.G := by scalar_tac
      have g1 : g.val + 1 ≤ 16 := by omega
      have n1 := Nat.mul_le_mul g1 m1; have n2 := Nat.mul_le_mul g1 m2; have n3 := Nat.mul_le_mul g1 m3
      have k1 := Nat.mul_le_mul_right (P.n * P.N) (Nat.succ_le_of_lt hg)
      have k2 := Nat.mul_le_mul_right (P.m * P.N) (Nat.succ_le_of_lt hg)
      have k3 := Nat.mul_le_mul_right ((P.e + 1) * P.m * P.N) (Nat.succ_le_of_lt hg)
      have lr := hr.len; have lbt := hb.len; have le := he.len; have lw := hw.len
      have Rr := hr.row ⟨g.val, hg⟩; have Rb := hb.row ⟨g.val, hg⟩
      have Re := he.row ⟨g.val, hg⟩; have Rw := hw.row ⟨g.val, hg⟩
      rw [mul_assoc] at lr lbt le lw
      dsimp only at Rr Rb Re Rw
      simp only [Nat.succ_eq_add_one] at k1 k2 k3 n3
      rw [← hln] at Rr Re k1 n1 lr le; rw [← hlm] at Rw k2 n2 lw; rw [← hlb] at Rb k3 n3 lbt
      have s1 := add_one_mul g.val ln.val; have s2 := add_one_mul g.val lm.val
      have s3 := add_one_mul g.val lb.val
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with mul_ok i1 ln (by rw [hi1]; omega) as ⟨i2, hi2⟩
      rw [hi1] at hi2
      step as ⟨rr, hrr, _⟩
      step as ⟨i3, hi3⟩
      step with mul_ok i1 lb (by rw [hi1]; omega) as ⟨i4, hi4⟩
      rw [hi1] at hi4
      step as ⟨bb, hbb, _⟩
      step with mul_ok i1 ln (by rw [hi1]; omega) as ⟨i5, hi5⟩
      rw [hi1] at hi5
      step as ⟨s, hs, _⟩
      rw [← hi, ← hi2, ← hrr] at Rr; rw [← hi3, ← hi4, ← hbb] at Rb; rw [← hi, ← hi5, ← hs] at Re
      step with encrypt_u_spec h hk _ _ _ (β := P.red ∘ β ⟨g.val, hg⟩) Rr Rb Re as ⟨v, hv⟩
      have lv : v.val.length = ln.val := by
        have := congrArg List.length hv; rwa [length_blocks, List.length_map, ← hln] at this
      step with extend_spec as ⟨cu1, hcu1⟩
      step as ⟨i6, hi6⟩
      step with mul_ok i1 lm (by rw [hi1]; omega) as ⟨i7, hi7⟩
      rw [hi1] at hi7
      step as ⟨s2, hs2, _⟩
      rw [← hi6, ← hi7, ← hs2] at Rw
      step with encrypt_v_spec h hk _ _ _ (β := P.red ∘ β ⟨g.val, hg⟩) Rr Rb Rw as ⟨v1, hv1⟩
      have lv1 : v1.val.length = lm.val := by
        have := congrArg List.length hv1; rwa [length_blocks, List.length_map, ← hlm] at this
      step with extend_spec as ⟨cv1, hcv1⟩
      rw [hcu1, hcv1, hi1]
      refine ⟨by omega, by simp; omega, by simp; omega, ?_, ?_, by omega⟩
      · rw [flat3_succ _ _ hg, ← h2, nats, List.map_append]; congr 1
      · rw [flat3_succ _ _ hg, ← h3, nats, List.map_append]; congr 1
    · have : g.val = P.G := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, List.take_of_length_le (by simp)] at h2 h3
      exact ⟨h2, h3⟩
  · simp [nats]

end Sylvanite.Impl.Blind
