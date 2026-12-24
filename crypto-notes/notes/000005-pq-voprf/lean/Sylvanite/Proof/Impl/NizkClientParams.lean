import Sylvanite.Spec.Code.NizkClientParams
import Sylvanite.Proof.Impl.NizkClientDefs
import Sylvanite.Proof.Impl.NizkList
import Sylvanite.Proof.Impl.ExtMul
import Sylvanite.Proof.Impl.ZqMul
import Sylvanite.Proof.Math.Nizk.Client
import Sylvanite.Gen.Nizk
/-! `params_a` builds the parameters of the specification's client proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk

@[step] theorem log2_ceil_spec (n : Usize) (hn : n.val ≤ 2 ^ 20) :
    nizk.log2_ceil n ⦃ r => r.val = Nat.clog 2 n.val ⦄ := by
  unfold nizk.log2_ceil nizk.log2_ceil_loop
  have hc : Nat.clog 2 n.val ≤ 20 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
  apply loop.spec_decr_nat (fun b : Usize => 21 - b.val) (fun b => b.val ≤ Nat.clog 2 n.val)
  · intro b hb
    unfold nizk.log2_ceil_loop.body
    step with one_shl_spec b (by omega) as ⟨i, hi⟩
    split
    · have : b.val < Nat.clog 2 n.val := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by rw [← hi]; scalar_tac)
      step as ⟨b1, h1⟩
      omega
    · have : Nat.clog 2 n.val ≤ b.val := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [← hi]; scalar_tac)
      simp only [WP.spec_ok]; omega
  · simp

@[step] theorem root_spec {q : ℕ} {z : zq.Zq} (h : Zq.WF z q) (g : U64) (b : Usize) (hg : g.val < q)
    (hb : b.val < 63) :
    nizk.root z g b ⦃ r => r.val < q ∧ (r.val : ZMod q) = (g.val : ZMod q) ^ ((q - 1) / 2 ^ (b.val + 1)) ⦄ := by
  unfold nizk.root
  have := h.pos
  have := h.q_eq
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨r, h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, hi2, hi, hi1, h.q_eq, Nat.shiftRight_eq_div_pow]

theorem uadd (x y : Usize) (h : x.val + y.val < 2 ^ 31) : x + y ⦃ r => r.val = x.val + y.val ⦄ :=
  Usize.add_spec (by have := usize_max_ge; omega)

theorem push_small {α} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 100) :
    v.push x ⦃ r => r.val = v.val ++ [x] ⦄ := alloc.vec.Vec.push_spec v x (by have := usize_max_ge; omega)

theorem cast32 (x : Usize) (h : x.val < 2 ^ 31) :
    (lift (UScalar.cast .U32 x) : Result U32) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]; scalar_tac

/-- What `params_a` copies from the suite, read against `c`. -/
structure PaCfg (s : params.Suite) (p : nizk_a.ParamsA) {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K]
    (c : ClientCfg P K) : Prop where
  suite : p.decs.suite = s.id
  sys : p.decs.sys.val = 0x40
  e : p.e = s.e
  beta : p.beta = s.beta
  logN : p.decs.logn.val = c.logN
  μ : p.mu.val = c.μ
  k : p.k.val = c.k
  nr : p.m.val = c.nr
  l : p.decs.ell.val = c.l
  η : p.decs.eta.val = c.η
  g : p.decs.grind.val = c.g
  J₀ : p.p1.rows.val = c.J₀
  J₁ : p.p2.rows.val = c.J₁
  T₀ : p.p1.zsq.val = c.T₀
  T₁ : p.p2.zsq.val = c.T₁
  zb₀ : p.p1.zb.val = c.zb₀
  zb₁ : p.p2.zb.val = c.zb₁
  ψ : (p.decs.psi.val : ZMod P.q) = c.ψ

variable {s : params.Suite} {P : Params} {z : zq.Zq}

section
variable {e : ℕ} [NeZero e] {β : ZMod P.q} [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))]
  {c : ClientCfg P (Kx e β)}

theorem ClAgrees.bits (h : ClAgrees s c) (hz : Zq.WF z P.q) : z.bits.val = c.bits := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, -⟩ := h.num
  have a := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h1.trans_lt hz.bits_hi)
  have b := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (hz.bits_lo.trans_lt h2)
  omega

set_option maxHeartbeats 800000 in
theorem params_a_spec (h : ClAgrees s c) (hz : Zq.WF z P.q) :
    nizk.params_a s z ⦃ p => ParamsA.WF P.q p c.B ∧ PaShape p P ∧ PaCfg s p c ⦄ := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, ⟨c1, c2, c3, c4, c5, c6⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩,
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, g1, g2, -, -, g5⟩ := h.num
  have ok := h.ok
  have fits := c.fits
  have k0 := ok.blk₀
  have k1 := ok.blk₁
  obtain ⟨x, hx⟩ := ok.dvdN
  obtain ⟨A, hA⟩ : ∃ A, A = P.G * P.n * P.N := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = P.G * P.m * P.N := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = P.G * (P.e * P.m) * P.N := ⟨_, rfl⟩
  have hB : P.G * ((P.e + 1) * P.m) * P.N = M + X := by rw [hM, hX]; ring
  have hB' : P.G * (P.e + 1) * P.m * P.N = M + X := by rw [hM, hX]; ring
  have hW : Client.nW P * P.N = A + (M + X) := by rw [hA, hM, hX]; unfold Client.nW; ring
  have h0 : Client.n₀ P * P.N = 2 * A + 2 * (M + X) + X := by rw [hA, hM, hX]; unfold Client.n₀; ring
  have h1 : Client.n₁ P * P.N = M := by rw [hM]
  have hE : P.G * (P.n + P.m + P.e * P.m) * P.N = A + M + X := by rw [hA, hM, hX]; ring
  have g2' : 2 * A + 2 * (M + X) + X ≤ 2 ^ 17 := by rw [hA, hM, hX]; convert g2 using 1; ring
  have dA : 8 ∣ A := by rw [hA, hx]; exact ⟨P.G * P.n * x, by ring⟩
  have dM : 8 ∣ M := by rw [hM, hx]; exact ⟨P.G * P.m * x, by ring⟩
  have dX : 8 ∣ X := by rw [hX, hx]; exact ⟨P.G * (P.e * P.m) * x, by ring⟩
  have u1 : P.e * P.m ≤ 1 * 16 := Nat.mul_le_mul d5 d3
  have u2 : P.G * P.n ≤ 16 * 16 := Nat.mul_le_mul d4 d2
  have u3 : P.G * (P.e + 1) ≤ 16 * 2 := Nat.mul_le_mul d4 (by omega)
  have u4 : P.G * (P.e + 1) * P.m ≤ 16 * 2 * 16 := Nat.mul_le_mul u3 d3
  have u5 : P.G * P.m ≤ 16 * 16 := Nat.mul_le_mul d4 d3
  have u6 : P.G * (P.e * P.m) ≤ 16 * (1 * 16) := Nat.mul_le_mul d4 u1
  have u7 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) d3
  have um := usize_max_ge
  have q48 := hz.lt48
  have mu := ok.mu_pos
  have cols := ok.cols
  have lp := ok.l_pos
  have hq : ∀ y, y ≤ 2 ^ 17 → y * P.q < 2 ^ 65 := fun y hy =>
    calc y * P.q ≤ 2 ^ 17 * P.q := Nat.mul_le_mul_right _ hy
      _ < 2 ^ 65 := by omega
  have l1 : 2 ≤ Nat.clog 2 (c.k + c.l + 1) := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)
  have l2 : Nat.clog 2 (c.k + c.l + 1) + 2 ≤ c.logN := by
    obtain ⟨y, hy⟩ : ∃ y, c.logN = y + 2 := ⟨c.logN - 2, by
      by_contra hc
      have : 2 ^ c.logN ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩
    have : Nat.clog 2 (c.k + c.l + 1) ≤ y := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [hy, pow_add] at e2; omega)
    omega
  have l3 : c.k + c.l + 1 ≤ 2 ^ Nat.clog 2 (c.k + c.l + 1) := Nat.le_pow_clog (by norm_num) _
  have two : (2#usize : Usize).val = 2 := rfl
  have oneu : (1#usize : Usize).val = 1 := rfl
  unfold nizk.params_a nizk.seg
  step with uadd s.client.k s.client.ell (by omega) as ⟨i, hi⟩
  step with uadd i 1#usize (by omega) as ⟨dd, hd⟩
  step as ⟨i1, hi1⟩
  replace hi1 : i1.val = P.e := by omega
  step with Usize.mul_spec (x := i1) (y := s.m) (by rw [hi1, a3]; omega) as ⟨nx, hnx⟩
  rw [hi1, a3] at hnx
  step with Usize.mul_spec (x := s.cts) (y := s.n) (by rw [a4, a2]; omega) as ⟨i2, hi2⟩
  step with Usize.mul_spec (x := i2) (y := s.deg) (by rw [hi2, a4, a2, a1]; omega) as ⟨lr, hlr⟩
  rw [hi2, a4, a2, a1, ← hA] at hlr
  step with Usize.mul_spec (x := s.cts) (y := s.tau) (by rw [a4, a5]; omega) as ⟨i3, hi3⟩
  step with Usize.mul_spec (x := i3) (y := s.m) (by rw [hi3, a4, a5, a3]; omega) as ⟨i4, hi4⟩
  step with Usize.mul_spec (x := i4) (y := s.deg) (by rw [hi4, hi3, a4, a5, a3, a1]; omega) as ⟨lb, hlb⟩
  rw [hi4, hi3, a4, a5, a3, a1, hB'] at hlb
  step with Usize.mul_spec (x := s.cts) (y := s.m) (by rw [a4, a3]; omega) as ⟨i5, hi5⟩
  step with Usize.mul_spec (x := i5) (y := s.deg) (by rw [hi5, a4, a3, a1]; omega) as ⟨lw, hlw⟩
  rw [hi5, a4, a3, a1, ← hM] at hlw
  step with Usize.mul_spec (x := s.cts) (y := nx) (by rw [a4, hnx]; omega) as ⟨i6, hi6⟩
  step with Usize.mul_spec (x := i6) (y := s.deg) (by rw [hi6, a4, hnx, a1]; omega) as ⟨lx, hlx⟩
  rw [hi6, a4, hnx, a1, ← hX] at hlx
  step with uadd lr lb (by omega) as ⟨nw, hnw⟩
  step with push_small (alloc.vec.Vec.new _) _ (by simp []) as ⟨s11, t1⟩
  step with push_small s11 _ (by simp [t1]) as ⟨s12, t2⟩
  step with push_small s12 _ (by simp [t1, t2]) as ⟨s13, t3⟩
  step with push_small s13 _ (by simp [t1, t2, t3]) as ⟨s14, t4⟩
  step with uadd nw lr (by omega) as ⟨i7, hi7⟩
  step with uadd i7 lw (by omega) as ⟨i8, hi8⟩
  step with push_small s14 _ (by simp [t1, t2, t3, t4]) as ⟨s15, t5⟩
  step with push_small (alloc.vec.Vec.new _) _ (by simp) as ⟨s21, t6⟩
  step with root_spec hz s.prim s.client.log_d d7 (by omega) as ⟨i9, r1, r2⟩
  step with cast32 s.client.log_d (by omega) as ⟨i10, hi10⟩
  step with log2_ceil_spec dd (by omega) as ⟨i11, hi11⟩
  step with uadd s.client.rows s.e (by omega) as ⟨i12, hi12⟩
  step with Usize.mul_spec (x := 2#usize) (y := s.e) (by rw [two]; omega) as ⟨i13, hi13⟩
  replace hi13 : i13.val = 2 * s.e.val := hi13
  step with uadd s.client.rows i13 (by omega) as ⟨i14, hi14⟩
  step with cast32 s.client.mu (by omega) as ⟨i15, hi15⟩
  step with Ext.new_spec hz s.e s.beta (by omega) (by omega) d8 as ⟨ex, hex⟩
  step with uadd lr lw (by omega) as ⟨i16, hi16⟩
  step with uadd i16 lx (by omega) as ⟨i17, hi17⟩
  step with Usize.mul_spec (x := 2#usize) (y := lr) (by rw [two]; omega) as ⟨i18, hi18⟩
  replace hi18 : i18.val = 2 * lr.val := hi18
  step with Usize.mul_spec (x := 2#usize) (y := lb) (by rw [two]; omega) as ⟨i19, hi19⟩
  replace hi19 : i19.val = 2 * lb.val := hi19
  step with uadd i18 i19 (by omega) as ⟨i20, hi20⟩
  step with uadd i20 lx (by omega) as ⟨i21, hi21⟩
  step with cast32 s.zb1 (by omega) as ⟨i22, hi22⟩
  step with cast32 s.zb2 (by omega) as ⟨i23, hi23⟩
  step with Usize.mul_spec (x := s.tau) (y := s.m) (by rw [a5, a3]; omega) as ⟨i24, hi24⟩
  rw [a5, a3] at hi24
  replace hi10 : i10.val = c.logN := hi10.trans b1
  replace hi15 : i15.val = c.μ := hi15.trans b2
  replace hi22 : i22.val = c.zb₀ := hi22.trans c5
  replace hi23 : i23.val = c.zb₁ := hi23.trans c6
  replace hd : dd.val = c.k + c.l + 1 := by omega
  rw [hd] at hi11
  have sy : tags.SYS_CLIENT.val = 0x40 := by unfold tags.SYS_CLIENT; rfl
  have hψ : (i9.val : ZMod P.q) = c.ψ := by rw [r2, h.psi, b1]
  have t15 : s15.val = [⟨0#usize, lr, 1#u64⟩, ⟨nw, lr, 1#u64⟩, ⟨lr, lb, 1#u64⟩, ⟨lr, lb, s.weight⟩, ⟨i8, lx, 1#u64⟩] := by
    rw [t5, t4, t3, t2, t1]; rfl
  have t21 : s21.val = [⟨i7, lw, 1#u64⟩] := by rw [t6]; rfl
  have c21 : i21.val = Client.n₀ P * P.N := by omega
  have one : (1#u64 : U64).val = 1 := rfl
  have zero : (0#usize : Usize).val = 0 := rfl
  have q1 : 1 < P.q := P.primeq.out.one_lt
  have kΓ := ok.blkΓ
  have kγ := ok.blkγ
  have kr := ok.blkr
  have kp := ok.blkp
  have cube := ok.cube
  have n14 : i14.val = c.nr + c.e + c.e := by omega
  refine ⟨⟨⟨?_, r1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, d8, hex,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨a1, ?_, ?_⟩, d5, a4, a2, a3, hi24, hnx, ?_, ?_, c21, ?_, ?_, ?_⟩,
    ⟨rfl, sy, rfl, rfl, hi10, hi15, b3, b4, b5, b6, b7, c1, c2, c3, c4, hi22, hi23, hψ⟩⟩ <;> dsimp only
  · omega
  · rw [hψ, hi10]; exact ok.root
  · omega
  · omega
  · rw [hi11]; omega
  · omega
  · omega
  · omega
  · rw [b6, n14, b5]; exact ⟨kΓ, kp, g5⟩
  · rw [c1]; exact ⟨f1, f3⟩
  · exact ⟨by omega, by omega, hq _ (by omega)⟩
  · rw [hi22]; omega
  · rw [c1, c21]; exact k0
  · rw [c2]; exact ⟨f2, f4⟩
  · exact ⟨by omega, by omega, hq _ (by omega)⟩
  · rw [hi23]; omega
  · rw [c2, hlw, ← h1]; exact k1
  · rw [t15]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by dsimp only; omega, by first | exact q1 | exact a6 ▸ d6⟩
  · rw [t15]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rw [t21]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g rfl; exact ⟨by dsimp only; omega, q1⟩
  · rw [t21]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · omega
  · omega
  · omega
  · omega
  · rw [hi15, b4, b3]; exact ⟨cube, cols⟩
  · rw [b4, b3]; omega
  · omega
  · rw [b8, c1, c2]; exact ⟨kγ, kr⟩
  · omega
  · rw [hnx, hi24, a3]
    obtain h | h : P.e = 0 ∨ P.e = 1 := by omega
    · rw [h]; omega
    · rw [h]; omega
  · omega
  · omega
  · omega
  · rw [t15, ← hA, ← hM, ← hX, hB]
    simp only [List.map_cons, List.map_nil, hlr, hlb, hlx, a6, one, zero, hi8, hi7, hlw]
  · rw [t21, ← hA, ← hM]
    simp only [List.map_cons, List.map_nil, hlr, one, hi7, hlw]

theorem params_a_of_eq (h : ClAgrees s c) (hz : Zq.WF z P.q) {p} (hp : nizk.params_a s z = .ok p) :
    ParamsA.WF P.q p c.B ∧ PaShape p P ∧ PaCfg s p c := by
  have := params_a_spec h hz
  rwa [hp, WP.spec_ok] at this

theorem ClAgrees.field_eq (h : ClAgrees s c) {p} (hp : PaCfg s p c) :
    e = p.e.val ∧ β = (p.beta.val : ZMod P.q) :=
  ⟨by rw [hp.e, ← h.e_eq]; exact h.num.2.1.2.2.2.2.2.2.2.symm, by rw [hp.beta, h.beta]⟩
end

/-- Under `ClAgrees` and `PaCfg`, `c` is the configuration `cfgOf p P c.bits c.B fits` for some `fits`. -/
theorem ClAgrees.cfg_eq {p : nizk_a.ParamsA} [NeZero p.e.val]
    [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod P.q)))]
    {c : ClientCfg P (Kx p.e.val (p.beta.val : ZMod P.q))} (h : ClAgrees s c) (hp : PaCfg s p c) :
    ∃ fits, c = cfgOf p P c.bits c.B fits := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hp
  have he := h.e_eq
  have hb := h.basis
  clear h
  obtain ⟨logN, μ, k, nr, l, η, g, e, J₀, J₁, T₀, T₁, zb₀, zb₁, bits, B, basis, ψ, fits⟩ := c
  dsimp only at *
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 he
  cases hb
  exact ⟨fits, rfl⟩

end Sylvanite.Impl
