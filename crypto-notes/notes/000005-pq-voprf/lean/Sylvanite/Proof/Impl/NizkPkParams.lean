import Sylvanite.Spec.Code.NizkPkParams
import Sylvanite.Proof.Impl.NizkPkDefs
import Sylvanite.Proof.Impl.NizkPkTables
import Sylvanite.Proof.Math.Nizk.Key
/-! `params_pk` builds the parameters of the key proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params}

theorem GroupAgrees.rep {g : params.Group} {G : Grp} {first count : ℕ} (h : GroupAgrees P g G first count)
    {bd : List U64} (hl : bd.length = P.N / 2) (hb : ∀ i < P.N / 2, bd[i]!.val = g.bd.val[clsOf P.d i]!.val) :
    GroupRep P g bd G first count :=
  ⟨h.first, h.count, h.f2, h.fb, h.spectral, h.nb, fun hs => ⟨hl,
    fun i hi => hb i (hl ▸ hi) ▸ (h.bd hs i (hl ▸ hi)).2,
    fun i hi => by rw [vw, hb i hi, (h.bd hs i hi).1, Int.cast_natCast]⟩⟩

theorem quadTerms_bound {L : KeyLayout P} (ok : L.Ok) :
    ∀ t ∈ quadTerms L, t.length ≤ ne P ∧ ∀ uv ∈ t, uv.1 < L.nr ∧ uv.2 < L.nr := by
  have kp := L.k_pos
  obtain ⟨a, ha⟩ := ok.dvd
  have hN : P.N = 2 * a * L.k := by rw [ok.even, ha]; ring
  have hr : P.N / L.k = 2 * a := by rw [hN]; exact Nat.mul_div_cancel _ kp
  have hnr : ne P * (2 * a) ≤ L.nr := by
    have h1 := L.go₀_le_bo₀.trans L.bo₀_le
    rw [go₀, hN, ← mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_right h1 kp
  have grp : ∀ f c, f + c ≤ ne P → ∀ t ∈ groupTerms (2 * a) f c,
      t.length ≤ ne P ∧ ∀ uv ∈ t, uv.1 < L.nr ∧ uv.2 < L.nr := by
    intro f c hfc t ht
    simp only [groupTerms, List.mem_map, List.mem_range] at ht
    obtain ⟨b, hb, rfl⟩ := ht
    refine ⟨by simp; omega, fun uv huv => ?_⟩
    simp only [List.mem_map, List.mem_range'_1] at huv
    obtain ⟨e, he, rfl⟩ := huv
    have : (e + 1) * (2 * a) ≤ ne P * (2 * a) := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at this
    dsimp only; omega
  intro t ht
  simp only [quadTerms, hr, List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · exact grp _ _ (by simp only [ne, first₁]; omega) t ht
  · exact grp _ _ (by simp only [ne, first₁]; omega) t ht
  · exact grp _ _ (by simp only [ne, first₂, first₁]; omega) t ht
  · simp only [List.mem_map, List.mem_range'_1] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    exact ⟨by simp only [ne, List.length_singleton]; omega, by simp; omega⟩

set_option maxHeartbeats 2000000 in
theorem params_pk_spec {z : zq.Zq} (h : Zq.WF z P.q) {s : params.Suite} {cos : Array I32 257#usize}
    {c : KeyCfg P} (hs : PkAgrees s cos c) :
    nizk.params_pk s z cos ⦃ p => ParamsPk.Rep z p c ∧
      Decs.dom p.b.decs = 0x53 * 2 ^ 24 + 2 ^ 16 + s.id.val * 2 ^ 8 + 0x80 ⦄ := by
  obtain ⟨lam, a, ok⟩ := hs.ok
  have lay := ok.layout
  obtain ⟨eN, es, ed, en, em, et⟩ := hs.dims
  obtain ⟨N512, N8, n16, m16, e1, d2, d256, dN⟩ := hs.small
  obtain ⟨eD, ek, enr, el, eη, eρ, eg, eJ, eT, ezb⟩ := hs.pk
  obtain ⟨D16, k9, l2, lk, l256, η256, ρ8, g64, nr11, nb3, lcD, bl, bh⟩ := hs.sizes
  obtain ⟨J8, J10, cq, zb1, zbq⟩ := hs.guard
  have um := usize_max_ge
  have hq : 2 ^ 27 < P.q := by rcases h.ok with a | a <;> omega
  have hq' : P.q < 2 ^ 48 := by rcases h.ok with a | a <;> omega
  have zb48 : c.zb < 48 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
  have Nle : P.N ≤ 512 := Nat.le_of_dvd (by norm_num) N512
  have Npos : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne _)
  have N8' : 8 ≤ P.N := Nat.le_of_dvd Npos N8
  have dpos : 0 < P.d := Nat.pos_of_ne_zero (NeZero.ne _)
  have kp := c.k_pos
  have keq : c.k = 2 ^ c.logk := ok.num.k_eq
  have k512 : c.k ≤ 512 := keq ▸ (Nat.pow_le_pow_right (by norm_num) k9 : 2 ^ c.logk ≤ 2 ^ 9)
  have dq := ok.num.dq_eq
  obtain ⟨C, hC⟩ : ∃ C, (P.e + 1) * P.m = C := ⟨_, rfl⟩
  have C32 : C ≤ 32 := hC ▸ Nat.mul_le_mul (show P.e + 1 ≤ 2 by omega) m16
  have b1 : P.n * C ≤ 16 * 32 := Nat.mul_le_mul n16 C32
  have b2 : P.m * C ≤ 16 * 32 := Nat.mul_le_mul m16 C32
  have hne : ne P = P.n * C + P.n * C + (P.m * C + (P.e + 1)) := by rw [← hC]
  have b3 : ne P * P.N ≤ 1538 * 512 := Nat.mul_le_mul (by omega) Nle
  have b4 : (P.n + P.m) * C * P.N ≤ 1024 * 512 := Nat.mul_le_mul (by rw [add_mul]; omega) Nle
  have b4' : (P.n + P.m) * C ≤ 1024 := by rw [add_mul]; omega
  have b5 : c.nr * c.k ≤ 2048 * 512 := Nat.mul_le_mul nr11 k512
  have b6 : (P.e + 1) * (P.N - P.d) ≤ 2 * 512 := Nat.mul_le_mul (by omega) (by omega)
  have bo1 := c.toKeyLayout.bo₀_le
  have gl0 : gl P c.C.g₀ ≤ 256 ∧ gl P c.C.g₁ ≤ 256 ∧ gl P c.C.g₂ ≤ 256 := by
    unfold gl; refine ⟨?_, ?_, ?_⟩ <;> split <;> omega
  have rk : P.N / c.k ≤ 512 := (Nat.div_le_self _ _).trans Nle
  have bok : c.bo₀ / c.k ≤ c.nr := Nat.div_le_of_le_mul (by rw [mul_comm]; exact bo1)
  have f0 := hs.g₀.first; have c0 := hs.g₀.count; have f1 := hs.g₁.first; have c1 := hs.g₁.count
  have f2 := hs.g₂.first; have c2 := hs.g₂.count
  simp only [first₂, first₁, hC] at f0 c0 f1 c1 f2 c2
  have cl : ∀ n ≤ 2 ^ 11, Nat.clog 2 n ≤ 11 := fun n hn => (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
  unfold nizk.params_pk
  step as ⟨i, hi⟩
  step as ⟨d1, hd1⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨dq1, hdq1⟩
  step with log2_ceil_pk as ⟨lq, hlq⟩
  step with log2_ceil_pk as ⟨lk', hlk'⟩
  step as ⟨hf, hhf⟩
  have elk : lk'.val = c.logk := by rw [hlk', ek, keq, Nat.clog_pow _ _ (by norm_num)]
  have blq := cl dq1.val (by omega)
  have x1 : s.tau.val * s.m.val = C := by rw [et, em, hC]
  step as ⟨cols, hcols⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have x2 : i4.val * cols.val = P.n * C + P.n * C + P.m * C := by rw [hi4, hi3, hcols, x1, en, em]; ring
  step as ⟨i5, hi5⟩
  step as ⟨nel, hnel⟩
  step with aidx_spec as ⟨g, hg⟩
  step with spectral_len_spec as ⟨i6, hi6⟩
  step with aidx_spec as ⟨g1, hg1⟩
  step with spectral_len_spec as ⟨i7, hi7⟩
  have y6 : i6.val = gl P c.C.g₀ := by rw [hi6, hg, gl, ← hs.g₀.spectral, hhf, eN]
  have y7 : i7.val = gl P c.C.g₁ := by rw [hi7, hg1, gl, ← hs.g₁.spectral, hhf, eN]
  step as ⟨i8, hi8⟩
  step with aidx_spec as ⟨g2, hg2⟩
  step with spectral_len_spec as ⟨i9, hi9⟩
  have y9 : i9.val = gl P c.C.g₂ := by rw [hi9, hg2, gl, ← hs.g₂.spectral, hhf, eN]
  have enel : nel.val = ne P := by omega
  have x3 : nel.val * s.deg.val = ne P * P.N := by rw [enel, eN]
  step as ⟨ng, hng⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  have x4 : i15.val * s.pk.k.val = c.bo₀ := by
    rw [hi15, ek, bo₀, yo, go₂, go₁, go₀]; congr 2; omega
  step as ⟨bo, hbo⟩
  step as ⟨i16, hi16⟩
  have e16 : i16.val = P.N / c.k := by rw [hi16, eN, ek]
  obtain rfl : g = s.pk.groups.val[0]! := hg
  obtain rfl : g1 = s.pk.groups.val[1]! := hg1
  obtain rfl : g2 = s.pk.groups.val[2]! := hg2
  step with push_group_terms_spec s.pk.groups.val[0]! i16 (alloc.vec.Vec.new _) (by omega) (by omega) (by simp) as ⟨q0, hq0⟩
  have l0 : q0.val.length ≤ 256 := by
    have := congrArg List.length hq0; simp [groupTerms] at this; omega
  step with push_group_terms_spec s.pk.groups.val[1]! i16 q0 (by omega) (by omega) (by omega) as ⟨q1, hq1⟩
  have l1 : q1.val.length ≤ 512 := by
    have := congrArg List.length hq1; simp [groupTerms] at this; omega
  step with push_group_terms_spec s.pk.groups.val[2]! i16 q1 (by omega) (by omega) (by omega) as ⟨q2, hq2⟩
  have l2' : q2.val.length ≤ 768 := by
    have := congrArg List.length hq2; simp [groupTerms] at this; omega
  step as ⟨i17, hi17⟩
  have e17 : i17.val = c.bo₀ / c.k := by rw [hi17, hbo, x4, ek]
  step with push_bit_terms_spec i17 s.pk.rows q2 (by omega) (by omega) (by omega) as ⟨q3, hq3⟩
  have l3 : q3.val.length ≤ 2 ^ 12 := by
    have := congrArg List.length hq3; simp at this; omega
  have eq3 : termsV q3.val = quadTerms c.toKeyLayout := by
    rw [hq3, hq2, hq1, hq0, e16, e17, enr, f0, c0, f1, c1, f2, c2, quadTerms, first₂, first₁, hC]; rfl
  have : (alloc.vec.Vec.new params.Group).val.length = 0 := rfl
  have : (alloc.vec.Vec.new VecU).val.length = 0 := rfl
  step as ⟨gs0, hgs0⟩
  have : gs0.val.length = 1 := by simp [hgs0]
  step as ⟨gs1, hgs1⟩
  have : gs1.val.length = 2 := by simp [hgs1, hgs0]
  step as ⟨gs2, hgs2⟩
  step with bounds_spec s.pk.groups.val[0]! s.deg s.d (by omega) (by omega) as ⟨v0, hv0, hv0'⟩
  step as ⟨bd0, hbd0⟩
  have : bd0.val.length = 1 := by simp [hbd0]
  step with bounds_spec s.pk.groups.val[1]! s.deg s.d (by omega) (by omega) as ⟨v1, hv1, hv1'⟩
  step as ⟨bd1, hbd1⟩
  have : bd1.val.length = 2 := by simp [hbd1, hbd0]
  step with bounds_spec s.pk.groups.val[2]! s.deg s.d (by omega) (by omega) as ⟨v2, hv2, hv2'⟩
  step as ⟨bd2, hbd2⟩
  have pl := hs.prim.1
  step with root_pk h as ⟨i18, hi18, hi18'⟩
  step as ⟨i19, hi19⟩
  have e19 : i19.val = c.logD := by rw [hi19, UScalar.cast_val_eq, eD]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with log2_ceil_pk as ⟨i20, hi20⟩
  step as ⟨i21, hi21⟩
  step as ⟨i22, hi22⟩
  step as ⟨i23, hi23⟩
  step as ⟨i24, hi24⟩
  step with one_shl_spec as ⟨i25, hi25⟩
  step with root_pk h as ⟨i26, hi26, hi26'⟩
  step with Ntt.new_wf h lk' i26 (by omega) hi26 (hi26' ▸ hs.prim.2 _ (by omega)) as ⟨tk, htk⟩
  step with root_pk h as ⟨i27, hi27, hi27'⟩
  step with Ntt.new_wf h lq i27 (by omega) hi27 (hi27' ▸ hs.prim.2 _ (by omega)) as ⟨tq, htq⟩
  step as ⟨i28, hi28⟩
  have e28 : i28.val = c.k := by rw [hi28, UScalar.cast_val_eq, ek]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with inv_spec h as ⟨i29, hi29, hi29'⟩
  step as ⟨i30, hi30⟩
  have e30 : i30.val = c.zb := by rw [hi30, UScalar.cast_val_eq, ezb]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨i31, hi31, _⟩
  have x5 : s.tau.val * i31.val = (P.e + 1) * (P.N - P.d) := by rw [hi31, et, eN, ed]
  step as ⟨i32, hi32⟩
  step as ⟨i33, hi33⟩
  step as ⟨i34, hi34⟩
  have x6 : i34.val * cols.val = (P.n + P.m) * C := by rw [hi34, hcols, x1, en, em]
  step as ⟨i35, hi35⟩
  have x7 : i35.val * s.deg.val = (P.n + P.m) * C * P.N := by rw [hi35, x6, eN]
  step as ⟨i36, hi36⟩
  step as ⟨i37, hi37⟩
  step as ⟨i38, hi38⟩
  step as ⟨i39, hi39⟩
  step as ⟨i40, hi40⟩
  have x8 : s.pk.rows.val * s.pk.k.val = c.nr * c.k := by rw [enr, ek]
  step as ⟨i41, hi41⟩
  step as ⟨i42, hi42⟩
  step as ⟨i43, hi43, _⟩
  step with cos_rows_spec h cos s.deg (eN ▸ N512) (by omega) hs.cos.1 as ⟨v3, hv3⟩
  step as ⟨i44, hi44⟩
  have e44 : i44.val = P.N / 2 := by rw [hi44, UScalar.cast_val_eq, hhf, eN]; exact Nat.mod_eq_of_lt (by simp; omega)
  step with inv_spec h as ⟨i45, hi45, hi45'⟩
  have unit : ∀ n : ℕ, 0 < n → n ≤ 512 → ((n : ZMod P.q))⁻¹ * n = 1 := fun n h0 h1 =>
    inv_mul_cancel₀ fun e => by
      have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 e); omega
  have nc := c.toKeyLayout.nc_eq
  rw [hC, ← mul_assoc] at nc
  have bA := ok.blocks
  rw [nb3] at bA
  have ed1 : d1.val = c.k + c.l + 1 := by omega
  have eg2 : gs2.val = [s.pk.groups.val[0]!, s.pk.groups.val[1]!, s.pk.groups.val[2]!] := by
    rw [hgs2, hgs1, hgs0]; rfl
  have eb2 : bd2.val = [v0, v1, v2] := by rw [hbd2, hbd1, hbd0]; rfl
  rw [eN, ed] at hv0' hv1' hv2'
  rw [eN] at hv0 hv1 hv2 hv3
  have sy : tags.SYS_PK.val = 128 := by unfold tags.SYS_PK; rfl
  refine ⟨⟨⟨lay, by omega, enr, ek, eq3, ⟨eJ, by dsimp only; omega, e30, eT⟩, ⟨eN, es, en, em, et, enel⟩,
    by dsimp only; omega, by dsimp only; omega, by simp [eg2, eb2], ?_, ?_, ?_, ?_,
    hi45, by rw [hi45', e44]; exact unit _ (by omega) (by omega)⟩,
    ⟨lq.val, _, ⟨⟨by simp [sy], hi18, ?_, by dsimp only; omega, ?_, ?_, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, ?_⟩, ⟨ek.trans keq, k9⟩, ⟨hi25, ?_⟩, ?_, htq,
      ⟨hi29, by rw [hi29', e28, ek]; exact unit _ kp k512⟩, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, l3, ?_⟩⟩,
    ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; rw [e30]; exact zbq⟩, ?_⟩, ?_,
    ⟨e19, by rw [hs.psi.1, ← eD]; exact hi18', el, eη, eg⟩, ⟨eρ, nb3, by dsimp only; omega⟩,
    ⟨by omega, hs.blocks.2⟩⟩, by simp [Decs.dom, sy]⟩
  · simp only [eg2, eb2]; exact hs.g₀.rep hv0 hv0'
  · simp only [eg2, eb2]; exact hs.g₁.rep hv1 hv1'
  · simp only [eg2, eb2]; exact hs.g₂.rep hv2 hv2'
  · refine hv3.congr fun i _ j _ => ?_
    rw [hs.cos.2.1, hs.cos.2.2 _ (Nat.mod_lt _ (by omega))]
  · dsimp only; rw [hi18', e19, eD]; exact hs.prim.2 _ D16
  · dsimp only; rw [hi20, ed1, e19]
    exact ⟨(Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega), lcD⟩
  · dsimp only; rw [hi20]; exact ⟨by omega, Nat.le_pow_clog (by norm_num) _⟩
  · dsimp only
    rw [eη, el, show i24.val = c.nr + c.ρ * 3 + c.ρ by omega]
    exact ⟨by omega, by omega, hs.blocks.1⟩
  · dsimp only; rw [hi25, hlq]; exact Nat.le_pow_clog (by norm_num) _
  · rw [hs.psi.2, ← elk, ← hi26']; exact htk
  · intro t ht
    have := quadTerms_bound lay (pairsV t.val) (eq3 ▸ List.mem_map_of_mem ht)
    refine ⟨by have := this.1; simp only [List.length_map] at this; omega, fun uv huv => ?_⟩
    dsimp only; rw [enr]; exact this.2 _ (List.mem_map_of_mem huv)
  · dsimp only; rw [hi10, x3]; exact ⟨N8.mul_left _, by omega, cq⟩
  · dsimp only; rw [hi10, x3, eJ]; exact ok.blocksR
  · have a1 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h.bits_lo.trans_lt bh)
    have a2 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (bl.trans_lt h.bits_hi)
    have a3 : 0 < c.bits := Nat.pos_of_ne_zero fun e => by rw [e] at bh; omega
    have a4 : 0 < z.bits.val := Nat.pos_of_ne_zero fun e => by have := h.bits_hi; rw [e] at this; omega
    omega

end Sylvanite.Impl
