import MoulinProg.OForm5
import MoulinProg.OFormD
import MoulinProg.OAid
/-! The terms of the challenge. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem gt_mont {r a b : Nat} {x y : FP} (h : r < 16291530649 ∧ (nat r : FP) * sc Fields.P = nat a * nat b) (ha : a = x.val)
    (hb : b = (y * sc Fields.P).val) : r = (x * y).val :=
  eq_val h.1 (cancel_sc Md.P (by rw [h.2, ha, hb, nat_val, nat_val, Lean.Grind.Semiring.mul_assoc]))
theorem chalIx_raw (T : Tied O o) {R : Par} {me : Place} {G : List Place} {nu xi : Vec} {m pos n y0 : Nat} {st : E2E.Lab → Place → Place → Nat → FP} {al nv xv : Nat → FP}
    (hh : Params R me hd) (hr : Has hd 480 (bytesOf rid)) (hk : ks.size = 75040 ∧ Bnd ks 256) (h7 : rd hd 7 = m ∧ rd hd 10 = pos ∧ pos < m ∧ m ≤ 128)
    (tk : R.places.take m = G ∧ m ≤ R.places.length) (src : PadSrc o me G .late rid ks st) (hn : n < 32) (hy : j_extat.Does O [n] [hd] fun r _ => r = y0)
    (ha : Wd 8 sx (y0 + 80) (60 * m) al) (hx : x + 270 * m ≤ sx.size ∧ sx.size < 2 ^ 40) (bs : Bnd sx 256)
    (h1 : IsV nu 6 fun j => nv j * sc Fields.P) (h2 : IsV xi 60 xv) :
    j_chalIx.Does O [n, x] [sx, nu, xi, hd, ks] fun _ out => Put sx (out 0) x
      ⟨tab (60 * m) fun e => al e * nv (e % 60 / 10) + padAt st .late G me (8192 * n + e) + if e / 60 = pos then xv (e % 60) else 0, []⟩ := by
  obtain ⟨e7, e10, l1, l2⟩ := h7
  obtain ⟨x2, x3⟩ := hx
  have sh := hh.size
  have bh := hh.bnd
  have sk := hk.1
  have bk := hk.2
  have s1 := h1.size
  have s2 := h2.size
  have b1 : Bnd nu 16291530649 := h1.bnd
  have b2 : Bnd xi 16291530649 := h2.bnd
  have w := ha.cut (Nat.le_refl _)
  have w0 := ha.1
  obtain ⟨A, hA⟩ : ∃ A : Nat → FP, A = fun j => if j < 60 * m then al j else 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat → FP, B = fun j => A j * nv (j % 60 / 10) := ⟨_, rfl⟩
  vc_start
  vc_step 1
  have ec : c = 60 * m := by omega
  subst ec
  vc_call hy
  subst h_j_extat
  vc_call fun x h1 h3 => ld_spec O Md.P (a := x) (n := 60 * m) h1 w h3 (by omega)
  have V1 : IsV (splice (zeros 7680) 0 v') 7680 A := ⟨by rw [size_splice, size_zeros], fun j hj => by
    rw [rd_splice, h_j_ld.size, size_zeros, hA]
    by_cases q : j < 60 * m
    · rw [if_pos ⟨Nat.zero_le _, by omega, hj⟩]; simp only [if_pos q]; exact h_j_ld.get (by omega)
    · rw [if_neg fun g => q (by omega)]; simp only [if_neg q]; exact rd_zeros⟩
  vc_for IsV v 7680 fun u => if u < i then B u else A u
  · exact V1.congr fun u _ => (if_neg (Nat.not_lt_zero _)).symm
  · have g0 : rd v i = (A i).val := (inv.get (by omega)).trans (by rw [if_neg (Nat.lt_irrefl _)])
    have g1 : rd v i < 16291530649 := g0 ▸ val_lt _
    have g2 := b1 (i % 60 / 10)
    vc
    exact inv.lp_next (f := B) (by omega) (by rw [hB]; exact gt_mont h_j_montp g0 (h1.get (by omega)))
  obtain ⟨C, hC⟩ : ∃ C : Nat → FP, C = fun u => if u < 60 * m then B u else A u := ⟨_, rfl⟩
  have V2 : IsV v 7680 C := hC ▸ inv
  clear inv
  vc_for IsV v 7680 fun u => if u < 512 * b ∧ 512 * (u / 512) < 60 * m then C u + padAt st .late G me (8192 * n + u) else C u
  · exact V2.congr fun u _ => (if_neg (by omega)).symm
  · vc_split
    · have V3 : IsV (slice v (512 * b) 512) 512 fun u => C (512 * b + u) :=
        (inv.slice (o := 512 * b) (m := 512) (by omega)).congr fun u _ => if_neg (by omega)
      have pd := pad_spec O T Md.P (l := .late) (n := m) hh hr sk bk tk.2 (by omega) (tk.1.symm ▸ src) V3 (b := 16 * n + b) (by omega)
      rw [tk.1] at pd
      vc_call Does.args O pd _ _ (by first | rfl | (rw [e7]; rfl)) rfl
      have z4 := h_j_pad.size
      have z5 := inv.size
      vc
      refine ⟨by rw [size_splice]; exact z5, fun u hu => ?_⟩
      beta_goal
      by_cases q : 512 * b ≤ u ∧ u < 512 * b + 512
      · rw [rd_splice_in (by omega) (by omega) (by omega), h_j_pad.get (by omega), if_pos (by omega),
          show 512 * b + (u - 512 * b) = u by omega, show 512 * (16 * n + b) + (u - 512 * b) = 8192 * n + u by omega]
      · rw [rd_splice_out (by omega), inv.get hu]
        by_cases g : u < 512 * b ∧ 512 * (u / 512) < 60 * m
        · rw [if_pos g, if_pos (by omega)]
        · rw [if_neg g, if_neg (by omega)]
    · vc
      exact inv.congr fun u hu => by
        by_cases g : u < 512 * b ∧ 512 * (u / 512) < 60 * m
        · rw [if_pos g, if_pos (by omega)]
        · rw [if_neg g, if_neg (by omega)]
  have V4 := inv
  have z3 := V4.size
  clear inv
  vc_call vadd_spec O Md.P (V4.slice (o := 60 * pos) (m := 60) (by omega)) h2
  have z4 := h_j_vadd.size
  have V5 : IsV (slice (splice v (60 * pos) v') 0 (60 * m)) (60 * m) fun e =>
      al e * nv (e % 60 / 10) + padAt st .late G me (8192 * n + e) + if e / 60 = pos then xv (e % 60) else 0 :=
    ⟨size_slice (by rw [size_splice]; omega), fun u hu => by
      have eC : C u = al u * nv (u % 60 / 10) := by rw [hC, hB, hA]; simp only [if_pos hu]
      rw [rd_slice_lt hu, Nat.zero_add]
      beta_goal
      by_cases q : u / 60 = pos
      · rw [rd_splice_in (by omega) (by omega) (by omega), h_j_vadd.get (by omega), if_pos q,
          show 60 * pos + (u - 60 * pos) = u by omega, show u - 60 * pos = u % 60 by omega, if_pos (by omega), eC]
      · rw [rd_splice_out (by omega), V4.get (by omega), if_pos (by omega), if_neg q, Lean.Grind.Semiring.add_zero, eC]⟩
  have l3 : lenZ Fields.P (60 * m) = 270 * m := by rw [lenZ_P]; unfold lenP; omega
  vc_call pack_spec O Md.P V5 (by first | rw [size_slice (by omega), l3, e7] | rw [size_slice (by omega), l3]) (by omega)
  vc
  exact put_one bs h_j_pack (by rw [tab_len, l3]; omega)
theorem chalIx_spec (T : Tied O o) {nu xi : Vec} {vs : List FP} (c : FCtx o U P rid hd sx ks x) (hn : phNo I < 24) (h : Ext U P (phNo I) sx 0)
    (h1 : IsV nu 6 fun j => lag ptP (P.at U).G P.i 0 * (1 + nuOf (((sides (kitsOf V I)).zip vs).map (bShare P.out)) j) * sc Fields.P)
    (h2 : IsV xi 60 fun e => P.out.p (pv + 8192 * phNo I + 7680 + e)) :
    j_chalIx.Does O [phNo I, x] [sx, nu, xi, hd, ks] fun _ out => Put sx (out 0) x (chalIxOf o U P V I vs) ∧
      (body (chalIxOf o U P V I vs)).length = 270 * (U.par P.hd).S.length := by
  obtain ⟨-, -, -, n7, n10, n11, n7', -, -, -, -, g1, g2⟩ := c.toHCtx.nums
  obtain ⟨-, b2, -, -, b5, -, -⟩ := batch_places c.ok c.batch.1
  have hK := (batch_places c.ok c.batch.1).1
  have p32 : phNo I < 32 := by omega
  have ex : xs (U.par P.hd) = 10 + 60 * (U.par P.hd).S.length := rfl
  have mu : 8 * xs (U.par P.hd) * phNo I + 8 * xs (U.par P.hd) ≤ 8 * xs (U.par P.hd) * 24 := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hn
  have r1 := c.free
  have r2 := c.room
  have src : PadSrc o P.i (U.par P.hd).S .late rid ks (lateOf o P rid) := fun j hj ne => by
    have e : (if lo P.i j = P.i then hi P.i j else lo P.i j) = j := by
      unfold lo hi; by_cases q : P.i < j
      · simp [q]
      · simp [q, ne]
    rw [if_pos rfl]
    refine ⟨⟨?_, fun z hz => c.ks_ok.2.mem (List.mem_of_mem_drop (List.mem_of_mem_take hz))⟩, rfl, fun n => ?_⟩
    · have := j.isLt; have := c.ks_ok.1; simp [pkAt, cut]; omega
    · rw [lateOf, e, c.pk j hj ne]; rfl
  have wa : Wd 8 sx (extAt (U.par P.hd) + 8 * xs (U.par P.hd) * phNo I + 80) (60 * (U.par P.hd).S.length) fun e => P.out.p (xb + 8192 * phNo I + 10 + e) := by
    have := (Wd.sub (w8_iff.1 h) (k := 10) (m := 60 * (U.par P.hd).S.length) (by omega)).congr (g := fun e => P.out.p (xb + 8192 * phNo I + 10 + e))
      fun i _ => by rw [← Nat.add_assoc]
    rwa [Nat.zero_add] at this
  have eb : chalIxOf o U P V I vs = ⟨tab (60 * (U.par P.hd).S.length) fun e => P.out.p (xb + 8192 * phNo I + 10 + e) *
      (lag ptP (P.at U).G P.i 0 * (1 + nuOf (((sides (kitsOf V I)).zip vs).map (bShare P.out)) (e % 60 / 10))) +
      padAt (lateOf o P rid) .late (U.par P.hd).S P.i (8192 * phNo I + e) +
      if e / 60 = (U.par P.hd).S.idxOf P.i then P.out.p (pv + 8192 * phNo I + 7680 + e % 60) else 0, []⟩ := by
    rw [chalIxOf, form, g1]
    refine congrArg (fun l => (⟨l, []⟩ : E2E.Vec)) (List.map_congr_left fun e he => ?_)
    have he' := List.mem_range.1 he
    have q := c.late.2 (8192 * phNo I + e) (by omega)
    rw [if_pos (by omega), ← Nat.add_assoc] at q
    rw [q]
    generalize P.out.p (xb + 8192 * phNo I + 10 + e) = a1
    generalize lag ptP (U.par P.hd).S P.i 0 = a2
    generalize nuOf _ (e % 60 / 10) = a3
    rw [show a2 * (a1 * (1 + a3)) = a1 * (a2 * (1 + a3)) by grind]
  rw [eb]
  refine (chalIx_raw O T c.par c.late.1 c.ks_ok ⟨n7, n10, by omega, by omega⟩ ⟨g2, (signers_le c.ok).1⟩ src p32 (extat_spec O c.toHCtx p32) wa
    ⟨by omega, r2.2.1⟩ r2.2.2 h1 h2).mono fun _ out g => ⟨g, ?_⟩
  rw [length_body, tab_len]; unfold lenP; simp only [List.length_nil]; omega
end Threshold.JPf
