import MoulinProg.KReshA
/-! A resharing: round 4. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
namespace Resh
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {hd px a ks d inp ix res : Vec} {s : Val → FP} {u : Val → Fq}
theorem hand_spec {p : Nat} [FermatPrime p] (hp : Md p) (hO : Tied O o) (hr : R.kind = .reshare) (ok : R.Ok) (hh : Params R i hd) (hi : i ∈ R.S)
    {st : E2E.Lab → Place → Place → Nat → Zp p} (h1 : ks.size = 75040) (bk : Bnd ks 256) (hl : Lanes o R i ks st) (hr' : Has hd 480 (bytesOf rid))
    (hpad : PadSrc o i R.S .late rid ks st) {w : Vec} {f : Nat → Zp p} (hw : IsV w 3072 f) (a r : Vec) (e : Nat) (hx : r.size ≤ 2960)
    (ba : Bnd a 256) (sa : a.size < 2 ^ 40) (he : e + 6 * r.size ≤ a.size) :
    j_hand.Does O [e, p] [a, w, r, hd, ks] fun _ out => Only a (out 0) [(e, e + lenZ p r.size)] ∧ (out 1).size = 3072 ∧
      Has (out 0) e (encZ (addPad st .late R.S i (E2E.tab r.size fun k => R.wt (ptZ p) i * f k - R.part (ptZ p) st i k))) := by
  have F := reshF hr ok
  have sh := hh.size; have bh := hh.bnd; have h7 := hh.par.2.2.2.2.2.2.1
  have nS := F.nS; have nN := F.nN; have ln := F.len; have sw := hw.size
  have hW := wt_spec O hp hh (n := R.S.length) (by omega) (by omega) F.nd (by rw [F.tS]; exact distinct_pt hp F.ndS (.inl F.oS))
  rw [F.tS, if_pos hi] at hW
  have wt : R.wt (ptZ p) i = lag (ptZ p) R.S i 0 := by rw [Par.wt, F.D, if_pos hi]
  rw [← wt] at hW
  vc_start
  vc_step
  vc_call (does_args O (xs' := [rd hd 7, p]) hW (by rw [h7]))
  vc_call (fun (c : Nat) (hc : c = (sc p * R.wt (ptZ p) i).val) => vscale_spec O hp hw hc)
  vc_call (parts_aux O hp hO hr ok hh hi h1 bk hl hx)
  have A := h_j_vscale.slice (o := 0) (m := n) (by omega)
  have B : IsV t n (R.part (ptZ p) st i) := hn ▸ h_j_parts
  have b0 := h_j_vscale.bnd
  vc_call (vsub_spec O hp A B)
  have b1 := h_j_vsub.bnd; have s1 := h_j_vsub.size
  vc_for Bnd v p ∧ ∀ k, k < n → rd v k =
    (R.wt (ptZ p) i * f k - R.part (ptZ p) st i k + if k < 512 * b then padAt st .late R.S i k else 0).val
  · refine ⟨b0.splice b1, fun k hk => ?_⟩
    rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, h_j_vsub.get hk, if_neg (by omega), Nat.zero_add]
    exact congrArg _ (by grind)
  · obtain ⟨i1, i2⟩ := inv
    vc_split
    · have C : IsV (Lang.slice v (512 * b) 512) 512 _ := IsV.of_bnd (size_slice (by omega)) i1.slice
      have D := pad_spec O hO hp (l := .late) (b := b) hh hr' h1 bk (n := R.S.length) (by omega) (by omega) (by rw [F.tS]; exact hpad) C (by omega)
      rw [F.tS] at D
      vc_call (does_args O (xs' := [37, rd hd 7, p, b]) D (by rw [h7]; rfl))
      vc
      have s2 := h_j_pad.size
      refine ⟨i1.splice h_j_pad.bnd, fun k hk => ?_⟩
      by_cases c : 512 * b ≤ k ∧ k < 512 * b + 512
      · rw [rd_splice_in c.1 (by omega) (by omega), h_j_pad.get (by omega), rd_slice_lt (by omega), show 512 * b + (k - 512 * b) = k by omega,
          i2 k hk, nat_val, if_neg (by omega), if_pos (by omega)]
        exact congrArg _ (by grind)
      · rw [rd_splice_out (by omega), i2 k hk]
        by_cases c' : k < 512 * b
        · rw [if_pos c', if_pos (by omega)]
        · rw [if_neg c', if_neg (by omega)]
    · vc
      refine ⟨i1, fun k hk => ?_⟩
      rw [i2 k hk, if_pos (by omega), if_pos (by omega)]
  obtain ⟨i1, i2⟩ := inv
  have E : IsV (Lang.slice v 0 n) n fun k => R.wt (ptZ p) i * f k - R.part (ptZ p) st i k + padAt st .late R.S i k :=
    ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add, i2 k hk, if_pos (by omega)]⟩
  vc_step
  obtain ⟨y1, y2⟩ := h_j_bytes
  vc_call (fun (s : Vec) (hs : s.size = lenZ p n) => pack_spec O hp E hs (by omega))
  vc
  have bb := Pf.bnd_of_bytes h_j_pack (encZ_bytes _)
  subst hn
  have := Only.splice ba bb (o := e) (by omega)
  rw [addPad_tab, ← h_j_pack, ← y1, ← sz_a']
  exact ⟨this, sz_v, Has.splice (by omega)⟩
theorem resh_lay (hr : R.kind = .reshare) (hh : HdrK R i hd px a) : oA R = 36864 ∧ oB R = 37120 ∧ oQ0 R = 60800 ∧ oQ1 R = 61056 ∧
    word hd 288 = 147392 ∧ 667392 ≤ a.size ∧ a.size < 2 ^ 40 ∧ 539552 ≤ px.size ∧ px.size < 2 ^ 40 ∧
    R.cntP false = 32 ∧ R.cntP true = 2960 ∧ R.cntQ false = 64 ∧ R.cntQ true = 1312 := by
  have a1 : oA R = 36864 := by simp [oA, outEnd, kitAt, outP, outQ, hr]
  have e1 : oE R = 147392 := by simp [oE, oC, oN, oZ, oY, oX, oQ1, oQ0, oB, a1, prK, rlK, Par.cntP, Par.cntQ, hr]
  have m : 200000 ≤ mxK R := Nat.le_max_left _ _
  have h1 := hh.eng; have h2 := hh.out
  have : word hd 280 = oA R := h1.1
  have : esK R = oE R - oA R := rfl
  refine ⟨a1, ?_, ?_, ?_, by omega, by omega, h1.2.2.2, by omega, h2.2.2, ?_, ?_, ?_, ?_⟩ <;>
    simp [oQ1, oQ0, oB, a1, Par.cntP, Par.cntQ, hr]
theorem resh_d (hr : R.kind = .reshare) (hh : HdrK R i hd px a) (h : IsD R d) :
    d.size = 18 ∧ rd d 0 = 36864 ∧ rd d 1 = 37120 ∧ rd d 2 = 60800 ∧ rd d 3 = 61056 := by
  obtain ⟨a0, a1, a2, a3, -⟩ := resh_lay hr hh
  exact ⟨size_of_toList h, (rd_of_toList h).trans a0, (rd_of_toList h).trans a1, (rd_of_toList h).trans a2, (rd_of_toList h).trans a3⟩
/-- The shares of an old party and of a new one, at their places. -/
theorem resh_old (hr : R.kind = .reshare) (hh : HdrK R i hd px a) (hS : Shares R i s u a) (hi : i ∈ R.S) :
    W8 a 36864 32 (fun n => s (.inl n)) ∧ W4 a 60800 64 fun n => u (.inl n) := by
  obtain ⟨a0, -, a2, -, -, -, -, -, -, c0, -, c2, -⟩ := resh_lay hr hh
  have := hS.a (by simpa [Par.recv, hr] using hi)
  rwa [a0, a2, c0, c2] at this
theorem resh_new (hr : R.kind = .reshare) (hh : HdrK R i hd px a) (hS : Shares R i s u a) (hi : i ∉ R.S) :
    W8 a 37120 2960 (fun n => s (.inr n)) ∧ W4 a 61056 1312 fun n => u (.inr n) := by
  obtain ⟨-, a1, -, a3, -, -, -, -, -, -, c1, -, c3⟩ := resh_lay hr hh
  have hN : i ∈ R.N := (List.mem_append.1 hh.me).resolve_left hi
  have := hS.b (by simpa [Par.recv, hr] using hN)
  rwa [a1, a3, c1, c3] at this
theorem two_parts {a0 a1 a2 : Vec} {e : Nat} {x y : Bytes} (p1 : Only a0 a1 [(e, e + 13320)]) (q1 : Only a1 a2 [(e + 13320, e + 13320 + 3936)])
    (p3 : Has a1 e x) (q3 : Has a2 (e + 13320) y) (n1 : x.length = 13320) (n2 : y.length = 3936) :
    Only a0 a2 [(e, e + 17256)] ∧ Has a2 e (x ++ y) ∧ (x ++ y).length = 17256 :=
  ⟨p1.trans q1 (by simp only [List.forall_mem_cons, List.cons_append, List.nil_append, List.mem_singleton, exists_eq_left, forall_eq, List.not_mem_nil, false_imp_iff, implies_true]; omega), Has.append.2 ⟨q1.has p3 (by rw [n1]; simp), by rw [n1]; exact q3⟩, by rw [List.length_append, n1, n2]⟩
theorem resh4_aux {vw : View} (hO : Tied O o) (hr : R.kind = .reshare) (hh : HdrK R i hd px a) (hk : Keys o R i rid vw.s key hd ks) (hd' : IsD R d)
    {rs : List Reply} {e : Nat} (hi : i ∈ R.S) (h2 : rs.length = 2) (hS : Shares R i (R.shP vw i rs) (R.shQ vw i rs) a)
    (ht : word hd 288 ≤ e ∧ e ≤ word hd 288 + 40048) : j_resh4.Does O [e] [a, hd, ks, d] fun _ out =>
      Only a (out 0) [(e, e + 17256)] ∧ Has (out 0) e (body (R.sendR vw key i rs).sum) ∧ (body (R.sendR vw key i rs).sum).length = 17256 := by
  obtain ⟨-, -, -, -, l1, l2, l3, -⟩ := resh_lay hr hh
  obtain ⟨d9, d0, -, d2, -⟩ := resh_d hr hh hd'
  obtain ⟨A, B⟩ := resh_old hr hh hS hi
  obtain ⟨-, K1, K2⟩ := hk.share (by simp [hr]) hi
  have sk := hk.size; have bk := hk.bnd; have ba := hh.bsx; have sh := hh.size
  have L := hk.lates (by simp [hr]) hi
  have LP : Lanes o R i ks vw.s.p := fun j hj l hl => hk.srcP hj hl
  have LQ : Lanes o R i ks vw.s.q := fun j hj l hl => hk.srcQ hj hl
  vc_start
  vc_call (ldAt O Md.P K1 bk (by decide))
  vc_call (ldAt O Md.P (Wd.sub A (k := 16) (m := 16) (by decide)) ba (by decide))
  vc_call (hand_spec O Md.P hO hr hh.ok hh.toParams hi sk bk LP hk.rid_at L.1 (isV_two h_j_ld_0 h_j_ld (by decide) rfl))
  obtain ⟨p1, p2, p3⟩ := h_j_hand
  rw [size_zeros, show lenZ Fields.P 2960 = 13320 by rw [lenZ_P]; rfl] at p1
  rw [size_zeros] at p3
  have sa := p1.1; have ba' := p1.2.1
  have B' := p1.w (Wd.sub B (k := 32) (m := 32) (by decide)) (by simp; omega)
  vc_step
  vc_call (ld4At O Md.q K2 bk (by decide))
  vc_call (ld4At O Md.q B' ba' (by decide))
  have st : (Lang.slice t 0 1312).size = 1312 := size_slice (by omega)
  vc_call (hand_spec O Md.q hO hr hh.ok hh.toParams hi sk bk LQ hk.rid_at L.2 (isV_two h_j_ld4_0 h_j_ld4 (by decide) (by first | rfl | assumption)))
  vc
  obtain ⟨q1, -, q3⟩ := h_j_hand
  rw [st, show lenZ Fields.q 1312 = 3936 by rw [lenZ_Q]] at q1
  rw [st] at q3
  have E : (R.sendR vw key i rs).sum = ⟨addPad vw.s.p .late R.S i (E2E.tab 2960 fun n =>
        R.wt ptP i * (if n < 2944 then key.p.getD n 0 else R.shP vw i rs (.inl (16 + (n - 2944)))) - R.part ptP vw.s.p i n),
      addPad vw.s.q .late R.S i (E2E.tab 1312 fun n =>
        R.wt ptQ i * (if n < 1280 then key.q.getD n 0 else R.shQ vw i rs (.inl (32 + (n - 1280)))) - R.part ptQ vw.s.q i n)⟩ := by
    simp only [Par.sendR, h2, hi, not_true_eq_false, if_false, if_true, Nat.reduceEqDiff]
  rw [tab_same (g := fun n => R.wt ptP i * (if n < 2944 then key.p.getD n 0 else R.shP vw i rs (.inl (16 + (n - 2944)))) - R.part ptP vw.s.p i n)
    fun k hk => by rw [if_pos (show k < 2944 + 16 from hk)]; rfl, encZ_P] at p3
  rw [tab_same (g := fun n => R.wt ptQ i * (if n < 1280 then key.q.getD n 0 else R.shQ vw i rs (.inl (32 + (n - 1280)))) - R.part ptQ vw.s.q i n)
    fun k hk => by rw [if_pos (show k < 1280 + 32 from hk)]; rfl, encZ_Q] at q3
  have n1 : ∀ g, (encP (addPad vw.s.p .late R.S i (E2E.tab 2960 g))).length = 13320 := fun g => by
    rw [← encZ_P, length_encZ, addPad_tab, lenZ_P]; simp [E2E.tab, lenP]
  have n2 : ∀ g, (encQ (addPad vw.s.q .late R.S i (E2E.tab 1312 g))).length = 3936 := fun g => by
    rw [← encZ_Q, length_encZ, addPad_tab, lenZ_Q]; simp [E2E.tab]
  rw [E, body]
  dsimp only
  exact two_parts p1 q1 p3 q3 (n1 _) (n2 _)
end Resh
end Threshold.JPf
