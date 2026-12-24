import CoordinatorProg.RPick
import Honest.BAsm
import MoulinProg.OOpen
/-! Assemble. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
theorem as_chal {c c' : Sig.NP Int} (t : Tern c.coeff) (t' : Tern c'.coeff) (ha : a.toList = encChal c) (hb : b.toList = encChal c') : a = b ↔ c = c' := by
  refine ⟨fun e => Sig.NP.ext_coeff fun n hn => ?_, fun e => Array.toList_inj.1 (by rw [ha, hb, e])⟩
  have := chal_rd ha hn; have := chal_rd hb hn; have := t n hn; have := t' n hn
  subst e
  omega
theorem as_best {A : Mat} {wt : Nat → Nat → Int} : (best32 A wt).length ≤ 32 ∧ ∀ k ∈ best32 A wt, k < 8192 :=
  ⟨List.length_take_le .., fun _ m => List.mem_range.1 (List.mem_mergeSort.1 (List.mem_of_mem_take m))⟩
attribute [local irreducible] Sig.Assemble.w1Of best32 in
theorem offset_spec (T : Tied O o) {d e w mu : Vec} {wt : Nat → Nat → Int} {c : Sig.NP Int} (hk : ks.size = 64 ∧ Bnd ks 256)
    (B : Best (o.E.xa s.k.ρ) wt ks) (hd : d.toList = encChal c ∧ Tern c.coeff) (he : Pf.IsE e (o.E.xa s.k.ρ)) (hw : IsWt w wt)
    (hm : mu.toList = bytesOf (s.mu o)) : r_offset.Does O [] [ks, d, e, w, mu] fun r _ => r = Hon.offsetOf o s.k s.M wt c ∧ r < 8192 := by
  have se : e.size = 12288 := he.1
  have sw : w.size = 2048 := hw.1.1
  have sm : mu.size = 64 := by rw [size_of_toList hm, E2E.PF.bytesOf_length]
  have sk := hk.1
  have sd := size_chal hd.1
  have bd : Bnd d 256 := Bnd.of_lt (by decide) fun n hn => by rw [chal_rd hd.1 (by omega)]; omega
  obtain ⟨l1, l2⟩ := as_best (A := o.E.xa s.k.ρ) (wt := wt)
  unfold Hon.offsetOf
  unfold Best at B
  generalize best32 _ wt = G at *
  generalize hc0 : c = c0 at *
  vc_start
  vc
  vc_for r < 8192 ∧ (got = 0 → r = 0 ∧ (G.find? fun κ => decide (Hon.chalAt o s.k s.M wt κ = c0)) = (G.drop t).find? fun κ => decide (Hon.chalAt o s.k s.M wt κ = c0)) ∧
    (got ≠ 0 → (G.find? fun κ => decide (Hon.chalAt o s.k s.M wt κ = c0)) = some r)
  · exact ⟨by omega, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_split
    · obtain ⟨r0, f⟩ := i2 hc
      vc_call code_run O (k := t) hk.2 (by omega) (by omega)
      have bt : G[t]? = some k := by rw [h_j_code]; exact B t hi_t
      have kk := l2 k (List.mem_of_getElem? bt)
      obtain ⟨lt, et⟩ := List.getElem?_eq_some_iff.1 bt
      rw [List.drop_eq_getElem_cons lt, et, List.find?_cons] at f
      vc_call high_spec O sz_u he hw kk
      have b16 : Bnd u (2 ^ 4) := AsmCode.w1_bnd h_j_high
      vc_step 3
      have ht := sib_tern O ct.toList
      vc_call narrow.spec O _ _ _ sz_x h_ball ht
      rw [sz_u, Pm.pack_congr h_j_high.2, ← Pm.w1Encode_eq] at h_pack
      have lq : p.toList.length = 1024 := by rw [length_toList']; omega
      rw [Pf.stream_48, T.H _ (by rw [List.length_append, hm, E2E.PF.bytesOf_length]; omega), hm, h_pack] at xof_ct
      have ec : Pf.sib O ct.toList = Hon.chalAt o s.k s.M wt k := by rw [xof_ct, T.sib, take_cut]; rfl
      rw [ec] at ht h_narrow
      have ed : x.toList = encChal (Hon.chalAt o s.k s.M wt k) := h_narrow.toList
      have bx : Bnd x 256 := h_narrow.bnd (by decide) fun _ _ => enc_lt (by decide)
      have q := as_chal ht hd.2 ed hd.1
      vc_step 1
      vc_split
      · vc
        rw [decide_eq_true (q.1 (bit_eq_one.1 (h_same ▸ hc)))] at f
        exact ⟨by omega, nofun, fun _ => f⟩
      · vc
        rw [decide_eq_false fun z => hc (h_same.trans (bit_pos (q.2 z)))] at f
        exact ⟨i1, fun _ => ⟨r0, f⟩, i3⟩
    · vc
      exact ⟨i1, fun z => absurd z hc, i3⟩
  · vc
    refine ⟨?_, inv.1⟩
    by_cases g : got = 0
    · rw [(inv.2.1 g).2, List.drop_of_length_le l1]; exact (inv.2.1 g).1
    · rw [inv.2.2 g]; rfl
open Sig.Encode in
theorem as_enc (ct : List Nat) (z : Nat → Nat → Int) {g g' : Nat → Nat → Bool} (e : ∀ i j, i < 8 → j < 256 → g i j = g' i j) :
    sigEncode ct z g = sigEncode ct z g' := by
  exact sigEncode_congr ct (fun _ _ _ _ => rfl) e
open Sig.Assemble in
theorem as_verdict {A : Mat} {t1 t1' : Nat → Rq} (e : ∀ i, i < 8 → t1 i = t1' i) (c : Sig.NP Int) (zz w : Nat → Nat → Int) (ct : Bytes) :
    AsmCode.verdict A t1 c zz w ct = AsmCode.verdict A t1' c zz w ct := by
  have a : ∀ i, i < 8 → approx A t1 (toq c) zz i = approx A t1' (toq c) zz i := fun i hi => by unfold approx; rw [e i hi]
  have g : ∀ i, i < 8 → hOf A t1 (toq c) zz w i = hOf A t1' (toq c) zz w i := fun i hi => funext fun j => by unfold hOf; rw [a i hi]
  unfold AsmCode.verdict
  rw [as_enc ct zz fun i j hi _ => congrFun (g i hi) j]
  exact Code.ite_iff (and_congr_right fun _ => and_congr (by rw [Hon.asm_weight g]) (forall_congr' fun i => forall_congr' fun hi => by rw [g i hi, a i hi]))
theorem as_pk (k : Key) : k.pk.length = 2592 ∧ IsBytes k.pk :=
  ⟨by rw [Hon.asm_pk, List.length_append, length_rho, Pm.length_pack (by decide)],
    fun b hb => by rw [Hon.asm_pk] at hb; exact (List.mem_append.1 hb).elim (Pm.rho_bytes _ b) (Pm.pack_bytes b)⟩
attribute [local irreducible] Sig.Assemble.w1Of AsmCode.verdict Hon.offsetOf wShift Sig.Assemble.zOf Best in
theorem asm_spec (T : Tied O o) (F : Fix o s pub) (L : Lists s D cb) (c0 : (D.C 0).isSome) (P : Picks D pc) (K : Offs o s D ks) {z : List Fq}
    (hs : sig.size = 4627) (hx : IsV x 1792 (z.getD · 0)) (hg : k = D.chalIx ∧ k < 2 * s.n) : r_asm.Does O [k] [sig, x, pub, cb, pc, ks] fun r out =>
      r = bit (asm o s D z ≠ []) ∧ (asm o s D z ≠ [] → (out 0).toList = asm o s D z) := by
  obtain ⟨eρ, eμ, -⟩ := pk_rho F
  have sc := L.1
  have sp := F.size
  have n3 := F.hd.ok
  have s1 := P.1
  have s2 := K.1
  have sx := hx.size
  obtain ⟨rfl, g2⟩ := hg
  generalize hz : z = z0 at *
  vc_start
  vc_step 2
  have ej : j = D.chalIx / 2 := by omega
  have lj : j < s.n := by omega
  rw [eρ, T.xa] at h_expandA
  vc_call fun x h => offsets.spec O x _ _ h h_expandA
  vc_call spot_spec O T F L c0 size_zeros size_zeros h_expandA lj
  obtain ⟨ey, ew⟩ := h_r_spot
  vc_call offset_spec O T ⟨size_slice (by omega), K.2.1.slice⟩ (K.2.2 c0 j lj) (P.2.2.2 D.chalIx (by omega)) h_offsets ew eμ
  obtain ⟨ek, kk⟩ := h_r_offset
  vc_call unpack_spec O Md.q (a := Lang.zeros 1792) (s := slice pub (40960 + 5376 * j) 5376) (n := 1792) (l := tab 1792 (s.yp j)) size_zeros (size_slice (by omega)) (by rw [length_tab])
    (by rw [F.yp j (by omega), encZ_Q]; exact List.prefix_refl _) (by decide)
  vc_call vadd_spec O Md.q hx h_j_unpack
  generalize hy : o.H (gPt (val D 0 0) j) = y0 at ey
  have by' : Bnd y 256 := Pf.bnd_of_bytes ey (Pf.bytesOf_lt _)
  vc_for IsV v 1792 fun m => z0.getD m 0 + s.yp j m + if m < 512 + n then ((offs y0 m : Int) : Fq) else 0
  · refine h_j_vadd.congr fun m hm => ?_
    rw [sf_get hm]
    split
    · rw [offs, if_neg (by omega)]; exact (Lean.Grind.Semiring.add_zero _).symm
    · exact (Lean.Grind.Semiring.add_zero _).symm
  · have v1 := inv.get (i := 512 + n) (by omega)
    have ob := off_bit ey hi_n
    vc_call j_add.spec O (p := Fields.q) _ _ Md.q (inv.bnd _) (ob ▸ val_lt _)
    vc
    refine ⟨by simp [sz_v], fun m hm => ?_⟩
    beta_goal
    by_cases e : m = 512 + n
    · rw [e, rd_wr_same (by omega), if_pos (by omega)]
      refine eq_val h_j_add.1 (h_j_add.2.trans ?_)
      rw [ob, v1, nat_val, nat_val, if_neg (by omega), Lean.Grind.Semiring.add_zero]
    · rw [rd_wr_ne e, inv.get hm]
      by_cases c : m < 512 + n
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
  have hv : Coefs v 7 (polyQ (fun m => z0.getD m 0 + s.yp j m + ((offs y0 m : Int) : Fq)) 0) := coefs_of (k := 7) (inv.congr fun m _ => by
    rw [Nat.zero_add]
    split
    · rfl
    · rw [offs, if_neg (by omega)]; rfl)
  have bv : Bnd v (2 ^ 32) := inv.bnd.mono (by decide)
  vc_step 1
  vc_call high_spec O size_zeros h_offsets ew kk
  have b16 : Bnd u (2 ^ 4) := AsmCode.w1_bnd h_j_high
  vc_step 3
  have sk : (slice pub 8192 2592).size = 2592 := size_slice (by omega)
  have N := AsmCode.assemble_bytes O sig v A (slice pub 8192 2592) ct c u k _ _ _ _ hs hv h_expandA (by omega) (Pf.bnd_of_bytes F.pk (as_pk _).2)
    sz_ct (Pf.bnd_of_bytes xof_ct (Lang.stream_lt _ _ _ _)) h_ballt h_j_high kk
  rw [slice_all sk] at N
  vc_call N
  vc
  rw [sz_u, Pm.pack_congr h_j_high.2, ← Pm.w1Encode_eq] at h_pack
  have lq : p.toList.length = 1024 := by rw [length_toList']; omega
  rw [Pf.stream_48, T.H _ (by rw [List.length_append, eμ, E2E.PF.bytesOf_length]; omega), eμ, h_pack] at xof_ct
  obtain ⟨r1, r2⟩ := h_assemble
  have e : (slice sig 0 (4627 * ok)).toList = asm o s D z0 := by
    rw [r2, F.pk, as_verdict (t1' := Hon.high1 s.k) fun i hi => by have := Hon.asm_t1 s.k [] hi; rwa [List.append_nil] at this, xof_ct, T.sib, take_cut,
      ek, ← hy, ej]
    rfl
  rw [← e]
  rcases (show ok = 0 ∨ ok = 1 by omega) with rfl | rfl
  · rw [slice_zero]; exact ⟨(bit_neg fun g => g rfl).symm, fun g => absurd rfl g⟩
  · rw [slice_all sz_sig]
    exact ⟨(bit_pos (p := sig.toList ≠ []) fun g => by have := size_of_toList g; rw [sz_sig] at this; cases this).symm, fun _ => rfl⟩
end Threshold.RPf
