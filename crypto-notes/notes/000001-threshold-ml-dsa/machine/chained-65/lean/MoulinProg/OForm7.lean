import MoulinProg.OFormD
import MoulinProg.SSeal
import MoulinProg.OAid
/-! The late coin, the first message, and the own entry. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem seed_spec {b : Vec} {n : Nat} (c : HCtx U P hd sx) (hb : b.size = 45) (hn : n < 24) {f : Nat → FP}
    (h : W8 sx (extAt (U.par P.hd) + 8 * xs (U.par P.hd) * n) 10 f) :
    j_seed.Does O [n] [b, sx, hd] fun _ out => (out 0).toList = encP (tab 10 f) := by
  have bp := batch_places c.ok c.batch.1
  have sh := c.par.size
  have bs := c.room.2.2
  have s1 := h.1
  have T4 : n < 32 := by omega
  have w := Wd.cut (w8_iff.1 h) (m := 10) (Nat.le_refl _)
  vc_start
  vc_call extat_spec O c T4
  subst h_j_extat
  vc_call ld_spec O Md.P size_zeros w bs.slice (by decide)
  vc_call pack_spec O Md.P h_j_ld (by rw [hb]; rfl) (by decide)
  vc
  rw [h_j_pack, encZ_P]
theorem ext_seed {n : Nat} (h : Ext U P n sx 0) : W8 sx (extAt (U.par P.hd) + 8 * xs (U.par P.hd) * n) 10 fun e => P.out.p (xb + 8192 * n + e) := by
  have := (w8_iff.1 h).sub (k := 0) (m := 10) (by unfold xs; omega)
  rw [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at this
  exact this.congr fun i _ => by rw [Nat.zero_add]
theorem seed_body (n : Nat) : body (seedOf P n) = encP (tab 10 fun e => P.out.p (xb + 8192 * n + e)) ∧ (body (seedOf P n)).length = 45 ∧
    (seedOf P n).Len (10, 0) := by
  have l : (seedOf P n).Len (10, 0) := ⟨length_tab .., rfl⟩
  exact ⟨List.append_nil _, by rw [length_body, l.1, l.2]; rfl, l⟩
theorem others_len (c : HCtx U P hd sx) : ((U.par P.hd).S.filter (· ≠ P.i)).length + 1 = (U.par P.hd).S.length := by
  have nd : (U.par P.hd).S.Nodup := c.ok.S_sorted.imp fun x => Fin.ne_of_lt x
  have e : (U.par P.hd).S.filter (· ≠ P.i) = (U.par P.hd).S.erase P.i := by
    rw [nd.erase_eq_filter]; exact List.filter_congr fun x _ => by by_cases e : x = P.i <;> simp [e]
  have := List.length_pos_of_mem c.batch.2
  rw [e, List.length_erase_of_mem c.batch.2]; omega
theorem form1_spec (T : Tied O o) {th next : Vec} {n y : Nat} {a b : Y} (c : FCtx o U P rid hd sx ks x) (hn : n < 24) (h : Ext U P n sx 0)
    (ht : th.toList = bytesOf a ∧ next.toList = bytesOf b) (hy : y + 48 ≤ outEnd (U.par P.hd)) :
    j_form1.Does O [n, y, x] [sx, hd, ks, th, next] fun r out =>
      let G := (P.at U).G.filter (· ≠ P.i); let m := outOf (sealed o P a none G [] ({ ent := seedOf P n }, tagsFor o U P b .wListed fun _ => seedOf P n) [])
      r = m.length ∧ r ≤ 20000 ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x m ∧ Has (out 0) y (sumKey o P a none G) ∧
        (sumKey o P a none G).length = 48 ∧ ∀ z, (z < y ∨ y + 48 ≤ z) → (z < x ∨ x + 20000 ≤ z) → rd (out 0) z = rd sx z := by
  have nu := c.toHCtx.nums
  have sh := c.par.size
  have bh := c.par.bnd
  have bs := c.room.2.2
  have ro := c.room
  have fr := c.free
  have ol := others_len c.toHCtx
  have sb := seed_body (P := P) n
  obtain ⟨sk0, bk⟩ := c.ks_ok
  have n7 := nu.2.2.2.1
  have eG := nu.2.2.2.2.2.2.2.2.2.2.2.1
  have eT := nu.2.2.2.2.2.2.2.2.2.2.2.2
  have pl : (U.par P.hd).S.length ≤ (U.par P.hd).places.length := by simp [Par.places]
  have sa : th.size = 64 := by rw [size_of_toList ht.1]; simp [bytesOf]
  have sn : next.size = 64 := by rw [size_of_toList ht.2]; simp [bytesOf]
  have sp : span (U.par P.hd) 0 (U.par P.hd).S.length = (U.par P.hd).S := eT
  obtain ⟨L, hL⟩ : ∃ L, L = tagsFor o U P b .wListed fun _ => seedOf P n := ⟨_, rfl⟩
  rw [← hL, eG]
  have pe : plain (({ ent := seedOf P n } : Msg), L) [] = List.replicate 48 0 ++ (body (seedOf P n) ++ tagBytes L) := by
    rw [plain, (encM_tags L _).1]; simp
  vc_start
  vc_step 2
  vc_call seed_spec O c.toHCtx size_zeros hn (ext_seed h)
  rw [← sb.1] at h_j_seed
  have by1 : IsBytes (body (seedOf P n)) := by rw [sb.1, ← encZ_P]; exact encZ_bytes _
  have bb : Bnd b 256 := Pf.bnd_of_bytes h_j_seed by1
  have z48 : (slice sx x 48).size = 48 := size_slice (by omega)
  vc
  rw [z48]
  obtain ⟨s, es⟩ : ∃ s, splice (splice sx x (zeros 48)) (x + 48) b = s := ⟨_, rfl⟩
  have s1 : s.size = sx.size := by rw [← es, size_splice, size_splice]
  have s2 : Bnd s 256 := es ▸ (bs.splice (Bnd.zeros (by decide))).splice bb
  have s3 : Has s (x + 48) (body (seedOf P n)) := by rw [← es, ← h_j_seed]; exact Has.splice (by rw [size_splice]; omega)
  have s4 : Has s x (List.replicate 48 0) := has_iff.2 ⟨by rw [List.length_replicate]; omega, fun k hk => by
    rw [List.length_replicate] at hk
    rw [← es, rd_splice_out (by omega), rd_splice_in (by omega) (by rw [size_zeros]; omega) (by omega), rd_zeros, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, if_pos hk]; rfl⟩
  have s5 : ∀ z, z < x ∨ x + 93 ≤ z → rd s z = rd sx z := fun z hz => by
    rw [← es, rd_splice_out (by omega), rd_splice_out (by rw [size_zeros]; omega)]
  rw [es]
  clear es
  have nm1 : (wr (zeros 1) 0 13).toList = encTn .wListed := by decide +kernel
  have N := otags_spec O T (R := U.par P.hd) (P := P) (name := .wListed) (v := seedOf P n) (s := 0) (src := x + 48) (buf := x) (x := x + 93)
    (sx := s) (n := (U.par P.hd).S.length) c.par ⟨c.ok.f_pos, c.ok.f_le⟩ ⟨pl, by omega⟩ ⟨sk0, bk⟩ ht.2 ⟨nm1, trivial⟩ s3 s2
    ⟨by rw [sb.2.2.1]; decide, by rw [sb.2.2.2]; decide⟩ (Nat.zero_le _) (fun g => absurd g (by decide)) ⟨by omega, by omega, by omega⟩
    (by rw [eT]; exact c.pk)
  rw [sb.2.2.1, sb.2.2.2] at N
  vc_call Does.args O N _ _ (by rw [n7]) rfl
  clear N
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h_j_otags
  have eL : mkTags o P b_0 ((((U.par P.hd).places.take (U.par P.hd).S.length).filter (· ≠ P.i)).map fun j =>
      (Tn.wListed, j, if 0 = 1 then syms (U.par P.hd).f (seedOf P n) j else seedOf P n)) = L := by
    rw [hL, Spec.tagsFor, eG, eT]; rfl
  rw [eL] at t1 t2 t5
  have lp := congrArg List.length pe
  simp only [List.length_append, List.length_replicate, sb.2.1] at lp
  have tx := has_append.2 ⟨s4.keep t3 fun k _ h2 => t6 k (.inl (by rw [List.length_replicate] at h2; omega)) (.inl rfl),
    by rw [List.length_replicate]; exact has_append.2 ⟨s3.keep t3 fun k _ h2 => t6 k (.inl (by omega)) (.inl rfl), by rw [sb.2.1]; exact t5⟩⟩
  rw [← pe] at tx
  have N := j_seal.spec O T (U.par P.hd) P a none false _ [] _ (zeros 48) ks hd th 0 (U.par P.hd).S.length x_0 c.par (by omega) (by omega) ⟨sk0, bk⟩
    size_zeros ht.1 t4 (by omega) (by rw [sp]; exact c.pk)
    ⟨by rw [sp, show x_0 + (48 + 64 * false.toNat) * ((U.par P.hd).S.filter (· ≠ P.i)).length = x by simp only [Bool.toNat_false]; omega]; exact tx, by omega⟩
  rw [sp] at N
  vc_call Does.args O N _ _ (by
    rw [n7, show (U.par P.hd).S.length - 1 = ((U.par P.hd).S.filter (· ≠ P.i)).length by omega, show z - x = _ from (by omega : _ = (plain (({ ent := seedOf P n } : Msg), L) []).length)]; rfl) rfl
  clear N
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := h_j_seal
  simp only [Bool.false_eq_true, if_false, Bool.toNat_false] at u3 u4 u5
  vc
  dsimp only
  generalize outOf (sealed o P a none ((U.par P.hd).S.filter (· ≠ P.i)) [] (({ ent := seedOf P n } : Msg), L) []) = m at u3 u4 u5 ⊢
  have lk : (sumKey o P a none ((U.par P.hd).S.filter (· ≠ P.i))).length = 48 := by rw [← u6, length_toList', u7]
  refine ⟨by omega, by omega, by rw [size_splice]; omega, u2.splice u8, u3.keep size_splice fun k _ _ => by rw [rd_splice_out (by omega)],
    by rw [← u6]; exact Has.splice (by omega), lk, fun k h1 h2 => ?_⟩
  rw [rd_splice_out (by omega), u5 k (by omega), t6 k (by omega) (.inl rfl), s5 k (by omega)]
theorem mine_and {a b : Prop} {_ : Decidable a} {_ : Decidable b} : bit a &&& bit b = bit (a ∧ b) := by
  by_cases h : a <;> by_cases h' : b <;> simp [bit, h, h']
theorem ld_raw {a s : Vec} (ha : a.size = 10) (hs : s.size = 80) (bs : Bnd s 256) :
    j_ld.Does O [] [a, s] fun _ out => (out 0).size = 10 ∧ Bnd (out 0) (2 ^ 64) ∧ ∀ i, i < 10 → rd (out 0) i = Num.le s.toList (8 * i) 8 := by
  vc_start
  vc_for ∀ k, k < i → rd a k = Num.le s.toList (8 * k) 8 ∧ rd a k < 2 ^ 64
  · exact fun _ h => absurd h (Nat.not_lt_zero _)
  · vc
    intro k hk
    rw [rd_wr]; split
    · next q => rw [q.1]; exact ⟨by rw [h_load64.1, le_slice_zero (Nat.le_refl _)], h_load64.2⟩
    · exact inv k (by omega)
  · vc
    exact ⟨by omega, Bnd.of_lt (by decide) fun k hk => (inv k (by omega)).2, fun k hk => (inv k (by omega)).1⟩
/-- al: the process is alive; else the words of the late coin need not hold values. -/
theorem mine_spec {t y : Nat} {φ : RPhase} {g : Got} {inp ix : Vec} {al : Prop} (c : HCtx U P hd sx) (h : Ent U P V φ.I pub (entry t)) (ha : PhaseAt V t φ pub)
    (hφ : φ.over = false ∧ 1 ≤ φ.r ∧ φ.r < 3 ∧ t < 24) (hl : Located (phasePlan U P φ) g inp ix) (hy : y + 48 ≤ sx.size)
    (hs : al → φ.r = 1 → Ext U P (phNo φ.I) sx 0 ∧ (P.psk.getD t []).length = 48 ∧ Has sx y (P.psk.getD t [])) :
    j_mine.Does O [entry t, data t, φ.r, y] [sx, pub, hd, inp, ix] fun r _ => r ≤ 1 ∧ (al → r = bit (Mine P t φ g)) := by
  have nu := c.nums
  have sh := c.par.size
  have bh := c.par.bnd
  have bs := c.room.2.2
  have ro := c.room
  have bp := batch_places c.ok c.batch.1
  obtain ⟨a1, a2, a3, bq⟩ := h.at'
  have si := hl.size
  have bi := hl.bnd
  have sm := hl.small
  have me : P.i ∈ (P.at U).G := nu.2.2.2.2.2.2.2.2.2.2.2.1 ▸ c.batch.2
  have le := (hl.fits.2.2.2.2.1 P.i).1
  have hb := (hl.parts P.i).1
  have n2 := nu.1
  have i8 : rd hd 2 < 256 := bh _
  have e3 := h.set.2.1
  have e2 := h.set.1
  have sm3 := h.small.2.2
  have x1 : 8 * xs (U.par P.hd) * (phNo φ.I + 1) ≤ 8 * xs (U.par P.hd) * 24 := Nat.mul_le_mul_left _ sm3
  have x2 : 10 ≤ xs (U.par P.hd) := by unfold xs; omega
  rw [Nat.mul_add] at x1
  have en : entry t = 14592 + 256 * t ∧ data t = 22784 + 2048 * t := ⟨rfl, rfl⟩
  rw [← n2] at hb
  vc_start
  vc_step 1
  vc_split
  · have pp : phasePlan U P φ = echoPlan U P (10, 0) 48 0 := if_pos hc
    have l8 : (g.1.x.com.ents P.i).Len (10, 0) := by rw [pp] at le; simpa only [echoPlan, on, if_pos me] using le
    have h1 := hb.1
    have h2 := h1.slice
    have h3 := h1.1
    rw [length_encP, l8.1, show lenP 10 = 45 from rfl] at h2 h3
    have cu := hl.cuts
    rw [pp] at cu
    have k5 : rd ix 5 + 48 ≤ inp.size := by have := cu.2.1; have := cu.2.2.1; have := cu.2.2.2.1; simp only [echoPlan] at *; omega
    have k6 : (slice inp (rd ix 5) 48).toList = g.2.1 := by rw [toList_slice]; exact cu.2.2.2.2.2.2.2.2.2.1
    clear cu
    vc_call Does.args O (extat_spec O c (n := phNo φ.I) (by omega)) _ _ (by rw [e3]) rfl
    vc_call ld_raw O size_zeros (size_slice (by omega)) bs.slice
    obtain ⟨v1, v2, v3⟩ := h_j_ld
    have N := unpack_spec O Md.P (l := (g.1.x.com.ents P.i).p) (n := 10) (a := zeros 10) (s := slice inp (rd ix (8 + rd hd 2)) 45) size_zeros
      ((size_slice h3).trans (by decide)) (Nat.le_of_eq l8.1.symm) (by rw [h2, encZ_P]; exact List.prefix_refl _) (by decide)
    vc_call N
    clear N
    have w1 := h_j_unpack.size
    have w2 : Bnd u (2 ^ 64) := h_j_unpack.bnd.mono (by decide)
    vc
    rw [hok, h_j_same, h_same, mine_and]
    refine ⟨bit_le, fun lv => bit_congr ?_⟩
    obtain ⟨q1, q2, q3⟩ := hs lv hc
    have q4 := (Wd.cut (w8_iff.1 (ext_seed q1)) (m := 10) (Nat.le_refl _)).2
    have q5 := q3.slice
    rw [q2] at q5
    rw [Mine, if_pos hc]
    refine and_congr ⟨fun e => ?_, fun e => ?_⟩ ⟨fun e => by rw [← k6, ← q5, e], fun e => Array.toList_inj.1 (by rw [k6, q5, e])⟩
    · refine body_inj l8 (seed_body _).2.2 ?_
      have q0 : (g.1.x.com.ents P.i).q = [] := List.length_eq_zero_iff.1 l8.2
      rw [(seed_body _).1, body, q0]
      refine (List.append_nil _).trans (congrArg encP (List.ext_getElem (by rw [l8.1, length_tab]) fun k k1 k2 => ?_))
      have k8 : k < 10 := Nat.lt_of_lt_of_eq k1 l8.1
      have a := h_j_unpack.get k8
      rw [← e, v3 k k8, h_j_extat, ← Nat.zero_add (8 * k), q4 k k8] at a
      simp only [tab, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k1] at a
      rw [← nat_val (g.1.x.com.ents P.i).p[k], ← nat_val (P.out.p _), a]; rfl
    · refine Array.ext (by omega) fun k k1 k2 => ?_
      have k8 : k < 10 := by omega
      rw [← rd_of_lt k1, ← rd_of_lt k2, v3 k k8, h_j_extat, ← Nat.zero_add (8 * k), q4 k k8, h_j_unpack.get k8, e]
      simp [seedOf, tab, k8]
  · obtain ⟨-, -, -, r2, r3⟩ := ha.live hφ.1
    obtain ⟨m1, -⟩ := r2 (by omega)
    obtain ⟨m2, m3⟩ := r3 (by omega)
    have pp : phasePlan U P φ = echoPlan U P (φ.picks.length, 0) 0 0 := if_neg hc
    have l8 : (g.1.x.com.ents P.i).Len (φ.picks.length, 0) := by rw [pp] at le; simpa only [echoPlan, on, if_pos me] using le
    have n4 := h.shape.2.2.1
    have b1 : (body φ.sent).length = 9 * rd pub (entry t + 2) := by
      rw [length_body, m2.1, m2.2, e2, m1]; unfold lenP; omega
    have b2 : (body (g.1.x.com.ents P.i)).length = 9 * rd pub (entry t + 2) := by
      rw [length_body, l8.1, l8.2, e2, m1]; unfold lenP; omega
    have u1 := m3.slice
    have u2 := hb.body.slice
    have s1 := m3.1
    have s2 := hb.body.1
    rw [b1] at u1 s1
    rw [b2] at u2 s2
    vc
    rw [h_same]
    refine ⟨bit_le, fun _ => bit_congr ?_⟩
    rw [Mine, if_neg hc]
    exact ⟨fun e => body_inj l8 m2 (by rw [← u1, ← u2, e]), fun e => Array.toList_inj.1 (by rw [u1, u2, e])⟩
end Threshold.JPf
