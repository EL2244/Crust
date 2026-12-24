import MoulinProg.OForm7
import MoulinProg.OSealU
/-! The first message of a phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

/-- The first message of a phase with the number n, on the hashes a and b. -/
noncomputable def firstMsg (o : Ops) (U : Setup) (P : SP) (a b : Y) (ms : Bytes) (n : Nat) : RAns K :=
  let m := plain (({ ent := seedOf P n } : Msg), tagsFor o U P b .wListed fun _ => seedOf P n) []
  .sealed ((mates U P.hd P.i).map fun j => (j, derive o (P.pk j) (.vtag P.i j a none))) []
    (xorB m ((o.ro (.key (sumKey o P a none (RO.bound U P.hd P.i ms)) (.stream a P.i none))).take m.length))
theorem form1_spec (T : Tied O o) {th next u : Vec} {n y : Nat} {a b : Y} {ms : Bytes} (c : FCtx o U P rid hd sx ks x) (hn : n < 24) (h : Ext U P n sx 0)
    (ht : th.toList = bytesOf a ∧ next.toList = bytesOf b) (hy : y + 64 ≤ outEnd (U.par P.hd)) (hu : u.size = 16 ∧ Bnd u 256)
    (eu : inMask u.toList 0 = inMask ms 0) :
    j_form1.Does O [n, y, x] [sx, hd, ks, th, next, u] fun r out =>
      let m := outOf (firstMsg o U P a b ms n); let sk := sumKey o P a none (RO.bound U P.hd P.i ms)
      r = m.length ∧ r ≤ 20000 ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x m ∧ Has (out 0) y sk ∧
        sk.length = 64 ∧ ∀ z, (z < y ∨ y + 64 ≤ z) → (z < x ∨ x + 20000 ≤ z) → rd (out 0) z = rd sx z := by
  have nu := c.toHCtx.nums
  have sh := c.par.size
  have bh := c.par.bnd
  have bs := c.room.2.2
  have ro := c.room
  have fr := c.free
  have ol : (mates U P.hd P.i).length + 1 = (U.par P.hd).S.length := others_len c.toHCtx
  have su := hu.1
  have n2 := nu.1
  have sb := seed_body (P := P) n
  obtain ⟨sk0, bk⟩ := c.ks_ok
  have n7 := nu.2.2.2.1
  have eG := nu.2.2.2.2.2.2.2.2.2.2.2.1
  have eT := nu.2.2.2.2.2.2.2.2.2.2.2.2
  have pl : (U.par P.hd).S.length ≤ (U.par P.hd).places.length := by simp [Par.places]
  have sa : th.size = 64 := by rw [size_of_toList ht.1]; simp [bytesOf]
  have sn : next.size = 64 := by rw [size_of_toList ht.2]; simp [bytesOf]
  obtain ⟨L, hL⟩ : ∃ L, L = tagsFor o U P b .wListed fun _ => seedOf P n := ⟨_, rfl⟩
  obtain ⟨SK, hSK⟩ : ∃ s, s = sumKey o P a none (RO.bound U P.hd P.i ms) := ⟨_, rfl⟩
  obtain ⟨VT, hVT⟩ : ∃ s, s = (mates U P.hd P.i).flatMap fun j => derive o (P.pk j) (.vtag P.i j a none) := ⟨_, rfl⟩
  have lv : VT.length = 64 * (mates U P.hd P.i).length := by rw [hVT]; exact Seal.len_flat _ _ 64 fun _ => Seal.len_take ..
  have eS : outOf (firstMsg o U P a b ms n) = VT ++ xorB (plain (({ ent := seedOf P n } : Msg), L) [])
      ((o.ro (.key SK (.stream a P.i none))).take (plain (({ ent := seedOf P n } : Msg), L) []).length) := by
    rw [hVT, hSK, hL]; simp [outOf, firstMsg, List.flatMap_def, Function.comp_def]
  dsimp only
  rw [eS, ← hSK]
  clear eS
  have pe : plain (({ ent := seedOf P n } : Msg), L) [] = List.replicate 64 0 ++ (body (seedOf P n) ++ tagBytes L) := by
    rw [plain, (encM_tags L _).1]; simp
  vc_start
  vc_step 2
  vc_call seed_spec O c.toHCtx size_zeros hn (ext_seed h)
  rw [← sb.1] at h_j_seed
  have by1 : IsBytes (body (seedOf P n)) := by rw [sb.1, ← encZ_P]; exact encZ_bytes _
  have bb : Bnd b 256 := Pf.bnd_of_bytes h_j_seed by1
  have z48 : (slice sx x 64).size = 64 := size_slice (by omega)
  vc
  rw [z48]
  obtain ⟨s, es⟩ : ∃ s, splice (splice sx x (zeros 64)) (x + 64) b = s := ⟨_, rfl⟩
  have s1 : s.size = sx.size := by rw [← es, size_splice, size_splice]
  have s2 : Bnd s 256 := es ▸ (bs.splice (Bnd.zeros (by decide))).splice bb
  have s3 : Has s (x + 64) (body (seedOf P n)) := by rw [← es, ← h_j_seed]; exact Has.splice (by rw [size_splice]; omega)
  have s4 : Has s x (List.replicate 64 0) := has_iff.2 ⟨by rw [List.length_replicate]; omega, fun k hk => by
    rw [List.length_replicate] at hk
    rw [← es, rd_splice_out (by omega), rd_splice_in (by omega) (by rw [size_zeros]; omega) (by omega), rd_zeros, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, if_pos hk]; rfl⟩
  have s5 : ∀ z, z < x ∨ x + 109 ≤ z → rd s z = rd sx z := fun z hz => by
    rw [← es, rd_splice_out (by omega), rd_splice_out (by rw [size_zeros]; omega)]
  rw [es]
  clear es
  have nm1 : (wr (zeros 1) 0 13).toList = encTn .wListed := by decide +kernel
  have N := otags_spec O T (R := U.par P.hd) (P := P) (name := .wListed) (v := seedOf P n) (s := 0) (src := x + 64) (buf := x) (x := x + 109)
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
  generalize plain (({ ent := seedOf P n } : Msg), L) [] = m at tx lp ⊢
  have N := sealu_spec O T (x := x_0) (sk := zeros 64) (c.toHCtx.keep ⟨t3.trans s1, t4⟩) ⟨sk0, bk⟩ size_zeros ht.1 hu c.pk (by omega)
  rw [eu, ← hVT] at N
  vc_call N
  clear N
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := h_j_sealu
  have u8 : sk.toList = SK := u5.trans hSK.symm
  have N := j_cover.spec O T a P.i none m _ sk th x ⟨u6, u7⟩ ht.1 ⟨tx.keep u1 fun k _ _ => u4 k (by omega), by omega⟩ u2 (by omega)
  vc_call Does.args O N _ _ (by rw [n2, show z - x = m.length by omega]; rfl) rfl
  clear N
  obtain ⟨c1, c2, c3, c4⟩ := h_j_cover
  rw [u8] at c3
  have lz : (xorB m ((o.ro (.key SK (.stream a P.i none))).take m.length)).length = m.length := by simp [xorB, Seal.len_take]
  generalize xorB m ((o.ro (.key SK (.stream a P.i none))).take m.length) = Z at c3 lz ⊢
  have w1 := has_append.2 ⟨u3.keep c1 fun k _ _ => c4 k (by omega), by rw [show x_0 + VT.length = x by omega]; exact c3⟩
  have lw : (VT ++ Z).length = VT.length + Z.length := List.length_append
  vc
  refine ⟨by omega, by omega, by rw [size_splice]; omega, c2.splice u7, w1.keep size_splice fun k _ _ => by rw [rd_splice_out (by omega)],
    by rw [← u8]; exact Has.splice (by omega), by rw [← u8, length_toList', u6], fun k h1 h2 => ?_⟩
  rw [rd_splice_out (by omega), c4 k (by omega), u4 k (by omega), t6 k (by omega) (.inl rfl), s5 k (by omega)]
end Threshold.JPf
