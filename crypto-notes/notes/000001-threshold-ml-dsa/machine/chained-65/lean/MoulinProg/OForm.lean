import MoulinProg.OTests2
import MoulinProg.OTests3
import MoulinProg.OForm2
import MoulinProg.OForm3
import MoulinProg.OForm4
import MoulinProg.OForm7
import MoulinProg.OForm8
import MoulinProg.OForm9
import MoulinProg.OAid
/-! The message after a reply in a phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem left_wide {R : Par} {as ts ns : List Nat} {a b : Vec} (h : Rests R as ts ns 0 0 a b) (l : Nat) : Rests R as ts ns l l a b :=
  ⟨h.1, h.2.1, fun z p q r _ => h.2.2 z p q r (.inr (Nat.zero_le _))⟩
theorem left_keeps {R : Par} {a b : Vec} {l u : Nat} (h : Keeps a b l u) (bb : Bnd b 256) : Rests R [] [] [] l u a b :=
  ⟨h.1, bb, fun z _ _ _ q => h.2 z q⟩
theorem form_two (T : Tied O o) {th a : Vec} {y : Y} {L : List (Sig.NP Int)} (f : FCtx o U P rid hd sx ks x) (h : Ent U P V I pub e)
    (hL : L.length = 2 * (nonces I).length ∧ Has pub d (L.flatMap encChal) ∧ (∀ z ∈ L, Tern z.coeff) ∧ pub.size < 2 ^ 41)
    (hs : (∀ a ∈ nonces I, Att P a sx 0) ∧ ∀ u ∈ kitsOf V I, NonceKit U P u sx 0) (sa : a.size = 10) (ht : th.toList = bytesOf y) :
    j_form3.Does O [e, d, 1, x] [sx, pub, hd, ks, th, a] fun r out =>
      let m := body (vOf o P V I L) ++ tagBytes (tagsFor o U P y (.gv L) fun _ => vOf o P V I L)
      r = m.length ∧ r ≤ 60000 ∧ Has (out 0) x m ∧ Rests (U.par P.hd) [] [] [] x (x + 60000) sx (out 0) := by
  obtain ⟨-, n3, -, n7, -, -, n7', -, f1, f2, -, g1, g2⟩ := f.toHCtx.nums
  have lv := vOf_len (o := o) h hL.1
  have lb := length_body (vOf o P V I L)
  have fv := formv_spec O f h hL hs
  have e2 := h.set.1
  have a1 := h.at'
  have l4 := h.shape.2.2.1
  have r1 := f.free
  have r2 := f.room
  have sk := f.ks_ok.1
  have bk := f.ks_ok.2
  have sh := f.par.size
  have bh := f.par.bnd
  have st : th.size = 64 := by rw [size_of_toList ht]; simp [bytesOf]
  have q1 : (vOf o P V I L).p.length = L.length := lv.1
  have q2 : (vOf o P V I L).q.length = 0 := lv.2
  rw [q1, q2] at lb
  have lp : lenP L.length ≤ 27 := by unfold lenP; omega
  have tg := fun (s nm : Vec) q1 q2 q3 q4 => otags_spec O T (R := U.par P.hd) (P := P) (y := y) (name := .gv L) (v := vOf o P V I L) (sx := s) (ks := ks)
    (nm := nm) (s := 0) (src := x) (buf := x) (x := x + lenP L.length) (n := (U.par P.hd).S.length) f.par ⟨f.ok.f_pos, f.ok.f_le⟩ (signers_le f.ok) f.ks_ok ht
    q1 q2 q3 (by omega) (Nat.zero_le _) (fun c => by omega) q4 (by rw [g2]; exact f.pk)
  rw [q1, q2, g2, ← g1] at tg
  simp only [show ¬ (0 = 1) by decide, if_false] at tg
  rw [Spec.tagsFor]
  generalize vOf o P V I L = v0 at *
  clear lv hs
  vc_start
  vc_step 2
  vc_split
  · vc_call fv
    obtain ⟨k1, k2, k3⟩ := h_j_formv
    have k4 := k1.1
    vc_call Does.args O (name_spec O (nm := zeros 1538) (r := 2) (m := n) (d := d) (L := L) size_zeros a1.2.2.2 hL.2.2.2
      fun _ => ⟨by omega, by omega, hL.2.1, hL.2.2.1⟩) _ _ rfl rfl
    obtain ⟨m1, m2, m3, m4⟩ := h_j_name
    rw [if_pos rfl] at m3 m4
    vc_step 1
    have j1 := h_j_bytes.1
    rw [show lenZ 16291530649 n = lenP n from lenZ_P _, show n = L.length by omega] at j1
    vc_call Does.args O (tg _ _ ⟨m3, m4⟩ k3 k2 ⟨by omega, by omega, by omega⟩) _ _ (by simp only [n7, j1, show n = L.length by omega, g1]) rfl
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h_j_otags
    vc
    dsimp only
    rw [List.length_append]
    refine ⟨by omega, by omega, has_append.2 ⟨k3.keep t3 fun u _ _ => t6 u (.inl (by omega)) (.inl trivial), by rw [lb]; exact t5⟩, by omega, t4, fun z _ _ _ q => ?_⟩
    rw [t6 z (by omega) (.inl trivial), k1.2 z (by omega)]
  · omega
theorem form_three (T : Tied O o) {th a : Vec} {L : List (Sig.NP Int)} {vs : List FP} (f : FCtx o U P rid hd sx ks x) (h : Ent U P V I pub e)
    (hL : L.length = 2 * (nonces I).length ∧ Has pub d (L.flatMap encChal) ∧ (∀ z ∈ L, Tern z.coeff) ∧ pub.size < 2 ^ 41)
    (hs : (∀ a ∈ nonces I, Att P a sx 0) ∧ (∀ u ∈ kitsOf V I, NonceKit U P u sx 0) ∧ Ext U P (phNo I) sx 0)
    (ha : a.size = 10 ∧ vs.length = 2 * (nonces I).length ∧ ∀ n, n < vs.length → rd a n = (vs.getD n 0).val) (st : th.size = 64) :
    j_form3.Does O [e, d, 2, x] [sx, pub, hd, ks, th, a] fun r out =>
      let m := body (chalIxOf o U P V I vs) ++ (encRespsOf o U P I L).flatten
      r = m.length ∧ r ≤ 60000 ∧ Has (out 0) x m ∧ Rests (U.par P.hd) [] (kitsOf V I) [phNo I] x (x + 60000) sx (out 0) := by
  obtain ⟨-, -, -, n7, -, -, n7', -⟩ := f.toHCtx.nums
  have e3 := h.set.2.1
  have a1 := h.at'
  have p32 : phNo I < 32 := h.shape.1.2.2.2.2.1
  have r1 := f.free
  have r2 := f.room
  have sk := f.ks_ok.1
  have sh := f.par.size
  have bh := f.par.bnd
  have sa := ha.1
  have hb := f.batch.1
  vc_start
  vc_step 2
  vc_split
  · omega
  vc_call nu_spec O (nu := zeros 6) f.toHCtx h size_zeros hs.2.1 ha
  have u1 := h_j_nu
  vc_call Does.args O (keys_spec O T (xi := zeros 60) f size_zeros p32) _ _ (by first | rw [e3] | rfl) rfl
  have u2 := h_j_keys
  vc_call Does.args O (chalIx_spec O T f h.small.2.2 hs.2.2 u1 u2) _ _ (by first | rw [e3] | rfl) rfl
  obtain ⟨⟨k1, k2, k3⟩, k4⟩ := h_j_chalIx
  have k5 := k1.1
  have s1 := (left_keeps (R := U.par P.hd) k1 k2).stay f.ok hb nofun nofun nofun (by omega)
  have lk := encResps_spec O T (f.keep ⟨k5, k2⟩) h hL
    (fun a q => s1.1 a (h.small.1 a q) nofun (hs.1 a q)) u2
    (show x ≤ x + 270 * (U.par P.hd).S.length ∧ x + 270 * (U.par P.hd).S.length ≤ x + 36000 by omega)
  vc_call Does.args O lk _ _ (by first | rw [n7] | rfl) rfl
  obtain ⟨t1, t2, t3, t4, t5⟩ := h_j_encResps
  have t6 := t3.1
  vc_call spent_spec O (f.toHCtx.keep ⟨t6.trans k5, t4⟩) h
  have w1 := left_wide h_j_spent x
  have w2 := (w1.stay f.ok hb nofun h.small.2.1 (fun n q => List.mem_singleton.1 q ▸ h.small.2.2) (by omega)).2.2.2
  vc
  dsimp only
  rw [List.length_append]
  refine ⟨by omega, by omega, (has_append.2 ⟨k3.keep t6 fun u _ _ => t3.2 u (.inl (by omega)), by rw [k4]; exact t5⟩).keep w1.1
    fun u _ _ => w2 u (by omega) (by omega), by have := w1.1; omega, w1.2.1, fun z p q r c => ?_⟩
  rw [w1.2.2 z p q r (by omega), t3.2 z (by omega), k1.2 z (by omega)]
/-- pub₁ is pub after the tests. -/
theorem form3_spec (T : Tied O o) {k : Key} {w : Nat → Fq} {pub₁ th a : Vec} {t : Nat} {φ : RPhase} {y : RReply} (c : PCtx U P k w pub hd) (h : Shown U P V pub)
    (hφ : P.phases[t]? = some φ ∧ φ.over = false ∧ φ.r < 3) (f : FCtx o U P rid hd sx ks x)
    (hs : (∀ a ∈ nonces φ.I, Att P a sx 0) ∧ (∀ u ∈ kitsOf V φ.I, NonceKit U P u sx 0) ∧ Ext U P (phNo φ.I) sx 0) (ne : ¬ phEnds o U P k w φ y)
    (hp : if φ.r = 1 then Picked (data t) (phPicks o U P k w φ y) pub pub₁ ∧ ∀ l, phPicks o U P k w φ y = some l → l.length = 2 * (nonces φ.I).length else pub₁ = pub)
    (ha : a.size = 10 ∧ ∀ n, n < phLen φ → rd a n = ((phOpen U P φ y).getD n 0).val) (ht : th.toList = bytesOf (phTh o φ y)) :
    j_form3.Does O [entry t, data t, φ.r, x] [sx, pub₁, hd, ks, th, a] fun r out => let m := outOf (phMsg o U P V k w φ y)
      r = m.length ∧ r ≤ 60000 ∧ Has (out 0) x m ∧
        Rests (U.par P.hd) [] (if φ.r = 1 then [] else kitsOf V φ.I) (if φ.r = 1 then [] else [phNo φ.I]) x (x + 60000) sx (out 0) := by
  have hK := c.small
  have sp := c.size
  obtain ⟨-, t21, r1, -, en⟩ := h.place hK ⟨by omega, c.bnd⟩ hφ.1
  have pa := (h.phases.2 t φ hφ.1).live hφ.2.1
  have e1 : entry t = 14592 + 256 * t := rfl
  have e2 : data t = 22784 + 2048 * t := rfl
  by_cases r : φ.r = 1
  · rw [if_pos r] at hp
    obtain ⟨l, hl⟩ : ∃ l, phPicks o U P k w φ y = some l := Option.ne_none_iff_exists'.1 fun g => ne ⟨r, g⟩
    have em : outOf (phMsg o U P V k w φ y) = body (vOf o P V φ.I l) ++ tagBytes (tagsFor o U P (phTh o φ y) (.gv l) fun _ => vOf o P V φ.I l) := by
      rw [phMsg, if_pos r, hl]
      exact ((List.append_nil _).trans (List.append_nil _)).trans (encM_tags _ _).1
    have s1 := hp.1.size.1
    rw [em, if_pos r, if_pos r, r]
    exact form_two O T f (en.keep hp.1.size fun z _ _ => hp.1.keep z (by omega)) ⟨hp.2 l hl, (hp.1.picks l hl).1, (hp.1.picks l hl).2, by omega⟩
      ⟨hs.1, hs.2.1⟩ ha.1 ht
  · rw [if_neg r] at hp
    subst hp
    have r2 : φ.r = 2 := by omega
    have pk := pa.2.2.2.1 (by omega)
    have em : outOf (phMsg o U P V k w φ y) = body (chalIxOf o U P V φ.I (phOpen U P φ y)) ++ (encRespsOf o U P φ.I φ.picks).flatten := by
      rw [phMsg, if_neg r]; exact encM_sum _ _
    have pl : phLen φ = φ.picks.length := if_neg r
    have lo : (phOpen U P φ y).length = φ.picks.length := by rw [phOpen, pl]; exact tab_len ..
    rw [em, if_neg r, if_neg r, r2]
    exact form_three O T f en ⟨pk.1, pk.2.1, pk.2.2, by omega⟩ hs ⟨ha.1, lo.trans pk.1, fun n q => ha.2 n (by omega)⟩
      (by rw [size_of_toList ht]; simp [bytesOf])
end Threshold.JPf
