import MoulinProg.OForm
import MoulinProg.OForm9
/-! The procedures that erase write zeros. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Threshold.JPf Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
open Threshold.Pf (Tern)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem wp_and {c vs as tr Q Q' H H'} (h : wp O c vs as tr Q H) (g : wp O c vs as tr Q' H') :
    wp O c vs as tr (fun a b t => Q a b t ∧ Q' a b t) fun t => H t ∧ H' t := by
  unfold wp at *
  revert h g
  split <;> exact And.intro
theorem shows_and {q : Lang.Proc} {xs bs R R'} (h : q.Shows O xs bs R) (g : q.Shows O xs bs R') :
    q.Shows O xs bs fun r out ms => R r out ms ∧ R' r out ms := fun t =>
  wp_mono (wp_and O (h t) (g t)) (fun _ _ _ ⟨⟨ms, a, r, b, c⟩, _, a', _, b', c'⟩ =>
    ⟨ms, a, r, b, c, Option.some.inj (b'.symm.trans b) ▸ List.append_cancel_left (a'.symm.trans a) ▸ c'⟩) fun _ k => k.1
/-- s is zero where sx is and on the places Z. -/
def Nil (Z : Nat → Prop) (sx s : Vec) : Prop := s.size = sx.size ∧ Bnd s 256 ∧ ∀ z, rd sx z = 0 ∨ Z z → rd s z = 0
theorem Nil.none {Z} (b : Bnd sx 256) (n : ∀ z, ¬ Z z) : Nil Z sx sx := ⟨rfl, b, fun z h => h.resolve_right (n z)⟩
theorem Nil.wipe {Z Z' : Nat → Prop} {s : Vec} {y n : Nat} (h : Nil Z sx s) (g : ∀ z, Z' z → Z z ∨ y ≤ z ∧ z < y + n) :
    Nil Z' sx (splice s y (zeros n)) := by
  refine ⟨size_splice.trans h.1, h.2.1.splice (Bnd.zeros (by decide)), fun z a => ?_⟩
  rw [rd_splice, size_zeros]
  split
  · exact rd_zeros
  · next c =>
    rcases a.imp_right (g z) with a | a | a
    · exact h.2.2 z (.inl a)
    · exact h.2.2 z (.inr a)
    · exact rd_of_le (by omega)
theorem Nil.then {Z Z' Z'' : Nat → Prop} {s s' : Vec} (h : Nil Z sx s) (g : Nil Z' s s') (k : ∀ z, Z'' z → Z z ∨ Z' z) : Nil Z'' sx s' :=
  ⟨g.1.trans h.1, g.2.1, fun z a => g.2.2 z (a.elim (fun a => .inl (h.2.2 z (.inl a))) fun a => (k z a).imp_left fun a => h.2.2 z (.inr a))⟩
/-- The places of the first k kits of the entry e; used3 takes all its kits and adds the late coin. -/
def kits (R : Par) (pub : Vec) (e k z : Nat) : Prop := ∃ u, u < k ∧ inKit R (rd pub (e + 28 + u)) z
def used3 (R : Par) (pub : Vec) (e z : Nat) : Prop := kits R pub e (rd pub (e + 2)) z ∨ inExt R (rd pub (e + 3)) z
theorem burn0 {a : Nat} (c : HCtx U P hd sx) (ha : a < P.hd.K) : j_burn.Does O [a] [sx, hd] fun _ out => Nil (inAtt P.hd.K a) sx (out 0) := by
  obtain ⟨hK, hT, h1, h2, h3, h4, h5⟩ := batch_places c.ok c.batch.1
  have n5 := c.nums.2.2.1
  have eK : (U.par P.hd).K = P.hd.K := rfl
  obtain ⟨r1, r2, r3⟩ := c.room
  have sh := c.par.size
  rw [eK] at hK h1 h2
  vc_start
  vc
  rw [size_zeros] at sz_sx' sz_sx'_0
  rw [sz_sx', sz_sx'_0]
  exact ((Nil.none (Z := fun _ => False) r3 fun _ => id).wipe (Z' := fun z => 69632 + 35904 * a ≤ z ∧ z < 69632 + 35904 * a + 2048)
    fun z k => .inr k).wipe fun z k => by unfold inAtt at k; omega
theorem spent0 (c : HCtx U P hd sx) (h : Ent U P V I pub e) :
    j_spent.Does O [e] [sx, pub, hd] fun _ out => Nil (used3 (U.par P.hd) pub e) sx (out 0) := by
  obtain ⟨hK, hT, h1, h2, h3, h4, h5⟩ := batch_places c.ok c.batch.1
  have n7 := c.nums.2.2.2.1
  have n7' := c.nums.2.2.2.2.2.2.1
  obtain ⟨r1, r2, r3⟩ := c.room
  have sh := c.par.size
  obtain ⟨a1, a2, a3, bp⟩ := h.at'
  obtain ⟨s1, s2, -, -, s5⟩ := h.set
  obtain ⟨-, l1, l2, l3, -⟩ := h.shape
  obtain ⟨-, m2, m3⟩ := h.small
  have ex : 8 * xs (U.par P.hd) = 80 := rfl
  have ey : 8 * xs (U.par P.hd) * (phNo I + 1) ≤ 8 * xs (U.par P.hd) * 24 := Nat.mul_le_mul_left _ m3
  have ez : 8 * xs (U.par P.hd) * (phNo I + 1) = 8 * xs (U.par P.hd) * phNo I + 8 * xs (U.par P.hd) := Nat.mul_succ ..
  have cT := kitat_spec O c
  have cE := extat_spec O c (n := phNo I) (by omega)
  vc_start
  vc_for Nil (kits (U.par P.hd) pub e k) sx₀ sx
  · exact Nil.none r3 fun _ ⟨_, _, _⟩ => by omega
  · have lk : k < (kitsOf V I).length := by omega
    have ga := has_at s5 lk
    have mk : rd pub (e + 28 + k) ∈ kitsOf V I := ga ▸ List.getElem_mem _
    have ak := m2 _ mk
    vc_call cT
    vc
    rw [size_slice (by omega)]
    refine inv.wipe fun z ⟨u, a, b⟩ => ?_
    by_cases q : u = k
    · subst q; unfold inKit at b; exact .inr (by omega)
    · exact .inl ⟨u, by omega, b⟩
  · vc_call er_args O cE _ _ (by rw [s2]) rfl
    vc
    rw [size_slice (by omega)]
    exact inv.wipe fun z q => q.imp_right fun q => by rw [s2] at q; unfold inExt at q; omega
theorem erase0 (c : HCtx U P hd sx) (h : Ent U P V I pub e) : j_erase.Does O [e] [sx, pub, hd] fun _ out =>
    Nil (fun z => used3 (U.par P.hd) pub e z ∨ ∃ u, u < rd pub (e + 2) ∧ inAtt P.hd.K (rd pub (e + 24 + u)) z) sx (out 0) := by
  have sh := c.par.size
  obtain ⟨a1, a2, a3, bp⟩ := h.at'
  obtain ⟨s1, -, -, s4, -⟩ := h.set
  obtain ⟨-, l1, l2, -⟩ := h.shape
  have m1 := h.small.1
  vc_start
  vc_call spent0 O c h
  have g := h_j_spent
  vc_for Nil (fun z => used3 (U.par P.hd) pub e z ∨ ∃ u, u < k ∧ inAtt P.hd.K (rd pub (e + 24 + u)) z) sx_0 sx
  · exact ⟨g.1, g.2.1, fun z q => g.2.2 z (q.imp_right fun q => q.resolve_right fun ⟨_, _, _⟩ => by omega)⟩
  · have lk : k < (nonces I).length := by omega
    have ga := has_at s4 lk
    have mk : rd pub (e + 24 + k) ∈ nonces I := ga ▸ List.getElem_mem _
    vc_call burn0 O (c.keep ⟨inv.1, inv.2.1⟩) (m1 _ mk)
    vc
    refine inv.then h_j_burn fun z q => q.elim (fun q => .inl (.inl q)) fun ⟨u, a, b⟩ => ?_
    by_cases q : u = k
    · exact .inr (q ▸ b)
    · exact .inl (.inr ⟨u, by omega, b⟩)
  · vc
    exact inv
/-- Nonce u of the entry e has returned in q. -/
def Back (pub q : Vec) (e j u : Nat) : Prop := let c := 17440 + rd pub (e + 8 + 2 * u) + 256 * rd pub (e + 9 + 2 * u); j < u ∧ c < 18432 ∧ rd q c = 1
theorem return0 {i : Nat} (cx : HCtx U P hd sx) (en : Ent U P V I pub e) (i8 : i < 128) : j_return.Does O [e, i] [pub, sx, hd] fun _ out =>
    Nil (fun z => ∃ u, u < rd pub (e + 2) ∧ ¬ Back pub (out 0) e i u ∧ inAtt P.hd.K (rd pub (e + 24 + u)) z) sx (out 1) := by
  have sh := cx.par.size
  obtain ⟨a1, a2, a3, bp⟩ := en.at'
  obtain ⟨s1, -, -, s4, -⟩ := en.set
  obtain ⟨-, l1, l2, -⟩ := en.shape
  have m1 := en.small.1
  have r3 := cx.room.2.2
  clear en
  vc_start
  vc_for Bnd pub 256 ∧ (∀ z, 18464 ≤ z → rd pub z = rd pub₀ z) ∧
    Nil (fun z => ∃ u, u < k ∧ ¬ Back pub₀ pub e i u ∧ inAtt P.hd.K (rd pub₀ (e + 24 + u)) z) sx₀ sx
  · exact ⟨bp, fun _ _ => rfl, Nil.none r3 fun _ ⟨_, _, _⟩ => by omega⟩
  · obtain ⟨b1, far, i2⟩ := inv
    have lk : k < (nonces I).length := by omega
    have ga := has_at s4 lk
    vc_call er_code O (s := slice pub (e + 8) 10) (k := k) b1.slice (by rw [size_slice (by omega)]; omega) (by rw [size_slice (by omega)]; omega)
    rw [rd_slice_lt (by omega), rd_slice_lt (by omega), far _ (by omega), far _ (by omega), show e + 8 + (2 * k + 1) = e + 9 + 2 * k by omega] at h_j_code
    have ek : rd pub (e + 24 + k) = rd pub_0 (e + 24 + k) := far _ (by omega)
    have c0 := bp (e + 8 + 2 * k)
    have c1 := bp (e + 9 + 2 * k)
    vc_step 2
    vc_cut back_2 ≤ 1 ∧ (back_2 = 1 → i < k ∧ c < 1024)
    · vc_split
      · vc
        exact ⟨bit_le, fun _ => by omega⟩
      · vc
        omega
    vc_split
    · have := hcut.2 hc
      vc
      refine ⟨b1.wr (by decide), fun z hz => (rd_wr_ne (by omega)).trans (far z hz), i2.1, i2.2.1, fun z q => i2.2.2 z (q.imp_right fun ⟨u, a, b, g⟩ => ⟨u, ?_, fun n => b ⟨n.1, n.2.1, ?_⟩, g⟩)⟩
      · refine Nat.lt_of_le_of_ne (by omega) fun n => b ?_
        subst n
        exact ⟨by omega, by omega, by rw [rd_wr, if_pos (by omega)]⟩
      · rw [rd_wr]; split
        · rfl
        · exact n.2.2
    · vc_call burn0 O (cx.keep ⟨i2.1, i2.2.1⟩) (a := rd pub (e + 24 + k)) (ek ▸ ga ▸ m1 _ (List.getElem_mem _))
      vc
      refine ⟨b1, far, i2.then h_j_burn fun z ⟨u, a, b, g⟩ => ?_⟩
      by_cases q : u = k
      · exact .inr (ek ▸ q ▸ g)
      · exact .inl ⟨u, by omega, b, g⟩
  · vc
    exact inv.2.2
theorem three0 (T : Tied O o) {lk : Nat} {th a : Vec} {L : List (Sig.NP Int)} {vs : List FP} (f : FCtx o U P rid hd sx ks x) (h : Ent U P V I pub e)
    (hL : L.length = 2 * (nonces I).length ∧ Has pub d (L.flatMap encChal) ∧ (∀ z ∈ L, Tern z.coeff) ∧ pub.size < 2 ^ 41)
    (hs : (∀ a ∈ nonces I, Att P a sx 0) ∧ (∀ u ∈ kitsOf V I, NonceKit U P u sx 0) ∧ Ext U P (phNo I) sx 0)
    (ha : a.size = 10 ∧ vs.length = 2 * (nonces I).length ∧ ∀ n, n < vs.length → rd a n = (vs.getD n 0).val) (st : th.size = 64) (hl : lk < 256) :
    j_form3.Does O [e, d, 2, x, lk] [sx, pub, hd, ks, th, a] fun r out =>
      r ≤ 100000 ∧ ∀ z, z < x ∧ rd sx z = 0 ∨ used3 (U.par P.hd) pub e z → rd (out 0) z = 0 := by
  obtain ⟨-, -, -, n7, -, -, n7', -⟩ := f.toHCtx.nums
  have a1 := h.at'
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
  vc_call parts3_spec O T (xi := zeros 60) f h size_zeros hs.2.1 ha
  obtain ⟨k4, k0, k3, k1, k2, u2⟩ := h_j_pieces
  have k5 := k1.1
  have sxi := u2.size
  have s1 := (left_keeps (R := U.par P.hd) k1 k2).stay f.ok hb nofun nofun nofun (by omega)
  vc_call encResps_spec O T (at0 := y) (heads := 1) (f.keep ⟨k5, k2⟩) h hL (fun a q => s1.1 a (h.small.1 a q) nofun (hs.1 a q)) u2 (by omega) ⟨hl, Nat.le_refl _⟩
  rw [Nat.mul_one] at h_j_encResps
  obtain ⟨t1, t2, t3, t4, t5⟩ := h_j_encResps
  have t6 := t3.1
  vc_call spent0 O (f.toHCtx.keep ⟨t6.trans k5, t4⟩) h
  vc
  exact ⟨by omega, fun z g => h_j_spent.2.2 z (g.imp_left fun g => by rw [t3.2 z (by omega), k1.2 z (by omega), g.2])⟩
end Threshold.Moulin.Out.W
