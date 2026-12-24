import GyreHelped.Statement.Blame
import Common.Tools.Ring
/-! # Public blame: the algebra of tags

The tags are linear in what they tag. So a true message passes the coordinator's test, and a true sum with the sum of true
tag shares passes each signer's test, for every key: the keys and pads cancel against the corrections. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (shamir weight)
open scoped BigOperators

variable {N r : ℕ}

section Linear
theorem toRow_add (u v : Vec 5 Fq) : toRow (u + v) = toRow u + toRow v := by
  funext k; by_cases h : k.val < 5 * 256 <;> simp [toRow, h]
theorem toRow_zero : toRow (0 : Vec 5 Fq) = 0 := by
  funext k; by_cases h : k.val < 5 * 256 <;> simp [toRow, h]
/-- `toRow` as an additive map. -/
def toRowHom : Vec 5 Fq →+ Vec 6 Fq := AddMonoidHom.mk' toRow toRow_add
theorem toRow_sub (u v : Vec 5 Fq) : toRow (u - v) = toRow u - toRow v := map_sub toRowHom u v
theorem toRow_nsmul (n : ℕ) (u : Vec 5 Fq) : toRow (n • u) = n • toRow u := map_nsmul toRowHom n u
theorem toRow_zsmul (n : ℤ) (u : Vec 5 Fq) : toRow (n • u) = n • toRow u := map_zsmul toRowHom n u
theorem toRow_sum {ι : Type} (s : Finset ι) (u : ι → Vec 5 Fq) : toRow (∑ i ∈ s, u i) = ∑ i ∈ s, toRow (u i) :=
  map_sum toRowHom u s

theorem mac_add (K : Key r) (x y : Vec 6 Fq) : mac K (x + y) = mac K x + mac K y := by
  funext l; simp [mac, mul_add, Finset.sum_add_distrib]
theorem mac_zero (K : Key r) : mac K 0 = 0 := by
  funext l; simp [mac]
theorem mac_sub (K : Key r) (x y : Vec 6 Fq) : mac K (x - y) = mac K x - mac K y := by
  funext l; simp only [mac, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem mac_zsmul (K : Key r) (n : ℤ) (x : Vec 6 Fq) : mac K (n • x) = n • mac K x := by
  funext l
  simp only [mac, Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring
theorem mac_nsmul (K : Key r) (n : ℕ) (x : Vec 6 Fq) : mac K (n • x) = n • mac K x := by
  funext l
  simp only [mac, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring
theorem mac_sum {ι : Type} (K : Key r) (s : Finset ι) (x : ι → Vec 6 Fq) :
    mac K (∑ i ∈ s, x i) = ∑ i ∈ s, mac K (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [mac_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mac_add, ih]

theorem macTags_add (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (t u : Fin N → Tag r) :
    macTags K' S (t + u) = macTags K' S t + macTags K' S u := by
  funext l; simp [macTags, mul_add, Finset.sum_add_distrib]
/-- `macTags K' S` as an additive map. -/
def macTagsHom (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) : (Fin N → Tag r) →+ Tag r :=
  AddMonoidHom.mk' (macTags K' S) (macTags_add K' S)
theorem macTags_zsmul (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (n : ℤ) (t : Fin N → Tag r) :
    macTags K' S (n • t) = n • macTags K' S t := map_zsmul (macTagsHom K' S) n t
theorem macTags_nsmul (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (n : ℕ) (t : Fin N → Tag r) :
    macTags K' S (n • t) = n • macTags K' S t := map_nsmul (macTagsHom K' S) n t
theorem macTags_sum {ι : Type} (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (s : Finset ι) (t : ι → Fin N → Tag r) :
    macTags K' S (∑ i ∈ s, t i) = ∑ i ∈ s, macTags K' S (t i) := map_sum (macTagsHom K' S) t s
/-- `macTags` reads the tags of `S` alone. -/
theorem macTags_congr (K' : Fin r → Fin N → Tag r) {S : Finset (Fin N)} {t u : Fin N → Tag r} (h : ∀ i ∈ S, t i = u i) :
    macTags K' S t = macTags K' S u := by
  funext l; unfold macTags; exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem combine_add (c : Fin 256 → ℤ) (U V : Fin 256 → Tag r) : combine c (U + V) = combine c U + combine c V := by
  simp [combine, smul_add, Finset.sum_add_distrib]
theorem combine_sub (c : Fin 256 → ℤ) (U V : Fin 256 → Tag r) : combine c (U - V) = combine c U - combine c V := by
  simp [combine, smul_sub, Finset.sum_sub_distrib]

/-- `scale` as an additive map in the challenge. -/
def scaleHom {n : ℕ} (v : Vec n Fq) : (Fin 256 → ℤ) →+ Vec n Fq := AddMonoidHom.mk' (fun c => scale c v) fun c c' => add_scale c c' v
/-- `scale c v = ∑ₖ cₖ (v times the k-th monomial)`. -/
theorem scale_eq_sum {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) : scale c v = ∑ k, c k • scale (Pi.single k 1) v := by
  have e : c = ∑ k, c k • (Pi.single k 1 : Fin 256 → ℤ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  change scaleHom v (∑ k, c k • (Pi.single k 1 : Fin 256 → ℤ)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_zsmul (scaleHom v) (c k) _

theorem mac_toRow_scale (K : Key r) (c : Fin 256 → ℤ) (u : Vec 5 Fq) :
    mac K (toRow (scale c u)) = combine c fun k => mac K (toRow (scale (Pi.single k 1) u)) := by
  rw [scale_eq_sum, toRow_sum, mac_sum, combine]
  exact Finset.sum_congr rfl fun k _ => by rw [toRow_zsmul, mac_zsmul]

theorem macTags_combine (K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (c : Fin 256 → ℤ) (U : Fin 256 → Fin N → Tag r) :
    macTags K' S (fun i => combine c fun k => U k i) = combine c fun k => macTags K' S (U k) := by
  have : (fun i => combine c fun k => U k i) = ∑ k, c k • U k := by
    funext i; simp [combine, Finset.sum_apply]
  rw [this, macTags_sum, combine]
  exact Finset.sum_congr rfl fun k _ => macTags_zsmul K' S (c k) (U k)
end Linear

/-- The difference of the shares with and without the loaded part `ρ`. -/
theorem toRow_split (n : ℕ) (c : Fin 256 → ℤ) (w : Fq) (a ρ : Vec 5 Fq) :
    toRow (n • scale c (w • (a + ρ))) - toRow (n • scale c (w • a)) = n • toRow (scale c (w • ρ)) := by
  rw [smul_add, scale_add, smul_add, toRow_add, add_sub_cancel_left, toRow_nsmul]

/-- **A true message passes the coordinator's test**, for any keys and pads of the coordinator, once the batch's and the
attempt's public values are the true ones. -/
theorem shareTag_message {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X) {j : Fin N} (hj : j ∈ B.S)
    (row : Row) (c : Fin 256 → ℤ) :
    shareTag B t j row c (message B t j row c).1 (message B t j row c).2.1 = (message B t j row c).2.2 := by
  simp only [shareTag, message, hpub, hatt, loadPub, attPub, if_pos hj]
  set c' := rowChal row c
  set m := (t.sg j).dealt row
  set w := weight B.S j
  set ρ := (B.sg j).rho
  set kt := (B.sg j).keyTags
  have h1 : mac B.co.key (m.1 + toRow (8 • scale c' (w • (sh j - ρ + ρ))) - toRow (8 • scale c' (w • (sh j - ρ)))) =
      mac B.co.key m.1 + 8 • combine c' (fun k => mac B.co.key (toRow (scale (Pi.single k 1) (w • ρ)))) := by
    rw [add_sub_assoc, toRow_split, mac_add, mac_nsmul, mac_toRow_scale]
  have h2 : macTags B.co.tagKey B.S (fun i => if i ∈ B.S then m.2.1 i + 8 • combine c' (fun k => (kt k).1 i) else 0) =
      macTags B.co.tagKey B.S m.2.1 + 8 • combine c' (fun k => macTags B.co.tagKey B.S (kt k).1) := by
    rw [macTags_congr B.co.tagKey (u := m.2.1 + 8 • fun i => combine c' fun k => (kt k).1 i)
      (fun i hi => by simp [hi]), macTags_add, macTags_nsmul, macTags_combine]
  have h3 : (B.co.keyPads j - fun k => mac B.co.key (toRow (scale (Pi.single k 1) (w • ρ))) +
      macTags B.co.tagKey B.S (kt k).1 + B.co.keyPads j k - (kt k).2) =
      (fun k => (kt k).2) - (fun k => mac B.co.key (toRow (scale (Pi.single k 1) (w • ρ)))) -
        (fun k => macTags B.co.tagKey B.S (kt k).1) := by
    funext k; simp only [Pi.sub_apply]; abel
  rw [h1, h2, h3, combine_sub, combine_sub]
  abel

theorem combine_sum {ι : Type} (c : Fin 256 → ℤ) (s : Finset ι) (U : ι → Fin 256 → Tag r) :
    combine c (fun k => ∑ j ∈ s, U j k) = ∑ j ∈ s, combine c (U j) := by
  simp only [combine, Finset.smul_sum]
  exact Finset.sum_comm

theorem toRow_scale_sum (n : ℕ) (c : Fin 256 → ℤ) (s : Finset (Fin N)) (u : Fin N → Vec 5 Fq) :
    ∑ j ∈ s, toRow (n • scale c (u j)) = toRow (n • scale c (∑ j ∈ s, u j)) := by
  rw [scale_sum, Finset.smul_sum, toRow_sum]

/-- The sum of the true messages of a row: the hidden row, with `8 c ∑ⱼ λⱼ Sⱼ` on the nonce row. -/
theorem sum_messages {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X) (row : Row) (c : Fin 256 → ℤ) :
    t.pub.handed row + ∑ j ∈ B.S, (message B t j row c).1 =
      X row + toRow (8 • scale (rowChal row c) (∑ j ∈ B.S, weight B.S j • sh j)) := by
  have e : ∀ j ∈ B.S, (message B t j row c).1 =
      ((t.sg j).dealt row).1 + toRow (8 • scale (rowChal row c) (weight B.S j • sh j)) := fun j hj => by
    simp only [message, hpub, loadPub, if_pos hj, sub_add_cancel]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, toRow_scale_sum, hatt]
  simp only [attPub]
  abel

/-- **A true sum with the sum of true tag shares passes each signer's test**, for any keys and pads, once the public values
are the true ones. -/
theorem sumTag_messages {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X) {i : Fin N} (hi : i ∈ B.S)
    (row : Row) (c : Fin 256 → ℤ) :
    sumTag B t i row c (t.pub.handed row + ∑ j ∈ B.S, (message B t j row c).1) =
      ∑ j ∈ B.S, (message B t j row c).2.1 i := by
  have hδ : ∀ j ∈ B.S, B.pub.delta j = sh j - (B.sg j).rho := fun j hj => by simp [hpub, loadPub, hj]
  have eM : t.pub.handed row + ∑ j ∈ B.S, (message B t j row c).1 -
      toRow (8 • scale (rowChal row c) (∑ j ∈ B.S, weight B.S j • B.pub.delta j)) =
      X row + toRow (8 • scale (rowChal row c) (∑ j ∈ B.S, weight B.S j • (B.sg j).rho)) := by
    have e : ∀ j ∈ B.S, (message B t j row c).1 = ((t.sg j).dealt row).1 +
        toRow (8 • scale (rowChal row c) (weight B.S j • B.pub.delta j)) + toRow (8 • scale (rowChal row c) (weight B.S j • (B.sg j).rho)) :=
      fun j hj => by
        simp only [message]
        rw [add_assoc, ← toRow_add, ← smul_add, ← scale_add, ← smul_add]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, toRow_scale_sum, toRow_scale_sum, hatt]
    simp only [attPub]
    abel
  have eT : ∀ j ∈ B.S, (message B t j row c).2.1 i =
      ((t.sg j).dealt row).2.1 i + 8 • combine (rowChal row c) fun k => ((B.sg j).keyTags k).1 i := fun j _ => by
    simp only [message, if_pos hi]
  have hcorr : t.pub.corr i row = mac (B.sg i).key (X row) + (t.sg i).pads row - ∑ j ∈ B.S, ((t.sg j).dealt row).2.1 i := by
    simp [hatt, attPub, hi]
  have hkey : (B.sg i).keyPads - B.pub.keyCorr i =
      (fun k => ∑ j ∈ B.S, ((B.sg j).keyTags k).1 i) -
        fun k => mac (B.sg i).key (toRow (scale (Pi.single k 1) (∑ j ∈ B.S, weight B.S j • (B.sg j).rho))) := by
    funext k; simp only [hpub, loadPub, if_pos hi, Pi.sub_apply]; abel
  simp only [sumTag]
  rw [eM, hcorr, hkey, combine_sub, Finset.sum_congr rfl eT, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← combine_sum, mac_add, toRow_nsmul, mac_nsmul, mac_toRow_scale]
  abel
end GyreHelped.Blame
