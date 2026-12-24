import RerandomisableKeys.DeviceSpec
import MlDsaRounding
import BoxRejection
/-! Definitions for the one-message signature scheme (a scheme is called a class). Elements of R_q are coefficient vectors, with the negacyclic product. -/
namespace EitherOrderSigning.OneMessageSigner
open RoundingExtraction Finset
abbrev N := ZMod 256
abbrev Fq := ZMod 8380417
abbrev Vec (k : ℕ) (R : Type) := Fin k × N → R
/-- product in R[x]/(x^256 + 1) -/
def nm {R : Type} [CommRing R] (c r : N → R) (j : N) : R := ∑ i, c i * ((sg i j : R) * r (j - i))
abbrev Mat := Fin 8 → Fin 7 → N → Fq
/-- challenges: l1 norm at most tau (the outputs of the FIPS 204 challenge sampler are among them) -/
abbrev Ch := {c : N → ℤ // ∑ i, |c i| ≤ 60}
def cz {k} (c : Ch) (x : Vec k ℤ) : Vec k ℤ := fun p => nmul c.1 (fun i => x (p.1, i)) p.2
def cq (c : Ch) (y : Vec 8 Fq) : Vec 8 Fq := fun p => nm (fun i => (c.1 i : Fq)) (fun i => y (p.1, i)) p.2
def mq {k} (x : Vec k ℤ) : Vec k Fq := fun p => x p
def Av (A : Mat) (x : Vec 7 ℤ) : Vec 8 Fq := fun p => ∑ j, nm (A p.1 j) (fun i => (x (j, i) : Fq)) p.2
def scale {n} (a : ℤ) (v : Vec 8 (Fin n)) : Vec 8 Fq := mq fun p => a * (v p).val
def top (t : Vec 8 Fq) : Vec 8 (Fin 4096) := fun p => ⟨((t p).val + 1023) / 2048, by have := (t p).val_lt; omega⟩
def tlo (t : Vec 8 Fq) : Vec 8 ℤ := fun p => (t p).val - 2048 * (top t p).val
def Hi (y : Vec 8 Fq) : Vec 8 (Fin 16) := fun p => ⟨(hi (y p).val).toNat, by have := decomp (y p).val; omega⟩
def Lo (y : Vec 8 Fq) : Vec 8 ℤ := fun p => lo (y p).val
/-- FIPS 204 rounding to the high part at d = 13 -/
def rnd (y : Vec 8 Fq) : Vec 8 (Fin 1024) := fun p => ⟨(p2hi (y p).val).toNat, by have := p2r (y p).val; omega⟩
def err (y : Vec 8 Fq) : Vec 8 ℤ := fun p => p2lo (y p).val
def Le {k} (x : Vec k ℤ) (b : ℤ) : Prop := ∀ p, |x p| ≤ b
def In {k} (a b : ℤ) (x : Vec k ℤ) : Prop := ∀ p, a ≤ x p ∧ x p ≤ b
instance {k} (x : Vec k ℤ) (b) : Decidable (Le x b) := inferInstanceAs (Decidable (∀ _, _))
instance {k} (x : Vec k ℤ) (a b) : Decidable (In a b x) := inferInstanceAs (Decidable (∀ _, _))
abbrev X := Vec 7 ℤ × Vec 8 ℤ
/-- R's ranges on (z', -u) -/
def V (Z U : ℤ) (x : X) : Bool := Le x.1 Z ∧ In (-U + 1) U (-x.2)
/-- the key link's ranges on (r, -e') -/
def P (x : X) : Bool := In (-4096) 4095 x.1 ∧ In (-5120) 5119 (-x.2)
def Sh (b : ℤ) (x : X) : Prop := Le x.1 b ∧ Le x.2 b
def cX (c : Ch) (x : X) : X := (cz c x.1, cz c x.2)
/-- under caps Z, U, an accepted reply less shift and secret stays short -/
def GCaps (Z U : ℤ) : Prop := ∀ c x x' t s, V Z U x = true → P x' = true → Sh 2 s → Sh 769537 (x - cX c (x' - (0, tlo t)) - cX c s)

inductive Out | big | low | ok (z : Vec 7 ℤ) (w : Vec 8 (Fin 16))
variable (A : Mat) (g : ℤ)
def key (s : X) : Vec 8 Fq := Av A s.1 + mq s.2
/-- one trial at challenge c; w is the hashed point -/
def trial (s : X) (c : Ch) (y : Vec 7 ℤ) : Out :=
  if y + cz c s.1 ∈ box (g - 120) then
    if Le (Lo (Av A y - mq (cz c s.2))) (261888 - 120 - 1) then .ok (y + cz c s.1) (Hi (Av A y)) else .low
  else .big
/-- the simulator reads t, never s; its tape is a mask -/
def sim (t : Vec 8 Fq) (c : Ch) (z : Vec 7 ℤ) : Out :=
  if z ∈ box (g - 120) then
    if Le (Lo (Av A z - cq c t)) (261888 - 120 - 1) then .ok z (Hi (Av A z - cq c t)) else .low
  else .big
/-- the shift: (z', u, hint) from v = w - c s2 -/
def shift (v : Vec 8 Fq) (c : Ch) (z r : Vec 7 ℤ) (e : Vec 8 ℤ) : Vec 7 ℤ × Vec 8 ℤ × Vec 8 Bool :=
  (z + cz c r, Lo v + cz c e, fun p => makeHint (-cz c e p) ((v p).val + cz c e p))
def Use (h : Vec 8 Bool) (y : Vec 8 Fq) : Vec 8 (Fin 16) := fun p => ⟨(useHint (h p) (y p).val).toNat, by
  have := decomp (y p).val; rw [useHint_eq]; split_ifs <;> omega⟩
def ctr (y : Vec 8 Fq) : Vec 8 ℤ := fun p => modpm (y p).val 8380417
/-- Ver's witness pass: (w1, (z', -u)) -/
def pass (t1 : Vec 8 (Fin 1024)) (c : Ch) (z : Vec 7 ℤ) (h : Vec 8 Bool) : Vec 8 (Fin 16) × X :=
  let v := Av A z - cq c (scale 8192 t1); (Use h v, z, -ctr (v - scale 523776 (Use h v)))
/-- Ver on a decoded signature (c~, z', hint); hc = Hc(mu, .), sib = the FIPS 204 challenge sampler under the cap -/
def Ver {T : Type} (Z U : ℤ) (hc : Vec 8 (Fin 16) → T) (sib : T → Option Ch) (t1 : Vec 8 (Fin 1024)) (ct : T) (z : Vec 7 ℤ)
    (h : Vec 8 Bool) : Prop := ∃ c, sib ct = some c ∧ hc (pass A t1 c z h).1 = ct ∧ V Z U (pass A t1 c z h).2 = true

/-! Ring laws -/
section
variable {R : Type} [CommRing R]
theorem sub_val (i j : N) : (j - i).val = (256 - i.val + j.val) % 256 := Fin.val_sub (n := 256) j i
theorem sg_co (i k j : N) : sg i j * sg k (j - i) = sg k j * sg i (j - k) := by
  have := i.val_lt; have := k.val_lt; have := j.val_lt
  simp only [sg, sub_val]; split_ifs <;> omega
theorem nm_left (a c x : N → R) : nm a (nm c x) = nm c (nm a x) := by
  funext j; simp only [nm, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  have := congrArg (Int.cast : ℤ → R) (sg_co i k j); push_cast at this
  rw [sub_right_comm]; linear_combination a i * c k * x (j - k - i) * this
theorem nm_add (a x y : N → R) (j) : nm a (fun i => x i + y i) j = nm a x j + nm a y j := by
  simp only [nm, mul_add, sum_add_distrib]
theorem nm_sum {ι} (s : Finset ι) (a : N → R) (x : ι → N → R) (j) : nm a (fun i => ∑ k ∈ s, x k i) j = ∑ k ∈ s, nm a (x k) j := by
  simp only [nm, mul_sum]; rw [sum_comm]
theorem nm_cast (c r : N → ℤ) (j) : ((nmul c r j : ℤ) : R) = nm (fun i => (c i : R)) (fun i => (r i : R)) j := by
  simp [nmul, nm]
/-- nm is the product of any ring with x^256 = -1 -/
theorem nm_ev (x : R) (hx : x ^ 256 = -1) (c r : N → R) :
    ∑ j, nm c r j * x ^ j.val = (∑ j, c j * x ^ j.val) * ∑ j, r j * x ^ j.val := by
  simp only [nm, sum_mul_sum, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight i), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  linear_combination c i * r k * pow_sg x hx i k
end
theorem cz_add {k} (c : Ch) (x y : Vec k ℤ) : cz c (x + y) = cz c x + cz c y := funext fun p => by
  simp only [cz, nmul, Pi.add_apply, mul_add, sum_add_distrib]
theorem cq_add (c : Ch) (x y) : cq c (x + y) = cq c x + cq c y := funext fun p => nm_add _ _ _ p.2
theorem mq_add {k} (x y : Vec k ℤ) : mq (x + y) = mq x + mq y := funext fun p => by simp [mq]
theorem Av_add (x y) : Av A (x + y) = Av A x + Av A y := funext fun p => by
  simp only [Av, Pi.add_apply, Int.cast_add, nm_add, sum_add_distrib]
theorem mq_cz (c : Ch) (x) : mq (cz c x) = cq c (mq x) := funext fun p => nm_cast _ _ _
theorem Av_cz (c : Ch) (x) : Av A (cz c x) = cq c (Av A x) := funext fun p => by
  simp only [Av, cq, cz, nm_sum, nm_cast]
  exact sum_congr rfl fun j _ => congrFun (nm_left _ _ _) _
theorem cz_le {k} (c : Ch) {x : Vec k ℤ} {b} (h : Le x b) : Le (cz c x) (60 * b) := fun p =>
  nmul_bound _ _ _ _ ((abs_nonneg _).trans (h p)) c.2 (fun i => h _) _
theorem mq_val (y : Vec 8 Fq) (x k : Vec 8 ℤ) (h : ∀ p, ((y p).val : ℤ) = x p + 8380417 * k p) : y = mq x := funext fun p => by
  have := congrArg (Int.cast : ℤ → Fq) (h p)
  have q : ((8380417 : ℕ) : Fq) = 0 := ZMod.natCast_self _
  push_cast at this q; simpa [mq, q] using this
theorem val_add (y : Vec 8 Fq) (x : Vec 8 ℤ) (p) : ∃ k, (((y + mq x) p).val : ℤ) = (y p).val + x p + 8380417 * k := by
  have : (((((y + mq x) p).val : ℤ) - ((y p).val + x p) : ℤ) : Fq) = 0 := by simp [mq]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  exact ⟨k, by push_cast at e ⊢; linarith⟩
theorem tlo_in (t) : In (-1023) 1024 (tlo t) ∧ ∀ p, (top t p).val ≤ 4092 :=
  ⟨fun p => by simp only [tlo, top]; omega, fun p => by have := (t p).val_lt; simp only [top]; omega⟩
theorem split (t) : scale 2048 (top t) + mq (tlo t) = t := by
  rw [scale, ← mq_add]; exact (mq_val t _ 0 fun p => by simp [tlo]).symm

/-- the caps on Z and U give GCaps -/
theorem g3 {Z U} (z : Z + 60 * 4096 ≤ 769537 - 120) (u : U + 60 * (5120 + 1023) ≤ 769537 - 120) : GCaps Z U := fun c x x' t s a b d => by
  simp only [V, P, decide_eq_true_eq] at a b
  have e1 := cz_le c (x := (x' - (0, tlo t)).1) (b := 4096) fun p => by have := b.1 p; simp [abs_le]; omega
  have e2 := cz_le c (x := (x' - (0, tlo t)).2) (b := 6143) fun p => by
    have := b.2 p; have := (tlo_in t).1 p; simp [abs_le] at *; omega
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have := a.1 p; have := e1 p; have := cz_le c d.1 p
    simp only [cX, Prod.fst_sub, Pi.sub_apply, abs_le] at *; omega
  · have := a.2 p; have := e2 p; have := cz_le c d.2 p
    simp only [cX, Prod.snd_sub, Pi.sub_apply, Pi.neg_apply, abs_le] at *; omega
def c60 : Ch := ⟨fun i => if i.val < 60 then 1 else 0, by decide +kernel⟩
theorem c60_at {k} (a : Fin k) (v : ℤ) : cz c60 (fun _ => v) (a, 255) = 60 * v := by
  have : ∑ i : N, c60.1 i * sg i 255 = 60 := by decide +kernel
  simp only [cz, nmul, ← mul_assoc, ← sum_mul, this]
/-- both caps are needed: GCaps holds exactly under the caps on Z and U -/
theorem gCaps_sharp {Z U} (z : 0 ≤ Z) (u : 0 < U) (h : GCaps Z U) : Z + 60 * 4096 ≤ 769537 - 120 ∧ U + 60 * (5120 + 1023) ≤ 769537 - 120 := by
  have := h c60 (fun _ => Z, fun _ => -U) (fun _ => -4096, fun _ => 5120) (fun _ => 1025) (fun _ => -2, fun _ => 2)
    (by simp [V, Le, In, abs_le]; omega) (by simp [P, In]) ⟨fun _ => by simp, fun _ => by simp⟩
  have e : ((fun _ => -4096, fun _ => 5120) : X) - (0, tlo fun _ => 1025) = (fun _ => -4096, fun _ => 6143) :=
    Prod.ext (sub_zero _) (funext fun _ => (by decide +kernel : (5120 : ℤ) - tlo (fun _ => 1025) (0, 0) = 6143))
  have a := this.1 (0, 255); have b := this.2 (0, 255)
  simp only [e, cX, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, c60_at, abs_le] at a b
  omega
/-- the instance of the linear signature with a shift -/
@[reducible] def lin (Z U : ℤ) (h : GCaps Z U) : Lin where
  X := X; Y := Vec 8 Fq; C := Ch; VK := Vec 8 (Fin 1024); Hh := Vec 8 (Fin 4096); Wc := Vec 8 (Fin 16)
  f := .mk' (key A) fun a b => by simp only [key, Prod.fst_add, Prod.snd_add, Av_add, mq_add]; abel
  cX c := .mk' (cX c) fun a b => Prod.ext (cz_add ..) (cz_add ..)
  cY c := .mk' (cq c) (cq_add c)
  comm c x := by simp only [AddMonoidHom.mk'_apply, key, cX, Av_cz, mq_cz, cq_add]
  lift := scale 8192; up := scale 2048; rep := scale 523776; top := top; low t := (0, tlo t)
  split t := by
    have : Av A 0 = 0 := funext fun p => by simp [Av, nm]
    simp only [AddMonoidHom.mk'_apply, key, this, zero_add]; exact eq_sub_of_add_eq (split t)
  V := V Z U; P := P; S := Sh 2; Gam := Sh 769537; g3 c x x' t s _ := h c x x' t s
@[reducible] def clsOne : Lin := lin A 507783 392960 (g3 (by norm_num) (by norm_num))
theorem consts : (507783 : ℤ) = 2 ^ 18 - 120 - 1 + 60 * 4096 ∧ (507783 + 60 * 4096 : ℤ) = 753543 ∧ (392960 + 60 * 6144 : ℤ) = 761600 ∧
    (769537 : ℤ) = 2 * 261888 + 1 + 60 * 4096 := by norm_num

/-! Rand, trial, shift, Ver -/
theorem round (y) : scale 8192 (rnd y) + mq (err y) = y ∧ In (-4095) 4096 (err y) := by
  choose a b c d k e using fun p => p2r (y p).val
  refine ⟨?_, fun p => ⟨c p, d p⟩⟩
  rw [scale, ← mq_add]
  exact (mq_val y _ (-k) fun p => by have := e p; have := a p; simp only [rnd, err, Pi.add_apply, Pi.neg_apply]; omega).symm
theorem mq_neg (x : Vec 8 ℤ) : mq (-x) = -mq x := funext fun p => by simp [mq]
/-- Rand's output satisfies the key link, with e' = e - t_lo in [-5119, 5119] -/
theorem rand_link (t) (r : Vec 7 ℤ) (h : In (-4096) 4095 r) : let y := t + Av A r; let e' := err y - tlo t
    scale 8192 (rnd y) = scale 2048 (top t) + key A (r, -e') ∧ P (r, -e') = true ∧ In (-5119) 5119 e' := by
  intro y e'
  have i : In (-5119) 5119 e' := fun p => by
    have := (round y).2 p; have := (tlo_in t).1 p; simp only [e', Pi.sub_apply]; omega
  refine ⟨?_, by simp only [P, neg_neg, decide_eq_true_eq]; exact ⟨h, fun p => by have := i p; omega⟩, i⟩
  have a := (round y).1; have b := split t
  simp only [key, e', sub_eq_add_neg, mq_neg, mq_add]
  linear_combination a - b
theorem pub (s : X) (c : Ch) (y) : Av A y - mq (cz c s.2) = Av A (y + cz c s.1) - cq c (key A s) := by
  simp only [key, Av_add, Av_cz, mq_cz, cq_add]; abel
theorem hi_shift (v : Vec 8 Fq) (x : Vec 8 ℤ) (b) (h : Le (Lo v) (261888 - b - 1)) (hx : Le x b) : Hi (v + mq x) = Hi v := funext fun p => by
  obtain ⟨k, e⟩ := val_add v x p
  ext; simp only [Hi, e, (hi_congr _ _).1, (hi_stable_small_add (v p).val _ b (by have := h p; simp only [Lo] at this; omega) (hx p)).1]
theorem trial_sim (s : X) (h : Sh 2 s) (c y) : trial A g s c y = sim A g (key A s) c (y + cz c s.1) := by
  simp only [trial, sim, ← pub]
  split_ifs with a b
  · rw [← hi_shift _ _ 120 b (cz_le c h.2), sub_add_cancel]
  all_goals rfl
theorem ctr_eq (y) : mq (ctr y) = y := by
  refine (mq_val y _ (fun p => if ((y p).val : ℤ) % 8380417 ≤ 8380417 / 2 then 0 else 1) fun p => ?_).symm
  have := (y p).val_lt; simp only [ctr, modpm_eq]; split_ifs <;> omega
theorem ctr_mq (u : Vec 8 ℤ) (h : Le u 4190208) : ctr (mq u) = u := funext fun p => by
  obtain ⟨k, e⟩ := val_add 0 u p
  have := abs_le.1 (h p)
  simp only [zero_add, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero] at e
  simp only [ctr, modpm_eq, e]; split_ifs <;> omega
/-- Ver's run is a witness of R -/
theorem ver_R {T Z U hc sib t1 ct z h} (v : Ver A (T := T) Z U hc sib t1 ct z h) : ∃ c, let y := pass A t1 c z h
    sib (hc y.1) = some c ∧ key A y.2 - cq c (scale 8192 t1) = scale 523776 y.1 ∧ V Z U y.2 = true := by
  obtain ⟨c, a, b, d⟩ := v
  exact ⟨c, b ▸ a, by simp only [pass, key, mq_neg, ctr_eq]; abel, d⟩
theorem decomp' (v) : scale 523776 (Hi v) + mq (Lo v) = v := by
  choose a b c d e k f using fun p => decomp (v p).val
  rw [scale, ← mq_add]
  exact (mq_val v _ k fun p => by have := f p; have := a p; simp only [Hi, Lo, Pi.add_apply]; omega).symm
/-- Completeness: a trial at outcome 0, shifted once, passes Ver whenever Acc's range test passes; Ver's u is the device's.
    The shift reads (t, c, z0, r) only. -/
theorem complete {T Z U} {hc : _ → T} {sib} (s : X) (hs : Sh 2 s) {c y z w} (r : Vec 7 ℤ) (hr : In (-4096) 4095 r)
    (hZ : g - 120 - 1 + 60 * 4096 ≤ Z) (tr : trial A g s c y = .ok z w) (ch : sib (hc w) = some c) :
    let k := key A s + Av A r; let o := shift (Av A y - mq (cz c s.2)) c z r (err k)
    o = shift (Av A z - cq c (key A s)) c z r (err k) ∧ pass A (rnd k) c o.1 o.2.2 = (w, o.1, -o.2.1) ∧
    (In (-U + 1) U o.2.1 → Ver A Z U hc sib (rnd k) (hc w) o.1 o.2.2) := by
  intro k o
  have tr' := tr
  rw [trial_sim A g s hs] at tr
  simp only [trial, sim] at tr tr'
  split_ifs at tr with a b; cases tr
  have eo : o = shift (Av A (y + cz c s.1) - cq c (key A s)) c (y + cz c s.1) r (err k) := by simp only [o, pub]
  generalize y + cz c s.1 = z at *
  generalize ev : Av A z - cq c (key A s) = v at *
  have ce : Le (cz c (err k)) 245760 := cz_le c (b := 4096) fun p => by have := (round k).2 p; rw [abs_le]; omega
  have e1 : Av A (z + cz c r) - cq c (scale 8192 (rnd k)) = v + mq (cz c (err k)) := by
    have := congrArg (cq c) (round k).1
    simp only [k, cq_add] at this
    rw [Av_add, Av_cz, mq_cz, ← ev]; linear_combination -this
  have e2 : Use o.2.2 (v + mq (cz c (err k))) = Hi v := funext fun p => by
    obtain ⟨j, e⟩ := val_add v (cz c (err k)) p
    have := hint_correct (v p).val _ (ce p)
    ext; simp only [Use, Hi, e, eo, shift, ← this, useHint_eq, (hi_congr _ _).1, (hi_congr _ _).2]
  have e3 : pass A (rnd k) c o.1 o.2.2 = (Hi v, o.1, -o.2.1) := by
    have : v + mq (cz c (err k)) - scale 523776 (Hi v) = mq (Lo v + cz c (err k)) := by
      rw [mq_add]; linear_combination -decomp' v
    simp only [pass, show o.1 = z + cz c r by rw [eo]; rfl, show o.2.1 = Lo v + cz c (err k) by rw [eo]; rfl, e1, e2, this]
    rw [ctr_mq _ fun p => by have := b p; have := ce p; simp only [Pi.add_apply, abs_le] at *; omega]
  refine ⟨eo, e3, fun u => ⟨c, ch, by rw [e3], ?_⟩⟩
  simp only [e3, V, neg_neg, decide_eq_true_eq]
  refine ⟨fun p => ?_, u⟩
  have := mem_Ioo.1 (Fintype.mem_piFinset.1 a p)
  have := cz_le c (x := r) (b := 4096) (fun p => by have := hr p; rw [abs_le]; omega) p
  simp only [eo, shift, Pi.add_apply, abs_le] at *; omega
end EitherOrderSigning.OneMessageSigner
#print axioms EitherOrderSigning.OneMessageSigner.nm_ev
#print axioms EitherOrderSigning.OneMessageSigner.g3
#print axioms EitherOrderSigning.OneMessageSigner.gCaps_sharp
#print axioms EitherOrderSigning.OneMessageSigner.clsOne
#print axioms EitherOrderSigning.OneMessageSigner.rand_link
#print axioms EitherOrderSigning.OneMessageSigner.ver_R
#print axioms EitherOrderSigning.OneMessageSigner.complete
