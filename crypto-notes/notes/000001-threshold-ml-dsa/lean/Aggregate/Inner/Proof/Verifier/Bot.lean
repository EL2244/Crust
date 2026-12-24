import Aggregate.Inner.Proof.Verifier.Dense
open Compressed

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Trees

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum

variable {E : Type} [Field E]

def rtAt (w t : ℕ) : ℕ := if t < 4 then (if t < 3 then w + 5 + t else 4) else 5 + (t - 4)
def rtBack (w k : ℕ) : ℕ := if k = 4 then 3 else if k < w + 5 then k - 1 else k - (w + 5)

def bitTab (data : ℕ → ℕ → ℕ → Bool) (b i x : ℕ) : E :=
  if data (x / 16) i (4 * (x % 16) + b) then 1 else 0

def tablePart (w : ℕ) (H tp rb rt : ℕ → E) : E :=
  ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) tp x * eqv (w + 4) rt x *
    ∏ b ∈ range 4, (1 + rb b * H (4 * x + b))

def fac (data : ℕ → ℕ → ℕ → Bool) (rb : ℕ → E) (b i x : ℕ) : E := 1 + rb b + rb b * bitTab data b i x

def dataPart (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (row rb rt : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ nr), ∑ x ∈ range (2 ^ (w + 4)),
    eqv nr row i * eqv (w + 4) rt x * ∏ b ∈ range 4, fac data rb b i x

def stepQ (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (H row tp r : ℕ → E) : E :=
  (dataPart nr w data row r (fun t => r (rtAt w t)) + ∏ b ∈ range 4, (1 + r b)) *
    tablePart w H tp r fun t => r (rtAt w t)

theorem aff_rt (w x : ℕ) : AffOn {k | 4 ≤ k ∧ k < w + 8}
    fun r : ℕ → E => eqv (w + 4) (fun t => r (rtAt w t)) x :=
  affOn_comp (AffOn.eqv (w + 4) x) (rtAt w) _
    (fun k hk => by simp only [rtAt, Set.mem_ofPred_eq]; split_ifs <;> omega)
    fun k hk k' hk' e => by simp only [rtAt] at e; split_ifs at e <;> omega

theorem aff_four (a c : ℕ → E) :
    AffOn (Set.Iio 4) fun r : ℕ → E => ∏ b ∈ range 4, (a b + r b * c b) :=
  AffOn.prod_range 4 fun k => (AffOn.const {k} (a k)).add ((AffOn.coord k).mul_const (c k))

theorem aff_rt_four (w x : ℕ) (a c : ℕ → E) : AffOn (Set.Iio (w + 8)) fun r : ℕ → E =>
    eqv (w + 4) (fun t => r (rtAt w t)) x * ∏ b ∈ range 4, (a b + r b * c b) :=
  aff_mul (aff_rt w x) (aff_four a c)
    (fun k hk => by simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hk ⊢; omega)
    (fun k hk => hk.2) fun k hk => by simp only [Set.mem_Iio] at hk ⊢; omega

theorem aff_tablePart (w : ℕ) (H tp : ℕ → E) :
    AffOn (Set.Iio (w + 8)) fun r => tablePart w H tp r fun t => r (rtAt w t) := by
  unfold tablePart
  refine AffOn.sum _ fun x _ => ?_
  simpa only [mul_assoc] using
    (aff_rt_four w x (fun _ => 1) fun b => H (4 * x + b)).const_mul (eqv (w + 4) tp x)

theorem aff_dataPart (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (row : ℕ → E) :
    AffOn (Set.Iio (w + 8)) fun r => dataPart nr w data row r (fun t => r (rtAt w t)) +
      ∏ b ∈ range 4, (1 + r b) := by
  refine AffOn.add ?_ ?_
  · unfold dataPart
    refine AffOn.sum _ fun i _ => AffOn.sum _ fun x _ => ?_
    have := (aff_rt_four w x (fun _ => 1) fun b => 1 + bitTab data b i x).const_mul (eqv nr row i)
    simpa only [mul_assoc, fac, mul_add, mul_one, add_assoc] using this
  · have := (aff_four (E := E) (fun _ => 1) fun _ => 1).mono (t := Set.Iio (w + 8))
      fun k hk => by simp only [Set.mem_Iio] at hk ⊢; omega
    simpa only [mul_one] using this

theorem stepQ_mdeg (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (H row tp : ℕ → E) :
    MDeg 2 (stepQ nr w data H row tp) :=
  (mdeg_of_aff (aff_dataPart nr w data row)).mul (mdeg_of_aff (aff_tablePart w H tp))

theorem stepQ_reads (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (H row tp : ℕ → E) :
    Reads (w + 8) (stepQ nr w data H row tp) := fun p p' h =>
  congrArg₂ (· * ·) (reads_of_aff (aff_dataPart nr w data row) p p' h)
    (reads_of_aff (aff_tablePart w H tp) p p' h)

theorem sum_prod_bits (f : ℕ → E → E) : ∀ n : ℕ,
    ∑ s ∈ range (2 ^ n), ∏ b ∈ range n, f b (bitsOf s b) = ∏ b ∈ range n, (f b 0 + f b 1)
  | 0 => by simp
  | n + 1 => by
    rw [sum_pow_succ, prod_range_succ, ← sum_prod_bits f n, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.1 hs
    have h : ∏ b ∈ range n, f b (bitsOf (2 ^ n + s) b) = ∏ b ∈ range n, f b (bitsOf s b) :=
      prod_congr rfl fun b hb => by unfold bitsOf; rw [testBit_add_lt s (mem_range.1 hb)]
    rw [prod_range_succ, prod_range_succ, h]
    simp only [bitsOf, testBit_low hs', testBit_high hs', if_true, Bool.false_eq_true, if_false]
    ring

def place (nr w c : ℕ) : ℕ :=
  if c < 3 then nr + w - 5 + 6 + c else if c < nr then c - 3
  else if c < nr + 4 then nr + w - 5 + (c - nr)
  else if c < nr + 6 then nr + w - 5 + 4 + (c - nr - 4) else nr - 3 + (c - nr - 6)

def xt (nr w : ℕ) (G : ℕ → ℕ → E) (q : ℕ → E) : E := ext2 nr (w + 4) G fun c => q (place nr w c)

theorem aff_xt {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (G : ℕ → ℕ → E) :
    AffOn (Set.Iio (nr + w + 4)) (xt nr w G) :=
  affOn_comp (aff_ext2 nr (w + 4) G) (place nr w) _
    (fun k hk => by simp only [place, Set.mem_Iio]; split_ifs <;> omega)
    fun k hk k' hk' e => by simp only [place] at e; split_ifs at e <;> omega

theorem bit_split (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (row word bit L : ℕ → E)
    (h1 : ∀ k < nr, L k = row k) (h2 : ∀ k < 4, L (nr + k) = bit (2 + k))
    (h3 : ∀ k < w, L (nr + (4 + k)) = word k) :
    ∑ i ∈ range (2 ^ nr), ∑ j ∈ range (2 ^ w), ∑ l ∈ range 64,
      eqv nr row i * eqv w word j * eqv 6 bit l * (if data j i l then 1 else 0) =
    ∑ b : Fin 4, eqv 2 bit b * ext2 nr (w + 4) (bitTab data b) L := by
  rw [Fin.sum_univ_eq_sum_range (fun b => eqv 2 bit b * ext2 nr (w + 4) (bitTab data b) L) 4]
  unfold ext2
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm, add_comm w 4, sum_pow_add]
  refine sum_congr rfl fun j _ => ?_
  rw [show (64 : ℕ) = 2 ^ (2 + 4) from rfl, sum_pow_add]
  refine sum_congr rfl fun t ht => sum_congr rfl fun b hb => ?_
  have ht' : t < 2 ^ 4 := mem_range.1 ht
  have hb' : b < 2 ^ 2 := mem_range.1 hb
  rw [eqv_add ht', show (6 : ℕ) = 2 + 4 from rfl, eqv_add hb', eqv_congr h1, eqv_congr h2,
    eqv_congr (p := fun k => L (nr + (4 + k))) h3, bitTab, show (2 ^ 4 * j + t) / 16 = j by omega,
    show 4 * ((2 ^ 4 * j + t) % 16) + b = 2 ^ 2 * t + b by omega]
  ring

variable [CharP E 2]

theorem two_zero : (2 : E) = 0 := CharTwo.two_eq_zero

theorem stepQ_bits (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (H row tp : ℕ → E) (y : ℕ) :
    stepQ nr w data H row tp (bitsOf y) =
      (∑ i ∈ range (2 ^ nr), eqv nr row i *
        ∏ b ∈ range 4, fac data (bitsOf (pick 4 id y)) b i (pick (w + 4) (rtAt w) y) +
        ∏ b ∈ range 4, (1 + bitsOf (pick 4 id y) b)) *
      (eqv (w + 4) tp (pick (w + 4) (rtAt w) y) *
        ∏ b ∈ range 4, (1 + bitsOf (pick 4 id y) b * H (4 * pick (w + 4) (rtAt w) y + b))) := by
  have hb : ∀ b ∈ range 4, (bitsOf (pick 4 id y) b : E) = bitsOf y b := fun b hb =>
    bitsOf_pick (mem_range.1 hb) id y
  unfold stepQ dataPart tablePart
  congr 1
  · congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [← sum_eqv_pick (w + 4) (rtAt w) y (P := fun t => bitsOf y (rtAt w t)) (fun _ _ => rfl)
        fun x => eqv nr row i * ∏ b ∈ range 4, fac data (bitsOf (pick 4 id y)) b i x]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_congr rfl fun b h => (show fac data (bitsOf (pick 4 id y) : ℕ → E) b i x =
        fac data (bitsOf y) b i x by unfold fac; rw [hb b h])]
      ring
    · exact prod_congr rfl fun b h => by rw [hb b h]
  · rw [← sum_eqv_pick (w + 4) (rtAt w) y (P := fun t => bitsOf y (rtAt w t)) (fun _ _ => rfl)
      fun x => eqv (w + 4) tp x * ∏ b ∈ range 4, (1 + bitsOf (pick 4 id y) b * H (4 * x + b))]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_congr rfl fun b h => (show 1 + (bitsOf (pick 4 id y) b : E) * H (4 * x + b) =
      1 + bitsOf y b * H (4 * x + b) by rw [hb b h])]
    ring

theorem sum_patterns (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E) (i x : ℕ) :
    ∑ s ∈ range (2 ^ 4), (∏ b ∈ range 4, fac data (bitsOf s : ℕ → E) b i x) *
      ∏ b ∈ range 4, (1 + bitsOf s b * H (4 * x + b)) = nibbles data H i x := by
  simp only [← prod_mul_distrib, fac]
  rw [sum_prod_bits fun b r => (1 + r + r * bitTab data b i x) * (1 + r * H (4 * x + b))]
  unfold nibbles nibble
  refine prod_congr rfl fun b _ => ?_
  rw [show 64 * (x / 16) + 4 * (x % 16) + b = 4 * x + b by omega]
  unfold bitTab
  split_ifs
  · linear_combination (2 + H (4 * x + b)) * two_zero (E := E)
  · linear_combination (1 + H (4 * x + b)) * two_zero (E := E)

theorem sum_patterns_one (H : ℕ → E) (x : ℕ) :
    ∑ s ∈ range (2 ^ 4), (∏ b ∈ range 4, (1 + (bitsOf s b : E))) *
      ∏ b ∈ range 4, (1 + bitsOf s b * H (4 * x + b)) = 1 := by
  simp only [← prod_mul_distrib]
  rw [sum_prod_bits fun b r => (1 + r) * (1 + r * H (4 * x + b))]
  exact prod_eq_one fun b _ => by linear_combination (1 + H (4 * x + b)) * two_zero (E := E)

theorem wSum_step (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (H pt p : ℕ → E) :
    wSum wtOne (stepQ nr w data H pt fun t => pt (nr + t)) (List.range (w + 8)) p =
      ext2 nr (w + 4) (nibbles data H) pt + 1 := by
  let σ : ℕ → ℕ := fun k => if k < 4 then k else rtAt w (k - 4)
  let τ : ℕ → ℕ := fun k => if k < 4 then k else 4 + rtBack w k
  have hσ : Sum.Inv (4 + (w + 4)) σ τ :=
    ⟨fun k hk => by simp only [σ, τ, rtAt, rtBack]; split_ifs <;> omega,
      fun k hk => by simp only [σ, τ, rtAt, rtBack]; split_ifs <;> omega⟩
  let Φ : ℕ → ℕ → E := fun s x => (∑ i ∈ range (2 ^ nr), eqv nr pt i *
      ∏ b ∈ range 4, fac data (bitsOf s) b i x + ∏ b ∈ range 4, (1 + bitsOf s b)) *
    (eqv (w + 4) (fun t => pt (nr + t)) x * ∏ b ∈ range 4, (1 + bitsOf s b * H (4 * x + b)))
  have h1 : ∀ y, stepQ nr w data H pt (fun t => pt (nr + t)) (bitsOf y) =
      Φ (pick (4 + (w + 4)) σ y % 16) (pick (4 + (w + 4)) σ y / 16) := fun y => by
    have := pick_lt 4 id y
    rw [stepQ_bits, pick_add 4 (w + 4) σ,
      pick_congr (n := 4) (σ := σ) (σ' := id) (fun k hk => by simp [σ, hk]),
      pick_congr (σ := fun k => σ (4 + k)) (σ' := rtAt w) (fun k _ => by simp [σ]),
      show (2 ^ 4 * pick (w + 4) (rtAt w) y + pick 4 id y) % 16 = pick 4 id y by omega,
      show (2 ^ 4 * pick (w + 4) (rtAt w) y + pick 4 id y) / 16 = pick (w + 4) (rtAt w) y by omega]
  rw [wSum_one (List.Perm.refl _) (stepQ_reads nr w data H pt _), sum_congr rfl fun y _ => h1 y,
    show w + 8 = 4 + (w + 4) by omega, sum_pick hσ fun z => Φ (z % 16) (z / 16), sum_pow_add, ext2,
    sum_comm (s := range (2 ^ nr)), ← sum_eqv_one (w + 4) fun t => pt (nr + t), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h2 : ∀ s ∈ range (2 ^ 4), Φ ((2 ^ 4 * x + s) % 16) ((2 ^ 4 * x + s) / 16) =
      (∑ i ∈ range (2 ^ nr), eqv nr pt i * eqv (w + 4) (fun t => pt (nr + t)) x *
        ((∏ b ∈ range 4, fac data (bitsOf s) b i x) *
          ∏ b ∈ range 4, (1 + bitsOf s b * H (4 * x + b)))) +
      eqv (w + 4) (fun t => pt (nr + t)) x * ((∏ b ∈ range 4, (1 + bitsOf s b)) *
          ∏ b ∈ range 4, (1 + bitsOf s b * H (4 * x + b))) := fun s hs => by
    have := mem_range.1 hs
    rw [show (2 ^ 4 * x + s) % 16 = s by omega, show (2 ^ 4 * x + s) / 16 = x by omega]
    simp only [Φ]
    rw [add_mul, sum_mul]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  rw [sum_congr rfl h2, sum_add_distrib, ← mul_sum, sum_patterns_one, mul_one, sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← mul_sum, sum_patterns]

theorem xt_bits (nr w : ℕ) (G : ℕ → ℕ → E) (y : ℕ) : xt nr w G (bitsOf y) =
    G (pick nr (place nr w) y) (pick (w + 4) (fun k => place nr w (nr + k)) y) :=
  ext2_pick nr (w + 4) (place nr w) y (fun _ _ => rfl) G

theorem wSum_of_aff {n : ℕ} {f Q : (ℕ → E) → E} (hf : AffOn (Set.Iio n) f) (hQ : Reads n Q)
    (h : ∀ y, Q (bitsOf y) = f (bitsOf y)) (p : ℕ → E) : wSum wtEq Q (List.range n) p = f p := by
  rw [wSum_eq (List.Perm.refl _) hQ, hf.extends p]
  exact sum_congr rfl fun y _ => by rw [h y]

theorem xt_fac {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool) (rb : ℕ → E) (b : ℕ)
    (q : ℕ → E) : xt nr w (fac data rb b) q = 1 + rb b + rb b * xt nr w (bitTab data b) q :=
  aff_ext (aff_xt h3 h2 _) ((AffOn.const _ (1 + rb b)).add ((aff_xt h3 h2 _).const_mul (rb b)))
    (fun y _ => by rw [xt_bits, xt_bits]; rfl) q

section Tail
variable (nr w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (rb : ℕ → E)

def pair (b b' : ℕ) : ℕ → ℕ → E := fun i x => fac data rb b i x * fac data rb b' i x

def layerA (q : ℕ → E) : E := xt nr w (pair data rb 0 1) q * xt nr w (pair data rb 2 3) q
def layerB (y : E) (q : ℕ → E) : E :=
  xt nr w (fac data rb 0) q * xt nr w (fac data rb 1) q +
    y * (xt nr w (fac data rb 0) q * xt nr w (fac data rb 1) q +
      xt nr w (fac data rb 2) q * xt nr w (fac data rb 3) q)

variable {nr w} (h3 : 3 ≤ nr) (h2 : 2 ≤ w)
include h3 h2

theorem layerA_mdeg : MDeg 2 (layerA nr w data rb) :=
  (mdeg_of_aff (aff_xt h3 h2 _)).mul (mdeg_of_aff (aff_xt h3 h2 _))

theorem layerB_mdeg (y : E) : MDeg 2 (layerB nr w data rb y) :=
  have h : ∀ b b', MDeg 2 fun q => xt nr w (fac data rb b) q * xt nr w (fac data rb b') q :=
    fun _ _ => (mdeg_of_aff (aff_xt h3 h2 _)).mul (mdeg_of_aff (aff_xt h3 h2 _))
  (h 0 1).add (((h 0 1).add (h 2 3)).const_mul y)

theorem wSum_layerA (p : ℕ → E) : wSum wtEq (layerA nr w data rb) (List.range (nr + w + 4)) p =
    xt nr w (fun i x => ∏ b ∈ range 4, fac data rb b i x) p :=
  wSum_of_aff (aff_xt h3 h2 _) (fun q q' h => by
      unfold layerA
      rw [reads_of_aff (aff_xt h3 h2 _) q q' h, reads_of_aff (aff_xt h3 h2 (pair data rb 2 3)) q q' h])
    (fun y => by simp only [layerA, xt_bits, pair, prod_range_succ, prod_range_zero]; ring) p

theorem wSum_layerB (y : E) (p : ℕ → E) :
    wSum wtEq (layerB nr w data rb y) (List.range (nr + w + 4)) p =
      xt nr w (pair data rb 0 1) p +
        y * (xt nr w (pair data rb 0 1) p + xt nr w (pair data rb 2 3) p) :=
  wSum_of_aff ((aff_xt h3 h2 _).add (((aff_xt h3 h2 _).add (aff_xt h3 h2 _)).const_mul y))
    (fun q q' h => by
      have e : ∀ b, xt nr w (fac data rb b) q = xt nr w (fac data rb b) q' := fun b =>
        reads_of_aff (aff_xt h3 h2 _) q q' h
      simp only [layerB, e])
    (fun z => by simp only [layerB, xt_bits, pair]) p

end Tail

variable [Fintype E]

noncomputable def botTail (nr w : ℕ) (rb tp rt : ℕ → E) (dv c : E) (p : ℕ → E) : Prot (BotOut E) :=
  (overCoords eqRoundDiff (List.range (nr + w + 4)) (c, p)).bind fun a =>
  (layerEnd2 a.1).bind fun e =>
  (overCoords eqRoundDiff (List.range (nr + w + 4)) (e.1, a.2)).bind fun c =>
  send (Fin 4 → E) fun x =>
  check (e.2 * ((1 + rb 0 + rb 0 * x 0) * (1 + rb 1 + rb 1 * x 1) +
      (1 + rb 2 + rb 2 * x 2) * (1 + rb 3 + rb 3 * x 3)) =
    c.1 + (1 + rb 0 + rb 0 * x 0) * (1 + rb 1 + rb 1 * x 1)) <|
  draw (Fin 2 → E) fun ν =>
  ret ⟨fun t => if t < 3 then c.2 (nr + w - 5 + 6 + t) else c.2 (t - 3),
    fun t => if t < 2 then c.2 (nr + w - 5 + 4 + t) else c.2 (nr - 3 + (t - 2)),
    fun t => if t < 2 then point ν t else c.2 (nr + w - 5 + (t - 2)),
    ∑ b : Fin 4, eqv 2 (point ν) b * x b, rb, tp, rt, dv⟩

def startPt (nr w : ℕ) (row r : ℕ → E) : ℕ → E := fun i =>
  if i < nr - 3 then row (3 + i) else if i < nr + w - 5 then r (5 + (2 + (i - (nr - 3))))
  else if i < nr + w - 5 + 4 then (if i - (nr + w - 5) < 3 then r (w + 5 + (i - (nr + w - 5))) else r 4)
  else if i < nr + w - 5 + 6 then r (5 + (i - (nr + w - 5 + 4))) else row (i - (nr + w - 5 + 6))

theorem bot_eq (nr w : ℕ) (st : E × (ℕ → E)) : bot nr w st =
    (plainRounds (w + 8) (st.1 + 1)).bind fun o => send (E × E) fun dm => check (dm.2 * dm.1 = o.1)
      (botTail nr w o.2 (fun t => st.2 (nr + t))
        (fun t => if t < 4 then (if t < 3 then o.2 (w + 5 + t) else o.2 4) else o.2 (5 + (t - 4)))
        dm.1 (dm.2 + ∏ b ∈ range 4, (1 + o.2 b)) (startPt nr w st.2 o.2)) := rfl

theorem rt_eq (w : ℕ) (r : ℕ → E) :
    (fun t => if t < 4 then (if t < 3 then r (w + 5 + t) else r 4) else r (5 + (t - 4))) =
      fun t => r (rtAt w t) := funext fun t => by unfold rtAt; split_ifs <;> rfl

theorem xt_start {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool) (row r : ℕ → E) :
    xt nr w (fun i x => ∏ b ∈ range 4, fac data r b i x) (startPt nr w row r) =
      dataPart nr w data row r fun t => r (rtAt w t) := by
  unfold xt ext2 dataPart
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [eqv_congr (n := nr) (p' := row) fun k hk => ?_,
    eqv_congr (n := w + 4) (p' := fun t => r (rtAt w t)) fun k hk => ?_]
  · simp only [startPt, place, rtAt]
    split_ifs <;> first | omega | rfl | (congr 1; omega)
  · simp only [startPt, place]
    split_ifs <;> first | omega | rfl | (congr 1; omega)

theorem bitHolds_iff {nr w : ℕ} (h3 : 3 ≤ nr) (_h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool)
    (q rb tp rt : ℕ → E) (ν : Fin 2 → E) (v dv : E) :
    BotOut.BitHolds nr w data ⟨fun t => if t < 3 then q (nr + w - 5 + 6 + t) else q (t - 3),
      fun t => if t < 2 then q (nr + w - 5 + 4 + t) else q (nr - 3 + (t - 2)),
      fun t => if t < 2 then point ν t else q (nr + w - 5 + (t - 2)), v, rb, tp, rt, dv⟩ ↔
    v = ∑ b : Fin 4, eqv 2 (point ν) b * xt nr w (bitTab data b) q := by
  unfold BotOut.BitHolds
  rw [bit_split nr w data _ _ _ (fun c => q (place nr w c)) ?_ ?_ ?_, eq_comm]
  · refine iff_of_eq (congrArg _ (sum_congr rfl fun b _ => ?_))
    rw [eqv_congr (n := 2) (p' := point ν) fun k hk => if_pos hk]
    rfl
  all_goals
    intro k hk
    simp only [place]
    split_ifs <;> first | omega | rfl | (congr 1; omega)

theorem all_bind {S T : Type} {κ : ENNReal} {R : T → Prop} {q : S → Prot T} (p : Prot S)
    (h : ∀ s, Doomed κ R (q s)) : Doomed κ R (p.bind q) :=
  Doomed.bind (R := fun _ => False) (fun s _ => h s) (doomed_of_false κ p)

theorem botTail_sound {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool) {κ : ℚ}
    (hκ : 2 / (Fintype.card E : ℚ) ≤ κ) (rb tp rt : ℕ → E) (dv c : E) (p : ℕ → E)
    (h : c ≠ xt nr w (fun i x => ∏ b ∈ range 4, fac data rb b i x) p) :
    Doomed (ENNReal.ofReal κ) (BotOut.BitHolds nr w data) (botTail nr w rb tp rt dv c p) := by
  have hκ' : ((2 : ℕ) : ℚ) / Fintype.card E ≤ κ := by exact_mod_cast hκ
  refine Doomed.bind (fun a ha => ?_) (over_sound diff_sound (layerA_mdeg data rb h3 h2) hκ'
    List.nodup_range (c, p) (by rwa [wSum_layerA data rb h3 h2]))
  refine Doomed.bind (fun e he => ?_) (end2_sound (div_card_le (by norm_num) hκ) ha)
  refine Doomed.bind (fun s hs => ?_)
    (over_sound diff_sound (layerB_mdeg data rb h3 h2 e.2) hκ' List.nodup_range (e.1, a.2)
      (by rwa [wSum_layerB data rb h3 h2]))
  intro x
  refine doomed_check.2 fun hc => ?_
  have hx : x ≠ fun b : Fin 4 => xt nr w (bitTab data b) s.2 := fun e' => hs (by
    simp only [layerB, xt_fac h3 h2]
    subst e'
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl] at hc
    linear_combination hc + (s.1 - e.2 * ((1 + rb 0 + rb 0 * xt nr w (bitTab data 0) s.2) *
      (1 + rb 1 + rb 1 * xt nr w (bitTab data 1) s.2) +
      (1 + rb 2 + rb 2 * xt nr w (bitTab data 2) s.2) *
      (1 + rb 3 + rb 3 * xt nr w (bitTab data 3) s.2))) * two_zero (E := E))
  exact doomed_draw_of _ ((chance_join_four hx).trans hκ) fun ν hν hb =>
    hν ((bitHolds_iff h3 h2 data _ _ _ _ ν _ _).1 hb)

theorem botTail_table {nr w : ℕ} {κ : ℚ} (hκ : 0 ≤ κ) (H rb tp rt : ℕ → E) (dv c : E) (p : ℕ → E)
    (h : tablePart w H tp rb rt ≠ dv) :
    Doomed (ENNReal.ofReal κ) (BotOut.TableHolds w H) (botTail nr w rb tp rt dv c p) :=
  all_bind _ fun _ => all_bind _ fun _ => all_bind _ fun _ _ => doomed_check.2 fun _ =>
    doomed_draw_of ∅ (by rwa [chance_empty]) fun _ _ => h

theorem botTail_live {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool) {δ : ℚ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (rb tp rt : ℕ → E) (dv c : E) (p : ℕ → E)
    (h : c = xt nr w (fun i x => ∏ b ∈ range 4, fac data rb b i x) p) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.BitHolds nr w data ∧ o.rb = rb ∧ o.tp = tp ∧ o.rt = rt ∧
      o.dv = dv) (botTail nr w rb tp rt dv c p) := by
  refine nd_bind (fun a ha => ?_) (over_live' diff_live (layerA_mdeg data rb h3 h2) h0 h1
    List.nodup_range (c, p) (by rwa [wSum_layerA data rb h3 h2]))
  refine nd_bind (fun e he => ?_) (end2_live h0 h1 ha)
  refine nd_bind (fun s hs => ?_) (over_live' diff_live (layerB_mdeg data rb h3 h2 e.2) h0 h1
    List.nodup_range (e.1, a.2) (by rwa [wSum_layerB data rb h3 h2]))
  refine nd_send (fun b : Fin 4 => xt nr w (bitTab data b) s.2) (nd_check ?_
    (nd_draw Set.univ h0 (by rwa [chance_univ]) fun ν _ hn =>
      hn ⟨(bitHolds_iff h3 h2 data _ _ _ _ ν _ _).2 rfl, rfl, rfl, rfl, rfl⟩))
  simp only [layerB, xt_fac h3 h2] at hs
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, hs]
  linear_combination (-(1 + rb 0 + rb 0 * xt nr w (bitTab data 0) s.2) *
    (1 + rb 1 + rb 1 * xt nr w (bitTab data 1) s.2)) * two_zero (E := E)

theorem bot_sound : BotStmt := by
  intro E _ _ _ nr w κ data H st h3 h2 hκ hne
  rw [bot_eq]
  refine Doomed.bind (fun o ho => ?_)
    (over_sound plain_sound (stepQ_mdeg nr w data H st.2 fun t => st.2 (nr + t))
      (by exact_mod_cast hκ) List.nodup_range (st.1 + 1, fun _ => 0)
      (by rw [wSum_step]; exact fun e => hne (add_right_cancel e)))
  intro dm
  refine doomed_check.2 fun hc => ?_
  rw [rt_eq]
  by_cases hd : tablePart w H (fun t => st.2 (nr + t)) o.2 (fun t => o.2 (rtAt w t)) = dm.1
  · refine (botTail_sound h3 h2 data hκ _ _ _ _ _ _ fun e => ho ?_).and_left
    rw [xt_start h3 h2] at e
    rw [stepQ, hd, ← e, ← hc]
    linear_combination (-dm.1 * ∏ b ∈ range 4, (1 + o.2 b)) * two_zero (E := E)
  · exact (botTail_table (le_trans (by positivity) hκ) H _ _ _ _ _ _ hd).and_right

theorem bot_live : BotLiveStmt := by
  intro E _ _ _ nr w δ data H st h3 h2 h0 h1 he
  have hq : (0 : ℚ) ≤ 1 / Fintype.card E := by positivity
  have hG : ∀ a : E, δ < chance {y : E | y ≠ a} := fun a => by
    rw [show {y : E | y ≠ a} = ({a} : Set E)ᶜ from rfl, chance_compl]
    unfold chance
    rw [Set.ncard_singleton]
    exact_mod_cast h1
  rw [bot_eq]
  refine nd_bind (fun o ho => ?_) (over_live plain_live
    (stepQ_mdeg nr w data H st.2 fun t => st.2 (nr + t)) h0
    (fun k => {y | y ≠ 1 + st.2 (nr + rtBack w k)}) (fun k => hG _) List.nodup_range
    (st.1 + 1, fun _ => 0) (by rw [wSum_step, he]))
  rw [rt_eq]
  refine nd_send (tablePart w H (fun t => st.2 (nr + t)) o.2 fun t => o.2 (rtAt w t),
    dataPart nr w data st.2 o.2 (fun t => o.2 (rtAt w t)) + ∏ b ∈ range 4, (1 + o.2 b))
    (nd_check ho.1.symm fun hd => botTail_live h3 h2 data h0 (by linarith) _ _ _ _ _ _ ?_
      (hd.mono le_rfl fun s hs => ⟨hs.1, ?_, fun k hk e => ?_⟩))
  · rw [xt_start h3 h2]
    linear_combination (∏ b ∈ range 4, (1 + o.2 b)) * two_zero (E := E)
  · unfold BotOut.TableHolds
    rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
    rfl
  · rw [hs.2.2.1, hs.2.2.2.1] at e
    have h := ho.2.1 (rtAt w k) (List.mem_range.2 (by unfold rtAt; split_ifs <;> omega))
    rw [show rtBack w (rtAt w k) = k by unfold rtAt rtBack; split_ifs <;> omega] at h
    exact h (by linear_combination e - (1 + st.2 (nr + k)) * two_zero (E := E))

theorem tree4_sound : Tree4Stmt := by
  intro E _ _ _ nr np w κ data H st h3 h2 hp hκ hne
  refine Doomed.bind (fun o ho => bot_sound E nr w κ data H o h3 h2 (div_card_le (by norm_num) hκ) ?_)
    (dense_sound E nr np (w + 4 - np) κ (nibbles data H) st h3 hκ hne)
  rwa [show np + (w + 4 - np) = w + 4 by omega] at ho

theorem tree4_live {nr np w : ℕ} {δ : ℚ} (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E) (st : E × (ℕ → E))
    (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hp : np ≤ w + 4) (h0 : 0 ≤ δ)
    (h1 : δ < 1 - 1 / (Fintype.card E : ℚ))
    (he : st.1 = ext2 nr np (top (w + 4 - np) (nibbles data H)) st.2) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.BitHolds nr w data ∧ o.TableHolds w H)
      (tree4 nr np w st) := by
  have hq : (0 : ℚ) ≤ 1 / Fintype.card E := by positivity
  refine nd_bind (fun o ho hd => bot_live E nr w δ data H o h3 h2 h0 h1 ?_
    (hd.mono le_rfl fun s hs => ⟨hs.1, hs.2.1⟩)) (dense_live' h3 h0 (by linarith) he)
  rwa [show np + (w + 4 - np) = w + 4 by omega] at ho

end Aggregate.Iop.Inner.Trees
