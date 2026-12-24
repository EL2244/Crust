import NistP.Small.X86.Invert52Words
import NistP.Small.X86.Invert52Certs
import NistP.Small.Words.Inverse
import NistP.Small.Words.Refs
import NistP.Arith.Sound
/-! # INVERT with IFMA: the long numbers -/
namespace NistP.Small.X86.Inv52
open Isa NistP.Inversion NistP.Cert.Inv NistP.Cert.Inv.Neon NistP.Arith NistP.Small.Inv
set_option exponentiation.threshold 700
set_option maxRecDepth 8000
variable {F : Calls}

def vec (v : ℕ → W) : List W := (List.range 11).map v
def Limbs (v : ℕ → W) (N : ℤ) : Prop := (∀ j < 11, (v j).toNat < 2 ^ 52) ∧ Cert.Inv.num 52 (fun j => ((v j).toNat : ℤ)) 0 11 = N
/-- X in limbs, the top one with its bias -/
def Long (v : ℕ → W) (X : ℤ) : Prop := Limbs v (X + 2 ^ 571)
/-- The same in eight limbs, if short -/
def Held (short : Bool) (v : ℕ → W) (X : ℤ) : Prop := if short then Limbs v (X + 2 ^ 415) ∧ v 8 = 0 ∧ v 9 = 0 ∧ v 10 = 0 else Long v X
instance {v N} : Decidable (Limbs v N) := by unfold Limbs; infer_instance

theorem Limbs.congr {v w N} (h : Limbs v N) (e : ∀ j < 11, w j = v j) : Limbs w N :=
  ⟨fun j hj => e j hj ▸ h.1 j hj, h.2 ▸ num_congr fun j hj => by rw [e _ (by omega)]⟩
theorem Limbs.low {v N} (h : Limbs v N) : Md 52 (v 0) N := by
  obtain ⟨r, e⟩ := num_two (b := 52) (s := 0) (n := 9) (v := fun j => ((v j).toNat : ℤ))
  exact ⟨-((v 1).toNat + 2 ^ 52 * r), by rw [← h.2, e]; ring⟩
theorem Long.low {v X} (h : Long v X) : Md 52 (v 0) X := (Limbs.low h).congr ⟨2 ^ 519, by ring⟩

theorem Held.low {short v X} (h : Held short v X) : Md 52 (v 0) X := by cases short; exacts [Long.low h, (Limbs.low h.1).congr ⟨2 ^ 363, by ring⟩]
theorem Held.congr {short v w X} (h : Held short v X) (e : ∀ j < 11, w j = v j) : Held short w X := by
  cases short; exacts [Limbs.congr h e, ⟨h.1.congr e, (e 8 (by omega)).trans h.2.1, (e 9 (by omega)).trans h.2.2.1, (e 10 (by omega)).trans h.2.2.2⟩]
theorem Limbs.eight {v N} (h : Limbs v N) (z : v 8 = 0 ∧ v 9 = 0 ∧ v 10 = 0) : Cert.Inv.num 52 (fun j => ((v j).toNat : ℤ)) 0 8 = N := by
  rw [← h.2, num.eq_2 52 _ 0 10, num.eq_2 52 _ 0 9, num.eq_2 52 _ 0 8]; simp [z]
theorem Limbs.small {v} {N : ℤ} (h : Limbs v N) (s : N < 2 ^ 416) : v 8 = 0 ∧ v 9 = 0 ∧ v 10 = 0 := by
  have := (num_bounds (b := 52) (s := 0) (n := 8) (v := fun j => ((v j).toNat : ℤ)) fun i hi => ⟨by omega, by have := h.1 (0 + i) (by omega); omega⟩).1
  have e := h.2
  rw [num.eq_2 52 _ 0 10, num.eq_2 52 _ 0 9, num.eq_2 52 _ 0 8] at e
  norm_num at e s
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> show _ = 0 <;> omega

theorem within_below {x : List W} {s n top} : Within (below s n top) x ↔ ∀ i < n, 0 ≤ sAt x (s + i) ∧ sAt x (s + i) < top := by
  simp only [Within, below, List.forall_mem_map, List.mem_range, Int.le_sub_one_iff]
theorem within_sized {x : List W} {i k r} : Within (sized i k :: r) x ↔ (-2 ^ k ≤ sAt x i ∧ sAt x i ≤ 2 ^ k) ∧ Within r x := List.forall_mem_cons
theorem toInt_small {w : W} (h : w.toNat < 2 ^ 60) : w.toInt = w.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem holds {s f c e} (h : Arith.check s [] f c e = true) : s.Holds (f.eval F) (f.Pre F) := Arith.check_sound _ s [] f c e nofun h

macro "spec_at " h:ident : tactic => `(tactic| simp [side, updateSpec, shortSpec, enterSpec, signedSpec, sixthSpec, raiseSpec, one, valWith, valWith_append, valWith_limbs, Slp.eval, Slp.runLines, comb, NistP.Expr.eval,
  -add_left_inj, -add_right_inj] at $h:ident)

theorem update_spec {d0 k0 d1 k1 t : W} {a b m : ℕ → W} {P Q A B M Z : ℤ} (h0 : Entry d0 k0 P) (h1 : Entry d1 k1 Q) (even : (P + Q) % 2 = 0)
    (ha : Long a A) (hb : Long b B) (hm : Limbs m M) (ht : t.toNat < 2 ^ 52) (e : 2 ^ 52 * Z = P * A + Q * B + t.toNat * M) (size : |Z| ≤ 2 ^ 530) :
    let y := (update 11).eval F ([d0, k0, d1, k1, word ((P + Q) / 2 - 2 ^ 51), t] ++ vec a ++ vec b ++ vec m)
    Long (y.getD · 0) Z ∧ |sAt y 11| ≤ 2 ^ 60 := by
  obtain ⟨p0, p1, p2⟩ := h0; obtain ⟨q0, q1, q2⟩ := h1
  generalize ex : [d0, k0, d1, k1, word ((P + Q) / 2 - 2 ^ 51), t] ++ vec a ++ vec b ++ vec m = x
  dsimp only
  have x0 : sAt x 0 = d0.toNat := ex ▸ toInt_small (w := d0) (by omega)
  have x1 : sAt x 1 = k0.toNat := ex ▸ toInt_small (w := k0) (by omega)
  have x2 : sAt x 2 = d1.toNat := ex ▸ toInt_small (w := d1) (by omega)
  have x3 : sAt x 3 = k1.toNat := ex ▸ toInt_small (w := k1) (by omega)
  have x4 : sAt x 4 = (P + Q) / 2 - 2 ^ 51 := ex ▸ word_toInt (by omega) (by omega)
  have x5 : sAt x 5 = t.toNat := ex ▸ toInt_small (w := t) (by omega)
  have xa (j) (hj : j < 11) : sAt x (6 + j) = (a (0 + j)).toNat := by
    have := ha.1 j hj; subst ex; interval_cases j <;> exact toInt_small (this.trans (by norm_num))
  have xb (j) (hj : j < 11) : sAt x (17 + j) = (b (0 + j)).toNat := by
    have := hb.1 j hj; subst ex; interval_cases j <;> exact toInt_small (this.trans (by norm_num))
  have xm (j) (hj : j < 11) : sAt x (28 + j) = (m (0 + j)).toNat := by
    have := hm.1 j hj; subst ex; interval_cases j <;> exact toInt_small (this.trans (by norm_num))
  obtain ⟨z, c⟩ := Spec.useSigned (holds (F := F) update_ok) (by decide +kernel) (by decide +kernel) rfl rfl (x := x) (by
    simp only [updateSpec, side, updateIn, within_append, within_below, within_sized, Nat.lt_one_iff, forall_eq, Nat.add_zero, x0, x1, x2, x3, x4]
    refine ⟨⟨by omega, by omega, nofun⟩, fun i hi => ?_⟩
    rcases (by omega : i = 0 ∨ 1 ≤ i ∧ i < 12 ∨ 12 ≤ i ∧ i < 23 ∨ 23 ≤ i) with rfl | h | h | h
    · rw [x5]; omega
    · have := ha.1 (i - 1) (by omega); rw [show 5 + i = 6 + (i - 1) by omega, xa _ (by omega), Nat.zero_add]; omega
    · have := hb.1 (i - 12) (by omega); rw [show 5 + i = 17 + (i - 12) by omega, xb _ (by omega), Nat.zero_add]; omega
    · have := hm.1 (i - 23) (by omega); rw [show 5 + i = 28 + (i - 23) by omega, xm _ (by omega), Nat.zero_add]; omega)
  have c := Congr.eq0 c 0
  generalize (update 11).eval F x = y at *
  spec_at c
  rw [x0, x1, x2, x3, x4, x5, (num_congr xa).trans ha.2, (num_congr xb).trans hb.2, (num_congr xm).trans hm.2] at c
  simp only [updateSpec, side, updateOut, within_append, within_below, within_sized] at z
  obtain ⟨⟨low, -, w, -⟩, l⟩ := z
  have l0 := l 0 (by omega); have l1 := l 1 (by omega)
  obtain ⟨h, eh⟩ : ∃ h, P + Q = 2 * h := ⟨(P + Q) / 2, by omega⟩
  have c : 2 ^ 52 * (Cert.Inv.num 52 (sAt y) 0 11 - 2 ^ 571 - Z - 1) + (sAt y 13 + sAt y 14 + 1) = 0 := by
    rw [eh, Int.mul_ediv_cancel_left _ (by norm_num)] at c
    linear_combination c - e + (A + 2 ^ 571) * p2 + (B + 2 ^ 571) * q2 + 2 ^ 571 * eh
  change 0 ≤ sAt y 13 ∧ sAt y 13 < _ at l0; change 0 ≤ sAt y 14 ∧ sAt y 14 < _ at l1
  have v : Cert.Inv.num 52 (sAt y) 0 11 = Z + 2 ^ 571 := by omega
  have top := num_bounds (b := 52) low
  have all (j) (hj : j < 11) : 0 ≤ sAt y j ∧ sAt y j < 2 ^ 52 := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · simpa using low j c
    · rw [num.eq_2 52 _ 0 10, Nat.zero_add] at v; rw [abs_le] at size; norm_num at top v size ⊢; omega
  exact ⟨⟨fun j hj => by have := u_of_s (all j hj).1; have := all j hj; simp only [uAt] at *; omega, v ▸ num_congr fun j hj => u_of_s (all _ (by omega)).1⟩, abs_le.2 w⟩

theorem short_spec {d0 k0 d1 k1 t : W} {a b m : ℕ → W} {P Q A B M Z : ℤ} (h0 : Entry d0 k0 P) (h1 : Entry d1 k1 Q) (even : (P + Q) % 2 = 0)
    (ha : Held true a A) (hb : Held true b B) (hm : Limbs m M) (sm : M < 2 ^ 416) (ht : t.toNat < 2 ^ 52) (e : 2 ^ 52 * Z = P * A + Q * B + t.toNat * M) (size : |Z| ≤ 2 ^ 400) :
    let y := (update 8).eval F ([d0, k0, d1, k1, word ((P + Q) / 2 - 2 ^ 51), t] ++ vec a ++ vec b ++ vec m)
    Held true (y.getD · 0) Z ∧ |sAt y 11| ≤ 2 ^ 60 := by
  obtain ⟨ha, za⟩ := ha; obtain ⟨hb, zb⟩ := hb
  obtain ⟨p0, p1, p2⟩ := h0; obtain ⟨q0, q1, q2⟩ := h1
  generalize ex : [d0, k0, d1, k1, word ((P + Q) / 2 - 2 ^ 51), t] ++ vec a ++ vec b ++ vec m = x
  dsimp only
  have x0 : sAt x 0 = d0.toNat := ex ▸ toInt_small (w := d0) (by omega)
  have x1 : sAt x 1 = k0.toNat := ex ▸ toInt_small (w := k0) (by omega)
  have x2 : sAt x 2 = d1.toNat := ex ▸ toInt_small (w := d1) (by omega)
  have x3 : sAt x 3 = k1.toNat := ex ▸ toInt_small (w := k1) (by omega)
  have x4 : sAt x 4 = (P + Q) / 2 - 2 ^ 51 := ex ▸ word_toInt (by omega) (by omega)
  have x5 : sAt x 5 = t.toNat := ex ▸ toInt_small (w := t) (by omega)
  have xa (j) (hj : j < 11) : sAt x (6 + j) = (a (0 + j)).toNat := by
    have := ha.1 j hj; subst ex; interval_cases j <;> exact toInt_small (this.trans (by norm_num))
  have xb (j) (hj : j < 11) : sAt x (17 + j) = (b (0 + j)).toNat := by
    have := hb.1 j hj; subst ex; interval_cases j <;> exact toInt_small (this.trans (by norm_num))
  have xm (j) (hj : j < 11) : sAt x (28 + j) = (m (0 + j)).toNat := by
    have := hm.1 j hj; subst ex; interval_cases j <;> exact toInt_small (this.trans (by norm_num))
  obtain ⟨z, c⟩ := Spec.useSigned (holds (F := F) short_ok) (by decide +kernel) (by decide +kernel) rfl rfl (x := x) (by
    simp only [shortSpec, side, within_append, within_below, within_sized, Nat.lt_one_iff, forall_eq, Nat.add_zero, x0, x1, x2, x3, x4]
    refine ⟨⟨⟨⟨by omega, by omega, nofun⟩, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h
      · rw [x5]; omega
      · have := ha.1 (i - 1) (by omega); rw [show 5 + i = 6 + (i - 1) by omega, xa _ (by omega), Nat.zero_add]; omega
    · have := hb.1 i (by omega); rw [xb _ (by omega), Nat.zero_add]; omega
    · have := hm.1 i (by omega); rw [xm _ (by omega), Nat.zero_add]; omega)
  have zero : ((update 8).eval F x).getD 8 0 = 0 ∧ ((update 8).eval F x).getD 9 0 = 0 ∧ ((update 8).eval F x).getD 10 0 = 0 := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  have c := Congr.eq0 c 0
  generalize (update 8).eval F x = y at *
  spec_at c
  rw [x0, x1, x2, x3, x4, x5, (num_congr fun j hj => xa j (by omega)).trans (ha.eight za), (num_congr fun j hj => xb j (by omega)).trans (hb.eight zb), (num_congr fun j hj => xm j (by omega)).trans (hm.eight (hm.small sm))] at c
  simp only [shortSpec, side, within_append, within_below, within_sized] at z
  obtain ⟨⟨low, -, w, -⟩, l⟩ := z
  have l0 := l 0 (by omega); have l1 := l 1 (by omega)
  obtain ⟨h, eh⟩ : ∃ h, P + Q = 2 * h := ⟨(P + Q) / 2, by omega⟩
  have c : 2 ^ 52 * (Cert.Inv.num 52 (sAt y) 0 8 - 2 ^ 415 - Z - 1) + (sAt y 13 + sAt y 14 + 1) = 0 := by
    rw [eh, Int.mul_ediv_cancel_left _ (by norm_num)] at c
    linear_combination c - e + (A + 2 ^ 415) * p2 + (B + 2 ^ 415) * q2 + 2 ^ 415 * eh
  change 0 ≤ sAt y 13 ∧ sAt y 13 < _ at l0; change 0 ≤ sAt y 14 ∧ sAt y 14 < _ at l1
  have v : Cert.Inv.num 52 (sAt y) 0 8 = Z + 2 ^ 415 := by omega
  have top := num_bounds (b := 52) low
  have all (j) (hj : j < 8) : 0 ≤ sAt y j ∧ sAt y j < 2 ^ 52 := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · simpa using low j c
    · rw [num.eq_2 52 _ 0 7, Nat.zero_add] at v; rw [abs_le] at size; norm_num at top v size ⊢; omega
  refine ⟨⟨⟨fun j hj => ?_, ?_⟩, zero⟩, abs_le.2 w⟩
  · by_cases c : j < 8
    · have := u_of_s (all j c).1; have := all j c; simp only [uAt] at *; omega
    · obtain rfl | rfl | rfl : j = 8 ∨ j = 9 ∨ j = 10 := by omega
      all_goals simp only [zero]; decide
  · rw [num.eq_2 52 _ 0 10, num.eq_2 52 _ 0 9, num.eq_2 52 _ 0 8, ← v, ← num_congr (n := 8) (s := 0) (s' := 0) (v := uAt y) fun j hj => u_of_s (all _ (by omega)).1]
    simp only [Nat.zero_add, zero]; simp; rfl

theorem held_spec {short : Bool} {d0 k0 d1 k1 t : W} {a b m : ℕ → W} {P Q A B M Z : ℤ} (h0 : Entry d0 k0 P) (h1 : Entry d1 k1 Q) (even : (P + Q) % 2 = 0) (ha : Held short a A) (hb : Held short b B)
    (hm : Limbs m M) (sm : short → M < 2 ^ 416) (ht : t.toNat < 2 ^ 52) (e : 2 ^ 52 * Z = P * A + Q * B + t.toNat * M) (size : |Z| ≤ if short then 2 ^ 400 else 2 ^ 530) :
    let y := (update (if short then 8 else 11)).eval F ([d0, k0, d1, k1, word ((P + Q) / 2 - 2 ^ 51), t] ++ vec a ++ vec b ++ vec m)
    Held short (y.getD · 0) Z ∧ |sAt y 11| ≤ 2 ^ 60 := by
  cases short; exacts [update_spec h0 h1 even ha hb hm ht e size, short_spec h0 h1 even ha hb hm (sm rfl) ht e size]

/-- Without a multiple of m, the first two sums give the bits from 26 on. -/
theorem update_high {short : Bool} {d : List W} {a b : ℕ → W} (l : d.length = 5) {Z : ℤ} : let y := (update (if short then 8 else 11)).eval F (d ++ 0 :: vec a ++ vec b ++ vec fun _ => 0)
    Held short (y.getD · 0) Z → |sAt y 11| ≤ 2 ^ 60 → Md 26 (sar (y.getD 11 0) 26) (Z / 2 ^ 26) ∧ ∀ c, Md 52 (sar (y.getD 11 0) 26 - word c + upW (y.getD 12 0) 26 38) (Z / 2 ^ 26 - c) := by
  obtain ⟨d0, k0, d1, k1, s, rfl⟩ : ∃ d0 k0 d1 k1 s, d = [d0, k0, d1, k1, s] := match d, l with | [_, _, _, _, _], _ => ⟨_, _, _, _, _, rfl⟩
  intro y h w
  have e0 : y.getD 0 0 = c1 (y.getD 11 0 + 0 + 0) 0 52 := by cases short <;> kernel_rfl
  have e1 : y.getD 1 0 = c1 (y.getD 12 0 + 0 + 0 + sar (y.getD 11 0 + 0 + 0) 52) 0 52 := by cases short <;> kernel_rfl
  obtain ⟨r, e⟩ := num_two (b := 52) (s := 0) (n := 9) (v := fun j => ((y.getD j 0).toNat : ℤ))
  obtain ⟨o, h⟩ : ∃ o : ℤ, Cert.Inv.num 52 (fun j => ((y.getD j 0).toNat : ℤ)) 0 11 = Z + 2 ^ 104 * o := by cases short; exacts [⟨2 ^ 467, h.2.trans (by ring)⟩, ⟨2 ^ 311, h.1.2.trans (by ring)⟩]
  rw [h, e0, Nat.zero_add, e1] at e
  rw [← word_of_toInt (y.getD 11 0), ← word_of_toNat (y.getD 12 0)] at e ⊢
  simp only [sAt, abs_le] at w
  generalize (y.getD 11 0).toInt = u at *; generalize ((y.getD 12 0).toNat : ℤ) = v at *
  simp only [BitVec.add_zero, show (0 : W) = 0#64 from rfl, sar_word (a := u) (by omega) (by omega), word_add, c1_toNat _ _ (show 52 ≤ 64 by omega)] at e ⊢
  have a1 := word_toNat u; have a2 := word_toNat (v + u / 2 ^ 52)
  obtain ⟨n, en⟩ : (2 : ℤ) ^ 52 ∣ u / 2 ^ 26 + 2 ^ 26 * v - Z / 2 ^ 26 := by norm_num at e a1 a2 ⊢; omega
  exact ⟨(md_w _).congr ⟨2 ^ 26 * n - v, by linear_combination en⟩, fun c => (((md_w _).sub (by omega) (md_w c)).add (by omega)
    (((md_w v).up (k := 26) (len := 38) (by omega)).mono (by omega))).congr ⟨n, by linear_combination en⟩⟩

theorem factor_spec {d0 k0 d1 k1 a b i : W} {P Q A B M : ℤ} (h0 : Entry d0 k0 P) (h1 : Entry d1 k1 Q) (ha : Md 52 a A) (hb : Md 52 b B) (hi : (2 : ℤ) ^ 52 ∣ i.toNat * M + 1) :
    ∃ t : W, factor.eval F [a, d0, b, d1, i] = [t] ∧ t.toNat < 2 ^ 52 ∧ (2 : ℤ) ^ 52 ∣ P * A + Q * B + t.toNat * M := by
  refine ⟨c1 (i + lo52 i (word (2 ^ 52 - 1) + lo52 a d0 + lo52 b d1)) 0 52, by kernel_rfl, by rw [c1_toNat _ _ (by omega)]; omega, ?_⟩
  have p : Md 52 d0 P := ⟨k0.toNat, by linear_combination h0.2.2⟩
  have q : Md 52 d1 Q := ⟨k1.toNat, by linear_combination h1.2.2⟩
  have mi : Md 52 i i.toNat := by simp [Md]
  have := (mi.add (by omega) (md_lo52 mi (((md_w (2 ^ 52 - 1)).add (by omega) (md_lo52 ha p)).add (by omega) (md_lo52 hb q)))).low (len := 52) le_rfl (by omega)
  convert ((Dvd.dvd.mul_right this M).add (hi.mul_left (P * A + Q * B))).add (Dvd.intro (i.toNat * M) rfl) using 1; ring

theorem number_num {x : List W} (l : x.length = 9) : (number x : ℤ) = Cert.Inv.num 64 (uAt x) 0 9 := by
  match x, l with
  | [_, _, _, _, _, _, _, _, _], _ => simp [number, Cert.Inv.num, uAt]; ring

/-- Words without a range, and those with a range from 0, are read without a sign. -/
theorem at_unsigned {rs : Ranges} {x : List W} {s n : ℕ} (h : ∀ i < n, s + i < vbase ∧ ((rs.lookup (s + i)).isSome → 0 ≤ sAt x (s + i))) {b} :
    Cert.Inv.num b (at' rs x) s n = Cert.Inv.num b (uAt x) s n := num_congr fun i hi => by
  rw [at', if_pos (h i hi).1]; split
  · exact (u_of_s ((h i hi).2 ‹_›)).symm
  · rfl

theorem enter_spec {x : List W} (l : x.length = 9) (h : number x < 2 ^ 528) : Long ((enter.eval F x).getD · 0) (2 * number x) := by
  have e := number_num l
  have top : uAt x 8 < 2 ^ 16 := by
    have := (num_bounds (b := 64) (s := 0) (n := 8) (v := uAt x) fun i _ => ⟨Int.natCast_nonneg _, by have := (x.getD (0 + i) 0).isLt; simp only [uAt]; omega⟩).1
    rw [num.eq_2 64 _ 0 8, Nat.zero_add] at e; norm_num at this e h ⊢; omega
  have s8 := s_of_u (top.trans (by norm_num))
  have : 0 ≤ uAt x 8 := Int.natCast_nonneg _
  obtain ⟨z, -, c⟩ := Spec.use (holds (F := F) enter_ok) (by decide +kernel) (by decide +kernel) rfl rfl (x := x) (within_below.2 fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [s8]; exact ⟨this, top⟩)
  have z := within_below.1 z
  have c := Congr.eq0 c 0
  spec_at c
  rw [at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun _ => (z i hi).1⟩, at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by
    obtain rfl : i = 8 := by revert i; decide
    rw [Nat.zero_add, s8]; exact this⟩, ← e] at c
  exact ⟨fun j hj => by have := z j hj; have := u_of_s this.1; simp only [uAt, Nat.zero_add] at *; omega, c⟩

theorem signed_spec {d : ℕ → W} {D s : ℤ} (hs : s = 0 ∨ s = -1) (h : Long d D) : (2 : ℤ) ^ 576 ∣ number (signed.eval F (word s :: vec d)) - (1 + 2 * s) * D := by
  have xd (j) (hj : j < 11) : sAt (word s :: vec d) (1 + j) = (d (0 + j)).toNat := by
    have := h.1 j hj; interval_cases j <;> exact toInt_small (this.trans (by norm_num))
  have w : Within ((0, ⟨s, s⟩) :: below 1 11) (word s :: vec d) := List.forall_mem_cons.2 ⟨by
    have : sAt (word s :: vec d) 0 = s := word_toInt (by omega) (by omega)
    simp only [this, le_refl, and_self], within_below.2 fun i hi => by have := h.1 i hi; rw [xd i hi, Nat.zero_add]; omega⟩
  have H : (signedSpec s).Holds (signed.eval F) (signed.Pre F) := by rcases hs with rfl | rfl; exacts [holds plus_ok, holds minus_ok]
  have c := Congr.at (Spec.use H (by rcases hs with rfl | rfl <;> decide +kernel) rfl rfl rfl w).2.2 0
  spec_at c
  rw [at_unsigned fun i hi => ⟨by simp [vbase]; omega, by simp⟩, at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun _ => by rw [xd i hi]; omega⟩,
    (num_congr fun i hi => (u_of_s (by rw [xd i hi]; omega)).trans (xd i hi)).trans h.2, ← number_num (by kernel_rfl)] at c
  convert c using 2 <;> norm_num

theorem sixth_spec {t : W} {w m : List W} (ht : t.toNat < 128) (lw : w.length = 9) (lm : m.length = 9) :
    ∀ {z}, z = (sixth.eval F (t :: w ++ m)).take 9 → ∃ l : ℤ, 0 ≤ l ∧ l < 64 ∧ number z < 2 ^ 570 ∧ (2 : ℤ) ^ 576 ∣ l + 64 * number z - (number w + t.toNat * number m) := by
  intro _ ez; rw [ez]; clear ez
  have x0 : sAt (t :: w ++ m) 0 = t.toNat := toInt_small (w := t) (by omega)
  obtain ⟨z, -, c⟩ := Spec.use (holds (F := F) sixth_ok) (by decide +kernel) (by decide +kernel) rfl rfl (x := t :: w ++ m) (within_below.2 fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [x0]; omega)
  have c := Congr.at c 0
  simp only [sixthSpec, side, within_append, within_below, Nat.lt_one_iff, forall_eq, Nat.add_zero] at z
  have ly : (sixth.eval F (t :: w ++ m)).length = 10 := by kernel_rfl
  have ew : Cert.Inv.num 64 (uAt (t :: w ++ m)) 1 9 = number w := by
    rw [number_num lw]; exact num_congr fun i hi => by simp [uAt, add_comm 1, List.getElem?_append_left (lw ▸ hi)]
  have em : Cert.Inv.num 64 (uAt (t :: w ++ m)) 10 9 = number m := by
    rw [number_num lm]; exact num_congr fun i hi => by rw [show 10 + i = 9 + i + 1 by omega]; simp [uAt, List.getElem?_append_right, lw]
  generalize sixth.eval F (t :: w ++ m) = y at *
  spec_at c
  rw [at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by
      obtain rfl : i = 8 := by revert i; decide
      exact z.1.1⟩, at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by exfalso; revert i; decide⟩,
    at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by exfalso; revert i; decide⟩] at c
  erw [ew, em, show at' (below 0 1 128) (t :: (w ++ m)) 0 = t.toNat from x0, show at' (below 8 1 288230376151711744 ++ below 9 1 64) y 9 = sAt y 9 from rfl] at c
  have e : (number (y.take 9) : ℤ) = Cert.Inv.num 64 (uAt y) 0 9 := by
    rw [number_num (by simp [ly])]; exact num_congr fun i hi => by simp [uAt, hi]
  refine ⟨_, z.2.1, z.2.2, ?_, by rw [e]; exact c⟩
  have := (num_bounds (b := 64) (s := 0) (n := 8) (v := uAt y) fun i _ => ⟨Int.natCast_nonneg _, by have := (y.getD (0 + i) 0).isLt; simp only [uAt]; omega⟩).2
  rw [num.eq_2 64 _ 0 8, Nat.zero_add, u_of_s z.1.1] at e; norm_num at this e z ⊢; omega

def shaped (m : ℕ) : Prop := m.log2 + 1 = 384 ∧ m + (2 ^ 128 + 2 ^ 96 + 1) = 2 ^ 384 + 2 ^ 32 ∨ m.log2 + 1 = 521 ∧ m + 1 = 2 ^ 521
instance {m} : Decidable (shaped m) := by unfold shaped; infer_instance

theorem raise_spec {m : ℕ} (hm : shaped m) {x : List W} (l : x.length = 9) (h : number x < m) :
    ∃ c : ℤ, Long (((raise (m.log2 + 1)).eval F x).getD · 0) (2 * c) ∧ 0 ≤ c ∧ c ≤ 2 * m ∧ (m : ℤ) ∣ 64 * number x - c := by
  have e := number_num l
  have u (y : List W) (i) : 0 ≤ uAt y i ∧ uAt y i < 2 ^ 64 := ⟨Int.natCast_nonneg _, by have := (y.getD i 0).isLt; simp only [uAt]; omega⟩
  have low (y : List W) (s n) := num_bounds (b := 64) (s := s) (n := n) (v := uAt y) fun i _ => u y _
  have long {y : List W} {v : ℤ} (z : ∀ i < 11, 0 ≤ sAt y (0 + i) ∧ sAt y (0 + i) < 2 ^ 52) (c : Cert.Inv.num 52 (uAt y) 0 11 = v + 2 ^ 571) : Long (y.getD · 0) v :=
    ⟨fun j hj => by have := z j hj; have := u_of_s this.1; simp only [uAt, Nat.zero_add] at *; omega, c⟩
  rcases hm with ⟨s, hm⟩ | ⟨s, hm⟩ <;> rw [s]
  · obtain ⟨z, -, c⟩ := Spec.use (holds (F := F) raise384_ok) (by decide +kernel) (by decide +kernel) rfl rfl (x := x) nofun
    have c0 := Congr.eq0 c 0
    have c1 := Congr.eq0 c 1
    simp only [raiseSpec, side, within_append, within_below, Nat.lt_one_iff, forall_eq, Nat.add_zero, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceEqDiff, if_false, show Nat.min 6 8 = 6 from rfl, Nat.reduceSub] at z
    generalize (raise 384).eval F x = y at *
    spec_at c0; spec_at c1
    have a (b s n) (h : s + n ≤ 21) : Cert.Inv.num b (at' (below 0 11 ++ (below 11 1 64 ++ below 18 3 1)) y) s n = Cert.Inv.num b (uAt y) s n := at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by
      by_cases a : s + i < 11
      · simpa using (z.1.1 _ a).1
      by_cases a : s + i = 11
      · exact a ▸ z.1.2.1
      by_cases a : s + i < 18
      · exfalso; revert k; have : 12 ≤ s + i := by omega
        generalize s + i = j at *; interval_cases j <;> decide
      · simpa [show 18 + (s + i - 18) = s + i by omega] using (z.2 (s + i - 18) (by omega)).1⟩
    have q : at' (below 0 11 ++ (below 11 1 64 ++ below 18 3 1)) y 11 = sAt y 11 := rfl
    have t (i) (h : i < 3) : uAt y (18 + i) = 0 := by have := z.2 i h; have := u_of_s this.1; omega
    have b : Cert.Inv.num 64 (at' [] x) 0 6 = Cert.Inv.num 64 (uAt x) 0 6 := at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by simp at k⟩
    erw [a 52 0 11 (by omega), a 64 12 9 (by omega), q] at c0
    erw [a 64 12 9 (by omega), q, b] at c1
    have := low y 12 6; have := low x 0 6; have := u x 6; have := u x 7; have := u x 8; have := t 0 (by omega); have := t 1 (by omega); have := t 2 (by omega)
    rw [num.eq_2 64 _ 12 8, num.eq_2 64 _ 12 7, num.eq_2 64 _ 12 6] at c0 c1
    rw [num.eq_2 64 _ 0 8, num.eq_2 64 _ 0 7, num.eq_2 64 _ 0 6] at e
    have hm : (m : ℤ) = 2 ^ 384 - (2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1) := by omega
    refine ⟨64 * number x - sAt y 11 * m, long z.1.1 ?_, ?_, ?_, ⟨sAt y 11, by ring⟩⟩ <;> rw [hm] <;> norm_num at * <;> omega
  · have top : uAt x 8 < 2 ^ 9 := by have := low x 0 8; rw [num.eq_2 64 _ 0 8, Nat.zero_add] at e; norm_num at *; omega
    have s8 := s_of_u (top.trans (by norm_num))
    obtain ⟨z, -, c⟩ := Spec.use (holds (F := F) raise521_ok) (by decide +kernel) (by decide +kernel) rfl rfl (x := x) (within_below.2 fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [s8]; exact ⟨(u x 8).1, top⟩)
    have c0 := Congr.eq0 c 0
    have c1 := Congr.eq0 c 1
    simp only [raiseSpec, side, within_append, within_below, Nat.lt_one_iff, forall_eq, Nat.add_zero, Nat.reduceAdd, Nat.reduceDiv, if_true, show Nat.min 9 8 = 8 from rfl, Nat.reduceSub] at z
    generalize (raise 521).eval F x = y at *
    spec_at c0; spec_at c1
    have a (b s n) (h : s + n ≤ 21) : Cert.Inv.num b (at' (below 0 11 ++ (below 11 1 64 ++ below 20 1 512)) y) s n = Cert.Inv.num b (uAt y) s n := at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by
      by_cases a : s + i < 11
      · simpa using (z.1.1 _ a).1
      by_cases a : s + i = 11
      · exact a ▸ z.1.2.1
      by_cases a : s + i < 20
      · exfalso; revert k; have : 12 ≤ s + i := by omega
        generalize s + i = j at *; interval_cases j <;> decide
      · exact (show s + i = 20 by omega) ▸ z.2.1⟩
    have q : at' (below 0 11 ++ (below 11 1 64 ++ below 20 1 512)) y 11 = sAt y 11 := rfl
    have b : Cert.Inv.num 64 (at' (below 8 1 512) x) 0 9 = Cert.Inv.num 64 (uAt x) 0 9 := at_unsigned fun i hi => ⟨by simp [vbase]; omega, fun k => by
      obtain rfl : i = 8 := by revert i; decide
      rw [Nat.zero_add, s8]; exact (u x 8).1⟩
    erw [a 52 0 11 (by omega), a 64 12 9 (by omega), q] at c0
    erw [a 64 12 9 (by omega), q, b, ← e] at c1
    have := low y 12 8; have := u_of_s z.2.1
    rw [num.eq_2 64 _ 12 8] at c0 c1
    have hm : (m : ℤ) = 2 ^ 521 - 1 := by omega
    refine ⟨64 * number x - sAt y 11 * m, long z.1.1 ?_, ?_, ?_, ⟨sAt y 11, by ring⟩⟩ <;> rw [hm] <;> norm_num at * <;> omega

/-- From eleven limbs to eight, and back -/
theorem Long.short {v : ℕ → W} {X : ℤ} (h : Long v X) (h0 : 0 ≤ X) (s : X < 2 ^ 400) : Held true (fun j => if 8 ≤ j then 0 else if j = 7 then v 7 ||| word (2 ^ 51) else v j) X := by
  have := num_bounds (b := 52) (s := 0) (n := 7) (v := fun j => ((v j).toNat : ℤ)) fun i hi => ⟨by omega, by have := h.1 (0 + i) (by omega); omega⟩
  have e := h.2
  have := h.1 7 (by omega); have := h.1 8 (by omega); have := h.1 9 (by omega); have := h.1 10 (by omega)
  rw [num.eq_2 52 _ 0 10, num.eq_2 52 _ 0 9, num.eq_2 52 _ 0 8, num.eq_2 52 _ 0 7] at e
  simp only [Nat.zero_add] at e
  have o : (v 7 ||| word (2 ^ 51)).toNat = 2 ^ 51 + (v 7).toNat := by
    rw [BitVec.toNat_or, show (word (2 ^ 51)).toNat = 2 ^ 51 * 1 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by norm_num at *; omega), Nat.mul_one]
  refine ⟨⟨fun j hj => ?_, ?_⟩, rfl, rfl, rfl⟩
  · have := h.1 j hj
    dsimp only; split_ifs; exacts [by decide, by rw [o]; norm_num at *; omega, this]
  · rw [num.eq_2 52 _ 0 10, num.eq_2 52 _ 0 9, num.eq_2 52 _ 0 8, num.eq_2 52 _ 0 7, num_congr (n := 7) (s' := 0) (v' := fun j => ((v j).toNat : ℤ)) fun j hj => by simp [show ¬ 8 ≤ j by omega, show j ≠ 7 by omega]]
    simp only [Nat.zero_add, le_refl, ite_true, Nat.reduceLeDiff, ite_false, o]; norm_num at *; omega
theorem Held.long {v : ℕ → W} {X : ℤ} (h : Held true v X) : let t := v 7 - word (2 ^ 51)
    Long (fun j => if j = 7 then c1 t 0 52 else if j = 10 then sar t 63 + word (2 ^ 51) else if 7 < j then c1 (sar t 63) 0 52 else v j) X := by
  intro t
  have e := h.1.eight h.2
  have := h.1.1 7 (by omega)
  rw [num.eq_2 52 _ 0 7] at e
  have et : t = word ((v 7).toNat - 2 ^ 51) := by rw [← word_sub, word_of_toNat]
  have k : ∃ s : ℤ, sar t 63 = word s ∧ ((c1 t 0 52).toNat : ℤ) = (v 7).toNat - 2 ^ 51 - s * 2 ^ 52 ∧ (s = 0 ∨ s = -1) := by
    have := word_toNat (((v 7).toNat : ℤ) - 2 ^ 51)
    rw [c1_toNat _ _ (by omega), et]
    by_cases c : (v 7).toNat < 2 ^ 51
    · exact ⟨-1, sar_63_neg (by omega) (by omega), by norm_num at *; omega, .inr rfl⟩
    · exact ⟨0, sar_63_nonneg (by omega) (by omega), by norm_num at *; omega, .inl rfl⟩
  obtain ⟨s, es, a, hs⟩ := k
  rw [es]
  refine ⟨fun j hj => ?_, ?_⟩
  · have := h.1.1 j hj
    dsimp only; split_ifs; exacts [by rw [c1_toNat _ _ (by omega)]; omega, by rcases hs with rfl | rfl <;> decide, by rcases hs with rfl | rfl <;> decide, this]
  · rw [num.eq_2 52 _ 0 10, num.eq_2 52 _ 0 9, num.eq_2 52 _ 0 8, num.eq_2 52 _ 0 7, num_congr (n := 7) (s' := 0) (v' := fun j => ((v j).toNat : ℤ)) fun j hj => by simp [show j ≠ 10 by omega, show j ≠ 7 by omega, show ¬ 7 < j by omega]]
    simp only [Nat.zero_add, ite_true, Nat.reduceEqDiff, Nat.reduceLT, ite_false, a] at e ⊢
    rcases hs with rfl | rfl
    · rw [show (c1 (word 0) 0 52).toNat = 0 from rfl, show (word 0 + word (2 ^ 51)).toNat = 2 ^ 51 from rfl]; norm_num at *; omega
    · rw [show (c1 (word (-1)) 0 52).toNat = 2 ^ 52 - 1 from rfl, show (word (-1) + word (2 ^ 51)).toNat = 2 ^ 51 - 1 from rfl]; norm_num at *; omega

end NistP.Small.X86.Inv52
