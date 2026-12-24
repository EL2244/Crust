import MoulinProg.OPick1
/-! The products of a challenge with its conjugate, the filter and the test on pairs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable (O : Oracle)

/-- cc holds 256 plus the coefficients 0 to 127 of c c*. -/
def IsCC (cc : Vec) (c : Sig.NP Int) : Prop := cc.size = 128 ∧ Bnd cc 513 ∧ ∀ j, j < 128 → (rd cc j : Int) - 256 = (c * c.conj).coeff j
theorem chal_rd {d : Vec} {c : Sig.NP Int} (hd : d.toList = encChal c) {n : Nat} (hn : n < 256) : rd d n = (c.coeff n % 256).toNat := by
  rw [rd_of_toList hd, encChal]
  simp [tab, List.getD_eq_getElem?_getD, hn]
theorem small_term {a b B o : Nat} {u v : Int} (h : (B = 1 ∧ o = 1) ∨ (B = 2 ∧ o = 4)) (hu : u.natAbs ≤ B) (hv : v.natAbs ≤ B)
    (ha : a = (u % 256).toNat) (hb : b = (v % 256).toNat) : (((a * b + o) % 2 ^ 8 : Nat) : Int) = u * v + o ∧ (a * b + o) % 2 ^ 8 ≤ 2 * o := by
  subst ha hb
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases (show u = -1 ∨ u = 0 ∨ u = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show v = -1 ∨ v = 0 ∨ v = 1 by omega) with rfl | rfl | rfl <;> decide
  · rcases (show u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (show v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
theorem auto_gen {cc d : Vec} {c : Sig.NP Int} {B o : Nat} (ho : (B = 1 ∧ o = 1) ∨ (B = 2 ∧ o = 4)) (hc : cc.size = 128) (hd : d.toList = encChal c)
    (ht : ∀ k, k < 256 → (c.coeff k).natAbs ≤ B) :
    j_auto.Does O [o] [cc, d] fun _ out => (out 0).size = 128 ∧ Bnd (out 0) (512 * o + 1) ∧
      ∀ j, j < 128 → (rd (out 0) j : Int) - 256 * o = (c * c.conj).coeff j := by
  have o4 : o ≤ 4 ∧ B ≤ 2 := by omega
  have sd : d.size = 256 := by rw [size_of_toList hd, encChal]; simp [tab]
  have bd : Bnd d 256 := Bnd.of_lt (by decide) fun n hn => by rw [chal_rd hd (by omega)]; omega
  have tf : ∀ m : Nat, m < 512 → (c.f ((m : Int) - 256)).natAbs ≤ B := fun m hm => by
    by_cases h : m < 256
    · rw [Sig.NP.anti', Int.natAbs_neg]; exact ht m h
    · rw [show (m : Int) - 256 = (m - 256 : Nat) by omega]; exact ht (m - 256) (by omega)
  vc_start
  vc_for Bnd x 256 ∧ ∀ m, m < i → rd x m = (256 - rd d m) % 2 ^ 8 ∧ rd x (256 + m) = rd d m
  · exact ⟨Bnd.zeros (by decide), fun m hm => by omega⟩
  · vc
    refine ⟨(inv.1.wr (Nat.mod_lt _ (by decide))).wr (bd i), fun m hm => ?_⟩
    simp only [rd_wr, size_wr]
    by_cases e : m = i
    · subst e
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      exact ⟨rfl, rfl⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact inv.2 m (by omega)
  have bx := inv.1
  have hx : ∀ m : Nat, m < 512 → rd x m = (c.f ((m : Int) - 256) % 256).toNat := fun m hm => by
    by_cases h : m < 256
    · have a := ht m h
      rw [Sig.NP.anti', (inv.2 m h).1, chal_rd hd h, show c.f m = c.coeff m from rfl]
      omega
    · have a := (inv.2 (m - 256) (by omega)).2
      rw [show 256 + (m - 256) = m by omega] at a
      rw [a, chal_rd hd (by omega), show (m : Int) - 256 = (m - 256 : Nat) by omega]; rfl
  clear inv
  vc_for ∀ m, m < j → rd cc m ≤ 512 * o ∧ (rd cc m : Int) - 256 * o = (c * c.conj).coeff m
  · intro m hm; omega
  · have hI := inv
    vc
    vc_for (s : Int) = (i * o : Nat) + Sig.sumTo i (fun m => c.f m * c.f ((m : Int) - j)) ∧ s ≤ 2 * (i * o)
    · exact ⟨by rw [Nat.zero_mul]; rfl, by omega⟩
    · have t := small_term ho (tf (256 + i) (by omega)) (tf (256 + i - j) (by omega)) (hx _ (by omega)) (hx _ (by omega))
      rw [show ((256 + i : Nat) : Int) - 256 = i by omega, show ((256 + i - j : Nat) : Int) - 256 = i - j by omega] at t
      have i2 := inv.2
      have i3 : i * o ≤ 256 * 4 := Nat.mul_le_mul (by omega) o4.1
      vc!
      rw [Sig.sumTo_succ, Nat.succ_mul]
      have := inv.1
      generalize i * o = io at *
      omega
    · vc
      intro m hm
      rw [rd_wr]; split
      · next e =>
        refine ⟨by have := inv.2; omega, ?_⟩
        rw [e.1, inv.1, show (c * c.conj).coeff j = (c * c.conj).f j from rfl, Sig.NP.mul_f,
          Sig.sumTo_congr (f := fun i => c.f i * c.conj.f ((j : Int) - i)) (g := fun m => c.f m * c.f ((m : Int) - j)) fun m _ => by
            rw [Sig.NP.conj_f, show -((j : Int) - m) = m - j by omega]]
        omega
      · exact hI m (by omega)
  · vc
    exact ⟨sz_cc, Bnd.of_lt (by omega) fun m hm => by have := (inv m (by omega)).1; omega, fun m hm => (inv m hm).2⟩
theorem auto_spec {cc d : Vec} {c : Sig.NP Int} (hc : cc.size = 128) (hd : d.toList = encChal c) (ht : Tern c.coeff) :
    j_auto.Does O [1] [cc, d] fun _ out => IsCC (out 0) c :=
  (auto_gen O (B := 1) (.inl ⟨rfl, rfl⟩) hc hd ht).mono fun _ _ h => ⟨h.1, h.2.1, fun j hj => by have := h.2.2 j hj; omega⟩
theorem sumsq_spec {cc : Vec} {m : Nat} {x : Sig.NP Int} (sc : cc.size = 128) (bc : Bnd cc 2049) (hm : m ≤ 1024)
    (h : ∀ j, j < 128 → (rd cc j : Int) - m = x.coeff j) :
    j_sumsq.Does O [m] [cc] fun r _ => (r : Int) = Sig.sum127 x x ∧ r ≤ 536870912 := by
  vc_start
  vc
  vc_for (s : Int) = Sig.sumTo (j - 1) (fun n => x.coeff (n + 1) * x.coeff (n + 1)) ∧ s ≤ 4194304 * j
  · exact ⟨rfl, by omega⟩
  · have a := h j hi_j
    have b := bc j
    have i2 := inv.2
    have e : Sig.sumTo (j + 1 - 1) (fun n => x.coeff (n + 1) * x.coeff (n + 1)) = s + ((rd cc j : Int) - m) * ((rd cc j : Int) - m) := by
      rw [show j + 1 - 1 = j - 1 + 1 by omega, Sig.sumTo_succ, ← inv.1, show j - 1 + 1 = j by omega, ← a]
    vc_split
    · have q1 : (m - rd cc j) * (m - rd cc j) ≤ 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
      vc!
      rw [e, Int.natCast_add, Int.natCast_mul, show ((m - rd cc j : Nat) : Int) = -((rd cc j : Int) - m) by omega, Int.neg_mul_neg]
      exact ⟨rfl, by omega⟩
    · have q1 : (rd cc j - m) * (rd cc j - m) ≤ 2048 * 2048 := Nat.mul_le_mul (by omega) (by omega)
      vc!
      rw [e, Int.natCast_add, Int.natCast_mul, show ((rd cc j - m : Nat) : Int) = (rd cc j : Int) - m by omega]
      exact ⟨rfl, by omega⟩
  · vc
    exact ⟨inv.1, by have := inv.2; omega⟩
theorem filter_iff {c : Sig.NP Int} (ht : Tern c.coeff) :
    rowL.Passes c ↔ (c * c.conj).coeff 0 = 49 ∧ Sig.sum127 (c * c.conj) (c * c.conj) ≤ 1450 := by
  show Sig.IsChallenge 49 c ∧ Sig.sum127 (c * c.conj) (c * c.conj) ≤ 1450 ↔ _
  refine and_congr_left' ⟨Sig.challenge_cc0, fun h => ?_⟩
  have t : ∀ j, j < 256 → c.coeff j = -1 ∨ c.coeff j = 0 ∨ c.coeff j = 1 := fun j hj => by have := ht j hj; omega
  exact ⟨t, (Sig.challenge_cc0 ⟨t, rfl⟩).symm.trans h⟩
theorem bit_same {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : bit p = bit q := by by_cases hp : p <;> simp [bit, hp, ← h]
theorem bit_not {p : Prop} {_ : Decidable p} (h : ¬ p) : 0 = bit p := (if_neg h).symm
theorem size_chal {d : Vec} {c : Sig.NP Int} (hd : d.toList = encChal c) : d.size = 256 := by rw [size_of_toList hd, encChal]; simp [tab]
theorem filter_spec {d : Vec} {c : Sig.NP Int} (hd : d.toList = encChal c) (ht : Tern c.coeff) :
    j_filter.Does O [] [d] fun r _ => r = bit (rowL.Passes c) := by
  have sd := size_chal hd
  vc_start
  vc_call auto_spec O size_zeros hd ht
  obtain ⟨c1, c2, c3⟩ := h_j_auto
  have c0 := c3 0 (by omega)
  vc_call sumsq_spec O (m := 256) c1 (c2.mono (by decide)) (by decide) c3
  have e := h_j_sumsq.1
  vc!
  refine bit_same ?_
  rw [filter_iff ht]
  omega
theorem pairs_iff (a b : Sig.NP Int) : rowL.Pairs a b ↔ 0 ≤ 13984475 - ((a + b) * (a + b).conj).coeff 0 * 114679 ∧
    4 * 1045557020 * Sig.sum127 ((a + b) * (a + b).conj) ((a + b) * (a + b).conj) ≤
      (13984475 - ((a + b) * (a + b).conj).coeff 0 * 114679) * (13984475 - ((a + b) * (a + b).conj).coeff 0 * 114679) := Iff.rfl
theorem twin_spec {a b : Vec} {x y : Sig.NP Int} (ha : a.toList = encChal x) (hb : b.toList = encChal y) (tx : Tern x.coeff) (ty : Tern y.coeff) :
    j_twin.Does O [] [a, b] fun r _ => r = bit (rowL.Pairs x y) := by
  have sa := size_chal ha
  have sb := size_chal hb
  have ba : Bnd a 256 := Bnd.of_lt (by decide) fun n hn => by rw [chal_rd ha (by omega)]; omega
  have bb : Bnd b 256 := Bnd.of_lt (by decide) fun n hn => by rw [chal_rd hb (by omega)]; omega
  have ad : ∀ k, (x + y).coeff k = x.coeff k + y.coeff k := fun _ => rfl
  vc_start
  vc
  vc_for Fill d (zeros 256) (fun n => ((x + y).coeff n % 256).toNat) i
  · exact Fill.start
  · vc
    refine inv.wr (by omega) ?_
    rw [chal_rd ha hi_i, chal_rd hb hi_i, ad]
    omega
  have ed : d.toList = encChal (x + y) := (inv.is sz_d).toList
  vc_call auto_gen O (B := 2) (o := 4) (.inr ⟨rfl, rfl⟩) size_zeros ed fun k hk => by have := tx k hk; have := ty k hk; rw [ad]; omega
  obtain ⟨c1, c2, c3⟩ := h_j_auto
  have c0 := c3 0 (by omega)
  have b0 := c2 0
  rw [pairs_iff]
  generalize (x + y) * (x + y).conj = z at *
  vc_split
  · vc_step 1
    vc_call sumsq_spec O (m := 1024) (x := z) c1 c2 (by decide) fun j hj => by have := c3 j hj; omega
    obtain ⟨e, l⟩ := h_j_sumsq
    have q1 : r * r ≤ 131415771 * 131415771 := Nat.mul_le_mul (by omega) (by omega)
    vc!
    refine bit_same ?_
    rw [show 13984475 - z.coeff 0 * 114679 = (r : Int) by omega, ← Int.natCast_mul, ← e]
    omega
  · vc!
    exact bit_not fun h => by have := h.1; omega
end Threshold.JPf
