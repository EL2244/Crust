import MoulinProg.KDealE
import MoulinProg.KDealG
/-! Words through slices. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kpCut {p : Nat} [FermatPrime p] {s o n x l : Nat} {a : Vec} {f : Nat → Zp p} (h : Wd s a o n f) (e : x = o) (el : l = s * n) :
    Wd s (Lang.slice a x l) 0 n f := by
  subst e el
  have := h.slice (u := x) (l := s * n) (Nat.le_refl _) (Nat.le_refl _) h.1
  rwa [Nat.sub_self] at this
theorem kpPut {p : Nat} [FermatPrime p] {s o n x : Nat} {a b : Vec} {f : Nat → Zp p} (ha : Bnd a 256)
    (h : b.size = s * n ∧ Bnd b 256 ∧ Wd s b 0 n f) (e : x = o) (hs : o + s * n ≤ a.size) :
    Only a (Lang.splice a x b) [(o, o + s * n)] ∧ Wd s (Lang.splice a x b) o n f := by
  subst e
  have := Only.splice (o := x) ha h.2.1 (by omega)
  rw [h.1] at this
  exact ⟨this, h.2.2.splice (u := x) (by omega)⟩
/-- Outside S, b is a. -/
def KFr (a b : Vec) (S : Nat → Prop) : Prop := b.size = a.size ∧ Bnd b 256 ∧ ∀ n, ¬ S n → rd b n = rd a n
theorem KFr.refl {a : Vec} {S} (h : Bnd a 256) : KFr a a S := ⟨rfl, h, fun _ _ => rfl⟩
theorem KFr.step {a b c : Vec} {S x y} (h : KFr a b S) (h' : Only b c [(x, y)]) (e : ∀ n, x ≤ n → n < y → S n) : KFr a c S :=
  ⟨h'.1.trans h.1, h'.2.1, fun n hn => (h'.2.2 n fun r hr => by
    cases List.mem_singleton.1 hr
    exact (Nat.lt_or_ge n x).imp id fun c => Nat.le_of_not_lt fun c' => hn (e n c c')).trans (h.2.2 n hn)⟩
theorem KFr.only {a b : Vec} {S ts} (h : KFr a b S) (e : ∀ n, (∀ r ∈ ts, n < r.1 ∨ r.2 ≤ n) → ¬ S n) : Only a b ts :=
  ⟨h.1, h.2.1, fun n hn => h.2.2 n (e n hn)⟩
theorem KFr.w {p : Nat} [FermatPrime p] {a b : Vec} {S s o n} {f : Nat → Zp p} (h : KFr a b S) (w : Wd s a o n f)
    (e : ∀ k, o ≤ k → k < o + s * n → ¬ S k) : Wd s b o n f := w.keep h.1 fun k h1 h2 => h.2.2 k (e k h1 h2)
theorem kpKeep {p : Nat} [FermatPrime p] {a b : Vec} {x y s o n} {f : Nat → Zp p} (h : Only a b [(x, y)]) (w : Wd s a o n f)
    (e : o + s * n ≤ x ∨ y ≤ o) : Wd s b o n f := h.w w fun r hr => by cases List.mem_singleton.1 hr; exact e
theorem kpSub {p : Nat} [FermatPrime p] {a : Vec} {s o n k m x} {f : Nat → Zp p} (h : Wd s a o n f) (e : x = o + s * k) (hm : k + m ≤ n) :
    Wd s a x m fun j => f (k + j) := e ▸ h.sub hm
theorem kpSt {a v : Vec} {n o x l : Nat} {f : Nat → FP} (ba : Bnd a 256) (hv : IsV v n f) (e : x = o) (el : l = 8 * n) (hs : o + 8 * n ≤ a.size)
    (hn : n < 2 ^ 40) : j_st.Does O [] [slice a x l, v] fun _ out => Only a (splice a x (out 0)) [(o, o + 8 * n)] ∧ Wd 8 (splice a x (out 0)) o n f :=
  (st_spec O Md.P hv (by rw [size_slice] <;> omega) hn).mono fun _ _ h => kpPut ba h e hs
theorem kpSt4 {a v : Vec} {n o x l : Nat} {f : Nat → Fq} (ba : Bnd a 256) (hv : IsV v n f) (e : x = o) (el : l = 4 * n) (hs : o + 4 * n ≤ a.size)
    (hn : n < 2 ^ 40) : j_st4.Does O [] [slice a x l, v] fun _ out => Only a (splice a x (out 0)) [(o, o + 4 * n)] ∧ Wd 4 (splice a x (out 0)) o n f :=
  (st4_spec O Md.P hv (by rw [size_slice] <;> omega) hn).mono fun _ _ h => kpPut ba h e hs
theorem kpLd {a v : Vec} {n o x l : Nat} {f : Nat → FP} (ba : Bnd a 256) (h : Wd 8 a o n f) (hv : v.size = n) (e : x = o) (el : l = 8 * n)
    (hn : n < 2 ^ 40) : j_ld.Does O [] [v, slice a x l] fun _ out => IsV (out 0) n f := ld_spec O Md.P hv (kpCut h e el) ba.slice hn
theorem kpHalf : (2 : FP)⁻¹ = nat 8145765325 := by
  have h : (2 : FP) * nat 8145765325 = 1 := by decide +kernel
  have h2 : (2 : FP) ≠ 0 := by decide +kernel
  grind
/-- The words of a range that was copied. -/
theorem kpMoved {p : Nat} [FermatPrime p] {s o n t : Nat} {a b : Vec} {f : Nat → Zp p} (h : Wd s a o n f) (ht : t + s * n ≤ b.size)
    (e : ∀ k, k < s * n → rd b (t + k) = rd a (o + k)) : Wd s b t n f := ⟨ht, fun i hi => by
  rw [← h.2 i hi]
  refine Threshold.Lang.le_same fun k hk => ?_
  have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_add] at this
  rw [getD_toList, getD_toList, Nat.add_assoc, Nat.add_assoc, e _ (by omega)]⟩
theorem kpSplice {p : Nat} [FermatPrime p] {a b : Vec} {n m o : Nat} {f g : Nat → Zp p} (h : IsV a n f) (hb : IsV b m g) (ho : o + m ≤ n) :
    IsV (Lang.splice a o b) n fun k => if o ≤ k ∧ k < o + m then g (k - o) else f k := ⟨by rw [size_splice]; exact h.1, fun k hk => by
  have := h.1; have := hb.1
  rw [rd_splice]
  by_cases c : o ≤ k ∧ k < o + m
  · rw [if_pos (by omega)]; simp only [if_pos c]; exact hb.2 _ (by omega)
  · rw [if_neg (by omega)]; simp only [if_neg c]; exact h.2 k hk⟩
end Threshold.JPf
