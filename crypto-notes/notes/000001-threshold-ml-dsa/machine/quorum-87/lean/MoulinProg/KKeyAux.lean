import MoulinProg.KKeyBase
import MoulinProg.KAux
/-! Small facts for the contracts of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kkMd : Md 16291530649 := .inl rfl
theorem kkFp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
section
variable {a b : Vec} {o o' x n m : Nat} {f g h : Nat → FP}
theorem W8.cast (w : W8 a o n f) (e : o' = o) : W8 a o' n f := e ▸ w
theorem W8.cat (h1 : W8 a o n f) (h2 : W8 a o' m g) (e : o' = o + 8 * n) (e1 : ∀ j, j < n → f j = h j) (e2 : ∀ j, j < m → g j = h (n + j)) :
    W8 a o (n + m) h := Wd.join (s := 8) (Wd.congr (s := 8) h1 e1) (Wd.congr (s := 8) (h2.cast e.symm) e2)
theorem W8.snoc {v : FP} (h1 : W8 a o n f) (h2 : W8 a o' 1 fun _ => v) (e : o' = o + 8 * n) (ev : v = f n) : W8 a o (n + 1) f :=
  h1.cat h2 e (fun _ _ => rfl) fun j hj => by rw [show j = 0 by omega]; exact ev
theorem W8.nil (h : o ≤ a.size) : W8 a o 0 f := ⟨h, nofun⟩
theorem kkSt {c v : Vec} {l : Nat} (hv : IsV v n f) (ha : Bnd a 256) (o : Nat) (e : x = o) (el : l = 8 * n) (h1 : x + l ≤ c.size) (h2 : x + l ≤ a.size)
    (hn : n < 2 ^ 40) : j_st.Does O [] [slice c x l, v] fun _ out =>
      Only a (Lang.splice a x (out 0)) [(o, o + 8 * n)] ∧ W8 (Lang.splice a x (out 0)) o n f :=
  (st_spec O Md.P hv (by rw [size_slice h1, el]) hn).mono fun _ _ h => kpPut ha h e (by omega)
theorem kkSt1 {c : Vec} {v : FP} {r : Nat} (ev : r = v.val) (ha : Bnd a 256) (o : Nat) (e : x = o) (h1 : x + 8 ≤ c.size) (h2 : x + 8 ≤ a.size) :
    j_st8.Does O [r] [slice c x 8] fun _ out => Only a (Lang.splice a x (out 0)) [(o, o + 8 * 1)] ∧ W8 (Lang.splice a x (out 0)) o 1 fun _ => v :=
  (j_st8.spec O _ r (size_slice h1) (ev ▸ Nat.lt_trans (val_lt v) (by decide))).mono fun _ _ h =>
    kpPut (s := 8) (n := 1) ha ⟨h.1, h.2.1, by omega, fun i hi => by rw [show i = 0 by omega]; exact h.2.2.trans ev⟩ e (by omega)
theorem kkNat (h : IsP a n f) {i : Nat} (hi : i < n) : (nat (rd a i) : FP) = f i := by rw [h.2 i hi, nat_val]
end
theorem kkCancel {r x c : FP} (h : r * sc Fields.P = x * (sc Fields.P * c)) : r = x * c := by
  have e := Lean.Grind.Field.mul_inv_cancel (sc_ne (p := Fields.P) Md.P)
  generalize sc Fields.P = s at h e
  have : r * (s * s⁻¹) = x * c * (s * s⁻¹) := by grind
  rwa [e, Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_one] at this
theorem IsSeg.cast {lt eq : Vec} {c m m' : Nat} {n n' : Nat → Nat} {S S' : Nat → SV} (h : IsSeg lt eq c m n S)
    (e : ∀ i, i < m' → i < m ∧ n' i ≤ n i ∧ S' i = S i) : IsSeg lt eq c m' n' S' :=
  let ⟨f, g, h1, h2, h3⟩ := h
  ⟨f, g, h1, h2, fun i hi k hk => by rw [(e i hi).2.2]; exact h3 i (e i hi).1 k (Nat.lt_of_lt_of_le hk (e i hi).2.1)⟩
theorem kkBit {p : Prop} [Decidable p] {q : Prop} [Decidable q] (h : p ↔ q) : (nat (bit p) : FP) = ind q := by
  by_cases c : p
  · rw [bit_pos c, ind, if_pos (h.1 c)]; rfl
  · rw [bit_neg c, ind, if_neg fun x => c (h.2 x)]; rfl
theorem kkSame {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : bit p = bit q := by
  by_cases c : p
  · rw [bit_pos c, bit_pos (h.1 c)]
  · rw [bit_neg c, bit_neg fun x => c (h.2 x)]
theorem kkPos {p : Prop} {_ : Decidable p} (h : p) : 1 = bit p := (bit_pos h).symm
theorem kkNeg {p : Prop} {_ : Decidable p} (h : ¬ p) : 0 = bit p := (bit_neg h).symm
theorem kkAnd {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : r ↔ p ∧ q) : bit p &&& bit q = bit r := by
  by_cases c : p <;> by_cases e : q <;> simp [bit, h, c, e]
theorem kkAndR {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : bit p &&& bit q = 1) : q := by
  by_cases c : p <;> by_cases e : q <;> simp_all [bit]
theorem kkNum {f g : Nat → FP} {n : Nat} (h : ∀ t, f t = g t) : (numV f n).val = (numV g n).val := by rw [funext h]
theorem kkVal (v : FP) : (v.val = 1 ↔ v = 1) ∧ (v.val ≤ 1 ↔ v = 0 ∨ v = 1) := by
  have h0 : (0 : FP).val = 0 := by decide +kernel
  have h1 : (1 : FP).val = 1 := by decide +kernel
  refine ⟨⟨fun h => val_inj (h.trans h1.symm), fun h => h ▸ h1⟩, fun h => ?_, fun h => by rcases h with h | h <;> subst h <;> omega⟩
  by_cases c : v.val = 0
  · exact .inl (val_inj (c.trans h0.symm))
  · exact .inr (val_inj (by omega))
theorem kkVal2 (v : FP) : v.val ≤ 2 ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
  have h0 : (0 : FP).val = 0 := by decide +kernel
  have h1 : (1 : FP).val = 1 := by decide +kernel
  have h2 : (2 : FP).val = 2 := by decide +kernel
  refine ⟨fun h => ?_, fun h => by rcases h with h | h | h <;> subst h <;> omega⟩
  by_cases c : v.val = 0
  · exact .inl (val_inj (c.trans h0.symm))
  by_cases c' : v.val = 1
  · exact .inr (.inl (val_inj (c'.trans h1.symm)))
  · exact .inr (.inr (val_inj (by omega)))
theorem pickK_lt (z : Nat → FP) (n : Nat) : pickK z n < 92 := pick_lt _ _
/-- The places of a key generation in d, and the room in A. -/
structure KN (A d : Vec) : Prop where
  sd : d.size = 18
  at' : rd d 0 = 68728 ∧ rd d 1 = 575144 ∧ rd d 4 = 625320 ∧ rd d 5 = 808096 ∧ rd d 6 = 990872 ∧ rd d 11 = 1332040
  sa : 1795208 ≤ A.size ∧ A.size < 2 ^ 40
  ba : Bnd A 256
theorem keyKN {R : Par} {i : Place} {hd px A d : Vec} (hg : R.kind = .keygen) (hh : HdrK R i hd px A) (hd' : IsD R d) : KN A d := by
  obtain ⟨n0, n1, n3, n4, n5, n6, n11, n7, sa, sa', ba⟩ := keyNums hg hh
  obtain ⟨sd, d0, d1, d3, d4, d5, d6, d11⟩ := keyD hd'
  exact ⟨sd, ⟨d0.trans n0, d1.trans n1, d4.trans n4, d5.trans n5, d6.trans n6, d11.trans n11⟩, ⟨sa, sa'⟩, ba⟩
theorem _root_.Threshold.JCode.j_keyT.size : j_keyT.data.size = 27 := by decide +kernel
theorem _root_.Threshold.JCode.j_keyT.bnd : Bnd j_keyT.data (2 ^ 16) := Bnd.of_all (by decide) (by decide +kernel)
end Threshold.JPf
