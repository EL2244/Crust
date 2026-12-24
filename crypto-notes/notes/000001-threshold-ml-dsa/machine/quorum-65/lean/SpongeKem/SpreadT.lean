import SpongeKem.SpreadR
import SpongeKem.SpreadS
/-! Over the matrix, two coins whose transforms differ in many pairs give one entry of u with small chance. -/
namespace Threshold.Moulin.Perm.Sp
open Skel Skel.Dist E2E Classical Kem
open Orc (octets)
open Lang (Oracle rd)
open Sig.Encode (simpleBitUnpack simpleBitUnpack_pack)

/-- The lists of n numbers below 7. -/
def sevens : Nat → List (List Nat) | 0 => [[]] | n + 1 => (List.range 7).flatMap fun b => (sevens n).map (b :: ·)
theorem sevens_length : ∀ n, (sevens n).length = 7 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [sevens, Sig.Encode.length_flatMap_const _ _ (7 ^ n) fun _ => by rw [List.length_map, sevens_length n], List.length_range, Nat.pow_succ']
theorem sevens_mem : ∀ {l : List Nat}, (∀ x ∈ l, x < 7) → l ∈ sevens l.length
  | [], _ => .head _
  | b :: l, h => List.mem_flatMap.2 ⟨b, List.mem_range.2 (h b (.head _)), List.mem_map.2 ⟨l, sevens_mem fun x m => h x (.tail _ m), rfl⟩⟩
/-- The differences of the coefficients, plus 3. -/
def gap (u u' : Poly) : List Nat := (List.range 256).map fun n => (rd u n + 3328 * rd u' n + 3) % 3329
theorem near {x y : Nat} (hx : x < 3329) (hy : y < 3329) (h : (2048 * x + 3329) / 6658 % 1024 = (2048 * y + 3329) / 6658 % 1024) :
    (x + 3328 * y + 3) % 3329 < 7 := by
  have : let a := (2048 * x + 3329) / 6658; let b := (2048 * y + 3329) / 6658; a = b ∨ a = 1024 ∧ b = 0 ∨ a = 0 ∧ b = 1024 := by omega
  have : y ≤ x + 3 ∧ x ≤ y + 3 ∨ x = 3328 ∧ y ≤ 1 ∨ x ≤ 1 ∧ y = 3328 := by omega
  rw [show x + 3328 * y + 3 = x + 3332 - y + 3329 * y - 3329 by omega]
  rcases this with c | ⟨rfl, c⟩ | ⟨c, rfl⟩
  · omega
  · obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    all_goals decide
  · omega
theorem gap_mem {f g f' g' : Poly} (h : compress 10 (add f g) = compress 10 (add f' g')) : gap (add f g) (add f' g') ∈ sevens 256 := by
  have k := @sevens_mem (gap (add f g) (add f' g')) fun x m => by
    obtain ⟨n, a, rfl⟩ := List.mem_map.1 m
    have a := List.mem_range.1 a
    have e := congrArg (simpleBitUnpack 10 · n) h
    simp only [compress, simpleBitUnpack_pack _ _ _ a, get_eq, Nat.mod_mod] at e
    exact near (by rw [rd_add _ _ a]; omega) (by rw [rd_add _ _ a]; omega) e
  rwa [gap, List.length_map, List.length_range] at k
theorem gap_par {a a' c c' e e' : Poly} (h : gap (add a e) (add a' e') = gap (add c e) (add c' e')) : Par a a' c c' := fun n m => by
  have k := up_iff.2 (List.map_inj_left.1 h n (List.mem_range.2 m))
  simp only [up_add, up_mul, show up 3328 = -1 from up_neg, ← cf.eq_1, cf_add _ _ m] at k
  grind
theorem point (c : F) : ((unifNat 3329).E fun s => yes (up s = c)) ≤ 1 / 3329 := by
  rw [E_congr_supp (g := fun s => if c.val = s then 1 else 0) fun s h => by
    have e : up s = c ↔ c.val = s := ⟨fun e => e ▸ Nat.mod_eq_of_lt (PF.unifNat_supp h), fun e => e ▸ Sig.ZP.ofNat_val c⟩
    simp only [yes, e], unifNat, E_unif, lsum_ite_eq List.nodup_range (List.mem_range.2 c.val_lt) fun _ => 1, List.length_range]
  decide +kernel

variable (y y' : Nat → Poly) (e e' : Poly)
/-- Pair k is the same in all entries; the places below 218 in other pairs. -/
def Equal (k : Nat) : Prop := ∀ j < 3, ∀ b < 2, cf (y j) (2 * k + b) = cf (y' j) (2 * k + b)
noncomputable def places : List Nat := (List.range 218).filter fun n => ¬ Equal y y' (n / 2)
def Gap (s : List Nat) (σ : Nat → Nat) : Prop := ∃ A : Nat → Poly, (∀ j < 3, ∀ n < 218, cf (A j) n = up (σ (218 * j + n))) ∧
  gap (add (nttInv (dot A y)) e) (add (nttInv (dot A y')) e') = s
variable {y y' e e'}
theorem slot {A A' : Nat → Poly} {k j : Nat} (hk : k < 128) (hj : j < 3) (h : Par (dot A y) (dot A y') (dot A' y) (dot A' y'))
    (n : ¬ ∀ b < 2, cf (y j) (2 * k + b) = cf (y' j) (2 * k + b)) (o : ∀ i < 3, i ≠ j → ∀ b < 2, cf (A i) (2 * k + b) = cf (A' i) (2 * k + b)) :
    ∀ b < 2, cf (A j) (2 * k + b) = cf (A' j) (2 * k + b) := by
  have a : 2 * k < 256 := by omega
  have b : 2 * k + 1 < 256 := by omega
  have u := h _ a; have v := h _ b
  simp only [dot, cf_add _ _ a, cf_add _ _ b, cf_even _ _ hk, cf_odd _ _ hk] at u v
  have t : ∀ p : Nat → Prop, (∀ b < 2, p (2 * k + b)) ↔ p (2 * k) ∧ p (2 * k + 1) := fun p =>
    ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun h => fun | 0, _ => h.1 | 1, _ => h.2⟩
  rw [t fun n => cf (y j) n = cf (y' j) n] at n
  have o0 := o 0 (by decide); have o1 := o 1 (by decide); have o2 := o 2 (by decide)
  rw [t fun n => cf (A _) n = cf (A' _) n] at o0 o1 o2 ⊢
  have z := pair_zero (x := cf (A j) (2 * k) - cf (A' j) (2 * k)) (y := cf (A j) (2 * k + 1) - cf (A' j) (2 * k + 1))
    (u := cf (y j) (2 * k) - cf (y' j) (2 * k)) (v := cf (y j) (2 * k + 1) - cf (y' j) (2 * k + 1)) hk (by clear u v; grind)
  clear o t h
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · rw [(o1 (by decide)).1, (o1 (by decide)).2, (o2 (by decide)).1, (o2 (by decide)).2] at u v
    have := z (by clear z v; grind) (by clear z u; grind); clear u v z; grind
  · rw [(o0 (by decide)).1, (o0 (by decide)).2, (o2 (by decide)).1, (o2 (by decide)).2] at u v
    have := z (by clear z v; grind) (by clear z u; grind); clear u v z; grind
  · rw [(o0 (by decide)).1, (o0 (by decide)).2, (o1 (by decide)).1, (o1 (by decide)).2] at u v
    have := z (by clear z v; grind) (by clear z u; grind); clear u v z; grind
theorem gap_le (h : 92 ≤ (places y y').length) (s : List Nat) :
    ((prodF (fun _ => unifNat 3329) (fun _ => 0) (List.range 654)).E fun σ => yes (Gap y y' e e' s σ)) ≤ (1 / 3329) ^ 92 := by
  obtain ⟨J, hJ⟩ := axiomOfChoice (r := fun k j : Nat => ¬ Equal y y' k → j < 3 ∧ ¬ ∀ b < 2, cf (y j) (2 * k + b) = cf (y' j) (2 * k + b))
    fun k => byContradiction fun c => c ⟨0, fun n => absurd (fun j a => byContradiction fun b => c ⟨j, fun _ => ⟨a, b⟩⟩) n⟩
  have m : ∀ n ∈ places y y', n < 218 ∧ J (n / 2) < 3 ∧ _ := fun n a =>
    ⟨List.mem_range.1 (List.mem_filter.1 a).1, hJ _ (of_decide_eq_true (List.mem_filter.1 a).2)⟩
  refine Rat.le_trans (fixed_le (PF.unifNat_mass (by decide)) _ (by decide +kernel) up point (fun n => 218 * J (n / 2) + n) (places y y')
    (fun n a => List.mem_range.2 (by have := m n a; omega))
    ((List.nodup_range.filter _).imp_of_mem fun a b c d => c (by have := m _ a; have := m _ b; omega)) _
    fun σ τ ⟨A, a, b⟩ ⟨A', a', b'⟩ o n c => ?_) (pow_anti (by decide +kernel) (by decide +kernel) h)
  obtain ⟨m1, m2, m3⟩ := m n c
  have k := slot (by omega) m2 (inv_par (gap_par (b.trans b'.symm))) m3 (fun i x z d w => by
    rw [a i x _ (by omega), a' i x _ (by omega), o _ fun l u v => z (by
      have := m l u
      rw [show n / 2 = l / 2 by omega]; omega)]) (n % 2) (by omega)
  rwa [Nat.div_add_mod, a _ m2 _ m1, a' _ m2 _ m1] at k
/-- A bound on the chance for one entry. -/
def row : Rat := 7 ^ 256 * (1 / 3329) ^ 92 + (lack + (lack + (lack + 0)))
def Meets (y y' : Nat → Poly) (e e' a b c : Poly) : Prop :=
  compress 10 (add (nttInv (dot ([a, b, c].getD · a) y)) e) = compress 10 (add (nttInv (dot ([a, b, c].getD · a) y')) e')
theorem row_le (h : 92 ≤ (places y y').length) : ((octets 840).E fun a => (octets 840).E fun b => (octets 840).E fun c =>
    yes (Meets y y' e e' (samp a) (samp b) (samp c))) ≤ row := by
  have l : 0 ≤ lack := by decide +kernel
  have o : ∀ p, yes p ≤ 1 := fun p => yes_le (fun _ => Rat.le_refl) (by decide)
  have z : (0 : Rat) ≤ 1 := by decide
  have k := union _ (sevens 256) _ fun s _ => gap_le (e := e) (e' := e') h s
  have i := Orc.prodF_iid (unifNat 3329) (fun _ => 0) (List.nodup_range (n := 654)) fun v => yes (∃ s ∈ sevens 256, Gap y y' e e' s (v.getD · 0))
  rw [List.length_range, Orc.iid_add _ 218 436] at i
  simp only [Orc.iid_add _ 218 218] at i
  rw [sevens_length, Rat.natCast_pow] at k
  refine Rat.le_trans (samp_le (fun a => (octets 840).E fun b => (octets 840).E fun c => yes (Meets y y' e e' a (samp b) (samp c))) _
    (Rat.add_nonneg l (Rat.add_nonneg l Rat.le_refl)) (fun _ => E_le_const _ z fun _ _ => E_le_const _ z fun _ _ => o _)
    (fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => yes_nonneg _) fun a u f =>
    samp_le (fun b => (octets 840).E fun c => yes (Meets y y' e e' a b (samp c))) _ (Rat.add_nonneg l Rat.le_refl)
      (fun _ => E_le_const _ z fun _ _ => o _) (fun _ => E_nonneg _ fun _ => yes_nonneg _) fun b v g =>
      samp_le (fun c => yes (Meets y y' e e' a b c)) _ Rat.le_refl (fun _ => o _) (fun _ => yes_nonneg _) fun c w j => ?_)
    (Rat.add_le_add_right.2 (Rat.le_trans (le_of_eq' i.symm) (Rat.le_trans (E_mono _ fun σ => yes_mono fun ⟨s, a, A, b, c⟩ =>
      ⟨s, a, A, fun j x n t => (b j x n t).trans (congrArg up ?_), c⟩) k)))
  · rw [Rat.add_zero]
    refine yes_mono fun t => ⟨_, gap_mem t, _, fun x p n q => up_iff.2 ?_, rfl⟩
    have := f.1; have := g.1
    obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    all_goals simp only [List.getD_cons_zero, List.getD_cons_succ, f.2 n q, g.2 n q, j.2 n q, Nat.mod_mod]
    all_goals simp only [List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_left (by omega), Nat.zero_add]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), show 218 * 1 + n - u.length = n by omega]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), show 218 * 2 + n - u.length - v.length = n by omega]
  · dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
end Threshold.Moulin.Perm.Sp
