import MoulinProg.LFftC
/-! The mixing. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

section
variable {y a t u : Vec} {c n : Nat} {f : Nat → FP}
theorem had_spec (ha : IsV a (c * 256) f) (hc : c < 2 ^ 20) : j_had.Does O [c] [a] fun _ out =>
    IsV (out 0) (c * 256) fun z => lsum (List.range 256) fun j => Packed.had 8 (z / c) j * f (c * j + z % c) := by
  have hp := Md.P
  have sa := ha.size
  let V := fun s z => hlay (fun r => f (c * r + z % c)) s (z / c)
  vc_start
  vc_for IsV a (c * 256) (V s)
  · exact ha.congr fun z _ => by simp only [V, hlay_zero, Nat.div_add_mod]
  · have s8 : 2 ^ s * (128 / 2 ^ s) = 128 ∧ 2 ^ s ≤ 128 := by
      have : ∀ s, s < 8 → 2 ^ s * (128 / 2 ^ s) = 128 ∧ 2 ^ s ≤ 128 := by decide
      exact this s hi_s
    have hh' : c * 2 ^ s ≤ 2 ^ 20 * 128 := Nat.mul_le_mul (by omega) s8.2
    have tot : 2 * (c * 2 ^ s) * (128 / 2 ^ s) = c * 256 := by rw [Nat.mul_assoc, Nat.mul_assoc, s8.1]; omega
    vc_step 1
    subst hh
    vc_for IsV a (c * 256) fun z => if z < 2 * (c * 2 ^ s) * b then V (s + 1) z else V s z
    · exact inv.congr fun z _ => by simp
    · have bl := @lf_row_le (2 * (c * 2 ^ s)) _ _ hi_b
      rw [tot] at bl
      vc_for IsV a (c * 256) fun z => if z < 2 * (c * 2 ^ s) * b + j ∨ (2 * (c * 2 ^ s) * b + c * 2 ^ s ≤ z ∧ z < 2 * (c * 2 ^ s) * b + c * 2 ^ s + j)
        then V (s + 1) z else V s z
      · exact inv.congr fun z _ => by congr 1; simp; omega
      · have ro := row_of hi_j
        have st := hlay_step (fun r => f (c * r + j % c)) (b := b) ro.1
        have d1 := @lf_row_div c (2 * 2 ^ s * b + j / c) _ ro.2.1
        have d2 := @lf_row_div c (2 * 2 ^ s * b + j / c + 2 ^ s) _ ro.2.1
        rw [show c * (2 * 2 ^ s * b + j / c) + j % c = 2 * (c * 2 ^ s) * b + j by have := ro.2.2; grind] at d1
        rw [show c * (2 * 2 ^ s * b + j / c + 2 ^ s) + j % c = 2 * (c * 2 ^ s) * b + j + c * 2 ^ s by have := ro.2.2; grind] at d2
        have e1 : V (s + 1) (2 * (c * 2 ^ s) * b + j) = V s (2 * (c * 2 ^ s) * b + j) + V s (2 * (c * 2 ^ s) * b + j + c * 2 ^ s) := by
          simp only [V, d1.1, d1.2, d2.1, d2.2]; exact st.1
        have e2 : V (s + 1) (2 * (c * 2 ^ s) * b + j + c * 2 ^ s) = V s (2 * (c * 2 ^ s) * b + j) - V s (2 * (c * 2 ^ s) * b + j + c * 2 ^ s) := by
          simp only [V, d1.1, d1.2, d2.1, d2.2]; exact st.2
        clear_value V
        clear d1 d2 st ro tot hh' hi_b
        generalize c * 2 ^ s = h at *
        have u0 := inv.get (i := 2 * h * b + j) (by omega)
        have v0 := inv.get (i := 2 * h * b + j + h) (by omega)
        rw [if_neg (by omega)] at u0 v0
        have bu : rd a (2 * h * b + j) < 16291530649 := u0 ▸ val_lt _
        have bv : rd a (2 * h * b + j + h) < 16291530649 := v0 ▸ val_lt _
        have sz := inv.size
        vc
        refine ⟨by simp only [size_wr]; exact sz, fun z hz => ?_⟩
        rw [rd_wr]; split
        · next e => dsimp only; rw [e.1, if_pos (by omega), e2]; exact lf_nat_eq h_j_sub.1 (by rw [h_j_sub.2, hu, hv, u0, v0, nat_val, nat_val])
        rw [rd_wr]; split
        · next e => dsimp only; rw [e.1, if_pos (by omega), e1]; exact lf_nat_eq h_j_add.1 (by rw [h_j_add.2, hu, hv, u0, v0, nat_val, nat_val])
        · simp only [size_wr] at *
          rw [inv.get hz]; congr 2; simp; omega
        all_goals infer_instance
      · vc
        exact inv.congr fun z _ => by congr 1; rw [Nat.mul_add]; simp; omega
    · vc
      exact inv.congr fun z hz => if_pos (by omega)
    all_goals exact Nat.zero_le _
  · vc
    refine inv.congr fun z hz => lsum_congr fun j _ => ?_
    rw [Nat.div_eq_of_lt (show z / c < 2 ^ 8 from (row_of hz).1)]; simp
theorem hadg_spec {g N : Nat} (ha : IsV a (c * N) f) (hc : c < 2 ^ 20) (hg : g ≤ 8 ∧ n ≤ 28 ∧ N ≤ 256)
    (hs : ∀ s, s < g → 2 ^ s * (n * 2 ^ g / 2 ^ (s + 1)) * 2 = N ∧ 2 ^ s ≤ 128) : j_hadg.Does O [g, n, c] [a] fun _ out =>
    IsV (out 0) (c * N) fun z => hlay (fun r => f (c * r + z % c)) g (z / c) := by
  have cn : c * N ≤ 2 ^ 20 * 256 := Nat.mul_le_mul (by omega) hg.2.2
  have kg : n * 2 ^ g ≤ 28 * 2 ^ 8 := Nat.mul_le_mul hg.2.1 (Nat.pow_le_pow_right (by decide) hg.1)
  have hp := Md.P
  have sa := ha.size
  let V := fun s z => hlay (fun r => f (c * r + z % c)) s (z / c)
  vc_start
  vc_for IsV a (c * N) (V s)
  · exact ha.congr fun z _ => by simp only [V, hlay_zero, Nat.div_add_mod]
  · have s8 := hs s hi_s
    have hh' : c * 2 ^ s ≤ 2 ^ 20 * 128 := Nat.mul_le_mul (by omega) s8.2
    have tot : 2 * (c * 2 ^ s) * (n * 2 ^ g / 2 ^ (s + 1)) = c * N := by rw [← s8.1]; grind
    vc_step 1
    subst hh
    vc_for IsV a (c * N) fun z => if z < 2 * (c * 2 ^ s) * b then V (s + 1) z else V s z
    · exact inv.congr fun z _ => by simp
    · have bl := @lf_row_le (2 * (c * 2 ^ s)) _ _ hi_b
      rw [tot] at bl
      vc_for IsV a (c * N) fun z => if z < 2 * (c * 2 ^ s) * b + j ∨ (2 * (c * 2 ^ s) * b + c * 2 ^ s ≤ z ∧ z < 2 * (c * 2 ^ s) * b + c * 2 ^ s + j)
        then V (s + 1) z else V s z
      · exact inv.congr fun z _ => by congr 1; simp; omega
      · have ro := row_of hi_j
        have st := hlay_step (fun r => f (c * r + j % c)) (b := b) ro.1
        have d1 := @lf_row_div c (2 * 2 ^ s * b + j / c) _ ro.2.1
        have d2 := @lf_row_div c (2 * 2 ^ s * b + j / c + 2 ^ s) _ ro.2.1
        rw [show c * (2 * 2 ^ s * b + j / c) + j % c = 2 * (c * 2 ^ s) * b + j by have := ro.2.2; grind] at d1
        rw [show c * (2 * 2 ^ s * b + j / c + 2 ^ s) + j % c = 2 * (c * 2 ^ s) * b + j + c * 2 ^ s by have := ro.2.2; grind] at d2
        have e1 : V (s + 1) (2 * (c * 2 ^ s) * b + j) = V s (2 * (c * 2 ^ s) * b + j) + V s (2 * (c * 2 ^ s) * b + j + c * 2 ^ s) := by
          simp only [V, d1.1, d1.2, d2.1, d2.2]; exact st.1
        have e2 : V (s + 1) (2 * (c * 2 ^ s) * b + j + c * 2 ^ s) = V s (2 * (c * 2 ^ s) * b + j) - V s (2 * (c * 2 ^ s) * b + j + c * 2 ^ s) := by
          simp only [V, d1.1, d1.2, d2.1, d2.2]; exact st.2
        clear_value V
        clear d1 d2 st ro tot hh' hi_b
        generalize c * 2 ^ s = h at *
        have u0 := inv.get (i := 2 * h * b + j) (by omega)
        have v0 := inv.get (i := 2 * h * b + j + h) (by omega)
        rw [if_neg (by omega)] at u0 v0
        have bu : rd a (2 * h * b + j) < 16291530649 := u0 ▸ val_lt _
        have bv : rd a (2 * h * b + j + h) < 16291530649 := v0 ▸ val_lt _
        have sz := inv.size
        vc
        refine ⟨by simp only [size_wr]; exact sz, fun z hz => ?_⟩
        rw [rd_wr]; split
        · next e => dsimp only; rw [e.1, if_pos (by omega), e2]; exact lf_nat_eq h_j_sub.1 (by rw [h_j_sub.2, hu, hv, u0, v0, nat_val, nat_val])
        rw [rd_wr]; split
        · next e => dsimp only; rw [e.1, if_pos (by omega), e1]; exact lf_nat_eq h_j_add.1 (by rw [h_j_add.2, hu, hv, u0, v0, nat_val, nat_val])
        · simp only [size_wr] at *
          rw [inv.get hz]; congr 2; simp; omega
        all_goals infer_instance
      · vc
        exact inv.congr fun z _ => by congr 1; rw [Nat.mul_add]; simp; omega
    · vc
      exact inv.congr fun z hz => if_pos (by omega)
    all_goals exact Nat.zero_le _
  · vc
    exact inv
theorem _root_.Threshold.JCode.j_coreT.size : j_coreT.data.size = 29 := by decide +kernel
noncomputable def coreF (x y : Nat) : FP := if rd j_coreT.data x / 2 ^ y % 2 = 1 then -1 else 1
theorem core_spec {r : Vec} {o : Nat} (ha : IsV a (c * n) f) (hr : r.size = c * n) (hc : c < 2 ^ 24) (hn : n ≤ 28 ∧ o + n ≤ 29) :
    j_core.Does O [o, n, c] [r, a] fun _ out =>
    IsV (out 0) (c * n) fun z => lsum (List.range n) fun y => coreF (o + z / c) y * f (c * y + z % c) := by
  let S := fun (m x t v : Nat) => v ≤ 16291530649 * m ∧ (nat v : FP) = lsum (List.range m) fun y => coreF (o + x) y * f (c * y + t)
  have sa := ha.size
  have cn : c * n ≤ 2 ^ 24 * 28 := Nat.mul_le_mul (by omega) hn.1
  have up : ∀ {r : Vec} {x y t v : Nat}, x < n → t < c →
      (Rw r c n fun i s => S (if i < x then n else if i = x then (if s < t then y + 1 else y) else 0) i s) → S (y + 1) x t v →
      Rw (wr r (c * x + t) v) c n fun i s => S (if i < x then n else if i = x then (if s < t + 1 then y + 1 else y) else 0) i s := by
    intro r x y t v hx ht inv hv
    have l := @lf_row_le c x n hx
    refine ⟨by rw [size_wr]; exact inv.1, fun i s hi hs => ?_⟩
    rw [rd_wr]; split
    · next e =>
      have a := lf_row_div (r := i) hs
      rw [e.1, (lf_row_div ht).1, (lf_row_div ht).2] at a
      obtain ⟨rfl, rfl⟩ := a
      simpa using hv
    · next e =>
      have := inv.2 i s hi hs
      have sz := inv.1
      rwa [show (if i < x then n else if i = x then (if s < t + 1 then y + 1 else y) else 0) =
        if i < x then n else if i = x then (if s < t then y + 1 else y) else 0 by grind]
  vc_start
  vc_step 1
  vc_for Rw r c n fun i s => S (if i < x then n else 0) i s
  · exact ⟨by rw [size_zeros, hr], fun i s _ _ => by rw [rd_zeros]; exact ⟨by omega, rfl⟩⟩
  · have lx := @lf_row_le c x n hi_x
    vc_for Rw r c n fun i s => S (if i < x then n else if i = x then y else 0) i s
    · exact inv.mono fun i s v _ _ k => by simpa using k
    · have ly := @lf_row_le c y n hi_y
      have tb : coreF (o + x) y = if rd j_coreT.data (o + x) / 2 ^ y % 2 = 1 then -1 else 1 := rfl
      have ba : Bnd a 16291530649 := ha.bnd
      vc_split
      · rw [if_pos (by omega)] at tb
        vc_for Rw r c n fun i s => S (if i < x then n else if i = x then (if s < t then y + 1 else y) else 0) i s
        · exact inv.mono fun i s v _ _ k => by simpa using k
        · have k := inv.2 x t hi_x hi_t
          simp only [Nat.lt_irrefl, if_false, if_true, S] at k
          have g := ha.get (i := c * y + t) (by omega)
          have bg := ba (c * y + t)
          have sz := inv.1
          vc
          refine up hi_x hi_t inv ⟨by omega, ?_⟩
          have e : (nat (rd r (c * x + t) + 16291530649 - rd a (c * y + t)) : FP) + nat (rd a (c * y + t)) =
              nat (rd r (c * x + t)) + nat 16291530649 := by rw [← nat_add, ← nat_add]; congr 1; omega
          rw [nat_P, k.2] at e
          rw [lsum_range_succ, tb, ← nat_val (f (c * y + t)), ← g]; grind
        · vc
          exact inv.mono fun i s v _ hs k => by simpa [hs] using k
      · rw [if_neg (by omega)] at tb
        vc_for Rw r c n fun i s => S (if i < x then n else if i = x then (if s < t then y + 1 else y) else 0) i s
        · exact inv.mono fun i s v _ _ k => by simpa using k
        · have k := inv.2 x t hi_x hi_t
          simp only [Nat.lt_irrefl, if_false, if_true, S] at k
          have g := ha.get (i := c * y + t) (by omega)
          have bg := ba (c * y + t)
          have sz := inv.1
          vc
          refine up hi_x hi_t inv ⟨by omega, ?_⟩
          rw [lsum_range_succ, tb, nat_add, k.2, g, nat_val]; grind
        · vc
          exact inv.mono fun i s v _ hs k => by simpa [hs] using k
    · vc
      exact inv.mono fun i s v _ _ k => by
        rwa [show (if i < x + 1 then n else 0) = if i < x then n else if i = x then n else 0 by grind]
  · have L : IsL r (c * n) fun z => lsum (List.range n) fun y => coreF (o + z / c) y * f (c * y + z % c) := by
      refine ⟨inv.1, Bnd.of_lt (by decide) fun z hz => ?_, fun z hz => ?_⟩
      · rw [inv.1] at hz
        have := inv.flat hz
        rw [if_pos (row_of hz).1] at this
        have := this.1; omega
      · have := inv.flat hz
        rw [if_pos (row_of hz).1] at this
        exact this.2
    vc_call norm_spec O L
    vc
    exact h_j_norm
def coreI (o g u v : Nat) : Int := (if rd j_coreT.data (o + u / 2 ^ g) / 2 ^ (v / 2 ^ g) % 2 = 1 then -1 else 1) *
  if Packed.popc g (u % 2 ^ g &&& v % 2 ^ g) % 2 = 0 then 1 else -1
theorem pm_if (x c : Nat) : Sig.Had.pm x c = if x / 2 ^ c % 2 = 1 then -1 else 1 := by unfold Sig.Had.pm; split <;> omega
theorem core_rows : (∀ x, x < 28 → Lighter.row87p.p1.core.getD x 0 = rd j_coreT.data (0 + x)) ∧
    ∀ x, x < 1 → Lighter.row87p.p2.core.getD x 0 = rd j_coreT.data (28 + x) := by decide +kernel
theorem core_sgn3 : ∀ a, a < 8 → ∀ b, b < 8 → Sig.Had.sgnN 16 (256 * a &&& 256 * b) = if Packed.popc 3 (a &&& b) % 2 = 0 then 1 else -1 := by
  decide +kernel
theorem core_sgn8 : ∀ x, x < 256 → Sig.Had.sgnN 16 (256 * x) = if Packed.popc 8 x % 2 = 0 then 1 else -1 := by decide +kernel
theorem core_sgn4 : ∀ a, a < 256 → ∀ b, b < 256 → Sig.Had.sgnN 16 (256 * a &&& 256 * b) = if Packed.popc 8 (a &&& b) % 2 = 0 then 1 else -1 := by
  intro a ha b _
  have e : ∀ x : Nat, 256 * x = x <<< 8 := fun x => by rw [Nat.shiftLeft_eq]; omega
  rw [e, e, ← Nat.shiftLeft_and_distrib, ← e]
  exact core_sgn8 _ (Nat.lt_of_le_of_lt Nat.and_le_left ha)
theorem core_tab1 (u : Nat) (hu : u < 224) (v : Nat) : Lighter.row87p.p1.mix (256 * u) (256 * v) = coreI 0 3 u v := by
  show Sig.Had.pm (Lighter.row87p.p1.core.getD (256 * u / 2 ^ 11) 0) (256 * v / 2 ^ 11) * Sig.Had.sgnN 16 (256 * u % 2 ^ 11 &&& 256 * v % 2 ^ 11) = _
  rw [show 256 * u / 2 ^ 11 = u / 2 ^ 3 by omega, show 256 * v / 2 ^ 11 = v / 2 ^ 3 by omega, show 256 * u % 2 ^ 11 = 256 * (u % 2 ^ 3) by omega,
    show 256 * v % 2 ^ 11 = 256 * (v % 2 ^ 3) by omega, core_rows.1 _ (by omega), core_sgn3 _ (by omega) _ (by omega), pm_if, coreI]
theorem core_tab2 (u : Nat) (hu : u < 256) (v : Nat) : Lighter.row87p.p2.mix (256 * u) (256 * v) = coreI 28 8 u v := by
  show Sig.Had.pm (Lighter.row87p.p2.core.getD (256 * u / 2 ^ 16) 0) (256 * v / 2 ^ 16) * Sig.Had.sgnN 16 (256 * u % 2 ^ 16 &&& 256 * v % 2 ^ 16) = _
  rw [show 256 * u / 2 ^ 16 = u / 2 ^ 8 by omega, show 256 * v / 2 ^ 16 = v / 2 ^ 8 by omega, show 256 * u % 2 ^ 16 = 256 * (u % 2 ^ 8) by omega,
    show 256 * v % 2 ^ 16 = 256 * (v % 2 ^ 8) by omega, core_rows.2 _ (by omega), core_sgn4 _ (by omega) _ (by omega), pm_if, coreI]
theorem core_cast (o g u y m : Nat) (hm : m < 2 ^ g) : ((coreI o g u (2 ^ g * y + m) : Int) : FP) = coreF (o + u / 2 ^ g) y * Packed.had g (u % 2 ^ g) m := by
  have c1 : ((1 : Int) : FP) = 1 := by decide +kernel
  have c2 : ((-1 : Int) : FP) = -1 := by decide +kernel
  rw [coreI, coreF, Packed.had, neg_pw, (lf_row_div hm).1, (lf_row_div hm).2]
  split <;> split <;> simp only [Int.mul_one, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, c1, c2] <;> grind
theorem mix_val {o g k z : Nat} {M : Nat → Nat → Int} (hc : 0 < c) (hM : ∀ v, v < 2 ^ g * k → M (z / c) v = coreI o g (z / c) v) :
    lsum (List.range k) (fun y => coreF (o + z / (2 ^ g * c)) y *
      hlay (fun r => f (c * r + (2 ^ g * c * y + z % (2 ^ g * c)) % c)) g ((2 ^ g * c * y + z % (2 ^ g * c)) / c)) =
    lsum (List.range (2 ^ g * k)) fun u => (M (z / c) u : FP) * f (c * u + z % c) := by
  have p := Nat.two_pow_pos g
  have t0 : z % c < c := Nat.mod_lt _ hc
  have i0 : z / c % 2 ^ g < 2 ^ g := Nat.mod_lt _ p
  have e0 : z % (2 ^ g * c) = c * (z / c % 2 ^ g) + z % c := by rw [Nat.mul_comm _ c, Nat.mod_mul]; omega
  have e1 : z / (2 ^ g * c) = z / c / 2 ^ g := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [lsum_blocks]
  refine lsum_congr fun y hy => ?_
  have l := @lf_row_le (2 ^ g) y k (List.mem_range.1 hy)
  rw [e0, e1, show 2 ^ g * c * y + (c * (z / c % 2 ^ g) + z % c) = c * (2 ^ g * y + z / c % 2 ^ g) + z % c by grind,
    (lf_row_div t0).1, (lf_row_div t0).2, hlay, (lf_row_div i0).1, ← lsum_mul_left]
  refine lsum_congr fun m hm => ?_
  have hm := List.mem_range.1 hm
  have a := had_per (F := FP) g (z / c % 2 ^ g) m y 0
  rw [Nat.mul_zero, Nat.add_zero] at a
  rw [hM _ (by omega), core_cast _ _ _ _ _ hm, Nat.add_comm (2 ^ g * y) (z / c % 2 ^ g), a]; grind
/-- The mixing on the units of a part. -/
theorem mixu_spec {r : Vec} {part : Nat} (hp : part = 0 ∧ n = 224 ∨ part = 1 ∧ n = 256) (ha : IsV a (c * n) f) (hr : r.size = c * n) (hc : c < 2 ^ 16) :
    j_mixu.Does O [part, c] [r, a] fun _ out => (IsV (out 0) (c * n) fun z => lsum (List.range n) fun u =>
      (((if part = 0 then Lighter.row87p.p1 else Lighter.row87p.p2).mix (256 * (z / c)) (256 * u) : Int) : FP) * f (c * u + z % c)) ∧ (out 1).size = c * n := by
  have sa := ha.size
  have pos : ∀ {z N}, z < c * N → 0 < c := fun h => Nat.lt_of_le_of_lt (Nat.zero_le _) (row_of h).2.1
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · vc_start
    vc_split
    · vc_call hadg_spec O ha (by omega) (by omega) (by decide)
      have e : c * 224 = 8 * c * 28 := by omega
      have s1 := h_j_hadg.size
      vc_call core_spec O (e ▸ h_j_hadg) (hr.trans e) (by omega) (by omega)
      vc
      refine ⟨IsV.congr (e ▸ h_j_core) fun z hz => ?_, s1⟩
      exact mix_val (o := 0) (g := 3) (k := 28) (M := fun u v => Lighter.row87p.p1.mix (256 * u) (256 * v)) (pos hz)
        fun v _ => core_tab1 _ (row_of hz).1 v
    · omega
  · vc_start
    vc_split
    · omega
    · vc_call hadg_spec O ha (by omega) (by omega) (by decide)
      have e : c * 256 = 256 * c * 1 := by omega
      have s1 := h_j_hadg.size
      vc_call core_spec O (e ▸ h_j_hadg) (hr.trans e) (by omega) (by omega)
      vc
      refine ⟨IsV.congr (e ▸ h_j_core) fun z hz => ?_, s1⟩
      exact mix_val (o := 28) (g := 8) (k := 1) (M := fun u v => Lighter.row87p.p2.mix (256 * u) (256 * v)) (pos hz)
        fun v _ => core_tab2 _ (row_of hz).1 v
end
end Threshold.JPf
