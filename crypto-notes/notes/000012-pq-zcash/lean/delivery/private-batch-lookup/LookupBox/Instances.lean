import LookupBox.Caps
import LookupBox.Join
import LookupBox.SaltedPicks
import LookupBox.SquareRootFloor
import LookupBox.IdealNormPacking
/-! The theorems at the page's parameters, the games written out, and variants that fail. -/
open Finset Matrix
namespace LookupBox
noncomputable section

/-! ## The box at n = 2048, p = 257 -/
namespace BuildRelation
def q0 : ℕ := 2 ^ 53 - 25255935
def Δ0 : ℕ := 35047467819008
instance : NeZero q0 := ⟨by decide⟩
theorem q0_spec : q0 = 257 * Δ0 + 1 ∧ q0 % 4096 = 1 ∧ q0.Prime := by
  refine ⟨by decide, by decide, ?_⟩
  refine lucas_primality 9007199229485057 (3 : ZMod 9007199229485057) (by reduce_mod_char) fun r hr hd => ?_
  rw [show 9007199229485057 - 1 = 2 ^ 13 * (79 * (257 * 54155131)) by norm_num] at hd
  have e {a : ℕ} (ha : a.Prime) (h : r ∣ a) : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 h
  rcases (Nat.Prime.dvd_mul hr).1 hd with h | h
  · obtain rfl := e Nat.prime_two (hr.dvd_of_dvd_pow h); reduce_mod_char; decide
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · obtain rfl := e (by norm_num) h; reduce_mod_char; decide
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h <;> obtain rfl := e (by norm_num) h <;> reduce_mod_char <;> decide

theorem Sh.mono {m : ℕ} {z : Rg m ℝ} {a b : ℝ} (h : Sh z a) (l : a ≤ b) : Sh z b := fun i => (h i).trans l

section
variable {ρ C Rec : Type} [Fintype ρ] [DecidableEq ρ] [Fintype C] {t k : ℕ}
/-- A panel is named by its group and its place in the group: t groups of k + 1 panels. -/
abbrev Panel (t k : ℕ) := Fin t × Fin (k + 1)
abbrev Masks (ρ : Type) := Par (Rg 10 (ZMod q0)) ρ (Fin 5) (Fin 2)
abbrev Blocks (t : ℕ) (ρ : Type) := Fin t → ℕ → Blk (Rg 10 ℤ) ρ (Fin 5) (Fin 2)
variable (P : Masks ρ) (place : C ≃ Panel t k × Fin (N 10)) (D : ρ → C → ℤ) (K : ℝ) (B : Blocks t ρ) (c : Fin t → Rg 10 (ZMod q0)) (rM : Fin t → Rg 10 ℤ)
/-- The ranges of beta_caps, for one pass. -/
abbrev InRange : Prop := Ranges (fun (y : Panel t k) v => (B y.1 v).map toR) (fun y => y.2) (fun y => toR (rM y.1)) (fun _ => ()) (fun _ => ())
  (fun _ => 1) K K (2 ^ 8) 8448 (2 ^ 17 * 1.012) (2 ^ 19 * 1.012) (2 ^ 22 * 1.127) (2 ^ 52)
/-- B is a build of the coded table D, whose columns lie in panels as place says, with a hint c for each group.
    It is in range however the hints are rounded within 2^21. -/
structure Built : Prop where
  table : ∀ (y : Panel t k) j, (B y.1 y.2).D j = mk fun a => D j (place.symm (y, a))
  rel : ∀ s, ∃ al c' cs, Rel (au 10 _) P (fun j => (B s j).map (modq q0)) k al c' cs ∧ c s = cs k
  range : ∀ rM, (∀ s, ShZ (rM s) (2 ^ 21)) → InRange (k := k) K B rM
/-- For any secrets, errors, flood and reply, a client that asks for the rows J, and whose check passes on their true contents X alone,
    accepts if and only if |h + dl| is below the threshold in every column. -/
def Decides (g : ℝ) (J : Finset ρ) (enc : Rec → C → ℤ) (solve : (C → ZMod 257) → Rec) (X : Rec) : Prop := ∀ S e (f b : C → ℝ),
  let s (z : C) := (place z).1.1; let i (z : C) : ℕ := (place z).1.2
  let w := -Wm (au 10 _) P (fun v => modq q0 (S v)) + e.map (modq q0) + (fun j => if j ∈ J then (Δ0 : Rg 10 (ZMod q0)) else 0, 0)
  let v (z : C) : ℝ := b z + (co ((c (s z) + modq q0 (rM (s z))) * modq q0 (S (k - i z))) (place z).2).val + f z
  let X' := solve fun z => (round (((257 : ℕ) : ℝ) / q0 * v z) : ℤ)
  let h (z : C) : ℝ := (co (M (auT 10 ℤ 1023) (B (s z)) (i z) (k - i z) e + E (auT 10 ℤ 1023) (B (s z)) (rM (s z)) (i z) (k - i z) S)
    (place z).2 : ℤ) + f z
  let dl (z : C) : ℝ := b z - (co (M (auT 10 _ 1023) (fun j => (B (s z) j).map (modq q0)) (i z) (k - i z) w) (place z).2).val
  (X' = X ∧ ∀ z, CheckedPass.Near q0 (Δ0 / 2 - g) (v z - Δ0 * enc X' z)) ↔ ∀ z, CheckedPass.Near q0 (Δ0 / 2 - g) (h z + dl z)

theorem built (h1 : P.g1 = g1 3) (h2 : P.g2 = g2 3) (hK : (t * (k + 1) : ℕ) ≤ K) (hD : ∑ j, ∑ z, (D j z : ℝ) ^ 2 ≤ 2 ^ 52) :
    ∃ B c, Built P place D K B c := by
  choose B al c' c R hB using fun s : Fin t => build_int (q := q0) (e := 3) (.inr rfl) (by decide) P h1 h2
    (fun v j => mk fun a => D j (place.symm ((s, Fin.ofNat (k + 1) v), a))) k
  have tb (y : Panel t k) j : (B y.1 y.2).D j = mk fun a => D j (place.symm (y, a)) := by rw [(hB _ _).1]; simp
  refine ⟨B, fun s => c s k, tb, fun s => ⟨al s, c' s, c s, R s, rfl⟩, fun rM hM => ⟨⟨(Nat.cast_nonneg _).trans hK, by norm_num, by norm_num, by norm_num⟩,
    by simpa using hK, by simpa using hK, fun b h l j => (((hB b.1 b.2).2.1 h l).1 j).toR.mono (by norm_num),
    fun b h l => ((hB b.1 b.2).2.1 h l).2.toR.mono (by norm_num), fun b v j => ?_, fun b v => ?_, fun b => (hM b.1).toR.mono (by norm_num),
    fun _ _ h => absurd rfl h, fun _ => ?_⟩⟩
  · obtain ⟨x, y, z⟩ := (hB b.1 v).2.2.1 j
    exact ⟨x.toR.mono (by norm_num), y.toR.mono (by norm_num), z.toR.mono (by norm_num)⟩
  · obtain ⟨x, y, z⟩ := (hB b.1 v).2.2.2
    exact ⟨x.toR.mono (by norm_num), y.toR.mono (by norm_num), z.toR.mono (by norm_num)⟩
  · have s (b : Panel t k) (j : ρ) : sq (((B b.1 b.2).map toR).D j) = ∑ a, (D j (place.symm (b, a)) : ℝ) ^ 2 := by
      show sq (toR ((B b.1 b.2).D j)) = _
      rw [tb, sq_mk]
    simp only [filter_true, s]
    rw [sum_comm]
    refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) hD
    rw [← Fintype.sum_prod_type', ← place.symm.sum_comp]

variable {P place D K B c} in
theorem Built.decides (H : Built P place D K B c) {g J enc solve} {X : Rec} (hs : solve (fun z => enc X z) = X)
    (hY : ∀ z, |(enc X z : ℝ)| ≤ g * (257 : ℕ) / 2) (hD : ∀ z, enc X z = ∑ j ∈ J, D j z) : Decides P place B c rM g J enc solve X := fun S e f b => by
  have id (y : Panel t k) : MaskIdentity 1023 P (B y.1) (rM y.1) y.2 (k - y.2) (c y.1 + modq q0 (rM y.1)) := by
    obtain ⟨al, c', cs, R, e⟩ := H.rel y.1
    have := maskIdentity_of_rel R (i := y.2) (u := k - y.2) (by omega) (rM y.1)
    rwa [show (y.2 : ℕ) + (k - y.2) = k by omega, ← e] at this
  have := box_verdict q0_spec.1 (by norm_num) g P (fun y : Panel t k => B y.1) (fun y => y.2) (fun y => k - y.2) (fun y => rM y.1) _ 1023 id
    (fun z => (place z).1) (fun z => (place z).2) S e f b J enc solve (· = X) X hs rfl hY fun z => by simp [hD, H.table, co_mk]
  exact (this.resolve_left fun h => h.2 h.1).1

theorem byte_sq (x : BoxByteCode.Byte) : (((x.val : ℤ) - 128 : ℤ) : ℝ) ^ 2 ≤ 2 ^ 14 := by
  have : (x.val : ℝ) ≤ 255 := by exact_mod_cast Nat.lt_succ_iff.1 x.2
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) x.val]
end

section
variable {R l g w t k : ℕ}
/-- R rows of w elements of l + 1 bytes -/
abbrev Table (R w l : ℕ) := Fin R → Fin w → Fin (l + 1) → BoxByteCode.Byte
/-- The exact code: in the column (slot, element, byte), the coded byte of row j less 128. -/
def exact (Tb : Table R w l) (j : Fin R) (z : Fin g × Fin w × Fin (l + 1)) : ℤ := (BoxByteCode.mulY^[z.1 * j] (Tb j z.2.1) z.2.2).val - 128
/-- The sparse code: in the column (band, slot, element, byte), the coded byte less 128 if row j lies in that slot, and 0 if not. -/
def sparse (ω : Fin 8 → Fin R → SegmentedCode.Coin g) (Tb : Table R w 15) (j : Fin R) (z : Fin 8 × Fin g × Fin w × Fin 16) : ℤ :=
  if (ω z.1 j).1 = z.2.1 then ((BoxByteCode.mulY (l := 15))^[(ω z.1 j).2] (Tb j z.2.2.1) z.2.2.2).val - 128 else 0

/-- The exact code with g slots, at any length l + 1 = 2^e, for at most 16 (l + 1) rows, 2^38 entries and K panels, in any layout: for all
    masks, every table has a build, and every set of at most g rows has an inverse of the coding with which the client decides by the threshold. -/
theorem box_instance {e : ℕ} {K : ℝ} (hl : l + 1 = 2 ^ e) (hR : R ≤ 16 * (l + 1)) (hN : R * (g * (w * (l + 1))) ≤ 2 ^ 38) (hK : (t * (k + 1) : ℕ) ≤ K)
    (place : Fin g × Fin w × Fin (l + 1) ≃ Panel t k × Fin (N 10)) (P : Masks (Fin R)) (h1 : P.g1 = g1 3) (h2 : P.g2 = g2 3) (Tb : Table R w l) :
    ∃ B c, Built P place (exact Tb) K B c ∧ ∀ u ≤ g, ∀ a : Fin u ↪ Fin R, ∃ solve, (∀ X, solve (fun z => encByte (fun y => a y) X z) = X) ∧
      ∀ rM, Decides P place B c rM g (univ.map a) (encByte fun y => a y) solve fun y => Tb (a y) := by
  obtain ⟨B, c, H⟩ := built P place (exact Tb) K h1 h2 hK (by
    refine (sum_le_card_nsmul _ _ _ fun j _ => sum_le_card_nsmul _ _ _ fun z _ => byte_sq _).trans ?_
    have : ((R * (g * (w * (l + 1))) : ℕ) : ℝ) ≤ 2 ^ 38 := by exact_mod_cast hN
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast at this ⊢; nlinarith)
  refine ⟨B, c, H, fun u hu a => ?_⟩
  obtain ⟨solve, hs⟩ := solveByte (g := g) (Wd := Fin w) hl hu (r := fun y => a y) fun x y h =>
    a.injective (Fin.ext (Nat.ModEq.eq_of_lt_of_lt h ((a x).2.trans_le hR) ((a y).2.trans_le hR)))
  exact ⟨solve, hs, fun rM => H.decides rM (hs _) (encByte_le hu _ _) (encByte_D Fin.val Tb _ (fun _ _ => rfl) a)⟩

/-- The same for the sparse code with 8 bands of g slots, for any slots and powers ω, and every solvable set of at most 8 g rows. -/
theorem sparse_instance {K : ℝ} (hN : R * (8 * (w * 16)) ≤ 2 ^ 38) (hK : (t * (k + 1) : ℕ) ≤ K)
    (place : Fin 8 × Fin g × Fin w × Fin 16 ≃ Panel t k × Fin (N 10)) (P : Masks (Fin R)) (h1 : P.g1 = g1 3) (h2 : P.g2 = g2 3)
    (ω : Fin 8 → Fin R → SegmentedCode.Coin g) (Tb : Table R w 15) :
    ∃ B c, Built P place (sparse ω Tb) K B c ∧ ∀ u ≤ 8 * g, ∀ a : Fin u ↪ Fin R, (¬ SegmentedCode.Sing fun i y => ω i (a y)) →
      ∃ solve, (∀ X, solve (fun z => SegmentedCode.enc (fun i y => ω i (a y)) X z) = X) ∧
        ∀ rM, Decides P place B c rM (8 * g : ℕ) (univ.map a) (SegmentedCode.enc fun i y => ω i (a y)) solve fun y => Tb (a y) := by
  obtain ⟨B, c, H⟩ := built P place (sparse ω Tb) K h1 h2 hK (by
    have row (j) : ∑ z, (sparse ω Tb j z : ℝ) ^ 2 ≤ 8 * (w * 16) * 2 ^ 14 := by
      rw [Fintype.sum_prod_type]
      refine (sum_le_card_nsmul _ _ (w * 16 * 2 ^ 14 : ℝ) fun i _ => ?_).trans_eq (by simp; ring)
      rw [Fintype.sum_prod_type, sum_eq_single (ω i j).1 (fun s _ n => by simp [sparse, n.symm]) (by simp)]
      refine (sum_le_card_nsmul _ _ (2 ^ 14 : ℝ) fun z _ => ?_).trans_eq (by simp)
      rw [sparse, if_pos rfl]; exact byte_sq _
    refine (sum_le_card_nsmul _ _ _ fun j _ => row j).trans ?_
    have : ((R * (8 * (w * 16)) : ℕ) : ℝ) ≤ 2 ^ 38 := by exact_mod_cast hN
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at this; nlinarith)
  refine ⟨B, c, H, fun u hu a n => ?_⟩
  obtain ⟨solve, hs⟩ := SegmentedCode.solve_enc (Wd := Fin w) n
  refine ⟨solve, hs, fun rM => H.decides rM (hs _) (fun z => ?_) fun z => by rw [SegmentedCode.enc, sum_filter, sum_map]; rfl⟩
  have h : (|SegmentedCode.enc (fun i y => ω i (a y)) (fun y => Tb (a y)) z| : ℝ) ≤ u * 128 := by
    have := SegmentedCode.enc_le (fun i y => ω i (a y)) (fun y => Tb (a y)) z
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have : (u : ℝ) ≤ (8 * g : ℕ) := by exact_mod_cast hu
  push_cast at *; nlinarith [Nat.cast_nonneg (α := ℝ) u]

/-- The listed shapes in the exact code, as (log2 of the rows, log2 of l + 1, row bytes, slots): Bodies at 4 and 2 slots, and Words. -/
def exactShapes : List (ℕ × ℕ × ℕ × ℕ) := [(15, 11, 16384, 4), (15, 11, 32768, 4), (16, 12, 32768, 4), (17, 13, 32768, 4), (17, 13, 16384, 4),
  (15, 11, 16384, 2), (15, 11, 32768, 2), (16, 12, 32768, 2), (17, 13, 32768, 2), (17, 13, 16384, 2),
  (12, 11, 2048, 8), (14, 11, 2048, 8), (15, 11, 2048, 8), (15, 11, 8192, 8)]
/-- The listed shapes in the sparse code, as (log2 of the rows, row bytes, slots in a band, panels in a group, K): Tags and Files. -/
def sparseShapes : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(13, 768, 8, 4, 384), (15, 896, 16, 4, 384),
  (17, 2048, 16, 4, 384), (17, 3584, 16, 8, 512), (18, 3712, 16, 8, 512), (18, 25344, 16, 8, 2048)]
/-- Each of them meets the hypotheses of box_instance or sparse_instance, and has a layout in whole groups. -/
theorem shapes :
    (∀ r e L g, (r, e, L, g) ∈ exactShapes → ∃ l w t, l + 1 = 2 ^ e ∧ w * (l + 1) = L ∧ 2 ^ r ≤ 16 * (l + 1) ∧ 2 ^ r * (g * (w * (l + 1))) ≤ 2 ^ 38 ∧
      t * (3 + 1) ≤ 384 ∧ Nonempty (Fin g × Fin w × Fin (l + 1) ≃ Panel t 3 × Fin (N 10))) ∧
    ∀ r L g k K, (r, L, g, k + 1, K) ∈ sparseShapes → ∃ w t, w * 16 = L ∧ 2 ^ r * (8 * (w * 16)) ≤ 2 ^ 38 ∧ t * (k + 1) ≤ K ∧
      Nonempty (Fin 8 × Fin g × Fin w × Fin 16 ≃ Panel t k × Fin (N 10)) := by
  have a : ∀ s ∈ exactShapes, let l := 2 ^ s.2.1 - 1; let w := s.2.2.1 / 2 ^ s.2.1; let t := s.2.2.2 * s.2.2.1 / 8192
      l + 1 = 2 ^ s.2.1 ∧ w * (l + 1) = s.2.2.1 ∧ 2 ^ s.1 ≤ 16 * (l + 1) ∧ 2 ^ s.1 * (s.2.2.2 * (w * (l + 1))) ≤ 2 ^ 38 ∧ t * (3 + 1) ≤ 384 ∧
        s.2.2.2 * (w * (l + 1)) = t * (3 + 1) * 2048 := by decide +kernel
  have b : ∀ s ∈ sparseShapes, let w := s.2.1 / 16; let t := 8 * s.2.2.1 * s.2.1 / 2048 / s.2.2.2.1
      w * 16 = s.2.1 ∧ 2 ^ s.1 * (8 * (w * 16)) ≤ 2 ^ 38 ∧ t * s.2.2.2.1 ≤ s.2.2.2.2 ∧ 8 * (s.2.2.1 * (w * 16)) = t * s.2.2.2.1 * 2048 := by decide +kernel
  refine ⟨fun r e L g h => ?_, fun r L g k K h => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := a _ h
    exact ⟨_, _, _, h1, h2, h3, h4, h5, ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin]; exact h6)⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := b _ h
    exact ⟨_, _, h1, h2, h3, ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin]; exact h4)⟩⟩

/-- Nm is the matrix of a build on s and the errors of its samples, which σ numbers, at the columns col. -/
def IsMatrix {r n : ℕ} (B : Blocks t (Fin R)) (rM : Fin t → Rg 10 ℤ) (σ : ((Fin R ⊕ Fin 5 × Fin (N 10)) ⊕ Fin 2 × Fin (N 10)) ⊕ Fin (N 10) ≃ Fin n)
    (col : Fin r → Panel t k × Fin (N 10)) (Nm : Matrix (Fin r) (Fin n) ℤ) : Prop := ∀ x z, let y := (col z).1
  (Nm *ᵥ x) z = co (M (auT 10 ℤ 1023) (B y.1) y.2 (k - y.2)
      (fun j => cst (x (σ (.inl (.inl (.inl j))))), fun j => mk fun a => x (σ (.inl (.inl (.inr (j, a))))),
        fun j => mk fun a => x (σ (.inl (.inr (j, a)))), 0, 0)
    + E (auT 10 ℤ 1023) (B y.1) (rM y.1) y.2 (k - y.2) (Pi.single 0 (mk fun a => x (σ (.inr a))))) (col z).2

/-- A build in range meets the hypothesis of hint_hiding on s and the errors of its samples, with the values of beta_caps. -/
theorem ok_instance {K β : ℝ} (hβ : (K, k, β) = (384, 3, 5.5e10) ∨ (K, k, β) = (512, 7, 5.4e10) ∨ (K, k, β) = (2048, 7, 1.03e11))
    {B : Blocks t (Fin R)} {rM} (H : InRange (k := k) K B rM) {r n σ} (col : Fin r ↪ Panel t k × Fin (N 10)) {Nm : Matrix (Fin r) (Fin n) ℤ}
    (h : IsMatrix B rM σ col Nm) : Gauss.Ok β Nm := by
  have c : #{y : Panel t k | k - y.2 = 0} ≤ t := by
    refine (card_le_card_of_injOn Prod.fst (t := univ) (by simp) fun x hx y hy e => Prod.ext e (Fin.ext ?_)).trans_eq (by simp)
    have := (mem_filter.1 hx).2; have := (mem_filter.1 hy).2; omega
  have c : (#{y : Panel t k | k - y.2 = 0} : ℝ) ≤ t := by exact_mod_cast c
  have hK := H.hK
  have go (G) := ok_s (r := r) (n := n) (B := fun y : Panel t k => B y.1) (rM := fun y => rM y.1) H (by norm_num : 1023 ≤ 2 ^ 10) (fun y => k - y.2) (G := G) (β := β)
  rcases hβ with e | e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;> simp at hK
  · exact go (384 / 4 + 16) (by linarith) (by simpa [N] using beta_caps.1) σ col Nm h
  · exact go (512 / 8 + 16) (by linarith) (by simpa [N] using beta_caps.2.1) σ col Nm h
  · exact go (2048 / 8 + 16) (by linarith) (by simpa [N] using beta_caps.2.2) σ col Nm h

/-- One build with no hypothesis, at the shape of Bodies for 3 payments a second (2^15 rows of 16,384 bytes, l + 1 = 2048, 4 slots, 8 groups of
    4 panels), for any masks and table: it meets Rel, Ranges and Hyp with the hints moved by 2^21 in every coefficient, and its matrix on s
    and the errors of its samples exists and has norm at most 5.5e10. -/
theorem box_closed (ar : Fin (2 ^ 15) → Rg 10 (ZMod q0)) (ka : Fin 5 → Rg 10 (ZMod q0)) (la mu : Fin 2 → Rg 10 (ZMod q0)) (Tb : Table (2 ^ 15) 8 2047) :
    ∃ (place : Fin 4 × Fin 8 × Fin (2047 + 1) ≃ Panel 8 3 × Fin (N 10)) (B : _) (c : _) (rM : Fin 8 → Rg 10 ℤ), (∀ s a, co (rM s) a = 2 ^ 21) ∧
      Built ⟨ar, ka, la, mu, g1 3, g2 3⟩ place (exact Tb) 384 B c ∧ InRange (k := 3) 384 B rM ∧
      (let a := N 10 / Real.pi + 1 / 2
       Hyp emb (auT 10 ℝ 1023) (fun (y : Panel 8 3) v => (B y.1 v).map toR) (fun y => y.2) (fun y => toR (rM y.1)) (fun _ => ()) (fun _ => ()) (fun _ => 1 ^ 2) 384 384
        (N 10 ^ 2 * (2 ^ 8) ^ 2 / 4) (N 10 ^ 2 * 8448 ^ 2 / 4) (a * (2 ^ 17 * 1.012)) (a * (2 ^ 19 * 1.012)) (a * (2 ^ 22 * 1.127)) (2 ^ 52)) ∧
      ∃ (σ : _ ≃ Fin 49152) (col : Fin 65536 ≃ Panel 8 3 × Fin (N 10)) (Nm : _), IsMatrix B rM σ col Nm ∧ Gauss.Ok 5.5e10 Nm := by
  let place : Fin 4 × Fin 8 × Fin (2047 + 1) ≃ Panel 8 3 × Fin (N 10) := Fintype.equivOfCardEq (by simp [N])
  obtain ⟨B, c, hB, -⟩ := box_instance (e := 11) (K := 384) rfl (by norm_num) (by norm_num) (by norm_num) place ⟨ar, ka, la, mu, g1 3, g2 3⟩ rfl rfl Tb
  have H := hB.range (fun _ => mk fun _ => 2 ^ 21) fun _ i => by rw [co_mk]; norm_num
  let σ : ((Fin (2 ^ 15) ⊕ Fin 5 × Fin (N 10)) ⊕ Fin 2 × Fin (N 10)) ⊕ Fin (N 10) ≃ Fin 49152 := Fintype.equivOfCardEq (by simp [N])
  let col : Fin 65536 ≃ Panel 8 3 × Fin (N 10) := Fintype.equivOfCardEq (by simp [N])
  obtain ⟨Nm, hN⟩ := matrix_N (B := fun y : Panel 8 3 => B y.1) (i := fun y => y.2) (rM := fun _ => mk fun _ => 2 ^ 21) (auT 10 ℤ 1023) (fun y => 3 - y.2) col
    (fun x => (fun j => cst (x (σ (.inl (.inl (.inl j))))), fun j => mk fun a => x (σ (.inl (.inl (.inr (j, a))))),
      fun j => mk fun a => x (σ (.inl (.inr (j, a)))), 0, 0)) (fun x => Pi.single 0 (mk fun a => x (σ (.inr a))))
    (fun x y => by simp only [Pi.add_apply, map_add, mk_add, Prod.mk_add_mk, add_zero]; rfl)
    (fun x y => by simp only [Pi.add_apply, mk_add, Pi.single_add])
  exact ⟨place, B, c, fun _ => mk fun _ => 2 ^ 21, fun _ a => by rw [co_mk], hB, H, H.hyp (by norm_num), σ, col, Nm, hN,
    ok_instance (.inl rfl) H col.toEmbedding hN⟩
end

/-- Without the threshold test the verdict depends on the rows: one residual rounds correctly on the sum 0 and wrongly on -1. -/
theorem rounding_leaks : ∃ ρ : ℝ, round ((257 : ℝ) / q0 * (Δ0 * (0 : ℤ) + ρ)) = 0 ∧ round ((257 : ℝ) / q0 * (Δ0 * (-1 : ℤ) + ρ)) = 0 :=
  ⟨Δ0 / 2, by rw [round_eq_zero_iff]; norm_num [q0, Δ0], by rw [round_eq_zero_iff]; norm_num [q0, Δ0]⟩
/-- The threshold test passes on a residual just under the threshold, and fails on one at it. -/
theorem threshold_sharp : CheckedPass.Near q0 (Δ0 / 2 - 8) (Δ0 / 2 - 9) ∧ ¬ CheckedPass.Near q0 (Δ0 / 2 - 8) (Δ0 / 2 - 8) := by
  refine ⟨⟨0, by norm_num [Δ0]⟩, fun ⟨k, h⟩ => ?_⟩
  rw [abs_lt] at h
  norm_num [q0, Δ0] at h
  have : (k : ℝ) < 1 := by linarith [h.1]
  have : k < 1 := by exact_mod_cast this
  omega
end BuildRelation

/-! ## Hiding -/
namespace Gauss
variable {r n0 : ℕ} {U U0 Kk : Type} [AddCommGroup U] [Fintype U] [AddCommGroup U0] [Fintype U0] [AddCommGroup Kk]
  (La0 : V n0 →+ U0 × Kk) (N0 : Matrix (Fin r) (Fin n0) ℤ) (g0 : V n0 → U)
/-- The real view with two secrets, written out: all samples, and the whole noise h. -/
theorem view_two (a b : ℝ) (μ : U0) (c : Layer U r) : hyb a b La0 N0 g0 μ [c] [] =
    (sph n0 a).bind fun x => (sph c.n a).bind fun y => (sph r b).map fun f =>
      (La0 x + (μ, 0), [c.La y + (g0 x, 0)], f + c.N *ᵥ y + N0 *ᵥ x) := by
  simp [hyb, out, wrap, ideal, other, PMF.map_bind, PMF.map_comp, Function.comp_def]
/-- hint_hiding at s0 = 6.4 sqrt(2 pi), secrets of width 4 s0 and a flood of width 18.67 beta: the error is 4 (dim x) 2^-144. -/
theorem hiding_instance {β : ℝ} (hβ : 0 < β) (L : List (Layer U r)) (hL : ∀ c ∈ L, Ok β c.N) (h0 : Ok β N0) (μ E) :
    let s := 6.4 ^ 2 * (2 * Real.pi); let a := 4 ^ 2 * s; let b := (18.67 * β) ^ 2
    |Pr (hyb a b La0 N0 g0 μ L []) E - Pr (hyb a b La0 N0 g0 0 L []) E -
      (advS s a b La0 N0 g0 μ E L.reverse [] + adv0 s a b La0 N0 μ E L - adv0 s a b La0 N0 0 E L - advS s a b La0 N0 g0 0 E L.reverse [])|
        ≤ 4 * ((n0 + (L.map (·.n)).sum) * 2⁻¹ ^ 144) := by
  intro s a b
  have := Real.pi_pos
  refine (hint_hiding La0 N0 g0 (t := 64) (by positivity) (by positivity) (by positivity) (by norm_num) (widths hβ).2
    (eps8.trans (by norm_num)) (widths hβ).1 L hL h0 μ E).trans ?_
  gcongr; exact eps8.le
end Gauss

/-! ## The sparse code -/
namespace SegmentedCode
variable {ι Wd : Type*} [Fintype ι] [DecidableEq ι] {c d m : ℕ}
open Classical in
/-- Lemma 1(b) on contents: g = 56 rows in 8 bands of 8 slots, or 120 in 8 bands of 16, among R = c m >= 1024. -/
theorem unsolvable_le {e : ℕ} (h : (Fintype.card ι, c, e) = (56, 8, 57) ∨ (Fintype.card ι, c, e) = (120, 16, 51)) (hm : 1024 ≤ c * m) (ρ : ι ↪ Fin (c * m)) :
    (#{ω : Fin 8 → Equiv.Perm (Fin (c * m)) × (ι → Fin 256) | Fail Wd fun j => reg Fin.divNat ρ (ω j)} : ℝ) ≤
      1 / 2 ^ e * Fintype.card (Equiv.Perm (Fin (c * m)) × (ι → Fin 256)) ^ 8 := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  refine (Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun ω _ => Fail.sing))).trans ?_
  rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h, rfl, rfl⟩ := h
  · refine (sparse_regular _ div_slots ρ (by norm_num) m0 (a0 := 23) (by simp; omega)).trans ?_
    rw [h, Fintype.card_fin]; gcongr; exact (rowsR hm).2.1
  · refine (sparse_regular _ div_slots ρ (by norm_num) m0 (a0 := 42) (by simp; omega)).trans ?_
    rw [h, Fintype.card_fin]; gcongr; exact (rowsR hm).2.2.1
/-- Unsolvable sets exist: two rows with the same slot and power in every band cannot be told apart. -/
theorem fail_of_same [Nonempty Wd] (ω : Fin d → ι → Coin c) {x y : ι} (ne : x ≠ y) (h : ∀ j, ω j x = ω j y) : Fail Wd ω := by
  refine ⟨fun r _ _ => if r = x then 1 else 0, fun r _ _ => if r = y then 1 else 0, fun e => ?_, fun j => ?_⟩
  · simpa [ne] using congrFun (congrFun (congrFun e x) (Classical.arbitrary _)) 0
  · funext s w p
    have k (r) : ω j (Equiv.swap x y r) = ω j r := by
      rcases eq_or_ne r x with rfl | a
      · simp [h]
      rcases eq_or_ne r y with rfl | b
      · simp [h]
      rw [Equiv.swap_apply_of_ne_of_ne a b]
    simp only [seg, sum_filter]
    refine Fintype.sum_equiv (Equiv.swap x y) _ _ fun r => ?_
    simp only [k, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
end SegmentedCode

/-! ## The lower bound -/
namespace Floor
open MvPolynomial
variable {F : Type*} [Field F] {R N k : ℕ}
/-- A Vandermonde code of degree 1, with a = N and r = Q, serves every set of Q positions. -/
theorem vandermonde_serves (ξ : Fin N → F) (hξ : Function.Injective ξ) (S : Finset (Fin N)) :
    let T : Matrix (Fin #S) (Fin N) (MvPolynomial (Fin N) F) := .of fun r i => C (ξ i ^ (r : ℕ)) * X i
    (∀ r i, (T r i).totalDegree ≤ 1) ∧ Served T S := by
  classical
  refine ⟨fun r i => (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun i => if i ∈ S then 1 else 0, fun D D' h i hi => ?_⟩
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun a => ξ (S.orderEmbOfFin rfl a))
    (v := fun a => D (S.orderEmbOfFin rfl a) - D' (S.orderEmbOfFin rfl a)) (hξ.comp (S.orderEmbOfFin rfl).injective) fun r => by
      have e := sub_eq_zero.2 (congrFun h r)
      simp only [mulVec, dotProduct, map_apply, of_apply, map_mul, eval_C, eval_X, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        sum_ite_mem, univ_inter, ← sum_sub_distrib] at e
      rw [← e, ← sum_coe_sort S, ← (S.orderIsoOfFin rfl).toEquiv.sum_comp]
      exact sum_congr rfl fun a _ => by simp; ring
  obtain ⟨a, rfl⟩ : i ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hi
  exact sub_eq_zero.1 (congrFun this a)
/-- A reply that ignores position i does not serve it. -/
theorem not_served (T : Matrix (Fin R) (Fin N) (MvPolynomial (Fin k) F)) {S : Finset (Fin N)} {i} (hi : i ∈ S) (h : ∀ r, T r i = 0) : ¬ Served T S := by
  rintro ⟨x, H⟩
  simpa using H (Pi.single i 1) 0 (by funext r; simp [h]) i hi
end Floor

/-- The page's example of the ring-unit check: B = 32, k = 3, q' just under 2^24, th + ts = 0.148. -/
theorem UnitNormCount.unit_instance {th ts : ℝ} (h0 : 0 ≤ th) (h1 : 0 ≤ ts) (h : th + ts ≤ 0.148) : Nat.Prime 16760833 ∧ 2 * 2048 ∣ 16760833 - 1 ∧
    2 * th < UnitNormCount.l 16760833 31 (3 - 1) ∧ √2 * (th + ts) < UnitNormCount.l 16760833 31 3 := by
  refine ⟨by norm_num, by norm_num, lt_of_le_of_lt (b := 0.296) (by linarith) (UnitNormCount.lt_l _ _ _ (by norm_num) _ (by norm_num)),
    lt_of_le_of_lt (b := √2 * 0.148) (by gcongr) (UnitNormCount.lt_l _ _ _ (by norm_num) _ ?_)⟩
  rw [mul_pow, show 31 + 1 = 2 * 16 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
end
end LookupBox
