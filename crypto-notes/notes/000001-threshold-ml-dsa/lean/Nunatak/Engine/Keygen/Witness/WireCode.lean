import Nunatak.Engine.Keygen.Statement.Wire
import Nunatak.Engine.Keygen.Witness.Field
/-! # A code at the design's sizes

At the design's field there is a code with pads of 34,529 bytes whose lengths are those of the table of messages. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire.Witness
open Classical Finset Function Common Nunatak.Protocol
set_option maxRecDepth 20000
set_option exponentiation.threshold 600
variable {G : FieldQ}

theorem least_eq (e m L : ℕ) (h1 : 1 ≤ L) (h2 : m ≤ L ^ (e + 1)) (h3 : (L - 1) ^ (e + 1) < m) : Check.least e m = L := by
  refine IsLeast.csInf_eq ⟨⟨h1, h2⟩, fun x hx => ?_⟩
  by_contra h
  have : x ^ (e + 1) ≤ (L - 1) ^ (e + 1) := Nat.pow_le_pow_left (by omega) _
  have := hx.2
  omega
theorem counts (ns a b c d m₂ m₃ m₄ : ℕ) (h0 : 1 ≤ ns) (l1 : Check.least 3 ns = a) (e2 : (ns + a - 1) / a = m₂) (l2 : Check.least 2 m₂ = b)
    (e3 : (m₂ + b - 1) / b = m₃) (l3 : Check.least 1 m₃ = c) (e4 : (m₃ + c - 1) / c = m₄) (l4 : Check.least 0 m₄ = d) :
    ∑ i : Fin 5, Check.count ns i = 15 + (2 * a - 2) + (2 * b - 2) + (2 * c - 2) + 2 * d := by
  have b1 : Check.before ns 1 = ns := by simp [Check.before]; omega
  have b2 : Check.before ns 2 = m₂ := by rw [Check.before]; simp [b1, l1, e2]
  have b3 : Check.before ns 3 = m₃ := by rw [Check.before]; simp [b2, l2, e3]
  have b4 : Check.before ns 4 = m₄ := by rw [Check.before]; simp [b3, l3, e4]
  simp [Fin.sum_univ_five, Check.count, Check.width, b1, b2, b3, b4, l1, l2, l3, l4]
theorem sum0 : (shape 0).sum = 2112 := by simp [shape]
theorem sum1 : (shape 1).sum = 704 := by simp [shape]
theorem sum2 : (shape 2).sum = 704 := by simp [shape]
/-- The levels hold 65 and 51 values, 2,145 and 1,683 bytes at 33 bytes each, as the table of messages says. -/
theorem c0 : ∑ i : Fin 5, Check.count 2112 i = 65 :=
  counts 2112 7 7 7 7 302 44 7 (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num))
theorem c1 : ∑ i : Fin 5, Check.count 704 i = 51 :=
  counts 704 6 5 5 5 118 24 5 (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (by norm_num))

/-- The values of a type are written in `n` bytes each, no two alike. -/
def Small (α : Type) (n : ℕ) : Prop := ∃ f : α → Bytes, (∀ a, (f a).length = n) ∧ Injective f
theorem Small.prod {α β : Type} {m n : ℕ} (a : Small α m) (b : Small β n) : Small (α × β) (m + n) := by
  obtain ⟨f, f1, f2⟩ := a
  obtain ⟨g, g1, g2⟩ := b
  refine ⟨fun x => f x.1 ++ g x.2, fun x => by simp [f1, g1], fun x y h => ?_⟩
  have := List.append_inj h (by rw [f1, f1])
  exact Prod.ext (f2 this.1) (g2 this.2)
theorem Small.fn (ι α : Type) [Fintype ι] [Fintype α] (b n k : ℕ) (hα : Fintype.card α ≤ 2 ^ b) (hk : Fintype.card ι = k)
    (h : b * k ≤ 8 * n) : Small (ι → α) n := by
  have : Fintype.card (ι → α) ≤ Fintype.card (Fin n → Fin 256) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hk]
    calc Fintype.card α ^ k ≤ (2 ^ b) ^ k := Nat.pow_le_pow_left hα _
      _ = 2 ^ (b * k) := (pow_mul ..).symm
      _ ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by norm_num) h
      _ = 256 ^ n := by rw [pow_mul]; norm_num
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
  exact ⟨fun a => List.ofFn (e a), by simp, fun a b h => e.injective (List.ofFn_injective h)⟩
theorem Small.of_inj {α β : Type} {n : ℕ} (b : Small β n) (g : α → β) (hg : Injective g) : Small α n := by
  obtain ⟨f, f1, f2⟩ := b
  exact ⟨f ∘ g, fun _ => f1 _, f2.comp hg⟩
theorem hq : Fintype.card Fq ≤ 2 ^ 23 := by rw [ZMod.card]; norm_num [q]
theorem h2 : Fintype.card (ZMod 2) ≤ 2 ^ 1 := by rw [ZMod.card]; norm_num
theorem s64 : Small Str64 64 := .fn _ _ 1 64 512 h2 (Fintype.card_fin _) (by norm_num)
theorem s32 : Small Str32 32 := .fn _ _ 1 32 256 h2 (Fintype.card_fin _) (by norm_num)
theorem sRho : Small Rho 32 := .fn _ _ 8 32 32 (by simp) (Fintype.card_fin _) (by norm_num)
theorem sDealt : Small Dealt 32384 := .fn _ _ 23 _ 11264 hq (Fintype.card_fin _) (by norm_num)
theorem sT : Small (Vec 6 Fq) 4416 := .fn _ _ 23 _ (6 * 256) hq (Fintype.card_fin _) (by norm_num)
theorem sPair : Small ModPair 8096 :=
  (Small.fn (Fin (5 * 256)) Fq 23 3680 (5 * 256) hq (Fintype.card_fin _) (by norm_num)).prod sT
theorem sDig : Small (Fin 6 → Str64) 384 := .fn _ _ 512 _ 6 (by simp) (Fintype.card_fin _) (by norm_num)
/-- The places of the values in the levels of proof `p`. -/
abbrev Idx (p : Fin 3) := Σ i : Fin 5, Fin (Check.count (shape p).sum i)
/-- The values of the levels at those places. -/
def cutL (p : Fin 3) (lv : Levels G) : Idx p → G.E := fun x => seq (lv x.1) x.2
theorem cut_inj {p : Fin 3} {a b : Levels G} (h : cutL p a = cutL p b) (ha : LevelsFit p a) (hb : LevelsFit p b) : a = b := by
  funext i k
  by_cases e : Check.count (shape p).sum i ≤ k
  · rw [ha i k e, hb i k e]
  · have := congrFun h ⟨i, ⟨k, not_le.1 e⟩⟩
    simpa [cutL, seq] using this
variable (hE : Fintype.card G.E ≤ 2 ^ 264)
include hE
theorem sL0 : Small (Idx 0 → G.E) 2145 := .fn _ _ 264 _ 65 hE (by simp only [Fintype.card_sigma, Fintype.card_fin, sum0, c0]) (by norm_num)
theorem sL1 : Small (Idx 1 → G.E) 1683 := .fn _ _ 264 _ 51 hE (by simp only [Fintype.card_sigma, Fintype.card_fin, sum1, c1]) (by norm_num)
theorem sL2 : Small (Idx 2 → G.E) 1683 := .fn _ _ 264 _ 51 hE (by simp only [Fintype.card_sigma, Fintype.card_fin, sum2, c1]) (by norm_num)
theorem sF : Small (Final G) 99 :=
  (Small.fn (Fin 3) G.E 264 99 3 hE (Fintype.card_fin _) (by norm_num)).of_inj (fun f => ![f.1.1, f.1.2, f.2]) fun a b h =>
    Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (congrFun h 2)
omit hE
/-- The lengths of the table of messages of section 7. -/
def lenOf : Kind → ℕ
  | .dealt => 32384 + 2145 | .digests => 384 | .signer => 64 + 8096 + 1683 | .final => 99 | .digestsFinal => 384 + 99
  | .signerFinal => 64 + 8096 + 1683 + 99 | .rho => 32 | .rhoT true => 32 + 4416 | .rhoT false => 32 + 32
  | .t true => 4416 | .t false => 32 | .echo => 64 + 64
/-- The levels of the body fit. -/
def Fit (b : Body G) : Prop := ∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2
include hE in
theorem enc_exists : ∃ enc : Body G → Bytes, (∀ b, (enc b).length = lenOf b.kind) ∧
    ∀ a b, Fit a → Fit b → a.kind = b.kind → enc a = enc b → a = b := by
  obtain ⟨f1, l1, i1⟩ := sDealt.prod (sL0 hE)
  obtain ⟨f2, l2, i2⟩ := sDig
  obtain ⟨f3, l3, i3⟩ := (s64.prod sPair).prod (sL1 hE)
  obtain ⟨f4, l4, i4⟩ := sF hE
  obtain ⟨f5, l5, i5⟩ := sDig.prod (sF hE)
  obtain ⟨f6, l6, i6⟩ := ((s64.prod sPair).prod (sL2 hE)).prod (sF hE)
  obtain ⟨f7, l7, i7⟩ := sRho
  obtain ⟨f8, l8, i8⟩ := sRho.prod sT
  obtain ⟨f9, l9, i9⟩ := sRho.prod s32
  obtain ⟨fa, la, ia⟩ := sT
  obtain ⟨fb, lb, ib⟩ := s32
  obtain ⟨fc, lc, ic⟩ := s64.prod s64
  refine ⟨fun
    | .dealt o lv => f1 (o, cutL 0 lv) | .digests g => f2 g | .signer δ d lv => f3 ((δ, d), cutL 1 lv) | .final f => f4 f
    | .digestsFinal g f => f5 (g, f) | .signerFinal δ d lv f => f6 (((δ, d), cutL 2 lv), f) | .rho x => f7 x
    | .rhoT x (.inl y) => f8 (x, y) | .rhoT x (.inr y) => f9 (x, y) | .t (.inl y) => fa y | .t (.inr y) => fb y
    | .echo e s => fc (e, s), ?_, ?_⟩
  · rintro (_ | _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _) | _)
    exacts [l1 _, l2 _, l3 _, l4 _, l5 _, l6 _, l7 _, l8 _, l9 _, la _, lb _, lc _]
  · rintro (_ | _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _) | _) (_ | _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | (_ | _) | _) ha hb hk h <;>
      try (cases hk; done)
    · have := i1 h; simp only [Prod.mk.injEq] at this
      rw [this.1, cut_inj this.2 (ha (0, _) rfl) (hb (0, _) rfl)]
    · rw [i2 h]
    · have := i3 h; simp only [Prod.mk.injEq] at this
      rw [this.1.1, this.1.2, cut_inj this.2 (ha (1, _) rfl) (hb (1, _) rfl)]
    · rw [i4 h]
    · have := i5 h; simp only [Prod.mk.injEq] at this; rw [this.1, this.2]
    · have := i6 h; simp only [Prod.mk.injEq] at this
      rw [this.1.1.1, this.1.1.2, cut_inj this.1.2 (ha (2, _) rfl) (hb (2, _) rfl), this.2]
    · rw [i7 h]
    · have := i8 h; simp only [Prod.mk.injEq] at this; rw [this.1, this.2]
    · have := i9 h; simp only [Prod.mk.injEq] at this; rw [this.1, this.2]
    · rw [ia h]
    · rw [ib h]
    · have := ic h; simp only [Prod.mk.injEq] at this; rw [this.1, this.2]
include hE in
/-- A code with pads of 34,529 bytes and the lengths of the table exists for each field of at most 2^264 elements. -/
theorem code_of_card : ∃ C : Code G 34529, ∀ ρ r i j, C.len ρ r i j = (due ρ r i j).elim 0 lenOf := by
  obtain ⟨enc, l, inj⟩ := enc_exists hE
  obtain ⟨dg, dl, di⟩ := s64
  refine ⟨⟨enc, fun ρ r i j x => if h : ∃ b, Due ρ r i j b ∧ enc b = x then some h.choose else none,
    fun ρ r i j => (due ρ r i j).elim 0 lenOf, dg, di, dl, fun ρ r i j => ?_, fun ρ r i j b hb => ⟨?_, ?_⟩⟩, fun _ _ _ _ => rfl⟩
  · rcases due ρ r i j with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) | (_ | _) | _ <;> simp [lenOf]
  · rw [hb.1, l]; rfl
  · have h : ∃ b', Due ρ r i j b' ∧ enc b' = enc b := ⟨b, hb, rfl⟩
    rw [dif_pos h]
    have s := h.choose_spec
    exact congrArg some (inj _ _ s.1.2 hb.2 (Option.some.inj (s.1.1.symm.trans hb.1)) s.2)
/-- **A code exists at the design's sizes**: its field, pads of 34,529 bytes and the lengths of the table of messages. -/
theorem code_at_design : ∃ C : Code Keygen.Witness.design 34529, ∀ ρ r i j, C.len ρ r i j = (due ρ r i j).elim 0 lenOf :=
  code_of_card (by rw [Keygen.Witness.design_card.1]; norm_num [q])
/-- The table `due` with these lengths gives the design's count for the roles in order: 71,097 bytes from round 2 on, in 26
messages. -/
theorem totals : ∑ r ∈ range 10, ∑ i : Party, ∑ j : Party, (due (Equiv.refl _) r i j).elim 0 (lenOf · + 32) = 71097 ∧
    ∑ r ∈ range 10, ∑ i : Party, ∑ j : Party, (due (Equiv.refl _) r i j).elim 0 (fun _ => 1) = 26 := by
  simp [Finset.sum_range_succ, Fin.sum_univ_three, due, lenOf]

end Nunatak.Engine.Keygen.Wire.Witness
