import LargeFew.Statement.Wire.Sampled
import LargeFew.Witness.Wire.Rings
import LargeTables.Main

/-! # The premises with noise from chains hold at the printed rows -/
noncomputable section
namespace LargeFew.Witness.Chains
open Common Finset Function Classical Module LargeFew LargeFew.Witness LargeFew.Guess LargeFew.Wire
open OutsideTables.Wire (Grid)
open MoulinTables (Short ChainsFit Row)
open MoulinCores (Picked)
open LargeTables (devs)
def row' (z : Size) (h : z.T₂ ≤ z.N) (N' T most : ℕ) (chain : Bool) (self : Fin N' → Option (Fin z.N)) (Said : Type) (dev : ℝ × ℝ) : Profile :=
  { row z h N' T most chain self Said with dev := dev }
theorem rings_ok' {z : Size} (ok : z.Ok) (w s ℓ : ℕ) (room : z.N + z.κ ≤ 2 ^ w) (hw : w ≤ 8) (wide : 256 ≤ w * (s + 1)) (hℓ : 256 ≤ ℓ) (N' T most : ℕ) (hT : T ≤ 256)
    (chain : Bool) (self : Fin N' → Option (Fin z.N)) (dev : ℝ × ℝ) : ∃ (Said : Type) (R : Rings (row' z ok.2.2.2.2.1 N' T most chain self Said dev)), R.Ok ∧ True' R w s ℓ z.κ := by
  have w0 : w ≠ 0 := by rintro rfl; simp at wide
  have : NeZero w := ⟨w0⟩
  obtain ⟨W, G⟩ := exists_galois w s w0
  obtain ⟨θ, d, θ0, pairs⟩ := G.dual
  let _ := Fintype.ofFinite (GaloisField 2 ℓ)
  have cK := card_field (n := ℓ) (by omega)
  obtain ⟨xP, hP⟩ := G.points w0 (Fin z.N ⊕ Fin z.κ) (by simpa using room)
  obtain ⟨xK, hK⟩ := field_points (Fin z.N ⊕ Fin z.κ) (GaloisField 2 ℓ) (by
    rw [cK]; simpa using room.trans (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨xQ, hQ⟩ := field_points (Fin z.N ⊕ Unit) Fq (by
    rw [ZMod.card]; have := ok.2.2.2.2.2; simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, q]; omega)
  let R : Rings (row' z ok.2.2.2.2.1 N' T most chain self ((Fin 16 → W.P) × (Fin 16 → W.P × GaloisField 2 ℓ)) dev) :=
    { w := w, s := s, g := T.size, κ := z.κ, wide := W, θ := θ, dual := d, V := Narrow W, finV := .ofFinite _, up := upOf W, out := outOf θ
      inn b := Ideal.Quotient.mk _ (d b), K := GaloisField 2 ℓ, gridP := gridOf xP hP, gridK := gridOf xK hK, gridQ := gridOf xQ hQ
      senders x y := firstOf x.helpers (needed x.slots y), form := .refl _ }
  have shaped : Shaped (row' z ok.2.2.2.2.1 N' T most chain self ((Fin 16 → W.P) × (Fin 16 → W.P × GaloisField 2 ℓ)) dev) :=
    (row_ok ok N' T most chain self ((Fin 16 → W.P) × (Fin 16 → W.P × GaloisField 2 ℓ))).2
  have send (x) (h : Sized x) (y : Row R) (n : ∀ g t, y ≠ .noise g t) : #(y.senders x) = y.need x.slots ∧ y.senders x ⊆ x.helpers := by
    obtain ⟨a, b, -⟩ := shaped.1 _ _ h.2
    cases y <;> first | exact (n _ _ rfl).elim | exact firstOf_spec (by simp only [needed]; omega)
  refine ⟨_, R, ⟨fun M κ h => ⟨h.1, h.2.1⟩, fun x h y => ?_, fun x h a t => shaped.2 x a t h, ⟨gridOf_apart xP hP, gridOf_apart xK hK, gridOf_apart xQ hQ⟩, ⟨θ0, pairs⟩,
    ⟨fun b => funext fun b' => ?_, up_out θ⟩, ⟨cK ▸ Nat.pow_le_pow_right two_pos hℓ, wide⟩, ⟨Nat.lt_size_self T,
    Nat.size_le.2 (hT.trans_lt (by norm_num))⟩, fun M κ h => (shaped.1 M κ h).2.2.1⟩, rfl, rfl, rfl, G, cK, ⟨up_injective, up_range⟩, fun x h y n => (send x h y n).1, rfl⟩
  · by_cases n : ∃ g t, y = .noise g t
    · obtain ⟨g, t, rfl⟩ := n
      exact ⟨zero_le, fun a m => by obtain ⟨t, -, rfl⟩ := mem_image.1 m; exact shaped.2 _ _ _ h⟩
    · exact (send x h y fun g t e => n ⟨g, t, e⟩).imp Eq.ge id
  · show low (show 17 ≤ 64 + s by omega) (W.tr (θ b' * d b)) = _
    rw [pairs, Pi.single_apply]; split_ifs <;> simp
theorem wide_of {x W : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) (h : 2 ^ 17 * √(x / m) ≤ W) : 0 ≤ W / 2 ^ 17 ∧ x ≤ m * (W / 2 ^ 17) ^ 2 := by
  have a : √(x / m) ≤ W / 2 ^ 17 := by rw [le_div_iff₀ (by positivity)]; linarith
  have b := Real.sqrt_nonneg (x / m)
  refine ⟨b.trans a, ?_⟩
  calc x = m * √(x / m) ^ 2 := by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := by gcongr
/-- The premises of NumbersShown hold together at the four printed rows, inside, with chains of table draws by the rule of section 2 of proofs/serac-keys.md. -/
theorem chains_met : ∀ y ∈ ringed, ∀ (most : ℕ) (chain : Bool), 1 ≤ most → ∃ (p : Profile) (R : Rings p) (d : LargeTables.Chains) (C : Finset p.Helper) (Cs : Finset p.Signer),
    p.N = y.1.N ∧ p.f = y.1.f ∧ p.N' = y.1.N ∧ p.T = y.1.f + 1 ∧ p.T₁ = y.1.T₁ ∧ p.T₂ = y.1.T₂ ∧ p.most = most ∧ p.chain = chain ∧ (∀ j, ∃ a ∈ p.self j, a.val = j.val) ∧
    True' R y.2.1 y.2.2 256 y.1.κ ∧ #Cs = p.T - 1 ∧ Fine R C Cs C ∧ (∀ j, ∀ a ∈ p.self j, j ∈ Cs ↔ a ∈ C) ∧ ChainsFit d ∧ p.dev = devs d ∧
    Picked (2 ^ 17 * √((Row.three.smooth₁ + 32 * 1183 ^ 2) / (p.T₁ - p.f : ℕ))) d.first ∧ Picked (2 ^ 17 * √((Row.three.smooth₂ + 1200 ^ 2) / (p.T₂ - p.f : ℕ))) d.second ∧
    ∀ S : Finset p.Signer, #S = p.T → ∃ x : p.Req, Fits x ∧ x.signers = S ∧ x.helpers = univ ∧ x.slots = y.1.κ ∧ x.pairs.Nonempty := by
  intro y hy most chain hm
  obtain ⟨ok, a, b, c⟩ := ringed_ok y hy
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := id ok
  obtain ⟨d, fit, p1, p2⟩ := LargeTables.Main.chainsExist (y.1.T₁ - y.1.f) (y.1.T₂ - y.1.f) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨Said, R, r1, r2⟩ := rings_ok' ok y.2.1 y.2.2 256 a b (by omega) le_rfl y.1.N (y.1.f + 1) most (by omega) chain some (devs d)
  have base := (row_ok ok y.1.N (y.1.f + 1) most chain some Said).1
  have s1 : 0 ≤ MoulinTables.Row.three.smooth₁ := by unfold MoulinTables.Row.smooth₁; positivity
  have s2 : 0 ≤ MoulinTables.Row.three.smooth₂ := by unfold MoulinTables.Row.smooth₂; positivity
  have w1 := wide_of (by positivity) (show 0 < y.1.T₁ - y.1.f by omega) p1.2.2.1
  have w2 := wide_of (by positivity) (show 0 < y.1.T₂ - y.1.f by omega) p2.2.2.1
  have e : #({t | t.val < y.1.f} : Finset (Fin y.1.N)) = y.1.f := card_first (by omega)
  refine ⟨_, R, d, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => ⟨j, rfl, rfl⟩, r2, e, ⟨⟨⟨base.base.overlap, base.base.sizes, base.base.panels, ⟨w1.1, w2.1, w1.2, w2.2⟩, base.base.ranks⟩,
    base.holders, base.helpers, base.distinct⟩, r1, Subset.rfl, e, e.trans_lt (Nat.lt_succ_self _)⟩, by rintro j _ ⟨⟩; rfl, fit, rfl, p1, p2,
    row_fits ok y.1.N (y.1.f + 1) most chain some Said hm⟩
end LargeFew.Witness.Chains
