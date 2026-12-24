import RobustTables.Statement.Run.Forms
import MoulinTables.Witness.Wire.Rings

/-! # The rings of the run for `u` exist

Points modulo `2^17` lie in a Galois ring of degree 8, and points modulo `2^16` in its quotient by `2^16`. The check ring is a Galois ring of degree 256 that contains the first. -/
noncomputable section
namespace RobustTables.Witness.Run
open Common SeedEngine SeedEngine.Witness MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits)
open MoulinCores.Run.Witness (Cover exists_tower)
open MoulinTables.Wire.Witness (AsInText coord_linear coord_one)
variable {p : Profile}

/-- What the run adds to the rings: finite types, the map that doubles, and a check ring with `2^256` residues and fifteen nodes. -/
structure Checked (R : Rings p) where
  (slots : Fintype R.Slot) (points : Fintype R.R₁)
  twice : R.R₂ →+ R.R₁
  doubles : (∀ j y, twice (R.pts₂.x j * y) = R.pts₁.x j * twice y) ∧ (∀ s y, twice (R.slot₂ s * y) = R.slot₁ s * twice y) ∧ ∀ n : ℤ, twice n = 2 * n
  (Λ : Type) [ring : CommRing Λ] [isLocal : IsLocalRing Λ] [fin : Fintype Λ] (emb : R.R₁ →+* Λ) (node : ℕ → Λ)
  faithful : Injective fun c => emb (R.up₁ c)
  nodes : Nodes node
  residues : residues Λ = 2 ^ 256
attribute [instance] Checked.ring Checked.isLocal Checked.fin

section Half
variable {E : Type} [Field E] (G : Cover 16 E)
/-- The ring modulo `2^16`. -/
abbrev Half := G.R ⧸ Ideal.span {(2 ^ 16 : G.R)}
theorem mem_half {y : G.R} (h : y ∈ (Ideal.span {(2 ^ 16 : G.R)}).toAddSubgroup) : ∃ t, y = 2 ^ 16 * t := Ideal.mem_span_singleton.1 h
theorem pow_zero' : (2 : G.R) ^ 17 = 0 := by
  have := congrArg (algebraMap (ZMod (2 ^ (16 + 1))) G.R) (ZMod.natCast_self (2 ^ (16 + 1)))
  rwa [map_natCast, map_zero, Nat.cast_pow, Nat.cast_ofNat] at this
/-- Twice any lift. -/
def double : Half G →+ G.R := QuotientAddGroup.lift _ (AddMonoidHom.mulLeft 2) fun y h => by
  obtain ⟨t, rfl⟩ := mem_half G h
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft, ← mul_assoc, ← pow_succ', pow_zero', zero_mul]
theorem double_mul (x : G.R) (y : Half G) : double G (Ideal.Quotient.mk _ x * y) = x * double G y := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul]; exact mul_left_comm 2 x y
theorem double_int (n : ℤ) : double G n = 2 * n := by
  rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {(2 ^ 16 : G.R)})) n]; rfl
/-- Values modulo `2^16` in the quotient. -/
def upHalf : Narrow →+* Half G := ZMod.castHom (m := ringChar (Half G)) (ringChar.dvd (by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← map_ofNat (Ideal.Quotient.mk _) 2, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))) _
/-- The first coordinate of any lift, modulo `2^16`. -/
def low : G.R →+ Narrow := (ZMod.castHom (pow_dvd_pow 2 (by norm_num)) Narrow).toAddMonoidHom.comp (G.basis.coord G.first).toAddMonoidHom
theorem low_mul (n : ℕ) (y : G.R) : low G (n * y) = n * low G y := by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
def prHalf : Half G →+ Narrow := QuotientAddGroup.lift _ (low G) fun y h => by
  obtain ⟨t, rfl⟩ := mem_half G h
  have := low_mul G (2 ^ 16) t
  rwa [ZMod.natCast_self, zero_mul, Nat.cast_pow, Nat.cast_ofNat] at this
theorem prHalf_linear (c : Narrow) (y : Half G) : prHalf G (upHalf G c * y) = c * prHalf G y := by
  rw [← ZMod.natCast_zmod_val c, map_natCast, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
theorem prHalf_one : prHalf G 1 = 1 := by
  show low G 1 = 1
  simp only [low, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, coord_one, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one]
end Half

/-- **The rings can be chosen so that the run has its data.** Rings that meet the premises with `κ + 1` slots among at most `255 - κ` holders give such rings with the same fields and slots. -/
theorem rings_checked {κ : ℕ} {ε : ℝ} (R : Rings p) (ok : R.Ok ε) (text : AsInText R 256 (κ + 1)) (hN : p.N + (κ + 1) ≤ 2 ^ 8) :
    ∃ R' : Rings p, R'.Ok ε ∧ AsInText R' 256 (κ + 1) ∧ Nonempty (Checked R') := by
  have fin : Finite R.Slot := Nat.finite_of_card_ne_zero (by rw [text.slots.1]; omega)
  obtain ⟨s, s0⟩ := exists_spots (H := p.Party) (σ := R.Slot) (GaloisField 2 8)
    (by rw [GaloisField.card 2 8 (by norm_num), text.slots.1]; simpa using hN) default
  obtain ⟨ι⟩ := exists_embedding 2 8 256 (by norm_num)
  obtain ⟨T⟩ := exists_tower ι 16
  let s₁ := T.low.spots s
  let s₂ := s₁.map (Ideal.Quotient.mk (Ideal.span {(2 ^ 16 : T.low.R)}))
  have z : s₁.slots.a default = 0 := (congrArg T.low.lift s0).trans (sub_self _)
  have res : residues T.high.R = 2 ^ 256 := T.high.residues_eq.trans (GaloisField.card 2 256 (by norm_num))
  obtain ⟨ν, hν, -⟩ := exists_nodes T.high.R (by rw [res]; norm_num)
  refine ⟨{ R with
      R₁ := T.low.R, R₂ := Half T.low, ring₁ := inferInstance, ring₂ := inferInstance, pts₁ := s₁.points, pts₂ := s₂.points, slot₁ := s₁.slots.a, slot₂ := s₂.slots.a
      up₁ := algebraMap _ _, pr₁ := (T.low.basis.coord T.low.first).toAddMonoidHom, up₂ := upHalf _, pr₂ := prHalf _ },
    ⟨ok.majority, ok.zero, fun t => ⟨(ok.slots t).1, s₁.slots.slot t, s₂.slots.slot t⟩, ok.lanes,
      ⟨coord_linear T.low, coord_one T.low, prHalf_linear _, prHalf_one _⟩, ok.back, ok.enc, ok.large⟩,
    ⟨text.fields, ⟨text.slots.1, fun a b h => ⟨(text.slots.2 a b h).1, s₁.slots.apart a b h, s₂.slots.apart a b h⟩⟩,
      ⟨text.first.1, z, (congrArg (Ideal.Quotient.mk _) z).trans (map_zero _)⟩, text.lanes, text.coin⟩,
    ⟨{ slots := Fintype.ofFinite R.Slot, points := inferInstanceAs (Fintype T.low.R), twice := double _
       doubles := ⟨fun _ => double_mul _ _, fun _ => double_mul _ _, double_int _⟩
       Λ := T.high.R, emb := T.emb, node := ν, faithful := T.inj.comp T.low.faithful, nodes := hν, residues := res }⟩⟩

end RobustTables.Witness.Run
