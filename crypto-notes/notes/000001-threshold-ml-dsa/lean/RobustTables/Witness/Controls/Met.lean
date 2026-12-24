import RobustTables.Witness.Controls.Stock

/-! # Controls: the premises on one holder and on four holders can be met -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits)
open MoulinTables.Witness (few few_ok one_ok Steady)

/-- Batches of one coin, one attempt and one kit, which all holders prepare. -/
def threes {p : Profile} (R : Rings p) : Firm p where
  R := R
  F := GaloisField Common.q 11
  finF := Fintype.ofFinite _
  emb := algebraMap _ _
  batch := number
  items b := [.coin b, .attempt b, .kit b]
  crew _ := univ
  digits := 11
theorem threes_threes {p : Profile} (R : Rings p) : Threes (threes R) := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
theorem threes_ok {p : Profile} {R : Rings p} (ok : p.Ok) (holders : p.N = 3 * p.f + 1 ∧ p.T = 2 * p.f + 1 ∧ p.preparers = univ) (hR : R.Ok (bits 256))
    (panels : ∀ a, (∀ i, p.wide a i = p.wide a 0) ∧ (∀ i, p.narrow a i = p.narrow a 0) ∧ (p.wide a 0 ⊆ p.narrow a 0 ∨ p.narrow a 0 ⊆ p.wide a 0)) :
    (threes R).Ok (bits 256) :=
  { profile := ok, holders, rings := hR, salts := le_rfl
    items := fun b => ⟨by simp [threes], fun y => by cases y <;> simp [threes, number]⟩
    crews := fun _ => by simp only [threes, card_univ, Fintype.card_fin]; omega
    panels := fun a => ⟨(panels a).1, (panels a).2.1, subset_univ _⟩
    nested := fun a => (panels a).2.2 }
theorem solo_met : ∃ X : Firm (few 0), X.Fine ∅ ∅ (bits 256) ∧ Threes X :=
  let ⟨R, hR, _⟩ := MoulinTables.Wire.Witness.rings_exist (few 0) 8 256 0 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  ⟨threes R, ⟨threes_ok one_ok ⟨rfl, rfl, rfl⟩ hR fun _ => ⟨fun _ => rfl, fun _ => rfl, .inl Subset.rfl⟩, Subset.rfl, rfl⟩, threes_threes R⟩
/-- Four holders beside one corrupt, of which three sign. All stand on each panel. -/
abbrev four : Profile := { few 3 with f := 1, T := 3, seeds := 3 }
theorem four_ok : four.Ok := by
  have s₁ : Row.three.smooth₁ ≤ 10 ^ 11 := by norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, Common.q]
  have s₂ : Row.three.smooth₂ ≤ 10 ^ 11 := by norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n, Common.q]
  exact ⟨by simp, by norm_num, (few_ok (n := 3) (by norm_num)).panels, ⟨by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith⟩,
    (few_ok (n := 3) (by norm_num)).ranks⟩
theorem four_met : ∃ X : Firm four, X.Fine ∅ {3} (bits 256) ∧ X.Fine {3} {3} (bits 256) ∧ Threes X :=
  let ⟨R, hR, _⟩ := MoulinTables.Wire.Witness.rings_exist four 8 256 0 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have ok := threes_ok four_ok ⟨rfl, rfl, rfl⟩ hR fun _ => ⟨fun _ => rfl, fun _ => rfl, .inl Subset.rfl⟩
  ⟨threes R, ⟨ok, empty_subset _, rfl⟩, ⟨ok, Subset.rfl, rfl⟩, threes_threes R⟩
/-- Fixed oracles with a given hash. -/
theorem fix_with {p : Profile} (X : Firm p) (H : Bytes → Out) : ∃ G : Fix X, G.H = H :=
  ⟨⟨H, fun z => (Table.law z).support_nonempty.choose, fun z => (After.law z).support_nonempty.choose,
    fun z => (Ahead.law (fun _ => pure 0) z).support_nonempty.choose⟩, rfl⟩
attribute [local irreducible] Ball in
/-- **The premises of the controls that are played with one holder can be met.** The key is a stock key, the challenges of two messages are `c` and `-c` for
a `c` with 49 signs, and the values `c s₁` and `c s₁ - (-c) s₁` are not zero modulo `q`. -/
theorem played_met : ∃ (X : Firm (few 0)) (G : Fix X) (key : Key) (m m' : Bytes) (c : Chal), X.Fine ∅ ∅ (bits 256) ∧ Threes X ∧
    key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ c ∈ Ball ∧ Steady G.H key m c ∧ Steady G.H key m' (-c) ∧
    modq (scale c key.2.1) ≠ 0 ∧ modq (scale c key.2.1) - modq (scale (-c) key.2.1) ≠ 0 := by
  obtain ⟨X, ok, three⟩ := solo_met
  obtain ⟨H, key, m, m', _, c, a, b, s₁, s₂, ball, d, e, _, f⟩ := MoulinTables.Witness.steady_met
  obtain ⟨G, rfl⟩ := fix_with X H
  refine ⟨X, G, key, m, m', c, ok, three, a, b, s₁, s₂, ball, d, e, fun z => f ?_, f⟩
  rw [neg_scale, show ∀ v : Vec 5 ℤ, modq (-v) = -modq v from fun v => funext fun i => Int.cast_neg _, z, neg_zero, sub_zero]

end RobustTables.Witness.Controls
