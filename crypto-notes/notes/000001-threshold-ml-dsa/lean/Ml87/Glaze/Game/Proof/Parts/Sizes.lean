import Ml87.Glaze.Game.Statement.Parted
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.PartsFair
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Game.Proof.Parts.Sizes` at the constants of ML-DSA-87.
/-! # The sizes of answers and of their parts -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Function Classical OnEngine
open Finset hiding image
open MoulinUnaided.EngineWire (Suite entries elements distM_then distM_all)
variable {α β : Type} {a b : ℕ}

/-- At most `2 ^ b` outcomes. -/
def Bits (p : PMF α) (b : ℕ) : Prop := p.support.encard ≤ 2 ^ b
theorem Bits.mono {p : PMF α} (h : Bits p a) (l : a ≤ b) : Bits p b := h.trans (pow_le_pow_right₀ one_le_two l)
theorem Bits.light {p : PMF α} (h : Bits p a) (l : a ≤ b) : Light b p := .few (h.mono l)
theorem Bits.map {p : PMF α} (h : Bits p b) (f : α → β) : Bits (p.map f) b := by
  rw [Bits, PMF.support_map]; exact (Set.encard_image_le ..).trans h
theorem bits_pure (x : α) (b : ℕ) : Bits (PMF.pure x) b := by
  rw [Bits, PMF.support_pure, Set.encard_singleton]; exact one_le_pow₀ one_le_two
theorem Bits.given {p : PMF α} (h : Bits p b) (P : α → Prop) : Bits (given p P) b := by
  refine (Set.encard_le_encard fun x hx => ?_).trans h
  unfold Common.given at hx
  split at hx
  exacts [((PMF.mem_support_filter_iff _).1 hx).2, hx]
theorem Bits.each {n : ℕ} {p : PMF α} (h : Bits p b) : Bits (each n fun _ => p) (n * b) := by
  have : (Common.each n fun _ => p).support = Set.pi Set.univ fun _ => p.support := by
    ext v; simp [each_apply, prod_ne_zero_iff]
  rw [Bits, this, Set.encard_pi_eq_prod_encard, prod_const, card_univ, Fintype.card_fin, mul_comm, pow_mul]
  exact pow_le_pow_left' h n
theorem Bits.cell {X : Type} {μ : PMF α} (h : Bits μ b) (o : Option α) (f : α → X) : Bits ((o.elim μ .pure).map f) b := by
  cases o; exacts [h.map f, (bits_pure _ b).map f]
theorem Light.mono {p : PMF α} (h : Light a p) (l : a ≤ b) : Light b p := by
  cases h with
  | few h => exact Bits.light h l
  | pair x r h => exact .pair x r h

/-- A type with at most `2 ^ b` values. -/
def Sized (α : Type) (b : ℕ) : Prop := Finite α ∧ Nat.card α ≤ 2 ^ b
namespace Sized
theorem bits (h : Sized α b) (p : PMF α) : Bits p b := by
  have := h.1
  refine Set.encard_le_card.trans ?_
  rw [ENat.card_eq_coe_natCard]; exact_mod_cast h.2
theorem light (h : Sized α a) (l : a ≤ b) (p : PMF α) : Light b p := (h.bits p).light l
theorem mono (h : Sized α a) (l : a ≤ b) : Sized α b := ⟨h.1, h.2.trans (pow_le_pow_right₀ one_le_two l)⟩
theorem fin {n : ℕ} (b : ℕ) (h : n ≤ 2 ^ b) : Sized (Fin n) b := ⟨inferInstance, by rwa [Nat.card_fin]⟩
theorem zmod {n : ℕ} [NeZero n] (b : ℕ) (h : n ≤ 2 ^ b) : Sized (ZMod n) b := ⟨inferInstance, by rwa [Nat.card_zmod]⟩
theorem prod (h : Sized α a) (h' : Sized β b) : Sized (α × β) (a + b) :=
  have := h.1; have := h'.1; ⟨inferInstance, by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul h.2 h'.2⟩
theorem fn {I : Type} [Finite I] {n : ℕ} (l : Nat.card I ≤ n) (h : Sized β b) : Sized (I → β) (n * b) :=
  have := h.1; ⟨inferInstance, by
    rw [Nat.card_fun, mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left h.2 _).trans (Nat.pow_le_pow_right (by positivity) l)⟩
theorem vec (n : ℕ) (h : Sized β b) : Sized (Fin n → β) (n * b) := h.fn (Nat.card_fin n).le
theorem of_inj (f : α → β) (hf : Injective f) (h : Sized β b) : Sized α b :=
  have := h.1; ⟨.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans h.2⟩
theorem bytes (n : ℕ) : Sized (Fin n → Fin 256) (n * 8) := (fin 8 le_rfl).vec n
theorem word (n : ℕ) : Sized (Word n) n := fin n le_rfl
theorem score : Sized Score 44 := zmod 44 (by norm_num)
theorem fq : Sized Fq 23 := zmod 23 (by norm_num)
theorem shift : Sized (ZMod 32) 5 := zmod 5 (by norm_num)
theorem piece : Sized Moulin.Engine.Piece 512 := zmod 512 (by unfold Moulin.Engine.pieces; rfl)
end Sized
open Sized

/-! ## The parts of G -/
section
variable {G : Moulin.Engine.Setup}
theorem bits_entries : ∀ i, Bits ((entries G).β i) (2 ^ 17)
  | .inl _ => ((fin 2 le_rfl).bits _).mono (by norm_num)
  | .inr (.inl _) => ((fin 164 (by norm_num)).bits _).mono (by norm_num)
  | .inr (.inr (.inl _)) => ((zmod 44 (by norm_num)).bits _).mono (by norm_num)
  | .inr (.inr (.inr (.inl _))) => (((((fin 7 le_rfl).vec 128).of_inj _ DFunLike.coe_injective).prod
      (Sized.vec (b := 1) 32 ⟨inferInstance, by simp⟩)).bits _).mono (by norm_num)
  | .inr (.inr (.inr (.inr _))) => ((zmod 44 (by norm_num)).bits _).mono (by norm_num)
theorem bits_elt (d N b : ℕ) (h : N - 1 + 1 ≤ 2 ^ b) :
    Bits (Moulin.Engine.distM 0 (Moulin.Engine.elt d (Moulin.Engine.below N))) (16384 / d * b) := by
  have one : Bits (Moulin.Engine.distM 0 (Moulin.Engine.below N)) b := ((fin b h).bits (PMF.uniformOfFintype _)).map fun i => (i.val : ℤ)
  rw [Moulin.Engine.elt, ← bind_pure_comp, distM_then, distM_all]
  exact one.each.map _
attribute [local irreducible] Moulin.Engine.distM Moulin.Engine.elt Bits in
theorem bits_elements (i) : Bits (elements.β i) (2 ^ 17) := (bits_elt 16 Moulin.Engine.Q0 68 (by norm_num)).mono (by norm_num)
theorem bits_part (Φ : Suite G) : ∀ x i, Bits ((Φ.tables.σ x).β i) (2 ^ 17)
  | .inl _ => bits_entries
  | .inr _ => bits_elements
theorem light_part (Φ : Suite G) (x i) : Light (2 ^ 17) ((Φ.tables.σ x).β i) := .few (bits_part Φ x i)
theorem bits_byParts (Φ : Suite G) (x i t) : Bits (MoulinUnaided.EngineWire.Parts.byParts (Λ := Φ.tables) (.part x i) t) (2 ^ 17) :=
  (bits_part Φ x i).cell _ _
theorem bits_commit (Φ : Suite G) (s j r z) : Bits (MoulinUnaided.EngineWire.Tosses.hash (P := Φ.plan) (.commit s j r) z) (2 ^ 17) :=
  ((((piece.prod (piece.of_inj _ Φ.enc.symm.injective)).bits _).cell _ _).map _).mono (by norm_num)
end

/-! ## Glaze's oracles -/
variable {Γ : Setting} {ρ : Row}
theorem sized_law : Nat.card (Fin 146 ⊕ Law) ≤ 805 := by
  rw [Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card]; decide +kernel
theorem light_out (p : PMF Out) : Light (2 ^ 19) p := (bytes 256).light (by norm_num) p
theorem light_ora (z : Ora Γ) : Light (2 ^ 19) z.law := by
  cases z
  exacts [(bytes 64).light (by norm_num) _, ((zmod 11 le_rfl).vec _).light (by norm_num) _, (bytes 64).light (by norm_num) _,
    (fq.vec _).light (by norm_num) _]
theorem light_ora₂ (z : Ora₂ Γ) (h : ¬ (z matches .tossOut ..)) : Light (2 ^ 19) z.law := by
  have e := score.vec 3
  cases z
  case tossOut => exact absurd rfl h
  case link => exact (score.vec 4).light (by norm_num) _
  case weights => exact (e.vec 4).light (by norm_num) _
  case checkPad => exact e.light (by norm_num) _
  case pads => exact (score.prod ((score.vec 4).prod (e.prod (e.prod (e.vec 4))))).light (by norm_num) _
  all_goals exact (bytes 64).light (by norm_num) _
theorem light_ora₃ (z : Ora₃ Γ) : Light (2 ^ 19) z.law := by
  cases z
  case degree => exact (((score.vec 22).vec 4).vec 20).light (by norm_num) _
  case tree => exact (bytes 64).light (by norm_num) _
  case mix => exact ((score.fn sized_law).vec 5).light (by norm_num) _
  case points => exact (score.vec 6).light (by norm_num) _
  case finish =>
    refine ((fin 12 le_rfl).prod (⟨inferInstance, ?_⟩ : Sized (Finset (Fin 8192)) 8192)).light (by norm_num) _
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  all_goals exact (bytes 48).light (by norm_num) _
theorem light_vectors (i) : Light (2 ^ 19) (vectors.β i) := (((word 64).prod (word 64)).vec 129).light (by norm_num) _
theorem light_spin {ω : Cut Γ.R.Word} (h : ∀ i, Light (2 ^ 19) (ω.β i)) (i) : Light (2 ^ 19) ((twistCut ω).β i) := by
  rcases i with i | _ | _
  exacts [h i, ((word 26).vec 257).light (by norm_num) _, (shift.prod shift).light (by norm_num) _]
theorem light_glaze {ω : Cut Γ.R.Word} (h : ∀ i, Light (2 ^ 19) (ω.β i)) (z i) : Light (2 ^ 19) ((glazeCut ω z).β i) := by
  rcases z with z | (z | z) | z
  exacts [light_out _, light_ora z, by have := light_ora₂ z; cases z <;> first | exact light_spin h i | exact this Bool.false_ne_true, light_ora₃ z]
theorem light_blocks (k i) : Light 1088 ((Cut.blocks k).β i) := (bytes 136).light le_rfl _

/-! ## The parts of the deal and of the streams -/
theorem rows_small : ∀ ρ ∈ rows, ρ.N ≤ 25 ∧ ρ.K ≤ 228 := by decide +kernel
theorem rows_narrow : ∀ ρ ∈ rows, ρ.α ≤ 1347 ∧ (∀ a ∈ ρ.α₀, a ≤ 1347) ∧ ∀ a ∈ ρ.groups, a ≤ 1347 := by decide +kernel
theorem light_piece (row : ρ ∈ rows) : Light b (wide ρ ρ.α) := .pair _ row (by exact_mod_cast (rows_narrow ρ row).1)
theorem light_noise (row : ρ ∈ rows) (G : Finset (Party ρ)) : Light b ((ρ.noise G).elim (pure 0) fun a => wide ρ a) := by
  rcases e : ρ.noise G with _ | a
  · exact .few (bits_pure _ _)
  refine .pair _ row (Rat.cast_le (K := ℝ).2 (?_ : a ≤ 1347) |>.trans_eq (by norm_num))
  unfold Row.noise at e
  split_ifs at e
  exacts [(rows_narrow ρ row).2.1 a e, (rows_narrow ρ row).2.2 a (List.mem_of_getElem? e)]
theorem light_deal (row : ρ ∈ rows) (z : Ora₄ ρ) (i : z.cut.ι) : Light (2 ^ 19) (z.cut.β i) := by
  have n := (Nat.card_fin _).le.trans (rows_small ρ row).1
  cases z
  case stream =>
    cases i
    exacts [(bytes 32).light (by norm_num) _, ((bytes 32).prod ((bytes 32).prod (((bytes 32).fn n).fn n))).light (by norm_num) _]
  case whole => cases i; exacts [light_piece row, light_noise row _]
  case piece => exact light_piece row
  case noiseKey => exact (bytes 32).light (by norm_num) _
  case noise => exact light_noise row _
  case matrix => exact (((fq.vec 256).vec 7).vec 8).light (by norm_num) _
theorem light_stream (row : Γ.ρ ∈ rows) {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {τ : Cut N.Tape} (h : ∀ i, Light (2 ^ 19) (τ.β i))
    (z : Streams.Ora₅ Γ) (i : (Streams.cut N τ z).ι) : Light (2 ^ 19) ((Streams.cut N τ z).β i) := by
  cases z
  case pool =>
    rcases i with _ | _ | _ | _
    exacts [(((word 192).vec 257).prod (shift.prod shift)).light (by norm_num) _, (bytes 32).light (by norm_num) _,
      (bytes 24).light (by norm_num) _, ((bytes 32).vec 2).light (by norm_num) _]
  case salt => exact (bytes 32).light (by norm_num) _
  case commit => exact h i
  case score => exact ((word 192).fn ((Nat.card_fin _).le.trans (rows_small _ row).2)).light (by norm_num) _
  case start => exact (word 63).light (by norm_num) _
  case block =>
    rcases i with _ | _ | _ | _
    exacts [((score.vec 22).vec 224).light (by norm_num) _, (((score.vec 22).vec 4).vec 27).light (by norm_num) _,
      ((score.vec 83).vec 20).light (by norm_num) _, (bytes 24).light (by norm_num) _]
theorem bits_sampled (ρ : Row) : Bits (Spec.sampled ρ) (448 * (136 * 8)) := ((((((bytes 136).vec 448).bits _).map _).given _).map _)
theorem light_tries {P : Routine Γ.Δ Γ.R} (h : ∀ t, Light (2 ^ 19) (P.base t)) (i) : Light (2 ^ 19) ((Streams.triesCut P).β i) := by
  rcases i with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
  exacts [(bytes 32).light (by norm_num) _, (word 128).light (by norm_num) _, h _,
    (((word 128).prod (word 64)).vec 512).light (by norm_num) _]
theorem light_base (ρ : Row) (σ : Series) : Light (2 ^ 19) (programs ρ σ).base := (bits_sampled ρ).light (by norm_num)

variable {ω : Cut Γ.R.Word}
theorem seeded_light (row : Γ.ρ ∈ rows) (tw : ∀ i, Light (2 ^ 19) (ω.β i)) (D : Draws Γ.Δ Γ.R) (oneKey d) :
    ∀ y, Light (2 ^ 19) ((seeded ω D oneKey d).P.ν y)
  | ⟨.inl z, i⟩ => light_glaze tw z i
  | ⟨.inr z, i⟩ => light_deal row z i
theorem streamed_light (row : Γ.ρ ∈ rows) (tw : ∀ i, Light (2 ^ 19) (ω.β i)) {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {τ : Cut N.Tape}
    (h : ∀ i, Light (2 ^ 19) (τ.β i)) (oneKey d) : ∀ y, Light (2 ^ 19) ((streamed ω N τ oneKey d).P.ν y)
  | ⟨.inl (.inl z), i⟩ => light_glaze tw z i
  | ⟨.inl (.inr z), i⟩ => light_stream row h z i
  | ⟨.inr z, i⟩ => light_deal row z i

end Glaze.Game.OnParts
