import SeedEngine.Keyed.Witness.Laid
import SeedEngine.Witness.ProgramPaired

/-! # Pages and keys with two moduli -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Finset Function Classical Common Setting

set_option maxRecDepth 8000 in
theorem one_near (A : Type) [Fintype A] [Nonempty A] :
    statDist ((unif (Fin 1 → Fin (2 ^ (Nat.clog 2 (Fintype.card A) + 300)))).map fun w =>
      (Fintype.equivFin A).symm ⟨(w 0).val % Fintype.card A, Nat.mod_lt _ Fintype.card_pos⟩) (unif A) ≤ 1 / 2 ^ 260 := by
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have h := mod_near (2 ^ (Nat.clog 2 (Fintype.card A) + 300)) (Fintype.card A)
  refine (SeedEngine.Witness.Pages.near_congr _ _ (Equiv.funUnique (Fin 1) _) (Fintype.equivFin A).symm fun _ => ?_).trans
    (h.trans ?_)
  · simp only [Equiv.funUnique_apply]; rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  push_cast
  rw [pow_add]
  have a : ((Fintype.card A : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (Fintype.card A) := by
    exact_mod_cast Nat.le_pow_clog one_lt_two _
  have b : (2 : ℝ) ^ 260 ≤ 2 ^ 300 := pow_le_pow_right₀ one_le_two (by norm_num)
  exact mul_le_mul a b (by positivity) (by positivity)

/-- One long page of bits, read as a number modulo the count of answers. -/
def onePage (G : Setting) : G.Paging where
  Page := Fin (2 ^ (Nat.clog 2 (Fintype.card (G.Expansion × G.Tail)) + 300))
  count := 1
  read w := (Fintype.equivFin _).symm ⟨(w 0).val % Fintype.card (G.Expansion × G.Tail), Nat.mod_lt _ Fintype.card_pos⟩

theorem onePage_near (G : Setting) : (onePage G).Near (1 / 2 ^ 260) := by
  exact one_near (G.Expansion × G.Tail)

/-- **The premises of `PagedAtSize` and `LaidAtSize` can be met with two moduli,** with a page and streams of bits. -/
theorem paired_met (Z : SeedEngine.Witness.Sizes) :
    let G := SeedEngine.Witness.Paired.G Z
    let X := SeedEngine.Witness.Paired.profile Z
    let Y := onePage G
    let K := bitKeying G
    G.Ok ∧ G.Paired 256 ∧ G.Rings 256 X.used ∧ Y.Near (1 / 2 ^ 260) ∧ K.Reads X (1 / 2 ^ 300) 1 ∧
    ∃ M, X.Ok M ∧ (∀ (α : Type) (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) (N : Counts) (m : ℕ), N.Paged m A →
        Counts.Capped { N with hashes := N.hashes + m } X →
        statDist ((Y.world (realStart X) (engine X)).law A) ((Y.world (idealStart X M) (joint X M)).law A) < 1 / 2 ^ 120 + 1 / 2 ^ 129) ∧
      ∀ (F : K.Fn) (fill : G.Fill) (A : K.Reader Y Prop) (N : Counts) (m p : ℕ), N.Laid p A →
        Counts.Capped { N with hashes := N.hashes + p } X → A.Calls (Y.mark (KCall.mark Call.reads)) m →
        G.perStep * m * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 129 →
        |(laid X {G.plus} F fill ∅ A True).toReal - (idealLaid X {G.plus} F fill M A True).toReal| <
          1 / 2 ^ 120 + 1 / 2 ^ 127 + |termsLaid X {G.plus} F fill ∅ A| := by
  intro G X Y K
  obtain ⟨ok, pr, rings, ⟨M, hM⟩, -⟩ := SeedEngine.Witness.Paired.paired_ok Z
  exact ⟨ok, pr, rings, onePage_near G, (bits_meet G X).1, M, hM, fun α A N m h cap => (pagedAtSize _ ok X M hM 256 (.inr pr) rings Y (onePage_near G) α A N m h cap).1,
    fun F fill A N m p h cap hm hc => laidAtSize _ ok X M hM 256 (.inr pr) rings K _ (bits_meet G X).1 F _
      (mem_singleton_self _) ∅ (empty_subset _) fill Y (onePage_near G) A N m p h cap hm hc⟩

end SeedEngine.Keyed.Witness
