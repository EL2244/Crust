import MoulinHelped.Adaptive.Counted.Witness.Spec
import Cost.Proof.Unpriced
/-! # Replies that no move writes, a control on Laid, and the prices that no result reads -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Common Cost
open Moulin.Engine (nth)

/-- Each written broadcast part has a word and rows that end, ties each row to the row before it, and holds bytes alone in aux. So it has
the periodic rows of the model's honest coordinator only if all drawn bits are 0. If it is tidy, it has rows that are read from a stream of
2^25 bytes, as the relay on bytes reads them, only if all bits of row 0 from place 2^23 on are 0. -/
def Outside : Prop := ∀ (G : Setup) (c : Cast G), (∀ n ≥ c.word.length, c.read.word n = 0) ∧ (∀ g, ∀ n ≥ c.rows.length, c.read.rows g n = false) ∧
  (∀ g n, c.read.rows (g + 1) n = c.read.rows g (c.stride + n)) ∧ (∀ a ∈ c.read.aux, a < 256) ∧
  (∀ g : Fin 40 → Fin 90112 → Bool, (c.read.rows = fun i n => g (.ofNat 40 i) (.ofNat 90112 n)) → ∀ i n, g i n = false) ∧
  ∀ (a : Fin (2 ^ 25) → Fin 256) (d s B : ℕ), c.Tidy B → (c.read.rows = fun g n => (nth a (d + (s * g + n) / 8)).val.testBit (n % 8)) →
    ∀ m ≥ 2 ^ 23, (nth a (d + m / 8)).val.testBit (m % 8) = false
/-- Laid fails for a forger whose whole answer to queries is one draw. -/
def DrawFails : Prop := ∀ (G : Setup) x y E c (A : Adversary G Win) (M : Reduction) j, M.ans = .draw j → ¬ Laid x y E c A M Instance Hash (Bytes × Sig)
/-- The program that a reduction makes of an adversary is the same at all prices. So Follows and Bounds hold with the term for the sampler
read at any prices, once they hold at these. -/
def Unpriced : Prop := ∀ (G : Setup) D S y y', @runs G (library G D S y) = @runs G (library G D S y') ∧ ∀ x c F (A : Adversary G Win) pre,
  Follows x y' (library G D S y') c F A pre S ∧ Bounds x y' (library G D S y') c F A →
  Follows x y' (library G D S y) c F A pre S ∧ Bounds x y' (library G D S y) c F A

theorem outside : Outside := fun G c => by
  have ends (g n) (h : n ≥ c.rows.length) : c.read.rows g n = false := List.getD_eq_default _ _ (h.trans (Nat.le_add_left ..))
  refine ⟨fun n h => List.getD_eq_default _ _ h, ends, fun g n => ?_, fun a h => ?_, fun g e i n => ?_, fun a d s B t e m h => ?_⟩
  · simp only [Cast.read, Nat.mul_succ, Nat.add_assoc]
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact b.2
  · have := ends i (n + 90112 * c.rows.length) (by omega)
    simpa [e, Fin.ofNat, Nat.mod_eq_of_lt n.2, Nat.mod_eq_of_lt i.2] using this
  · have := ends 0 m (t.2.2.2.2.2.2.1.trans h)
    simpa [e] using this
theorem draw_fails : DrawFails := by
  rintro G x y E c A ⟨a, b, d, l⟩ j rfl ⟨φ, Φ, -, -, hp⟩
  obtain ⟨f, hf, e⟩ := hp (Call.h []) (.num 0) rfl
  cases f with
  | draw => exact hf
  | ret a => exact Prog.noConfusion rfl (heq_of_eq rfl) rfl (heq_of_eq e)
  | ask z k => exact Prog.noConfusion rfl (heq_of_eq rfl) rfl (heq_of_eq e)
theorem unpriced : Unpriced := fun G D S y y' => by
  have e : @runs G (library G D S y) = @runs G (library G D S y') := by
    funext A M I' Q' R' α' _ _ _ _ _
    unfold runs
    rw [Unpriced.layer_eq (E := library G D S y) (E' := library G D S y') rfl rfl]
  refine ⟨e, fun x c F A pre h => ?_⟩
  unfold Follows Bounds KeyOnlyBounds Counted.forging Counted.signing at h ⊢
  rwa [e]
end MoulinHelped.Adaptive.Counted.Witness
