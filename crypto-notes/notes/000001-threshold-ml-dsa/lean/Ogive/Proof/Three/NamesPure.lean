import Ogive.Proof.Three.BaseReads
import Ogive.Proof.Tables
/-! # True values o, true pieces and true bits on a fixed table -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α γ : Type}

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
/-- In case I the one hidden group is the one that u lacks. -/
theorem hidden_of_seat {S : Seats Γ} (h : Seated .three S) {p : Fin 3} (hp : S p = Γ.u) (g : Fin 3) : Hidden S g ↔ g = p + 1 := by
  have inj : Injective S := StrictMono.injective h
  rw [hidden_iff, ← hp, inj.ne_iff, inj.ne_iff]; clear hp; revert p g; decide
theorem last_of_seat {S : Seats Γ} (h : Seated .three S) {p : Fin 3} (hp : S p = Γ.u) : last S = p + 1 := by
  simp only [last, hidden_of_seat h hp]; clear hp; revert p; decide
theorem seat_p {β : Books Γ} {i pid P} (h : β.seat i pid = some P) : ∃ P₀, β.pools pid = some P₀ ∧ P = { P₀ with p := P.p } ∧ ((∃ p, P₀.S p = i) → P.S P.p = i) := by
  simp only [Books.seat, Option.map_eq_some_iff] at h
  obtain ⟨P₀, h₀, rfl⟩ := h
  exact ⟨P₀, h₀, rfl, fun e => by simp only [dif_pos e]; exact e.choose_spec⟩
/-- Two honest places. -/
theorem other_honest {S : Seats Γ} (h : Seated .three S) (p : Fin 3) : ∃ q, q ≠ p ∧ S q ≠ Γ.u := by
  have inj : Injective S := StrictMono.injective h
  have ne : ∀ p : Fin 3, p + 2 ≠ p ∧ p + 1 ≠ p + 2 ∧ p + 1 ≠ p := by decide
  by_cases e : S (p + 1) = Γ.u
  · exact ⟨p + 2, (ne p).1, fun e' => absurd (inj (e.trans e'.symm)) (ne p).2.1⟩
  · exact ⟨p + 1, (ne p).2.2, e⟩

/-! ## The first bit -/
theorem firstBit_none {s : ℕ} {b : Fin 64 → ZMod 2} : firstBit s b = none ↔ ∀ m : Fin 64, m.val < s → b m = 0 := by
  simp only [firstBit, List.findIdx?_eq_none_iff, List.mem_finRange, true_imp_iff, decide_eq_false_iff_not, not_and]
  exact forall_congr' fun m => imp_congr_right fun _ => by rcases bit_cases (b m) with h | h <;> simp [h]
theorem firstBit_some {s k : ℕ} {b : Fin 64 → ZMod 2} :
    firstBit s b = some k ↔ ∃ h : k < 64, k < s ∧ b ⟨k, h⟩ = 1 ∧ ∀ m : Fin 64, m.val < k → b m = 0 := by
  simp only [firstBit, List.findIdx?_eq_some_iff_getElem, List.length_finRange, List.getElem_finRange, decide_eq_true_eq, not_and]
  refine exists_congr fun h => ⟨fun ⟨⟨a, c⟩, d⟩ => ⟨a, c, fun m hm => ?_⟩, fun ⟨a, c, d⟩ => ⟨⟨a, c⟩, fun j hj _ => ?_⟩⟩
  · exact (bit_cases _).resolve_right (d m hm (lt_trans hm a))
  · exact fun o => absurd ((d ⟨j, lt_trans hj h⟩ hj).symm.trans o) (by decide)
theorem firstBit_congr {s : ℕ} {b b' : Fin 64 → ZMod 2} (h : ∀ m : Fin 64, m.val < s → b m = b' m) : firstBit s b = firstBit s b' := by
  unfold firstBit; congr 1; funext m
  by_cases hm : m.val < s <;> simp [hm, h m]
/-- The claimed bits are the true ones on the first n places. -/
def Truthful (b : Fin 64 → ZMod 2) (claimed : Word) (n : ℕ) : Prop := claimed = below n b
theorem truthful_zero {s : ℕ} {b : Fin 64 → ZMod 2} : Truthful b 0 s ↔ firstBit s b = none := by
  rw [firstBit_none, Truthful, funext_iff]
  exact forall_congr' fun m => by by_cases h : m.val < s <;> simp [below, h, eq_comm]
theorem truthful_claimed {s n : ℕ} {b : Fin 64 → ZMod 2} (h1 : 1 ≤ n) (hs : n ≤ s) (h64 : s ≤ 64) :
    Truthful b (claimed n) n ↔ firstBit s b = some (n - 1) := by
  rw [firstBit_some, Truthful, funext_iff]
  constructor
  · intro h
    refine ⟨by omega, by omega, ?_, fun m hm => ?_⟩
    · have := h ⟨n - 1, by omega⟩
      simp only [claimed, below] at this; rw [if_pos (by omega), if_pos (by omega)] at this; exact this.symm
    · have := h m
      simp only [claimed, below] at this; rw [if_neg (by omega), if_pos (by omega)] at this; exact this.symm
  · rintro ⟨h, -, one, zero⟩ m
    simp only [claimed, below]
    by_cases e : m.val + 1 = n
    · rw [if_pos e, if_pos (by omega), ← one]; congr 1; ext; simp; omega
    · rw [if_neg e]; split_ifs with c
      · exact (zero m (by omega)).symm
      · rfl

/-! ## True values -/
variable (G : (z : Ora .three Γ) → z.Ans)
theorem eval_staged [Zero α] (l : List γ) (x : Fin 64 → γ → Three.Code Γ α) (k : Fin 64) :
    Hop.eval G (staged l x) k = l[k.val]?.elim 0 fun y => Hop.eval G (x k y) := by
  simp only [staged, eval_each]; cases l[k.val]? <;> rfl
theorem eval_own [Zero α] (p : Fin 3) (x : Fin 3 → Three.Code Γ α) : Hop.eval G (own p x) = fun g => if g = p + 1 then 0 else Hop.eval G (x g) := by
  funext g; simp only [own, eval_each]; split_ifs <;> rfl
variable (A : Mat) (P : Pool Γ) (pid : Hash) (r : Γ.Party → Pair) (x₀ : Option Pair) (kit : ℕ) (places : List (ℕ × Attempt × Pick))
def trueO (g : Fin 3) : Counts Γ := Hop.eval G (realO A P pid r x₀ kit places g)
def trueB (g : Fin 3) : Fin 64 → Γ.ρ.Circle → ZMod 2 := Hop.eval G (staged places fun m _ => piece pid P.S P.more.named (kit + m) g)
/-- The value v of a place, and its bit. -/
def spot (o : Fin 3 → Counts Γ) (m : Fin 64) : Γ.ρ.Circle := ∑ g, o g m + Γ.ρ.lo
def trueBit (m : Fin 64) : ZMod 2 := ∑ g, trueB G P pid kit places g m (spot (trueO G A P pid r x₀ kit places) m)
def truePc (n : ℕ) (g : Fin 3) : Word := below n fun m => trueB G P pid kit places g m (spot (trueO G A P pid r x₀ kit places) m)
/-- What the place p holds of the true values. -/
def ownOf (p : Fin 3) (o : Fin 3 → Counts Γ) : Fin 3 → Counts Γ := fun g => if g = p + 1 then 0 else o g
theorem trueO_below (g : Fin 3) : trueO G A P pid r x₀ kit places g = below places.length (trueO G A P pid r x₀ kit places g) := by
  funext m; simp only [below]; split_ifs with h
  · rfl
  · simp only [trueO, realO, eval_staged, List.getElem?_eq_none (not_lt.1 h), Option.elim]
theorem pieces_sum (S : Seats Γ) (x : Named Γ) (n : ℕ) (v : Γ.ρ.Circle) : ∑ g, Hop.eval G (piece pid S x n g) v =
    Γ.ρ.verdict (G (.inr (.inr (.number pid n)))) (∑ g, Hop.eval G (mask pid S x n g)) v := by
  rw [← three_sum _ (last S)]
  have h1 : last S + 2 ≠ last S := by generalize last S = a; revert a; decide
  have h2 : last S + 1 ≠ last S := by generalize last S = a; revert a; decide
  simp only [piece, if_neg h1, if_neg h2, if_true, eval_bind, eval_F, eval_each, eval_pure]
  linear_combination (Hop.eval G (loose pid S x n (last S + 1)) v + Hop.eval G (loose pid S x n (last S + 2)) v) * two
/-- The true bit is the verdict of the kit at the total count. -/
theorem trueBit_eq {m : Fin 64} {y} (h : places[m.val]? = some y) : trueBit G A P pid r x₀ kit places m =
    Γ.ρ.verdict (G (.inr (.inr (.number pid (kit + m))))) 0 ((∑ g, Hop.eval G (count A (allOf r x₀) P.S y.2.1 y.2.2.c g) : ℤ) + Γ.ρ.lo) := by
  simp only [trueBit, trueB, eval_staged, h, Option.elim, pieces_sum, spot, trueO, realO, eval_bind, eval_pure, sum_add_distrib, Row.verdict]
  congr 3; push_cast; abel
end Ogive.Three.Proof.Naming
