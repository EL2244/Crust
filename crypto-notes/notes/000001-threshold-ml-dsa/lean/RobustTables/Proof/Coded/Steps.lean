import RobustTables.Proof.Coded.Tests
import RobustTables.Proof.Coded.StepsRing

/-! # Accounts on finite data: the steps on lists -/
noncomputable section
namespace RobustTables
namespace Coded
open Finset Function Common RobustTools Classical
variable {G : Checks} {W : G.Rg → Type} (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G W) (t : Talk G) (c : G.Rg)

theorem blocks_read : (S.read pt c).blocks = (S c).blocks := rfl
theorem prod_drop {l : List ℕ} {n : ℕ} (h : n < l.length) : (l.drop n).prod = l.getD n 0 * (l.drop (n + 1)).prod := by
  rw [List.drop_eq_getElem_cons h, List.prod_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem folded_agrees (h : G.Held c) : ∀ n ≤ (S c).blocks.length,
    Agree ((S c).blocks.drop n).prod (Checks.folded (S.read pt) t.read c h n) (folded S t c (pt c h.1, h.2) n)
  | 0, _ => by
    have a := (S c).start_agrees (pt c) (Checks.omega t.read c) (((S c).read (pt c)).wires h fun i => (said t c 0).getD i 0) (h.2 .last) ((S c).blocks.drop 0).prod
    rw [Sheet.wires_read] at a
    rw [Checks.folded, folded, said_read, ← funext (omega_read t c)]
    exact a
  | n + 1, hn => by
    have a := folded_agrees h n (by omega)
    rw [prod_drop (by omega)] at a
    rw [Checks.folded, folded, said_read, coin_read]
    exact a.next _ _ _
theorem last_agrees (h : G.Held c) :
    Agree 1 (Checks.folded (S.read pt) t.read c h (S c).blocks.length) (folded S t c (pt c h.1, h.2) (S c).blocks.length) := by
  simpa using folded_agrees pt S t c h _ le_rfl
theorem delta_read (h : G.Held c) : Checks.delta (S.read pt) t.read c h = delta S t c (pt c h.1, h.2) := by
  obtain ⟨a, b, d⟩ := last_agrees pt S t c h
  have e : (S.read pt c).Plain ↔ (S c).count = 0 := (S c).plain_iff (pt c)
  simp only [Checks.delta, delta, e, blocks_read, a 0 one_pos, b 0 one_pos, d, said_read, coin_read, depth_read]
/-- A part has the given values at the places in use, and zero elsewhere. -/
theorem getD_laid (n m : ℕ) (g : ℕ → G.K c) : (laid S c n g).getD m 0 = if Checks.Used (S.read pt) c n m then g m else 0 := by
  have e : (S.read pt c).Plain ↔ (S c).count = 0 := (S c).plain_iff (pt c)
  have e' : (S.read pt c).inner.length = (S c).inner.length := List.length_map _
  simp only [laid, getD_trim, Checks.Used, depth_read, blocks_read, e, e']
  by_cases h₀ : n = 0
  · simp only [h₀, if_true]
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, h]
    · exact getD_of_le (by simpa using h)
  by_cases h₁ : n ≤ depth S
  · simp only [h₀, h₁, if_true, if_false]
    generalize (S c).blocks.getD (n - 1) 0 = b
    rcases m with _ | m
    · simp
    · rw [List.getD_cons_succ]
      split_ifs with h
      · have : m < 2 * b - 2 := by omega
        simp [List.getD_eq_getElem?_getD, this, add_comm]
      · exact getD_of_le (by simp only [List.length_map, List.length_range']; omega)
  · simp only [h₀, h₁, if_false]
    by_cases h₂ : (S c).count = 0
    · simp [h₂]
    · rcases m with _ | m <;> simp [h₂]
theorem part_read (h : G.Hand) : Checks.part (S.read pt) t.read h = (part S t fun c => (pt c (h c).1, (h c).2)).read := by
  funext c m
  simp only [Checks.part, Part.read, part, getD_laid pt, length_read, depth_read, blocks_read]
  split_ifs with u h₀ h₁
  · congr 1
    simp only [Sheets.read, Sheet.read, List.getElem?_map]
    cases (S c).inner[m]? with
    | none => rfl
    | some q => exact q.eval_read (pt c) _
  · have hn : t.length - 1 < (S c).blocks.length := by
      by_contra k
      simp only [Checks.Used, h₀, depth_read, h₁, if_true, if_false, blocks_read] at u
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 k)] at u
      simp at u
    have a := folded_agrees pt S t c (h c) _ hn.le
    rw [prod_drop hn, show t.length - 1 + 1 = t.length by omega] at a
    rw [a.part]
  · exact (last_agrees pt S t c (h c)).1 0 one_pos
  · rfl
theorem length_folded (h : Held G W c) : ∀ n, (folded S t c h n).X.length ≤ (S c).count + 1 ∧ (folded S t c h n).Y.length ≤ (S c).count
  | 0 => ⟨((S c).length_start ..).1.le, ((S c).length_start ..).2.le⟩
  | n + 1 => by
    have a := length_folded h n
    simp only [folded, Lists.next, length_fold]
    omega
end Coded
open Coded

theorem codedSteps : CodedSteps := fun _ _ pt S t h =>
  ⟨fun c => delta_read pt S t c (h c), part_read pt S t h, fun c => length_folded S t c _⟩

end RobustTables
