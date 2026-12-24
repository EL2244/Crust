import Graupel.Proof.WeightsFresh
open Common.Hop Common.ReprogramMany
noncomputable section
namespace Graupel.Proof.Weights
open Classical Function Common
open Common (Game)
open Common.Hop (Caller Seen)
open Graupel.Reshare.Range (chance)
open scoped ENNReal

theorem exists_top (Y : Type) [Fintype Y] [Nonempty Y] (ε : ℝ≥0∞) : ∃ R : Set Y, Reshare.Range.chance (unif Y) (· ∈ R) ≤ ε ∧
    ∀ A : Set Y, Reshare.Range.chance (unif Y) (· ∈ A) ≤ ε → ∃ φ : Equiv.Perm Y, ∀ y, φ y ∈ A → y ∈ R := by
  obtain ⟨R, hR, top⟩ := Finset.exists_max_image (Finset.univ.filter fun F : Finset Y => Reshare.Range.chance (unif Y) (· ∈ F) ≤ ε)
    Finset.card ⟨∅, by simp [Reshare.Range.chance]⟩
  refine ⟨R, by simpa using hR, fun A hA => ?_⟩
  obtain ⟨A', sub, card⟩ := Finset.exists_subset_card_eq (top A.toFinset (by simpa using hA))
  have e : {y // y ∈ A'} ≃ {y // y ∈ A} := Fintype.equivOfCardEq (by simp [card])
  exact ⟨e.extendSubtype, fun y h => by_contra fun n => e.extendSubtype_not_mem y (fun m => n (sub m)) h⟩
variable (S : Setup)
def top : Set S.Value := (exists_top S.Value (.ofReal S.eps)).choose
variable {S}
def turn (A : Set S.Value) : Equiv.Perm S.Value := if h : ∃ φ : Equiv.Perm S.Value, ∀ y, φ y ∈ A → y ∈ top S then h.choose else 1
theorem turn_mem {A : Set S.Value} (h : Reshare.Range.chance (unif S.Value) (· ∈ A) ≤ .ofReal S.eps) {y} (m : turn A y ∈ A) : y ∈ top S := by
  have e : ∃ φ : Equiv.Perm S.Value, ∀ y, φ y ∈ A → y ∈ top S := (exists_top S.Value (.ofReal S.eps)).choose_spec.2 A h
  rw [turn, dif_pos e] at m
  exact e.choose_spec y m

variable (S)
abbrev Rank := S.O ⊕ ℕ × Cell
abbrev Rank.Ans : Rank S → Type := Two S.VO fun _ => S.Value
def Rank.law : (z : Rank S) → PMF (z.Ans S) := laws S.νO fun _ => unif S.Value
def Rank.watch : Rank S → Bool | .inl _ => false | .inr _ => true
def Rank.rare : (z : Rank S) → Set (z.Ans S) | .inl _ => ∅ | .inr _ => top S
variable {S}
def renumber (s : State S) (n : Cell → ℕ) (d : Dig) (i : ℕ) (u : Dig) : Cell → ℕ :=
  fun x => if Holds d i u x then s.used.length + 1 else n x
def ranked : (c : Call S) → State S × (Cell → ℕ) → Prog (Rank S) (Rank.Ans S) (c.Reply × State S × (Cell → ℕ))
  | .ora (.inl z), s => .ask (.inl z) fun v => .ret (v, s)
  | .ora (.inr x), s => .ask (.inr (s.2 x, x)) fun r => .ret (turn (s.1.bad x) r, s)
  | .moment d i bad, s => if s.1.Opens d bad then
      .draw (unif Dig) fun u => .ret (some u, s.1.after d i bad u, renumber s.1 s.2 d i u) else .ret (none, s)
  | .test x, s => .ask (.inr (s.2 x, x)) fun r => .ret (turn (s.1.bad x) r, s.1.tested x (turn (s.1.bad x) r), s.2)
def logged : Prog (Call S) (Call.Reply S) Bool → State S → (Cell → ℕ) → Seen (Rank.Ans S) → Prog (Rank S) (Rank.Ans S) Bool
  | .ret _, _, _, l => .ret (decide (∃ a ∈ l, a.2 ∈ Rank.rare S a.1))
  | .draw q k, s, n, l => .draw q fun b => logged (k b) s n l
  | .ask (.ora (.inl z)) k, s, n, l => .ask (.inl z) fun v => logged (k v) s n l
  | .ask (.ora (.inr x)) k, s, n, l => .ask (.inr (n x, x)) fun r => logged (k (turn (s.bad x) r)) s n l
  | .ask (.moment d i bad) k, s, n, l => if s.Opens d bad then
      .draw (unif Dig) fun u => logged (k (some u)) (s.after d i bad u) (renumber s n d i u) l else logged (k none) s n l
  | .ask (.test x) k, s, n, l => .ask (.inr (n x, x)) fun r =>
      logged (k (turn (s.bad x) r)) (s.tested x (turn (s.bad x) r)) n (⟨.inr (n x, x), r⟩ :: l)
structure Tied (m : ℕ) (bad : Sets S) (n : Cell → ℕ) (T : Tab S.VO) (G : Cell → Option S.Value) (U : Tab (Rank.Ans S)) : Prop where
  other : ∀ z, U (.inl z) = T z
  cell : ∀ x, G x = Option.map (turn (bad x)) (U (.inr (n x, x)))
  old : ∀ x, n x ≤ m
  new : ∀ k x, m < k → U (.inr (k, x)) = none
def Sound (s : State S) : Prop := (∀ x, x.1 ∉ s.used → s.bad x = ∅) ∧ Rare S s.bad
theorem Sound.after {s : State S} (h : Sound s) {d bad} (o : s.Opens d bad) (i u) : Sound (s.after d i bad u) := by
  refine ⟨fun x n => ?_, fun x => ?_⟩ <;> simp only [State.after]
  · have : x.1 ≠ d ∧ x.1 ∉ s.used := by simpa [State.after] using n
    rw [if_neg fun k : Holds d i u x => this.1 k.1, h.1 x this.2]
  · split_ifs with k
    · rw [h.1 x (k.1 ▸ o.1), Set.empty_union]; exact o.2.2 x
    · exact h.2 x
theorem Tied.after {s : State S} {n T G U} (h : Tied s.used.length s.bad n T G U) (d i bad u) :
    Tied (s.used.length + 1) (s.after d i bad u).bad (renumber s n d i u) T (Rule.forget (cells d i u) G) U := by
  refine ⟨h.other, fun x => ?_, fun x => ?_, fun k x l => h.new k x (by omega)⟩ <;> by_cases c : Holds d i u x
  · rw [h.new _ x (by simp [renumber, c])]; simp [Rule.forget, mem_cells, c]
  · have e : renumber s n d i u x = n x := if_neg c
    rw [e]; simpa [State.after, Rule.forget, mem_cells, c] using h.cell x
  · simp [renumber, c]
  · simpa [renumber, c] using (h.old x).trans (Nat.le_succ _)
theorem tied_ask {m bad n} {T : Tab S.VO} {G U} (h : Tied m bad n T G U) (x : Cell)
    {K : S.Value → Player Cell Dig S.Value Bool} {K' : S.Value → Prog (Rank S) (Rank.Ans S) Bool}
    (e : ∀ r G U, Tied m bad n T G U → ReprogramMany.law true (K (turn (bad x) r)) G true ≤ lazy (Rank.law S) (K' r) U true) :
    ReprogramMany.law true (.ask (.ask x) K) G true ≤ lazy (Rank.law S) (.ask (.inr (n x, x)) K') U true := by
  cases k : U (.inr (n x, x)) with
  | some r => rw [Rule.law_some true K ((h.cell x).trans (by rw [k]; rfl)), lazy_ask_some (V := Rank.Ans S) _ k]; exact e r G U h
  | none =>
    rw [Rule.law_none true K ((h.cell x).trans (by rw [k]; rfl)), lazy_ask_none (V := Rank.Ans S) _ k,
      ← Reprogram.unif_equiv (turn (bad x)), bind_true, bind_true]
    refine avg_le_avg fun r _ => e r _ _ ⟨fun z => ?_, fun w => ?_, h.old, fun j w l => ?_⟩
    · rw [put_other _ (by simp)]; exact h.other z
    · by_cases c : w = x
      · subst c; rw [put_same U]; exact put_same (V := fun _ => S.Value) ..
      · rw [put_other U (by simp [c]), ← h.cell w]; exact put_other (V := fun _ => S.Value) _ c _
    · rw [put_other _ (by have := h.old x; simp; omega)]; exact h.new j w l
theorem law_set (p : Prog (Call S) (Call.Reply S) Bool) (s : State S) (n l T G U) (ok : Sound s)
    (h : Tied s.used.length s.bad n T G U) (won : s.won → ∃ a ∈ l, a.2 ∈ Rank.rare S a.1) :
    ReprogramMany.law true (player p s T) G true ≤ lazy (Rank.law S) (logged p s n l) U true := by
  induction p generalizing s n l T G U with
  | ret b =>
    show PMF.pure (b && s.won) true ≤ PMF.pure (decide _) true
    cases e : s.won
    · simp
    · rw [decide_eq_true (won e)]; exact (PMF.coe_le_one ..).trans (by simp)
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b s n l T G U ok h won).trans_eq (bind_true ..).symm)
  | ask c k ih =>
    rcases c with (z | x) | ⟨d, i, bad⟩ | x
    · rw [logged]
      cases e : T z with
      | some v => rw [player_some k s e, lazy_ask_some (V := Rank.Ans S) _ ((h.other z).trans e)]; exact ih v s n l T G U ok h won
      | none =>
        rw [player_none k s e, lazy_ask_none (V := Rank.Ans S) _ ((h.other z).trans e), bind_true]
        refine (bind_true ..).trans_le (avg_le_avg fun v _ => ih v s n l _ G _ ok ⟨fun w => ?_, fun w => ?_, h.old, fun j w c => ?_⟩ won)
        · by_cases c : w = z
          · subst c; rw [put_same U, put_same T]
          · rw [put_other _ (by simpa using c), put_other _ c]; exact h.other w
        · rw [put_other _ (by simp)]; exact h.cell w
        · rw [put_other _ (by simp)]; exact h.new j w c
    · exact tied_ask h x fun r G U t => ih _ s n l T G U ok t won
    · rw [player, logged]; split_ifs with o
      · rw [Rule.law_set, named, PMF.bind_map, bind_true]
        exact (avg_le_avg fun u _ => ih _ _ _ l T _ U (ok.after o i u) (h.after d i bad u) won).trans_eq (bind_true ..).symm
      · exact ih _ s n l T G U ok h won
    · refine tied_ask h x fun r G U t => ih _ _ n _ T G U ok t fun w => ?_
      rcases Bool.or_eq_true_iff.1 w with w | w
      · obtain ⟨a, m, e⟩ := won w; exact ⟨a, List.mem_cons_of_mem _ m, e⟩
      · exact ⟨_, List.mem_cons_self, turn_mem (ok.2 x) (of_decide_eq_true w)⟩
end Graupel.Proof.Weights
