import Refine.Yedoma.Statement.Picked
import Refine.Yedoma.Proof.Layout.RepliesShape
/-! # A pool gives its first good lines, and pools share none -/
namespace Refine.Yedoma.Picked
open Classical
open Deal (Lines)
open Pieces (number)
variable {y : Replies} {l : Lines} {top : List Aeneas.Std.Usize} {pool count : ℕ}

theorem get_pos {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
/-- A line with a top other than zero, or none. -/
def Shown (y : Replies) (top : List Aeneas.Std.Usize) (k : ℕ) : Prop := k ≠ noLane → ∃ h ∈ number y top k, h ≠ 0

theorem steps_eq {M : List ℕ} {a z : List ℕ} (ha : a.length ≤ count) (run : M.foldlM (keptStep y l top pool count) a = some z) :
    z = a ++ ((M.map (l.lane pool)).filter fun k => number y top k ≠ some 0).take (count - a.length) ∧
      ∀ k ∈ z, k ∈ a ∨ Shown y top k := by
  induction M generalizing a with
  | nil => cases run; exact ⟨by simp, fun _ h => .inl h⟩
  | cons i M ih =>
    obtain ⟨b, e, r⟩ := Option.bind_eq_some_iff.1 run
    unfold keptStep at e
    split at e
    · next c =>
      obtain ⟨n, en, rfl⟩ := Option.map_eq_some_iff.1 e
      by_cases h0 : n = 0
      · rw [if_pos h0] at r
        subst h0
        obtain ⟨h1, h2⟩ := ih ha r
        exact ⟨by simpa [en] using h1, h2⟩
      · rw [if_neg h0] at r
        obtain ⟨h1, h2⟩ := ih (by simp; omega) r
        refine ⟨?_, fun k hk => ?_⟩
        · rw [h1, List.map_cons, List.filter_cons_of_pos (by simp [en, h0]), show count - a.length = count - (a.length + 1) + 1 by omega]
          simp
        · rcases h2 k hk with m | m
          · rcases List.mem_append.1 m with m | m
            · exact .inl m
            · rw [List.mem_singleton.1 m]; exact .inr fun _ => ⟨n, en, h0⟩
          · exact .inr m
    · cases e
      obtain ⟨h1, h2⟩ := ih ha r
      have : count - a.length = 0 := by omega
      exact ⟨by simpa [this] using h1, h2⟩
theorem kept_eq {out} (e : y.kept l top pool count = some out) :
    out = (y.good l top pool).take count ++ .replicate (count - ((y.good l top pool).take count).length) noLane ∧ ∀ k ∈ out, Shown y top k := by
  obtain ⟨z, run, rfl⟩ := kept_iff.1 e
  obtain ⟨h1, h2⟩ := steps_eq (Nat.zero_le _) run
  refine ⟨by rw [h1]; rfl, fun k hk => ?_⟩
  rcases List.mem_append.1 hk with m | m
  · exact (h2 k m).resolve_left (by simp)
  · exact fun c => (c (List.eq_of_mem_replicate m)).elim
theorem kept_at {out} (e : y.kept l top pool count = some out) {i} (hi : i < count) : out[i]! = (y.good l top pool).getD i noLane := by
  rw [(kept_eq e).1]
  by_cases c : i < (y.good l top pool).length
  · simp [List.getElem?_append_left, hi, c]
  · have : ((y.good l top pool).take count).length ≤ i := by simp; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right this, List.getElem?_replicate, if_pos (by omega)]
    simp [List.getElem?_eq_none (not_lt.1 c)]

/-- Pool r has the line k. -/
def Owns (l : Lines) (k r : ℕ) : Prop := ∃ i < l.pools[r]!.2 * l.each, l.lane r i = k
theorem lane_inj (hs : l.Sized) (ha : l.Apart) {r r' i i' : ℕ} (hr : r < l.pools.length) (hr' : r' < l.pools.length)
    (hi : i < l.pools[r]!.2 * l.each) (hi' : i' < l.pools[r']!.2 * l.each) (e : l.lane r i = l.lane r' i') : r = r' ∧ i = i' := by
  have a2 := hs.2.2 l.pools[r]! (by simp [hr])
  have b2 := hs.2.2 l.pools[r']! (by simp [hr'])
  have a4 := Nat.mod_lt i (Nat.pos_of_mul_pos_right (show 0 < l.pools[r]!.2 * l.each by omega))
  have b4 := Nat.mod_lt i' (Nat.pos_of_mul_pos_right (show 0 < l.pools[r']!.2 * l.each by omega))
  simp only [Lines.lane] at e
  have e1 : l.pools[r]!.1 + i % l.pools[r]!.2 = l.pools[r']!.1 + i' % l.pools[r']!.2 := by
    have := congrArg (· % l.groups) e
    simp only [Nat.add_assoc, Nat.mul_add_mod_self_right] at this
    rwa [Nat.mod_eq_of_lt (b := l.groups) (by omega), Nat.mod_eq_of_lt (b := l.groups) (by omega)] at this
  have e2 : i / l.pools[r]!.2 = i' / l.pools[r']!.2 := Nat.eq_of_mul_eq_mul_right (show 0 < l.groups by omega) (by omega)
  obtain rfl : r = r' := by
    rcases Nat.lt_trichotomy r r' with t | t | t
    · have := ha r' hr' r t; omega
    · exact t
    · have := ha r hr r' t; omega
  exact ⟨rfl, by rw [← Nat.div_add_mod i l.pools[r]!.2, ← Nat.div_add_mod i' l.pools[r]!.2, e2]; omega⟩
theorem kept_count (hs : l.Sized) (ha : l.Apart) (hp : pool < l.pools.length) {out} (e : y.kept l top pool count = some out) {k}
    (hk : k ≠ noLane) : out.count k ≤ if Owns l k pool then 1 else 0 := by
  have sub : ((y.good l top pool).take count).Sublist ((List.range (l.pools[pool]!.2 * l.each)).map (l.lane pool)) :=
    (List.take_sublist ..).trans List.filter_sublist
  rw [(kept_eq e).1, List.count_append, List.count_replicate, if_neg (by simpa using hk.symm), Nat.add_zero]
  refine (sub.count_le k).trans ?_
  split
  · exact List.nodup_iff_count_le_one.1 (List.Nodup.map_on (fun a m b m' e =>
      (lane_inj hs ha hp hp (List.mem_range.1 m) (List.mem_range.1 m') e).2) List.nodup_range) k
  · next c =>
    refine (List.count_eq_zero.2 fun m => c ?_).le
    obtain ⟨i, m, e⟩ := List.mem_map.1 m
    exact ⟨i, List.mem_range.1 m, e⟩

/-! ## Folds -/
variable {α γ : Type} {f : α → γ → Option α}
theorem fold_count (c : α → ℕ) (own : γ → Prop) {L : List γ} {a b : α} (run : L.foldlM f a = some b)
    (hs : ∀ x ∈ L, ∀ a b, f a x = some b → c b ≤ c a + if own x then 1 else 0) : c b ≤ c a + L.countP (own ·) := by
  induction L generalizing a with
  | nil => cases run; simp
  | cons x L ih =>
    obtain ⟨d, e, r⟩ := Option.bind_eq_some_iff.1 run
    have := ih r fun z m => hs z (by simp [m])
    have := hs x (by simp) _ _ e
    rw [List.countP_cons]
    split at this <;> simp [*] <;> omega
theorem owners_le (hs : l.Sized) (ha : l.Apart) {L : List γ} (g : γ → ℕ) (hn : (L.map g).Nodup) (hg : ∀ x ∈ L, g x < l.pools.length) (k : ℕ) :
    L.countP (fun x => Owns l k (g x)) ≤ 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.countP_cons]
    split
    · next c =>
      have : L.countP (fun x => Owns l k (g x)) = 0 := List.countP_eq_zero.2 fun z m c' => by
        obtain ⟨i, hi, e⟩ := of_decide_eq_true c
        obtain ⟨j, hj, e'⟩ := of_decide_eq_true c'
        exact hn.1 ((lane_inj hs ha (hg x (by simp)) (hg z (by simp [m])) hi hj (e.trans e'.symm)).1 ▸ List.mem_map_of_mem m)
      omega
    · exact ih hn.2 fun z m => hg z (by simp [m])
theorem fold_split {L : List γ} {a b : α} (run : L.foldlM f a = some b) {i : ℕ} (hi : i < L.length) :
    ∃ c d, (L.take i).foldlM f a = some c ∧ f c L[i] = some d ∧ (L.drop (i + 1)).foldlM f d = some b := by
  rw [← List.take_append_drop i L, List.drop_eq_getElem_cons hi, List.foldlM_append] at run
  obtain ⟨c, e, r⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨d, e', r'⟩ := Option.bind_eq_some_iff.1 r
  exact ⟨c, d, e, e', r'⟩
theorem count_modify {β : Type} (c : β → ℕ) {L : List β} {g n : ℕ} {t : β → β} (h : ∀ x, c (t x) ≤ c x + n) :
    ((L.modify g t).map c).sum ≤ (L.map c).sum + n := by
  induction L generalizing g with
  | nil => simp
  | cons x L ih =>
    cases g with
    | zero => have := h x; simp; omega
    | succ g => have := ih (g := g); simp; omega
theorem fresh_of {x : List ℕ} (h1 : ∀ k, k ≠ noLane → x.count k ≤ 1) (h2 : ∀ k ∈ x, Shown y top k) : y.Fresh top x := by
  refine ⟨List.nodup_iff_count_le_one.2 fun k => ?_, h2⟩
  by_cases c : k = noLane
  · exact (List.count_eq_zero.2 fun m => by simpa [c] using (List.mem_filter.1 m).2).le.trans zero_le_one
  · exact (List.filter_sublist.count_le k).trans (h1 k c)

end Refine.Yedoma.Picked
