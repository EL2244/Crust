import Refine.NunatakCores.Proof.Circuit.Graded
import Refine.NunatakCores.Proof.Layout.Wide
/-! # A chain has four levels of additions at most -/
noncomputable section
namespace Refine.Serac.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.NunatakCores Refine.NunatakCores.Proof Classical
variable {C B P : Type}

/-- The level of word j: 0 for a summand, and one more than the words that an inner addition names. -/
def levelOf (a : Adds) (j : ℕ) : ℕ := (a.inner.foldl (fun l x => l ++ [(x.map fun t => l[t.natAbs]!).foldr max 0 + 1]) (List.replicate a.D 0))[j]!
def Levelled (a : Adds) : Prop := levelOf a 0 = 0 ∧ (∀ j < a.D + a.inner.length, levelOf a j ≤ 3) ∧
  ∀ i < a.inner.length, ∀ x ∈ a.inner[i]!, levelOf a x.natAbs < levelOf a (a.D + i)
theorem levelled {p} (h : Cores p) : Levelled (chain p) := h.onChain (P := fun _ _ c => Levelled c) (by unfold Levelled; decide) (by unfold Levelled; decide)
theorem mapM_same {α β : Type} {f g : α → Script C β} {l : List α} (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, h a (by simp), ih fun b m => h b (by simp [m])]

variable {G : circuit.Gates C B P} {St Ext Has Pub M cap} (S : Graded G St Ext Has Pub M cap) {c : C} {n t : ℕ}
include S
theorem lines_levelled (a : Adds) (words : List (List B)) (more : List (List (List B))) (d : ℕ) (h : St c n)
    (hn : n + 6 * ((NunatakCores.weight a.inner + NunatakCores.weight a.lines) * d + (more.map NunatakCores.weight).sum) * (M + 1) < 2 ^ 31) (h2 : 2 ≤ d)
    (ha : NamesEarlier a words.length) (lv : Levelled a) (hD : words.length = a.D) (ht : t + 4 * d ≤ cap) (h0 : words ≠ [])
    (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Has t c w) (hl : more.length = a.lines.length) (hm : ∀ m ∈ more, m.length ≤ d ∧ ∀ l ∈ m, ∀ w ∈ l, Has t c w) :
    Gate.lines G a words more c ⦃ out c' => St c' (n + 6 * ((NunatakCores.weight a.inner + NunatakCores.weight a.lines) * d +
      (more.map NunatakCores.weight).sum) * (M + 1)) ∧ Ext c c' ∧ out.length = a.lines.length ∧ ∀ l ∈ out, l.length = d ∧ ∀ w ∈ l, Has (t + 4 * d) c' w ⦄ := by
  have mono : ∀ {x y : ℕ}, x ≤ y → 6 * x * (M + 1) ≤ 6 * y * (M + 1) := fun h => Nat.mul_le_mul_right _ (by omega)
  have add : ∀ x y : ℕ, 6 * (x + y) * (M + 1) = 6 * x * (M + 1) + 6 * y * (M + 1) := fun _ _ => by ring
  have w0 := List.length_pos_iff.2 h0
  rw [show Gate.lines G a words more = a.inner.foldlM (init := words) (fun words a => do pure (words ++ [← Gate.add G (← Gate.columns G words a)])) >>=
    fun ws => Gate.lines G ⟨a.D, [], a.lines⟩ ws more by simp [Gate.lines]]
  refine seq (foldlM_spec a.inner _ (fun pre ws c' => St c' (n + 6 * (NunatakCores.weight pre * d) * (M + 1)) ∧ Ext c c' ∧ ws.length = a.D + pre.length ∧
    ∀ j (h : j < ws.length), ws[j].length = d ∧ ∀ w ∈ ws[j], Has (t + levelOf a j * d) c' w) words c ⟨S.mono h (by omega), S.refl _, hD,
      fun j m => ⟨(hw _ (List.getElem_mem m)).1, fun w x => S.up (Nat.le_add_right ..) ((hw _ (List.getElem_mem m)).2 w x)⟩⟩ ?_) ?_
  · rintro pre x post ws c1 e ⟨s1, x1, e1, g1⟩
    have lt : pre.length < a.inner.length := by simp [e]
    have hx := ha.1 pre.length lt
    have up := lv.2.2 _ lt
    have ex : a.inner[pre.length] = x := by simp [e]
    rw [getElem!_pos a.inner _ lt, ex, ← e1] at up
    rw [ex, hD, ← e1] at hx
    have ew : NunatakCores.weight (pre ++ [x]) * d = NunatakCores.weight pre * d + (x.length * d + NunatakCores.weight ([] : List (List B))) := by
      simp [NunatakCores.weight]; ring
    have le : NunatakCores.weight (pre ++ [x]) * d ≤ (NunatakCores.weight a.inner + NunatakCores.weight a.lines) * d + (more.map NunatakCores.weight).sum :=
      (Nat.mul_le_mul_right _ (by rw [e]; simp [NunatakCores.weight]; omega)).trans (Nat.le_add_right ..)
    have := mono le
    rw [ew, add] at this
    have top := lv.2.1 ws.length (by omega)
    obtain ⟨L, eL⟩ : ∃ L, levelOf a ws.length = L + 1 := by
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hx.1
      exact ⟨levelOf a ws.length - 1, by have := up y hy; omega⟩
    have z : 0 < ws.length := by omega
    let ws' := ws.mapIdx fun j l => if levelOf a j ≤ L then l else ws[0]
    have same : ∀ j, levelOf a j ≤ L → (item ws j : Script C _) = item ws' j := fun j k => by
      funext c; simp only [item, ws', List.getElem?_mapIdx, if_pos k]; cases ws[j]? <;> rfl
    have big : (L + 1) * d ≤ 3 * d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at big
    have key := line_graded S (t := t + L * d) ws' x [] d s1 (by omega) h2 (by omega) (List.ne_nil_of_length_pos (by simpa [ws'] using z)) (fun l m => ?_)
      (by simpa [ws'] using hx) (by simp) (pure ()) (fun _ => []) fun _ => .ret ⟨rfl, rfl⟩
    · simp only [pure_bind, List.length_nil, Nat.sub_zero, List.take_length, List.zipWith_nil_right, List.append_nil] at key
      rw [← bind_assoc, show Gate.columns G ws x = Gate.columns G ws' x by
        unfold Gate.columns
        rw [same 0 (by rw [lv.1]; omega)]
        exact bind_congr fun _ => mapM_same fun _ _ => mapM_same fun y m => by rw [same _ (by have := up y m; omega)]]
      refine seq key ?_
      rintro out c2 ⟨s2, x2, e2, g2⟩
      refine .ret ⟨by rw [ew, add]; exact S.mono s2 (by omega), S.trans x1 x2, by simp [e1, Nat.add_assoc], fun j m => ?_⟩
      by_cases q : j < ws.length
      · rw [List.getElem_append_left q]; exact ⟨(g1 j q).1, fun w k => S.has x2 ((g1 j q).2 w k)⟩
      · obtain rfl : j = ws.length := by simp at m; omega
        rw [List.getElem_concat_length rfl, eL, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact ⟨e2, g2⟩
    · obtain ⟨j, q, rfl⟩ := List.getElem_of_mem m
      simp only [ws', List.getElem_mapIdx]
      split
      · exact ⟨(g1 ..).1, fun w k => S.up (Nat.add_le_add_left (Nat.mul_le_mul_right _ ‹_›) _) ((g1 ..).2 w k)⟩
      · exact ⟨(g1 0 z).1, fun w k => S.up (by rw [lv.1]; omega) ((g1 0 z).2 w k)⟩
  rintro ws c1 ⟨s1, x1, e1, g1⟩
  have sp : (NunatakCores.weight a.inner + NunatakCores.weight a.lines) * d + (more.map NunatakCores.weight).sum = NunatakCores.weight a.inner * d +
    ((NunatakCores.weight ([] : List (List ℤ)) + NunatakCores.weight a.lines) * d + (more.map NunatakCores.weight).sum) := by simp [NunatakCores.weight]; ring
  rw [sp, add, ← Nat.add_assoc] at hn ⊢
  refine weaken (lines_graded S (t := t + 3 * d) ⟨a.D, [], a.lines⟩ ws more d s1 hn h2 ⟨by simp, fun l m => by simpa [e1, hD] using ha.2 l m⟩ (by simp; omega)
    (List.ne_nil_of_length_pos (by omega)) (fun l m => ?_) hl fun m k => ⟨(hm m k).1, fun l u w v => S.up (by omega) (S.has x1 ((hm m k).2 l u w v))⟩)
    fun _ _ u => ⟨u.1, S.trans x1 u.2.1, u.2.2.1, fun l m => ⟨(u.2.2.2 l m).1, fun w k => S.up (by simp; omega) ((u.2.2.2 l m).2 w k)⟩⟩
  obtain ⟨j, q, rfl⟩ := List.getElem_of_mem m
  exact ⟨(g1 j q).1, fun w k => S.up (Nat.add_le_add_left (Nat.mul_le_mul_right _ (lv.2.1 j (e1 ▸ q))) _) ((g1 j q).2 w k)⟩

end Refine.Serac.Proof.Pass
