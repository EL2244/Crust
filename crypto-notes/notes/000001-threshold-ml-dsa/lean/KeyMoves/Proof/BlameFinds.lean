import KeyMoves.Proof.BlameRules

/-! # What the replay finds -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem first_found {α : Type} {P : α → Prop} {S : Prop} {a b c d : List α} {f : List α → Bool} (hf : ∀ x, f x = true ↔ x ≠ []) (ha : ∀ x ∈ a, P x)
    (h : a = [] → (∀ x ∈ b, P x) ∧ (∀ x ∈ c, P x) ∧ (∀ x ∈ d, P x) ∧ (S → c = [] → d ≠ [])) :
    (∀ x ∈ ([a, b, c, d].find? f).getD [], P x) ∧ (S → ([a, b, c, d].find? f).getD [] ≠ []) := by
  have no : f [] = false := Bool.eq_false_iff.2 fun e => (hf _).1 e rfl
  by_cases ea : a = []
  swap; · simpa only [List.find?_cons, (hf a).2 ea, Option.getD_some] using ⟨ha, fun _ => ea⟩
  obtain ⟨hb, hc, hd, ne⟩ := h ea
  by_cases eb : b = []
  swap; · simpa only [List.find?_cons, ea, no, (hf b).2 eb, Option.getD_some] using ⟨hb, fun _ => eb⟩
  by_cases ec : c = []
  swap; · simpa only [List.find?_cons, ea, eb, no, (hf c).2 ec, Option.getD_some] using ⟨hc, fun _ => ec⟩
  by_cases ed : d = []
  · simpa only [List.find?_cons, ea, eb, ec, ed, no, List.find?_nil, Option.getD_none] using ⟨nofun, fun s => (ne s ec ed).elim⟩
  simpa only [List.find?_cons, ea, eb, ec, no, (hf d).2 ed, Option.getD_some] using ⟨hd, fun _ => ed⟩
theorem zipWith_add_sub {M : Type} [AddCommGroup M] {a c : List M} (h : a.length = c.length) : List.zipWith (· - ·) (List.zipWith (· + ·) a c) c = a :=
  List.ext_getElem (by simp [h]) fun i _ _ => by simp
theorem lookup_pairs {ι M : Type} [BEq ι] [LawfulBEq ι] {l : List ι} {g : ι → M} {i} (h : i ∈ l) : (l.map fun i => (i, g i)).lookup i = some (g i) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : i = a
    · subst e; simp
    · simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact ih ((List.mem_cons.1 h).resolve_left e)

variable {shares : ℕ → T.B} {lists : Option (T.B × (Role → List T.B))} {early : Role → Option (ℕ → Key T)} {B B' : Key T → Cell T → Prop}
  {c pd : ℕ → Role → List (Cell T) × T.B}
theorem rowOf_congr {l} {a a' : ℕ → List (Cell T) × T.B} (h : ∀ i ∈ y.S, (a i).1 = (a' i).1) : z.rowOf D y l a = z.rowOf D y l a' :=
  List.map_congr_left fun _ _ => congrArg _ (Rings.outputs_congr _ _ fun i hi => congrArg (List.getD · _ _) (h i hi))
theorem shareOf_congr {a a' : ℕ → List (Cell T) × T.B} (h : ∀ i ∈ y.S, (a i).2 = (a' i).2) : z.shareOf D y a = z.shareOf D y a' :=
  congrArg ((z.ring D).joinCoin _) (Rings.outputs_congr _ _ h)
theorem finds_congr {i : ∀ k c, Decidable (B k c)} {i' : ∀ k c, Decidable (B' k c)} (h : ∀ j ∈ roles ∅ y.S', ∀ e ∈ early j, ∀ u ∈ z.K'.all.erase j.index, ∀ x, B (e u) x ↔ B' (e u) x) :
    z.finds D y b shares lists early B c pd = z.finds D y b shares lists early B' c pd := by
  unfold Move.finds
  dsimp only
  congr 5
  exact List.filter_congr fun j hj => decide_eq_decide.2 (exists_congr fun u => and_congr_right fun hu => forall₂_congr fun e he => by rw [h j hj e he u hu])
/-- The replay names a role, and no good one. -/
theorem finds_fair [∀ k c, Decidable (B k c)] (dealt : z.Dealt D y t b.seed b.dealOf) (hc : ∀ i ∈ y.S, ∀ l ∈ y.cast, c i l = z.clear D t b.seed i l)
    (hp : ∀ i ∈ y.S, ∀ l ∈ y.cast, l ≠ old i → pd i l = z.pad D y t i l)
    (bound : ∀ j ∈ y.S', j ∈ z.G' → ∃ e ∈ early ⟨true, j⟩, ∀ u ∈ z.K'.all.erase j, b.hash j u = .honest (e u) ∧ B (e u) (poly (z.row D y t b ⟨true, j⟩) ((z.ring D).pt u)))
    (own : ∀ i ∈ y.S, i ∈ z.G → shares i = z.share D y t b (old i))
    (said : ∀ x ∈ lists, ∀ j ∈ y.cast, z.good j = true → x.2 j = (z.row D y t b j).map ((z.ring D).Comb x.1))
    (fault : S → ¬ ((∀ i ∈ y.S, shares i = z.shareOf D y (z.clear D t b.seed · (old i))) ∧
      ∀ x ∈ lists, ∀ j ∈ y.cast, x.2 j = (z.rowOf D y j (z.clear D t b.seed · j)).map ((z.ring D).Comb x.1))) :
    Fair A z.good y.cast (z.finds D y b shares lists early B c pd) ∧ (S → z.finds D y b shares lists early B c pd ≠ []) := by
  have rows {l} (hl : l ∈ y.cast) : z.rowOf D y l (c · l) = z.rowOf D y l (z.clear D t b.seed · l) := rowOf_congr fun i hi => congrArg (·.1) (hc i hi l hl)
  have coins {l} (hl : l ∈ y.cast) : z.shareOf D y (c · l) = z.shareOf D y (z.clear D t b.seed · l) := shareOf_congr fun i hi => congrArg (·.2) (hc i hi l hl)
  have form {i : Role} (hi : i ∈ y.olds) : i = old i.index ∧ i.index ∈ y.S := by
    obtain ⟨_ | _, i⟩ := i
    exacts [⟨rfl, mem_roles.1 hi⟩, nomatch (mem_olds.1 hi).1]
  suffices h : (∀ x ∈ _, x ∈ y.cast ∧ z.good x = false) ∧ (S → _ ≠ ([] : List Role)) from ⟨fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact ⟨(h.1 j hj).1, fun g => nomatch (h.1 j hj).2.symm.trans g⟩, fun s e => h.2 s (List.map_eq_nil_iff.1 e)⟩
  refine first_found (fun x => decide_eq_true_iff) (fun i hi => ?_) fun none => ?_
  · obtain ⟨hi, e⟩ := List.mem_filter.1 hi
    obtain ⟨e₀, hS⟩ := form hi
    refine ⟨(mem_olds.1 hi).2, Bool.eq_false_iff.2 fun g => ?_⟩
    obtain ⟨l, hl, ne, e⟩ := of_decide_eq_true e
    rw [e₀] at ne g
    obtain ⟨u, v⟩ := dealt.deal _ hS (good_old.1 g) l hl ne
    rw [hc _ hS l hl, hp _ hS l hl ne] at e
    exact e.elim (· u) fun e => e.2 (v e.1)
  have took {l} (hl : l ∈ y.cast) (i) (hi : i ∈ y.S) : (z.taken D y t b.seed b.dealOf l i).1 = (z.clear D t b.seed i l).1 ∧
      (l.new = false → (z.taken D y t b.seed b.dealOf l i).2 = (z.clear D t b.seed i l).2) := by
    unfold Move.taken
    split
    · exact ⟨rfl, fun _ => rfl⟩
    next ne =>
    have := List.filter_eq_nil_iff.1 none (old i) (mem_olds.2 ⟨rfl, mem_S.1 hi⟩)
    simp only [decide_eq_true_eq, not_exists, not_and, not_or, not_not] at this
    obtain ⟨u, v⟩ := this l hl (Ne.symm ne)
    rw [show (old i).index = i from rfl, hc i hi l hl, hp i hi l hl (Ne.symm ne)] at u v
    exact ⟨by rw [u, zipWith_add_sub ((length_dealtV ..).trans (length_padsV ..).symm)], fun e => by rw [v e, add_sub_cancel_right]⟩
  have row {l} (hl : l ∈ y.cast) : z.row D y t b l = z.rowOf D y l (c · l) := (rowOf_congr fun i hi => (took hl i hi).1).trans (rows hl).symm
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun j hj => ?_, fun s e e' => fault s ⟨fun i hi => ?_, fun x hx j hj => ?_⟩⟩
  · obtain ⟨hj, e⟩ := List.mem_filter.1 hj
    obtain ⟨nw, hj'⟩ := mem_news.1 hj
    refine ⟨hj', Bool.eq_false_iff.2 fun g => ?_⟩
    obtain ⟨u, hu, e⟩ := @of_decide_eq_true _ (_) e
    obtain ⟨_, j⟩ := j
    cases nw
    obtain ⟨k, hk, all⟩ := bound j (mem_S'.2 hj') (good_new.1 g)
    rw [row hj'] at all
    exact e k hk (.inl (all u hu))
  · obtain ⟨hi, e⟩ := List.mem_filter.1 hi
    obtain ⟨e₀, hS⟩ := form hi
    have hi' := (mem_olds.1 hi).2
    refine ⟨hi', Bool.eq_false_iff.2 fun g => of_decide_eq_true e ?_⟩
    rw [own _ hS (good_old.1 (e₀ ▸ g)), ← e₀]
    exact (shareOf_congr fun d hd => (took hi' d hd).2 (mem_olds.1 hi).1).trans (coins hi').symm
  · obtain ⟨hj, e⟩ := List.mem_filter.1 hj
    obtain ⟨x, hx, e⟩ := of_decide_eq_true e
    exact ⟨hj, Bool.eq_false_iff.2 fun g => e ((said x hx j hj g).trans (congrArg _ (row hj)))⟩
  · have := List.filter_eq_nil_iff.1 e (old i) (mem_olds.2 ⟨rfl, mem_S.1 hi⟩)
    simp only [decide_eq_true_eq, not_not] at this
    exact this.trans (coins (mem_S.1 hi))
  · have := List.filter_eq_nil_iff.1 e' j hj
    simp only [decide_eq_true_eq, not_exists, not_and, not_not] at this
    exact (this x hx).trans (congrArg _ (rows hj))

end KeyMoves
