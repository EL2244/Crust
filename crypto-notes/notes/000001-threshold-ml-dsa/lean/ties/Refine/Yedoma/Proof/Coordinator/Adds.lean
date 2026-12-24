import Refine.Yedoma.Proof.Coordinator.Keeps
/-! # What each call adds to the books -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)
variable {p : Profile} {A B C : Books}

theorem adds_refl (B : Books) (k : ℕ) : B.Adds B k := ⟨by omega, by omega⟩
theorem adds_trans {j k n} (a : A.Adds B j) (b : B.Adds C k) (h : j + k ≤ n) : A.Adds C n := ⟨by have := a.1; have := b.1; omega, by have := a.2; have := b.2; omega⟩
theorem small_of (h1 : B.size < 2 ^ 48) (h2 : B.counts.top < 2 ^ 62) : B.Small := by
  simp only [Books.size, Used.top, List.foldr] at h1 h2
  simp only [Books.Small, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega
theorem order_adds {busy n salts} : B.Adds (B.order p busy n salts).2 0 := by
  rcases order_cases p B busy n salts with ⟨e, he⟩ | ⟨-, g, -, he⟩ <;> rw [he]
  · exact adds_refl ..
  obtain ⟨t, parts, e, hb⟩ := plan_books (p := p) (B := cleared B) (sizeOf p B n)
  have len : parts.length = B.parts.length := by simpa [cleared] using congrArg List.length e
  rw [hb]
  exact ⟨by simp only [Books.size, cleared, List.length_drop]; omega, le_rfl⟩
theorem close_adds {r : Request} {kept : List Name} {spent fault} (ha : r.attempts.length ≤ 16) (hg : r.gates.length ≤ 2)
    (hk : kept.length ≤ 16) : B.Adds (B.close r kept spent fault) 36 := by
  obtain ⟨parts, more, gone, approved, s, h1, h2, e⟩ := close_shape (B := B) r kept spent fault
  have := s.length
  rw [e]
  exact ⟨by simp only [Books.size, List.length_append]; omega, by simp⟩
theorem fail_adds (h : B.Sound p) : B.Adds B.fail 256 := by
  refine ⟨?_, by simp [Books.fail]⟩
  have names : (B.ended.elim [] fun e => (List.range (e.2.gate e.2.gates)).map fun i => (⟨e.1, i⟩ : Name)).length ≤ 256 := by
    cases e : B.ended with
    | none => simp
    | some x => have := (h.ended x e).counts; simp [Order.gate, Order.index]; omega
  have two (q r : Known → Bool) (h : ∀ x, q x → ¬ r x) (l : List Known) : (l.filter q).length + (l.filter r).length ≤ l.length := by
    induction l with
    | nil => simp
    | cons x l ih => have := h x; cases a : q x <;> cases b : r x <;> simp_all <;> omega
  have g := List.length_filter_le (fun x : Name => decide (∀ e ∈ B.ended, x.batch ≠ e.1)) B.gates
  have r := List.length_filter_le (fun x : Ready => decide (∀ e ∈ B.ended, x.name.batch ≠ e.1)) B.ready
  simp only [Books.size, Books.fail, List.length_append, List.length_map]
  generalize hq : List.filter _ B.parts = l1
  generalize hr : List.filter _ B.parts = l2
  have : l1.length + l2.length ≤ B.parts.length := by
    rw [← hq, ← hr]; exact two _ _ (fun x k k' => (of_decide_eq_true k).1 (of_decide_eq_true k')) _
  omega
theorem pass_adds {o : Order} {s : Outcomes} (ho : o.Sized p) : B.Adds (B.pass p o s) 256 := by
  have hc := ho.counts
  have made (k good) : (B.made p o s k good).length ≤ 64 := by
    simp only [Books.made, List.length_map]
    refine (List.length_filter_le ..).trans ?_
    simp only [List.length_zipIdx, Order.news]; split <;> omega
  have t := bindAll_thinner (p := p) (B := noted p B o s) o s
  have step : ∀ (l : List ℕ) (a : List Ready × Books), (l.foldl (bindStep p o s) a).1.length ≤ a.1.length + l.length ∧
      (l.foldl (bindStep p o s) a).2.counts.top ≤ a.2.counts.top + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro a
      have c : (a.2.bind p o s k).2.counts = a.2.counts := by unfold Books.bind; dsimp only; split <;> cases a.2.find _ <;> rfl
      have : (bindStep p o s a k).1.length ≤ a.1.length + 1 ∧ (bindStep p o s a k).2.counts.top ≤ a.2.counts.top + 1 := by
        unfold bindStep
        split <;> rename_i e <;> rw [e] at c <;> simp only [List.length_append, List.length_singleton, Used.top, List.foldr, ← c] <;> omega
      have := ih (bindStep p o s a k)
      simp only [List.foldl_cons, List.length_cons]; omega
  have k := step (List.range o.attempts.length) ([], noted p B o s)
  rw [← bindAll_eq] at k
  have l := t.2.length
  have m1 := made .Kept s.kept
  have m2 := made .Fresh s.fresh
  have e1 := congrArg (·.gates.length) t.1
  have e2 := congrArg (·.ready.length) t.1
  have e3 := congrArg (·.stale.length) t.1
  simp only [noted, List.length_append, List.length_range, List.length_nil] at k l e1 e2 e3
  refine ⟨?_, k.2.trans (by omega)⟩
  simp only [Books.size, Books.pass, List.length_append, List.length_map, List.length_reverse, List.length_range]
  omega
theorem spend_adds (l : List Name) (h : B.Apart) : B.Adds (l.foldl Books.spend B) l.length := by
  induction l generalizing B with
  | nil => exact adds_refl ..
  | cons x l ih =>
    have e : (B.spend x).parts.map (·.name) = B.parts.map (·.name) := by
      simp only [Books.spend, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [Function.comp]; split <;> rfl
    have c : B.parts.countP (·.name = x) ≤ 1 := by
      have := List.nodup_iff_count_le_one.1 h x
      rwa [List.count_eq_countP, List.countP_map, show ((· == x) ∘ Known.name) = fun y => decide (y.name = x) from funext fun y => by rw [Bool.eq_iff_iff]; simp] at this
    refine adds_trans (j := 1) ⟨by simp [Books.size, Books.spend], ?_⟩ (ih (B := B.spend x) (by unfold Books.Apart; rwa [e])) (by simp; omega)
    simp only [Books.spend, Used.top, List.foldr]; omega

end Refine.Yedoma.Proof.Coordinator
