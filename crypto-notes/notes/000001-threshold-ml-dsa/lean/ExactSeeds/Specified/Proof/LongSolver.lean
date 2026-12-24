import SeedEngine.Specified.Proof.JoinUse
import ExactSeeds.Joined.Proof.LongSparse
/-! # Labels of seeds that a solver asks for, counted by use -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof.Labels
open Finset Function Classical Common
open SeedEngine SeedEngine.Specified SeedEngine.Specified.Proof SeedEngine.Specified.Proof.Join SeedEngine.Specified.Proof.JoinSets
open SeedEngine.Specified.Streaming
open SeedEngine.Setup.Setting (Serves Look Draw hiddenSets)
open SeedEngine.Setup.Proof (calls_fetch)
open SeedEngine.Setup.Proof.Sets (serve_none leaves_result Held)
open SeedEngine.Keyed (Distinct)
open SeedEngine.Keyed.Proof (Named seedLabels distinct_bind distinct_map)
open Joined.Proof.Long (Sparse)
open Common.Prog (Calls)

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}
  (X : E.Profile) (I : Intake E) (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets) (U : E.Sets) (long : S.Other → Prop)

/-- The marked label of another step that a call reads under the seed of U. -/
def reads : (B ⊕ P.Look) ⊕ Top S P → Option S.Other
  | .inr (.stream _ a x) => if a = .inl U ∧ long x then some x else none
  | _ => none
omit [E.Chosen] in
theorem reads_some {j a x b} (h : b ∈ reads (B := B) (P := P) U long (.inr (.stream j a x))) : a = .inl U ∧ long x ∧ b = x := by
  simp only [reads, Option.mem_def] at h
  split_ifs at h with c
  exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
/-- The label is marked and of another step. -/
def Other (z : P.Dg × S.short.Label) : Prop := ∃ a x, z.2 = .inr (a, x) ∧ long x
/-- The label is one of the engine. -/
def Own (z : P.Dg × S.short.Label) : Prop := ∃ u, z.2 = .inl u
def may (o : Option P.Dg) (t : Finset S.Other) : Finset (P.Dg × S.short.Label) := o.toFinset ×ˢ t.image fun x => .inr (.inl U, x)

omit [E.Chosen] in
theorem mem_extra {c : (B ⊕ P.Look) ⊕ Top S P} {l} (h : l ∈ extra c) : ∃ j a x, c = .inr (.stream j a x) ∧ l = .inr (a, x) := by
  rcases c with c | c | _ | _ | ⟨j, a, x⟩ | _ | _
  case inr.stream => exact ⟨j, a, x, rfl, mem_singleton.1 h⟩
  all_goals exact absurd h (notMem_empty _)

theorem served_other {n : ℕ} (A : Joint S P B RB α) {s₀ : Finset S.Other} (hA : Sparse (reads U long) n A s₀) (t)
    (u : (Z.σ × P.Func) × E.Real) (w) (ht : Held t u.1.2) {s : Finset (P.Dg × S.short.Label)} (sub : s ⊆ may U t.name s₀) :
    Distinct (fun z => Other long z ∧ S.short.keyOf z.2 = .inl U) n
      (((A.serve (gate T) t).serve (both X I T F opens Z C) u).serve (keeps (Draw.law P)) w) s := by
  induction A generalizing t u w s s₀ with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (hA b) t u w ht sub
  | ask c k ih =>
    have all : Named univ u.2 := ⟨fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩
    have z := (gate_seeded X I T F opens Z C (.inl U) c t u all ht (L := seedLabels S.short (.inl U) univ ∪ extra c) subset_union_left
      subset_union_right).of_le (o₁ := Sum.elim (Sum.elim (fun _ => false) fun z => (Other long z ∧ S.short.keyOf z.2 = .inl U) ∧
        z ∉ may U t.name (s₀ ∪ (reads U long c).toFinset)) fun _ => false) (by
      rintro ((y | ⟨m, l⟩) | y) h
      · exact h
      · simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨⟨a, x, d, lx⟩, k⟩, out⟩ := h
        cases d
        obtain rfl : a = .inl U := k
        refine ⟨⟨⟨U, rfl⟩, rfl⟩, fun q => out ?_⟩
        obtain ⟨q₁, q₂⟩ := mem_product.1 q
        rcases mem_union.1 q₂ with q₂ | q₂
        · obtain ⟨_, -, _, e, -⟩ := (mem_filter.1 q₂).2
          cases e
        · refine mem_product.2 ⟨q₁, mem_image.2 ⟨x, mem_union_right _ ?_, rfl⟩⟩
          obtain ⟨j, a, x', rfl, e⟩ := mem_extra q₂
          cases e
          exact Option.mem_toFinset.2 (if_pos ⟨rfl, lx⟩)
      · exact h)
    rw [show (Prog.ask c k).serve (gate T) t = gate T c t >>= fun r => (k r.1).serve (gate T) r.2 from rfl, serve_seq, serve_seq]
    refine distinct_bind (B := may U t.name (s₀ ∪ (reads U long c).toFinset)) (le_trans ?_ hA.1) (serve_none (fun x w e => ?_) z w)
      (leaves_result (gate_leaves X I T F opens Z C c t u all ht) w)
      (fun r ⟨nm, ht', _⟩ s' sub' => ih r.1.1.1 (hA.2 _) _ _ _ ht' (sub'.trans (product_subset_product_left fun x hx => ?_)))
      (sub.trans (product_subset_product_right (image_subset_image subset_union_left)))
    · cases t.name <;> simp [may, card_image_le]
    · rcases x with x | z
      · exact (Calls.call_zero (by cases x; exacts [rfl, by simpa using e]) 0).map
      · exact calls_fetch (Draw.law P) z w _
    · exact Option.mem_toFinset.2 (nm x (Option.mem_toFinset.1 hx))

theorem served_own {n : ℕ} (A : Joint S P B RB α) {m : ℕ} (hm : A.Calls (Top.mark starts) m) (t)
    (u : (Z.σ × P.Func) × E.Real) (w) {W : Finset E.Dg} (hs : Named W u.2) (ht : Held t u.1.2) (hW : #W + m ≤ n)
    {s : Finset (P.Dg × S.short.Label)} (sub : s ⊆ t.name.toFinset ×ˢ seedLabels S.short (.inl U) W) :
    Distinct (fun z => Own z ∧ S.short.keyOf z.2 = .inl U) n
      (((A.serve (gate T) t).serve (both X I T F opens Z C) u).serve (keeps (Draw.law P)) w) s := by
  induction A generalizing m t u w W s with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (hm b) t u w hs ht hW sub
  | ask c k ih =>
    have e₁ := hm.1
    have e₅ := SeedEngine.Keyed.Proof.card_seedLabels (K := S.short) (.inl U) W
    have e₆ : #(t.name.toFinset ×ˢ seedLabels S.short (.inl U) W) ≤ #(seedLabels S.short (.inl U) W) := by
      rw [card_product]
      cases t.name <;> simp
    have z := (gate_seeded X I T F opens Z C (.inl U) c t u hs ht (L := seedLabels S.short (.inl U) W ∪ extra c) subset_union_left
      subset_union_right).of_le (o₁ := Sum.elim (Sum.elim (fun _ => false) fun z => (Own z ∧ S.short.keyOf z.2 = .inl U) ∧
        z ∉ t.name.toFinset ×ˢ seedLabels S.short (.inl U) W) fun _ => false) (by
      rintro ((y | ⟨m, l⟩) | y) h
      · exact h
      · simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨⟨v, d⟩, k⟩, out⟩ := h
        cases d
        refine ⟨⟨⟨U, k⟩, k⟩, fun q => out ?_⟩
        obtain ⟨q₁, q₂⟩ := mem_product.1 q
        rcases mem_union.1 q₂ with q₂ | q₂
        · exact mem_product.2 ⟨q₁, q₂⟩
        · obtain ⟨j, a, x', -, e⟩ := mem_extra q₂
          cases e
      · exact h)
    rw [show (Prog.ask c k).serve (gate T) t = gate T c t >>= fun r => (k r.1).serve (gate T) r.2 from rfl, serve_seq, serve_seq]
    refine distinct_bind (e₆.trans (by omega)) (serve_none (fun x w e => ?_) z w)
      (leaves_result (gate_leaves X I T F opens Z C c t u hs ht) w) (fun r ⟨nm, ht', W', z₁, z₂, hs'⟩ s' sub' =>
        ih r.1.1.1 (hm.2 _) _ _ _ hs' ht' (by omega) (sub'.trans (product_subset_product (fun x hx => ?_)
          (SeedEngine.Keyed.Proof.seedLabels_mono _ z₁)))) sub
    · rcases x with x | z
      · exact (Calls.call_zero (by cases x; exacts [rfl, by simpa using e]) 0).map
      · exact calls_fetch (Draw.law P) z w _
    · exact Option.mem_toFinset.2 (nm x (Option.mem_toFinset.1 hx))

theorem solver_of {A : Joint S P B RB Prop} {l : P.Dg × S.short.Label → Prop} {n : ℕ} (h : ∀ s,
    Distinct (fun z => l z ∧ S.short.keyOf z.2 = .inl U) n (((A.serve (gate T) ⟨none, fun _ => none, fun _ => False⟩).serve
      (both X I T F opens Z C) ((s, blank P), .first (Classical.arbitrary _))).serve (keeps (Draw.law P)) fun _ => none) ∅) :
    Distinct l n (setSolver T X I F opens Z C (.inl U) A) ∅ := by
  refine SeedEngine.Keyed.Proof.distinct_toKey _ (fun z : P.Dg × S.short.Label => S.short.keyOf z.2) _ _ _ _ ?_
  rw [revealed_eq]
  intro s
  refine distinct_map _ ?_
  rw [gated, serve_map]
  refine distinct_map _ ?_
  rw [serve_map, serve_map]
  exact distinct_map _ (h s)
/-- A solver asks for no more marked labels of other steps than the environment reads under its seed. -/
theorem solver_other {A : Joint S P B RB Prop} {n : ℕ} (hA : Sparse (reads U long) n A ∅) :
    Distinct (Other long) n (setSolver T X I F opens Z C (.inl U) A) ∅ :=
  solver_of X I T F opens Z C U fun _ => served_other X I T F opens Z C U long A hA _ _ _ (fun _ _ h => by cases h) (empty_subset _)
/-- It asks for at most one label of the engine for each start. -/
theorem solver_own {A : Joint S P B RB Prop} {n : ℕ} (hA : A.Calls (Top.mark starts) n) :
    Distinct Own n (setSolver T X I F opens Z C (.inl U) A) ∅ :=
  solver_of X I T F opens Z C U fun _ => served_own X I T F opens Z C U A hA _ _ _ (W := ∅)
    ⟨fun _ _ _ h => (by rcases h with h | h <;> cases h), fun _ _ _ h => by cases h⟩ (fun _ _ h => by cases h) (by simp) (empty_subset _)
/-- A solver for a key that is no seed asks for no label of a seed. -/
theorem solver_none (A : Joint S P B RB Prop) (p) {l : P.Dg × S.short.Label → Prop} (h : ∀ z, l z → S.OfSeed z.2) :
    Distinct l 0 (setSolver T X I F opens Z C (.inr p) A) ∅ := by
  have kc := SeedEngine.Keyed.Proof.keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2) (fun z => S.short.keyOf z.2) ∅
    (hiddenSets C) (.inr p) (revealed T X I F opens Z C A) 0
  exact (SeedEngine.Keyed.Proof.longCalls _ _ _ _ _ (fun _ => id) _ _ 0 0).2.2.2.2 (kc.1.of_le fun x => by
    rcases x with y | ⟨m, z⟩
    · simp
    · simp only [Sum.elim_inr, decide_eq_true_eq]
      intro k e
      obtain ⟨V, k⟩ := h _ k
      cases k.symm.trans e)

open SeedEngine.Keyed SeedEngine.Keyed.Proof in
/-- The split of the terms, for a count of the labels of seeds. -/
theorem byLabels (L : Form S P) (A : Joint S P B RB Prop) (n : ℕ)
    (hn : ∀ U, Distinct (fun z => S.OfSeed z.2) n (setSolver T X I L.fn opens Z C (.inl U) A) ∅) :
    |setTerms T X I L.fn opens Z C A - L.terms T X I opens Z C A n| ≤ L.squares C n := by
  have h₂ (z : P.Dg × S.short.Label) (_ : S.OfSeed z.2) := L.count z
  have split : setTerms T X I L.fn opens Z C A =
      ∑ a ∈ hiddenSets C, prf Y.oracle L.F₀ (((setSolver T X I L.fn opens Z C a A).via L.π.asking).via (expanding L.gen)) +
      ∑ U ∈ C, ∑ m ∈ range (L.parts * n),
        prg L.gen Y.oracle (toLabel L.gen L.long m ((setSolver T X I L.fn opens Z C (.inl U) A).via L.π.asking)) := by
    rw [setTerms, ← SeedEngine.Setup.Proof.Sets.sum_sets, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    refine (inParts _ _ _ _ _ L.π Y.oracle _ _).trans ?_
    rcases a with U | p
    · exact longStreams _ _ _ _ _ _ Y.oracle L.F₀ L.gen L.long _ _ L.plain
        ((partCalls _ _ _ _ L.π _ L.parts n).2.2 _ L.long L.seeds h₂ (hn U))
    · exact longStreams _ _ _ _ _ _ Y.oracle L.F₀ L.gen L.long _ 0 L.plain ((partCalls _ _ _ _ L.π _ L.parts 0).2.2 _ L.long L.seeds h₂
        (solver_none X I T L.fn opens Z C A p fun _ => id))
  rw [split, Form.terms, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    ((L.parts * n : ℕ) * (L.blocks * (L.blocks - 1) / 2 / Fintype.card L.Blk : ℝ)) fun U _ => ?_).trans
    (le_of_eq (by rw [nsmul_eq_mul, Form.squares]; push_cast; ring)))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, card_range])))
  have k := longCalls _ _ _ _ L.Y₀ L.gen L.long ((setSolver T X I L.fn opens Z C (.inl U) A).via L.π.asking) m 0
  exact (inCounterMode _ _ _ _ _ _ Y.oracle L.enc L.long L.counter L.Y₀ L.gen L.blocks L.len L.cipher _ k.2.1 k.2.2.1).1
end ExactSeeds.Joined.Specified.Proof.Labels
