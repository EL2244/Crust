import Ml87.Glaze.Centred.Game.Proof.Argument.StepsBase
-- A copy of `Glaze.Centred.Game.Proof.Argument.StepsStay` at the constants of ML-DSA-87.
/-! # What a table gives under the name of a cheater stays -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)} {s s' : Lab Γ}

theorem bind_same {x x' : Option α} {f f' : α → Option β} (e : x' = x) (h : ∀ a, x = some a → f' a = f a) : x' >>= f' = x >>= f := by
  subst e; cases x'
  exacts [rfl, h _ rfl]
/-- A walk from a string in `K` reads only strings in `K`. -/
theorem walk_stays {δ : Type} {pre pre' : δ → Option (δ × δ)} {K : δ → Prop} (same : ∀ x, K x → pre' x = pre x)
    (down : ∀ x y, pre x = some y → K y.1 ∧ K y.2) (d p : ℕ) {x : δ} (hx : K x) :
    HashTree.walk pre' d p x = HashTree.walk pre d p x ∧ ∀ y, HashTree.walk pre d p x = some y → K y := by
  induction d generalizing p x with
  | zero => exact ⟨rfl, fun y h => by cases h; exact hx⟩
  | succ d ih =>
    simp only [HashTree.walk, same x hx]
    rcases e : pre x with _ | y
    · exact ⟨rfl, fun _ h => by cases h⟩
    · simp only [Option.bind_eq_bind, Option.bind_some]
      split_ifs
      exacts [ih _ (down x y e).1, ih _ (down x y e).2]

namespace Extends
variable (h : Extends C s s') (t : Tidy C s)
include h t
theorem nodeWalk {root : Seed} (k : root ∈ s.known) (p : ℕ) :
    HashTree.walk (fun x => anyOf fun z => s'.book.table (.node z.1 z.2) = some x) 13 p root =
      HashTree.walk (fun x => anyOf fun z => s.book.table (.node z.1 z.2) = some x) 13 p root ∧
    ∀ y, HashTree.walk (fun x => anyOf fun z => s.book.table (.node z.1 z.2) = some x) 13 p root = some y → y ∈ s.known :=
  walk_stays (K := (· ∈ s.known)) (fun x hx => congrArg anyOf (funext fun z => propext (h.old (z := .node z.1 z.2) trivial hx)))
    (fun x y e => have e := anyOf_spec e; have c := (t.closed (.node y.1 y.2) x e).2; ⟨c (by simp [holds]), c (by simp [holds])⟩) 13 p k
theorem poolLeaf {root : Dig} (k : narrow root ∈ s.known) (B : Shape) (p : ℕ) :
    s'.book.table.poolLeaf root B p = s.book.table.poolLeaf root B p ∧ ∀ y, s.book.table.poolLeaf root B p = some y → narrow y ∈ s.known :=
  walk_stays (K := (narrow · ∈ s.known)) (fun x hx => congrArg anyOf (funext fun z => propext (h.old (z := .tree z.1 z.2) trivial hx)))
    (fun x y e => have e := anyOf_spec e; have c := (t.closed (.tree y.1 y.2) x e).2; ⟨c (by simp [holds]), c (by simp [holds])⟩) _ p k
omit t in
theorem leafBehind {b : Name Γ} (c : b.2.1 ∈ C) (p : Fin 8192) {x : Seed} (k : x ∈ s.known) :
    (anyOf fun v : (Rows × (Fin 20 → Score)) × B24 => s'.book.table (.leaf b p v.1 v.2) = some x) =
      anyOf fun v : (Rows × (Fin 20 → Score)) × B24 => s.book.table (.leaf b p v.1 v.2) = some x :=
  congrArg anyOf (funext fun v => propext (h.old (z := .leaf b p v.1 v.2) c k))
theorem leafAt {b : Name Γ} (c : b.2.1 ∈ C) {root : Seed} (k : root ∈ s.known) : leafAt s'.book.table b root = leafAt s.book.table b root :=
  funext fun p => bind_same (h.nodeWalk t k p).1 fun x e => congrArg _ (h.leafBehind c p ((h.nodeWalk t k p).2 x e))
theorem passing {b : Name Γ} (c : b.2.1 ∈ C) {y : Seed × Test} (k : y.1 ∈ s.known) (γ) :
    s'.book.table.passing b y γ = s.book.table.passing b y γ :=
  funext fun p => bind_same (h.nodeWalk t k p).1 fun x e => bind_same (h.leafBehind c p ((h.nodeWalk t k p).2 x e)) fun _ _ => rfl
theorem rowsOf {b : Name Γ} (c : b.2.1 ∈ C) {y : Seed × Test} (k : y.1 ∈ s.known) : rowsOf s'.book.table b y = rowsOf s.book.table b y :=
  funext fun γ => by unfold Argument.rowsOf; rw [h.passing t c k]
theorem columns {b : Name Γ} (c : b.2.1 ∈ C) {y : Seed × Test} (k : y.1 ∈ s.known) : s'.book.table.columns b y = s.book.table.columns b y :=
  funext fun γ => by unfold Table₃.columns; rw [h.passing t c k]
theorem behind {r : Root Γ} (k : narrow r.2.2 ∈ s.known) (B : Shape) (b : ℕ) : s'.book.table.behind r B b = s.book.table.behind r B b :=
  bind_same (h.poolLeaf t k B b).1 fun d e => congrArg anyOf (funext fun y => propext
    (h.old (z := .block (r.1, r.2.1, b) y.1 y.2) trivial ((h.poolLeaf t k B b).2 d e)))
theorem rows {u : Start Γ} (c : u.1.2.1 ∈ C) (o : s.chal (tested u) ≠ none) : s'.rows u = s.rows u := by
  unfold Lab.rows; rw [h.chal_eq o, h.rowsOf t c (y := (u.2.2.2.2.1, u.2.2.2.2.2.1)) (t.roots u.1 _ o)]
theorem spots {u : Start Γ} (c : u.1.2.1 ∈ C) (o : s.chal (tested u) ≠ none) (e v) : s'.spots u e v = s.spots u e v := by
  unfold Lab.spots; rw [h.rows t c o, h.chal_eq o, funext (h.passing t c (y := (u.2.2.2.2.1, u.2.2.2.2.2.1)) (t.roots u.1 _ o))]
/-- The test of luck stays at the challenge of a cheater whose earlier challenges are drawn. -/
theorem unlucky {z : Ora₃ Γ} (c : Foul C z) (r : Ready s z) (k : holds z ⊆ s.known ∨ s'.book.table = s.book.table) (w : z.Ans) :
    s'.Unlucky z w ↔ s.Unlucky z w := by
  cases z with
  | degree b root =>
    simp only [Lab.Unlucky]
    rcases k with k | k
    · rw [h.leafAt t c (k (mem_singleton_self _))]
    · rw [k]
  | mix u => simp only [Lab.Unlucky]; rw [h.rows t c r]
  | points u q => simp only [Lab.Unlucky]; rw [h.rows t c r.1, h.chal_eq r.2]
  | finish u q v n => simp only [Lab.Unlucky]; rw [h.chal_eq r.2.2]; simp only [h.spots t c r.1]
  | _ => exact c.elim
/-- The old challenges of cheaters stay lucky. -/
theorem lucky (z w) (o : s.chal z = some w) (c : Foul C z) : Ready s' z ∧ ¬ s'.Unlucky z w :=
  ⟨h.ready (t.lucky z w o c).1, fun u => (t.lucky z w o c).2 ((h.unlucky t c (t.lucky z w o c).1 (.inl (by
    cases z with
    | degree b root => exact singleton_subset_iff.2 (t.roots b root (by simp [o]))
    | node | tree => exact c.elim
    | _ => exact empty_subset _)) w).1 u)⟩
end Extends

/-- The degree test of a block in the table has its challenge. -/
theorem Tidy.behind (t : Tidy C s) {r : Root Γ} {B : Shape} {b : ℕ} {y} (e : s.book.table.behind r B b = some y) :
    s.chal (.degree (r.1, r.2.1, b) y.1) ≠ none := by
  obtain ⟨d, -, e⟩ := Option.bind_eq_some_iff.1 e
  exact t.tested _ _ y.2 (by rw [anyOf_spec e]; simp)
theorem pulled_eq (s : Lab Γ) (r : Root Γ) (B : Shape) (n : ℕ) : pulled s r B n = if n / B.K < B.blocks then
    s.book.table.behind r B (n / B.K) >>= fun y =>
      (s.chal (.degree (r.1, r.2.1, n / B.K) y.1)).bind (s.book.table.columns (r.1, r.2.1, n / B.K) y) >>= fun col =>
      s.book.table.poolLeaf r.2.2 B (B.blocks + n) >>= fun d =>
      (anyOf fun x : Opened × B24 => (s.book.table (.entries (r.1, r.2.1, n / B.K) (n % B.K) x.1 x.2)).map widen = some d) >>= fun x =>
      pure (leafOf fun c => held col c + offset x.1 0 c) else none := by
  unfold pulled; split <;> rfl
theorem stays : Stays := fun Γ C s s' r B t h c k => funext fun n => by
  rw [pulled_eq, pulled_eq]; split_ifs; swap; · rfl
  refine bind_same (h.behind t k _ _) fun y e => bind_same ?_ fun col _ => bind_same (h.poolLeaf t k _ _).1 fun d e => bind_same ?_ fun _ _ => rfl
  · rw [h.chal_eq (t.behind e), h.columns t (b := (r.1, r.2.1, n / B.K)) c (t.roots _ _ (t.behind e))]
  · refine congrArg anyOf (funext fun x => propext ?_)
    simp only [Option.map_eq_some_iff]
    refine exists_congr fun v => and_congr_left fun w => h.old (z := .entries (r.1, r.2.1, n / B.K) (n % B.K) x.1 x.2) c ?_
    have := (h.poolLeaf t k _ _).2 d e
    rwa [← w, narrow_widen] at this

/-! ## Extraction reads nothing new -/
theorem lawWith_each_still {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R β} {v : Fin n → β} {u : σ}
    (hf : ∀ i, lawWith h (f i) u = .pure (v i, u)) : lawWith h (each n f) u = .pure (v, u) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, u)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, hf, PMF.pure_bind, lawWith_seq, ih fun i => hf i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun x => PMF.pure (x, u)) (Fin.cons_self_tail v)
theorem Tidy.extract (t : Tidy C s) (r : Root Γ) (B : Shape) :
    lawWith (ro Ora₃.law) (s.book.table.extract r B) s.chal = .pure (pulled s r B, s.chal) := by
  unfold Table₃.extract
  rw [lawWith_seq, lawWith_each_still (v := fun b : Fin B.blocks => s.book.table.behind r B b >>= fun y =>
    (s.chal (.degree (r.1, r.2.1, b) y.1)).bind (s.book.table.columns (r.1, r.2.1, b) y)), PMF.pure_bind, lawWith_pure]
  · refine congrArg (fun x => PMF.pure (x, s.chal)) (funext fun n => ?_)
    rw [pulled_eq]; split_ifs with c
    · simp only [c, dif_pos, bind_assoc]
    · simp only [c, dif_neg, not_false_eq_true]; rfl
  · intro b
    rcases e : s.book.table.behind r B b with _ | y
    · rfl
    · obtain ⟨γ, g⟩ := Option.ne_none_iff_exists'.1 (t.behind e)
      simp only [Option.elim, Option.bind_eq_bind, Option.bind_some, g]
      rw [lawWith_map, ora₃, lawWith_call, ro_some _ g, PMF.pure_map]
theorem looks : Looks := fun Γ C s s' r B e t h => by
  obtain ⟨T, m, rfl, -⟩ := goes_look.1 h
  rw [t.extract, PMF.mem_support_pure_iff] at m
  cases m; exact ⟨rfl, rfl⟩

end Glaze.Game.Argument
