import Refine.MoulinSealed.Statement.Chain
import Refine.MoulinSealed.Proof.Whole
/-! # What parties seal opens, and what the coordinator wraps passes -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (R : Reading G)

theorem piece_flat {α : Type} {n : ℕ} (f : α → Fin n → Fin 256) (rest : Bytes) :
    ∀ (L : List α) (p : ℕ) {j}, L[p]? = some j → piece n p ((L.flatMap fun j => List.ofFn (f j)) ++ rest) = List.ofFn (f j)
  | a :: L, 0, j, e => by cases e; rw [piece, List.flatMap_cons, List.append_assoc, Nat.mul_zero, List.drop_zero, List.take_left' (List.length_ofFn ..)]
  | a :: L, p + 1, j, e => by
    rw [← piece_flat f rest L p e, piece, piece, List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (List.length_ofFn ..)]
theorem others_erase (s : Finset (Party G)) (i) : others s i = (s.sort (· ≤ ·)).erase i := List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  (Finset.pairwise_sort _ _) ((Finset.pairwise_sort _ _).sublist List.erase_sublist)
  ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).erase _)).2 fun x => by simp [(Finset.sort_nodup s _).mem_erase_iff])
/-- The places but r hold the other parties. -/
theorem places_but {α : Type} [DecidableEq α] {A : List α} (nd : A.Nodup) {j} (hj : j ∈ A) :
    ((List.range A.length).filter (· ≠ A.idxOf j)).map (A[·]?) = (A.erase j).map some := by
  have all : A.map some = (List.range A.length).map (A[·]?) := List.ext_getElem (by simp) fun k a b => by simp at a; simp [a]
  rw [nd.erase_eq_filter, show (A.filter (· != j)).map some = (A.map some).filter (· ≠ some j) by rw [List.filter_map]; congr 1; simp [Function.comp_def, bne, beq_eq_decide],
    all, List.filter_map]
  refine congrArg _ (List.filter_congr fun k hk => ?_)
  have hk := List.mem_range.1 hk
  simp only [Function.comp, decide_eq_decide, ne_eq, not_iff_not, List.getElem?_eq_getElem hk, Option.some.injEq]
  exact ⟨fun c => by subst c; exact List.getElem_idxOf _, fun c => by rw [← c, nd.idxOf_getElem]⟩
theorem honest_claim (l v set) (s e : Finset (Party G)) (K : Party G → Party G → Dig) (hedge : Party G → Dig) (m : Party G → Bytes) (w)
    (sym : ∀ a b, K a b = K b a) (cap : ∀ j ∈ s, 48 + (m j).length ≤ 2 ^ 25)
    (hw : ∀ j ∈ s, w j = some (closedBytes (R.asks j (K j) (hedge j) (.close l v s (decide (j ∈ e)) (m j))))) :
    opening R l v set (s.sort (· ≤ ·)) e w = .opened (fun j => if j ∈ s then some (m j) else none) fun j =>
      if j ∈ s then List.ofFn (total ((others s j).map fun a => R.point (.keyed (K j a) (.mark l a j v)))) else [] := by
  let mark (a b : Party G) : Mark := R.point (.keyed (K a b) (.mark l a b v))
  let sum (j : Party G) : Mark := total ((others s j).map fun a => R.point (.keyed (K j a) (.mark l a j v)))
  have nd := Finset.sort_nodup s (· ≤ ·)
  have mem (j) : j ∈ s.sort (· ≤ ·) ↔ j ∈ s := Finset.mem_sort _
  generalize hA : s.sort (· ≤ ·) = A at nd mem ⊢
  have oth (j) : others s j = A.erase j := hA ▸ others_erase s j
  have fl {α : Type} {n : ℕ} (f : α → Fin n → Fin 256) (L : List α) : (L.flatMap fun j => List.ofFn (f j)).length = n * L.length := by simp [List.length_flatMap, mul_comm]
  have form (j) (hj : j ∈ s) : ∃ x, w j = some (((A.erase j).flatMap fun a => List.ofFn (mark j a)) ++ x ++
      Sealed.under (R.point (.cover l (sum j) v j)) (List.replicate 48 0 ++ m j)) ∧ 48 * (A.length - 1) + x.length = head A e j := by
    refine ⟨_, by rw [hw j hj, asks_close, closedBytes, List.flatMap_map, ← oth], ?_⟩
    by_cases c : j ∈ e
    · simp only [c, decide_true, if_true, head, List.flatMap_map]
      rw [fl, oth, List.length_erase_of_mem ((mem j).2 hj)]; omega
    · simp [c, head]
  have tags (j) (hj : j ∈ s) : tagsFor A w j = (A.erase j).map fun a => List.ofFn (mark a j) := by
    have hr := List.idxOf_lt_length_of_mem ((mem j).2 hj)
    rw [show (A.erase j).map (fun a => List.ofFn (mark a j)) = ((A.erase j).map some).map (·.elim [] fun a => List.ofFn (mark a j)) by rw [List.map_map]; rfl,
      ← places_but nd ((mem j).2 hj), List.map_map]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨hk, ne⟩ := List.mem_filter.1 hk
    have hk := List.mem_range.1 hk; have ne := of_decide_eq_true ne
    obtain ⟨x, ex, -⟩ := form A[k] ((mem _).1 (List.getElem_mem hk))
    simp only [Function.comp, List.getElem?_eq_getElem hk, Option.bind_some, ex, Option.getD_some, Option.elim_some, List.append_assoc]
    refine piece_flat _ _ _ _ ?_
    rw [← List.eraseIdx_idxOf_eq_erase, nd.idxOf_getElem, List.getElem?_eraseIdx]
    by_cases c : A.idxOf j < k
    · rw [if_pos c, if_pos c, List.getElem?_eq_getElem hr, List.getElem_idxOf]
    · rw [if_neg c, if_neg (by omega), show A.idxOf j - 1 + 1 = A.idxOf j by omega, List.getElem?_eq_getElem hr, List.getElem_idxOf]
  have sums (j) (hj : j ∈ s) : sumFor A w j = sum j := by
    rw [sumFor, tags j hj, List.map_map, ← oth]
    exact congrArg total (List.map_congr_left fun a _ => (fix_ofFn _).trans (by dsimp only [mark]; rw [sym a j]))
  have pre (j) (hj : j ∈ s) : (((A.erase j).flatMap fun a => List.ofFn (mark j a))).length = 48 * (A.length - 1) := by
    rw [fl, List.length_erase_of_mem ((mem j).2 hj)]
  have bodies (j) (hj : j ∈ s) : body R l v A e w j = List.replicate 48 0 ++ m j := by
    obtain ⟨x, ex, lx⟩ := form j hj
    rw [body, sums j hj, ex, Option.getD_some, List.drop_left' (by rw [List.length_append, pre j hj, lx])]
    exact over_under _ _ _ _ (by rw [List.length_append, List.length_replicate]; exact cap j hj)
  have opens (j) (hj : j ∈ A) : ¬ Shut R l v A e w j := fun c => c (by rw [bodies j ((mem j).1 hj), List.take_left' (List.length_replicate ..)])
  have long (j) (hj : j ∈ A) : ∃ y, w j = some y ∧ head A e j + 48 ≤ y.length ∧ blamed set (G.point j) y = none := by
    obtain ⟨x, ex, lx⟩ := form j ((mem j).1 hj)
    refine ⟨_, ex, ?_, ?_⟩
    · simp only [List.length_append, pre j ((mem j).1 hj), Sealed.under, List.length_mapIdx, List.length_replicate]; omega
    · unfold blamed; split
      · next b c => have := congrArg List.length c; simp only [List.length_append, Sealed.under, List.length_mapIdx, List.length_replicate, List.length_singleton] at this; omega
      · rfl
  have x0 : lacks set A w (head A e · + 48) = {} := by
    simp only [lacks, Found.mk.injEq, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, decide_eq_true_eq]
    refine ⟨fun j hj ⟨y, a, _, c⟩ => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> obtain ⟨z, e1, e2, e3⟩ := long j hj
    · cases Option.some.inj (e1.symm.trans a); omega
    · simp [e1, e3]
    · simp [e1]
  have ends : A.filter (fun j => Shut R l v A e w j ∧ j ∈ e) = [] := List.filter_eq_nil_iff.2 fun j hj c => opens j hj (of_decide_eq_true c).1
  simp only [opening, x0, ends, ne_eq, not_true, if_false, List.filter_nil, List.map_nil, List.flatMap_nil]
  rw [if_neg fun ⟨j, hj, c⟩ => opens j hj c]
  congr 1 <;> funext j <;> by_cases c : j ∈ s
  · rw [if_pos ((mem j).2 c), if_pos c, bodies j c, List.drop_left' (List.length_replicate ..)]
  · rw [if_neg (mt (mem j).1 c), if_neg c]
  · rw [if_pos ((mem j).2 c), if_pos c, sums j c]
  · rw [if_neg (mt (mem j).1 c), if_neg c]
theorem passes_claim (i keys hedge) (common : Bytes) (own : Party G → Bytes) (sum : Party G → Option Mark) (handed tags) (hc : common.length < 2 ^ 32)
    (ho : R.own handed tags = own i) :
    let inner := le 4 common.length ++ common ++ own i; let list := hashes R (R.listed.map fun j => own j ++ (sum j).elim [] List.ofFn)
    Tested R i keys hedge (sum i) (inner ++ (sum i).elim [] List.ofFn ++ list) (.inr (inner, list)) := by
  intro inner list
  let f (j : Party G) : Dig := first 64 (R.X.gOf "private" [own j ++ (sum j).elim [] List.ofFn])
  have el : list = R.listed.flatMap fun j => List.ofFn (f j) := List.flatMap_map ..
  have l4 : (le 4 common.length).length = 4 := by simp [le]
  have iv : integer (le 4 common.length) = common.length := by simp [integer, le, List.range_succ]; omega
  have W : Wrapped R (inner ++ (sum i).elim [] List.ofFn ++ list) inner handed tags (sum i) f := ⟨by rw [el], by
    simp only [unframe, inner, List.append_assoc]; rw [List.take_left' l4, List.drop_left' l4, iv, List.drop_left, ho]⟩
  have := Tested.long (i := i) (keys := keys) (hedge := hedge) (due := sum i) W rfl
  rwa [if_neg (not_not.2 (by show f i = R.point (.hash (.part handed tags (sum i))); simp only [f, ← ho]; rfl)), if_neg (not_not.2 rfl), ← el] at this
end Refine.MoulinSealed
