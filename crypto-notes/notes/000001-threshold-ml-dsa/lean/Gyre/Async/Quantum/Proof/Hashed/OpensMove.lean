import Gyre.Async.Quantum.Proof.Hashed.Opens
open Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Opening
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h : In (V L) → Ans L} {D : Finset (In (V L) × Ans L)}
  {g : Leaf ℕ (V L) → Leaf ℕ (V L)} {v : SaltName (V L) → List (V L) × ℕ → List (V L) × ℕ}

variable (g v) in
def onIn : In (V L) → In (V L)
  | .leaf z d => .leaf (g z) d
  | .vec y e => .vec y (v y e)
  | x => x
variable (g v D) in
def moved : Finset (In (V L) × Ans L) := D.image fun e => (onIn g v e.1, e.2)
theorem mem_moved {x y} : (x, y) ∈ moved D g v ↔ ∃ x', (x', y) ∈ D ∧ onIn g v x' = x := by
  simp only [moved, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨a, h1, h2, h3⟩ => ⟨a.1, h3 ▸ h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨(a, y), h1, h2, rfl⟩⟩
theorem Apart.moved (hD : Apart D) : Apart (Opening.moved D g v) := fun ⟨⟨_, y⟩, ha, ⟨_, y'⟩, hb, n, e⟩ => by
  obtain ⟨x, h1, rfl⟩ := mem_moved.1 ha
  obtain ⟨x', h2, rfl⟩ := mem_moved.1 hb
  exact hD ⟨_, h1, _, h2, fun k => n (congrArg (onIn g v) k), e⟩
theorem find_moved (hD : Apart D) (d : ℕ) : find (moved D g v) d = (find D d).map (onIn g v) := by
  cases e : find D d with
  | some x =>
    obtain ⟨y, h1, rfl⟩ := find_mem e
    exact find_eq hD.moved (mem_moved.2 ⟨x, h1, rfl⟩)
  | none =>
    cases e' : find (moved D g v) d with
    | none => rfl
    | some x =>
      obtain ⟨y, h1, rfl⟩ := find_mem e'
      obtain ⟨x', h2, -⟩ := mem_moved.1 h1
      cases e.symm.trans (find_eq hD h2)
theorem below_moved (hD : Apart D) : ∀ k d n, below (moved D g v) k d n = below D k d n
  | 0, _, _ => rfl
  | k + 1, d, n => by
    rw [below, below, find_moved hD]
    rcases find D d with _ | x
    · rfl
    cases x <;> simp only [Option.map_some, Option.bind_some, onIn, below_moved hD k]
theorem halves_moved (hD : Apart D) (z) : halves (moved D g v) z = halves D z := by
  rw [halves, halves, find_moved hD]
  rcases find D _ with _ | x
  · rfl
  cases x <;> rfl
theorem sliceIn_moved (hD : Apart D) (z d) : sliceIn (moved D g v) z d = sliceIn D z d := by
  rw [sliceIn, sliceIn, find_moved hD]
  rcases find D _ with _ | x
  · rfl
  cases x <;> rfl
theorem sumIn_moved (hD : Apart D) (z j) : sumIn (moved D g v) z j = sumIn D z j := by
  rw [sumIn, sumIn, below_moved hD]
  refine congrArg _ (funext fun e => ?_)
  rw [find_moved hD]
  rcases find D e with _ | x
  · rfl
  cases x <;> rfl
theorem Keeps.sliceIn (hg : Keeps g) (z d) : Hashed.sliceIn D (g z) d = Hashed.sliceIn D z d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg.names z
  simp only [Hashed.sliceIn, h1, h2, h3, h4, h5]
theorem Keeps.filled (hg : Keeps g) (z d) : Hashed.filled D (g z) d = g (Hashed.filled D z d) := by
  rw [Hashed.filled, Hashed.filled, hg.sliceIn]
  exact (hg.frag z _).symm
theorem Keeps.form (hg : Keeps g) (w : Leaf ℕ (V L)) (s b i l j) :
    g w = ⟨s, b, i, l, j, (g w).part, []⟩ ↔ w = ⟨s, b, i, l, j, w.part, []⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg.names w
  have h6 := hg.frag_eq w
  generalize g w = u at *
  cases u; cases w
  simp only [Leaf.mk.injEq, true_and] at *
  rw [h1, h2, h3, h4, h5, h6]
theorem leafIn_moved (hD : Apart D) (hg : Keeps g) (z j) :
    leafIn (moved D g v) z j = (leafIn D z j).map fun y => (g y.1, y.2) := by
  simp only [leafIn, halves_moved hD, below_moved hD, funext (find_moved (g := g) (v := v) hD)]
  rcases (halves D z).bind _ with _ | a
  · rfl
  simp only [Option.bind_some]
  rcases find D a with _ | x
  · rfl
  cases x <;> simp only [Option.map_some, Option.bind_some, onIn, Option.map_none]
  rw [if_congr (hg.form ..) rfl rfl]
  split_ifs <;> rfl
theorem keyIn_moved (hD : Apart D) (hg : Keeps g) (z) : keyIn (moved D g v) z = (keyIn D z).map g := by
  simp only [keyIn, halves_moved hD, find_moved hD]
  rcases halves D z with _ | a
  · rfl
  simp only [Option.bind_some]
  rcases find D a.2 with _ | x
  · rfl
  cases x <;> simp only [Option.map_some, Option.bind_some, onIn, Option.map_none]
  refine (if_congr (and_congr_left' (hg.form _ _ _ _ _ 0)) rfl rfl).trans ?_
  unfold keyLeaf
  split_ifs <;> rfl
theorem whole_moved (hD : Apart D) (hg : Keeps g) (z) : Whole (moved D g v) z ↔ Whole D z := by
  simp only [Whole, leafIn_moved hD hg, keyIn_moved hD hg, halves_moved hD, sliceIn_moved hD, Fills, below_moved hD,
    Option.isSome_map, Option.mem_def, Option.map_eq_some_iff]
  refine and_congr_left' (forall₂_congr fun j _ => ⟨fun ⟨_, ⟨y, a, e⟩, b⟩ => ⟨y, a, ?_⟩, fun ⟨y, a, b⟩ => ⟨_, ⟨y, a, rfl⟩, ?_⟩⟩)
  · rwa [← e, hg.sliceIn] at b
  · rwa [hg.sliceIn]
theorem wholeT_moved (hD : Apart D) (z) : WholeT (moved D g v) z ↔ WholeT D z := by
  simp only [WholeT, sumIn_moved hD, Fills, below_moved hD]
theorem openRoot_moved (hD : Apart D) (hg : Keeps g) (r) : openRoot (moved D g v) r = (openRoot D r).map g := by
  rcases r with _ | ⟨z, r⟩
  · rfl
  by_cases e : r = [] ∧ Shaped z
  · obtain ⟨rfl, e⟩ := e
    have hi : g z = z := hg.high z (by have := e.1; have := e.2.2.2.1; omega)
    by_cases hz : z.l ≤ 128
    · rw [open_position e hz, open_position e hz, List.map_append, List.map_map, List.map_cons]
      refine congrArg₂ _ (List.map_congr_left fun j _ => ?_) (congrArg₂ _ ?_ ?_)
      · simp only [slot, leafIn_moved hD hg, Function.comp_apply]
        cases leafIn D z j with
        | none => exact (hg.zero _ rfl).symm
        | some y => rw [Option.map_some, Option.elim_some, Option.elim_some, ← hg.filled, filled, filled, sliceIn_moved hD]
      · rw [keySlot, keySlot, keyIn_moved hD hg]
        cases keyIn D z
        exacts [(hg.zero _ rfl).symm, rfl]
      · rw [if_congr (whole_moved hD hg z) rfl rfl]
        split_ifs
        · rfl
        · rw [List.map_singleton, hi]
    · rw [open_total e hz, open_total e hz, List.map_append, List.map_map]
      refine congrArg₂ _ (List.map_congr_left fun j hj => ?_) ?_
      · rw [Function.comp_apply, show sumSlot (moved D g v) z j = sumSlot D z j by rw [sumSlot, sumSlot, sumIn_moved hD]]
        by_cases w : (sumIn D z j).isSome
        · exact (hg.high _ (by rw [sumSlot_h w, (sumSlot_names hj w).1]; omega)).symm
        · rw [sumSlot, Option.not_isSome_iff_eq_none.1 w]
          exact (hg.zero _ rfl).symm
      · rw [if_congr (wholeT_moved hD z) rfl rfl]
        split_ifs
        · rfl
        · rw [List.map_singleton, hi]
  · have k : g ∘ junk = junk := funext fun lf => hg.zero _ rfl
    rw [open_raw e, open_raw e, List.map_append, List.map_map, k, List.map_singleton, hg.zero _ rfl]
theorem openVec_moved (hD : Apart D) {s st j k} (h0 : ∀ d, v (s, st, j, k) ([], d) = ([], d))
    (h1 : ∀ e, e.1 ≠ [] → (v (s, st, j, k) e).1 ≠ []) (d : ℕ) :
    openVec (moved D g v) s st j k ([], d) = v (s, st, j, k) (openVec D s st j k ([], d)) := by
  rcases openVec_cases (D := D) (s := s) (st := st) (j := j) (k := k) d with e | ⟨e, f, n, e'⟩
  · rw [e, h0]
    rcases openVec_cases (D := moved D g v) (s := s) (st := st) (j := j) (k := k) d with e2 | ⟨e2, f, n, -⟩
    · exact e2
    rw [find_moved hD] at f
    obtain ⟨x, f1, f2⟩ := Option.map_eq_some_iff.1 f
    cases x <;> simp only [onIn, reduceCtorEq, In.vec.injEq] at f2
    obtain ⟨rfl, rfl⟩ := f2
    rename_i e3
    obtain ⟨xs, t⟩ := e3
    by_cases k' : xs = []
    · subst k'
      exact absurd (congrArg Prod.fst (h0 t)) n
    · exact absurd (congrArg Prod.fst ((openVec_nil f1 k').symm.trans e)) k'
  · rw [e']
    exact openVec_nil (by rw [find_moved hD, f]; rfl) (h1 e n)
theorem openVec_kept (hD : Apart D) (hf : Tabled h D) {h'} (hf' : Tabled h' (moved D g v)) {s st j k}
    (hv : ∀ e, v (s, st, j, k) e = e) : openVec (moved D g v) s st j k = openVec D s st j k := funext fun ⟨xs, d⟩ => by
  by_cases n : xs = []
  · subst n
    rw [openVec_moved hD (fun _ => hv _) (fun e n => by rwa [hv]), hv]
  by_cases f : ∃ d', find D d' = some (.vec (s, st, j, k) (xs, d))
  · obtain ⟨d', f⟩ := f
    rw [openVec_back hf f n, openVec_back hf' (by rw [find_moved hD, f, Option.map_some, onIn, hv]) n]
  · rw [openVec_other n (not_exists.1 f), openVec_other n fun d' f' => ?_]
    rw [find_moved hD] at f'
    obtain ⟨x, f1, f2⟩ := Option.map_eq_some_iff.1 f'
    cases x <;> simp only [onIn, reduceCtorEq, In.vec.injEq] at f2
    obtain ⟨rfl, f2⟩ := f2
    exact f ⟨d', by rw [f1, ← f2, hv]⟩
theorem cls_moved_eq (hD : Apart D) (hg : Keeps g) (hd : ∀ lf, Digests.digest p (g lf) = Digests.digest p lf) :
    (cls p (moved D g v)).G = (cls p D).G := by
  simp only [cls, openRoot_moved hD hg, List.map_map, Function.comp_def, hd]
end Gyre.Async.Hashed.Opening
