import Proof.Join.ActsWords
/-! # The inputs, results and regions of a signature, argument by argument -/
namespace PQ.Join
open Isa Isa.Core Isa.X86
open Top hiding Place Area
open NistP.Edge (Ptr Cell encode)

variable {g : Sig} {m : NistP.Edge.Mem} {args : List NistP.Edge.Val} {L : List (List Area)}

def inputs (g : Sig) (nD : Nat) (m : NistP.Edge.Mem) (args : List NistP.Edge.Val) : List (Item × Bool) :=
  (g.params.zip args).zipIdx.flatMap fun
    | ((.word pub, v), i) => [(.reg (g.arg i) v, pub)]
    | ((.buffer _ _ l _ _ pub, .ptr q), i) => l.map fun s => (.span (nD + 1 + i) q s, pub)
    | ((.pointers _ _ l pub first n s, .ptr q), i) => (l.map fun s => (.span (nD + 1 + i) q s, pub)) ++
        (List.range n).map fun j => (.span (nD + 16 + j) (pointerAt m (plus q first) j) s, false)
    | _ => []

def outputs (g : Sig) (nD : Nat) (args : List NistP.Edge.Val) (v : NistP.Edge.Val) : List Item :=
  ((g.params.zip args).zipIdx.flatMap fun
    | ((.buffer _ _ _ l _ _, .ptr q), i) => l.map (.span (nD + 1 + i) q)
    | _ => []) ++ if g.status then [.reg g.value v] else []

def touch (a : Area) : NistP.Edge.Event := .touch a.at'.blk a.at'.off a.size

def events (L : List (List Area)) : List (List NistP.Edge.Event) := L.map (·.map touch)

/-- `L` has the areas of each argument. -/
structure Fit (g : Sig) (m : NistP.Edge.Mem) (args : List NistP.Edge.Val) (L : List (List Area)) : Prop where
  len : args.length = g.params.length
  count : L.length = g.params.length
  kind : ∀ (i : Nat) a, g.params[i]? = some a → ∃ v A, args[i]? = some v ∧ L[i]? = some A ∧ a.areas m v = some A
  inside : ∀ A ∈ L, ∀ a ∈ A, ∃ x, m[a.at'.blk]? = some x ∧ a.at'.off + a.size ≤ x.cells.size ∧ x.aligned a.at'.off a.align = true ∧
    (a.written = true → x.writable = true)
  apart : ∀ (i j i' j' : Nat) A A' a a', L[i]? = some A → A[j]? = some a → L[i']? = some A' → A'[j']? = some a' → (i, j) ≠ (i', j') →
    a.written = true → a.at'.apart a.size a'.at' a'.size = true
  touched : g.touched m args = (events L).flatten

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → r.length = l.length
  | [], _, e => by cases e; rfl
  | _ :: _, _, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, _, _, h, rfl⟩ := e
    simp [mapM_length h]

theorem pairwise_ne {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) (s : ∀ a b, R a b → R b a) {i j : Nat} {a b}
    (x : l[i]? = some a) (y : l[j]? = some b) (ne : i ≠ j) : R a b := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 x
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 y
  rcases Nat.lt_or_gt_of_ne ne with k | k
  · exact List.pairwise_iff_getElem.1 h _ _ hi hj k
  · exact s _ _ (List.pairwise_iff_getElem.1 h _ _ hj hi k)

theorem fit (h : g.Fits m args true) : ∃ L, Fit g m args L := by
  obtain ⟨len, L, e, ok, ap⟩ := h
  refine ⟨L, len, by simp [mapM_length e, len], fun i a ha => ?_, fun A hA a ha => ?_, fun i j i' j' A A' a a' h1 h2 h3 h4 ne w => ?_, ?_⟩
  · have lt : i < args.length := len ▸ (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨A, x, y⟩ := mapM_get e i (a, args[i]) (List.getElem?_zip_eq_some.2 ⟨ha, by simp⟩)
    exact ⟨_, A, by simp, x, y⟩
  · obtain ⟨o, r⟩ := ok a (List.mem_flatten.2 ⟨A, hA, ha⟩)
    simp only [NistP.Edge.Mem.room, NistP.Edge.Mem.ok, widen, ite_true, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at o r
    obtain ⟨x, hx, o⟩ := o
    refine ⟨x, hx, by simpa [hx] using o.1.1.2, o.2, fun w => ?_⟩
    obtain ⟨-, y, hy, k⟩ := r w
    cases hx.symm.trans hy; exact k
  · have sym : ∀ a b : Area, ((a.written || b.written) = true → a.at'.apart a.size b.at' b.size = true) →
        (b.written || a.written) = true → b.at'.apart b.size a.at' a.size = true := fun a b h k => by
      have := h (Bool.or_comm .. ▸ k)
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this ⊢; omega
    obtain ⟨p1, p2⟩ := List.pairwise_flatten.1 ap
    by_cases c : i = i'
    · subst c; cases h1.symm.trans h3
      exact pairwise_ne (p1 A (List.mem_of_getElem? h1)) sym h2 h4 (fun c => ne (c ▸ rfl)) (by simp [w])
    · exact pairwise_ne p2 (fun _ _ h b hb a ha => sym _ _ (h a ha b hb)) h1 h3 c a (List.mem_of_getElem? h2) a' (List.mem_of_getElem? h4) (by simp [w])
  · rw [Sig.touched, e, Option.getD_some, List.map_flatten]; rfl

theorem Fit.each (h : Fit g m args L) {γ δ : Type} {F : (Param × NistP.Edge.Val) × Nat → List γ} {G : δ → List γ} {r : List δ} (e : r.length = g.params.length)
    (k : ∀ (i : Nat) a v A b, a.areas m v = some A → g.params[i]? = some a → args[i]? = some v → r[i]? = some b → F ((a, v), i) = G b) :
    (g.params.zip args).zipIdx.flatMap F = r.flatMap G := by
  refine flatMap_eq (by simp [h.len, e]) fun i x b hx hb => ?_
  rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hx
  obtain ⟨⟨a, v⟩, hx, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hx
  obtain ⟨v', A, h3, -, h4⟩ := h.kind i a h1
  cases h2.symm.trans h3
  simpa using k i a v A b h4 h1 h2 hb

theorem Fit.ins (h : Fit g m args L) (nD) : ((inputs g nD m args).flatMap fun t => t.1.places.map (·, t.2)) = g.ins nD ∧
    (inputs g nD m args).map (·.1.size) = g.inSizes ∧ (inputs g nD m args).map (·.2) = g.inPublic ∧
    (inputs g nD m args).map (·.1.cells m) = g.inCells m args := by
  simp only [inputs, List.flatMap_assoc, List.map_flatMap]
  refine ⟨h.each (by simp) ?_, h.each rfl ?_, h.each rfl ?_, h.each (by simp [h.len]) ?_⟩ <;> intro i a v A b e h1 h2 hb
  · obtain rfl : b = (a, i) := by simpa [List.getElem?_zipIdx, h1, eq_comm] using hb
    cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e <;> simp [Item.places, List.flatMap_map, List.map_flatMap]
  · cases h1.symm.trans hb
    cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e <;> simp [Item.size, Function.comp_def, List.map_const']
  · cases h1.symm.trans hb
    cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e <;> simp [Function.comp_def, List.map_const']
  · cases (List.getElem?_zip_eq_some.2 (show g.params[i]? = some (a, v).1 ∧ _ from ⟨h1, h2⟩)).symm.trans hb
    cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e <;> simp [Item.cells, Function.comp_def]

theorem Fit.outs (h : Fit g m args L) (nD v m') : (outputs g nD args v).flatMap Item.places = g.outs nD ∧
    (outputs g nD args v).map Item.size = g.outSizes ∧ (outputs g nD args v).map (·.cells m') = g.outCells m' args v := by
  simp only [outputs, Sig.outs, Sig.outSizes, Sig.outCells, List.flatMap_append, List.map_append, List.flatMap_assoc, List.map_flatMap]
  refine ⟨congr (congrArg _ (h.each (by simp) ?_)) (by split <;> rfl), congr (congrArg _ (h.each rfl ?_)) (by split <;> rfl),
    congr (congrArg _ (h.each (by simp [h.len]) ?_)) (by split <;> rfl)⟩ <;> intro i a v A b e h1 h2 hb
  · obtain rfl : b = (a, i) := by simpa [List.getElem?_zipIdx, h1, eq_comm] using hb
    cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e <;> simp [Item.places, List.flatMap_map]
  · cases h1.symm.trans hb
    cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e <;> simp [Item.size, Function.comp_def]
  · cases (List.getElem?_zip_eq_some.2 (show g.params[i]? = some (a, v).1 ∧ _ from ⟨h1, h2⟩)).symm.trans hb
    cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq] at e <;> simp [Item.cells, Function.comp_def]

end PQ.Join
