import Gyre.Async.Proof.Lemmas.Slices

set_option linter.unusedSectionVars false

namespace Gyre.Async.Slices

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P) (s : Sid P A) (prev : List Shape)

def cut (f : ℕ) (vs : List Val) : List (List (Option Val)) :=
  (List.range ((vs.length + f) / (f + 1))).map fun k => (List.range (f + 1)).map fun g => vs[k * (f + 1) + g]?

theorem cut_mem {f : ℕ} {vs : List Val} {u g : ℕ} {v : Val} (h : ((cut f vs).getD u []).getD g none = some v) :
    v ∈ vs := by
  simp only [cut, List.getD_eq_getElem?_getD, List.getElem?_map] at h
  cases e : (List.range ((vs.length + f) / (f + 1)))[u]? with
  | none => simp [e] at h
  | some k =>
    simp only [e, Option.map_some, Option.getD_some, List.getElem?_map] at h
    cases e' : (List.range (f + 1))[g]? with
    | none => simp [e'] at h
    | some g' =>
      simp only [e', Option.map_some, Option.getD_some] at h
      exact List.mem_of_getElem? h

def freeVals : List Val := (List.range (c.circ.rows s prev)).map .a ++ (List.range (c.nmask s prev)).map .mask
def heldVals : List Val := if prev = [] then (List.range s.chunks).map .share ++ (List.range s.chunks).map .opn else []

theorem cols_eq : c.cols s prev = (some (c.chi s prev) :: List.replicate s.f none) ::
    (cut s.f (freeVals c s prev) ++ cut s.f (heldVals s prev)) := by
  have h1 : (1 + s.f) / (s.f + 1) = 1 := by rw [Nat.add_comm]; exact Nat.div_self (Nat.succ_pos _)
  simp only [Ctx.cols, Ctx.parts, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, h1,
    List.range_one, List.map_cons, List.map_nil, List.singleton_append, List.cons.injEq]
  refine ⟨?_, rfl⟩
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [List.eq_replicate_iff]

theorem place_zero (g : ℕ) : place c s prev 0 g = if g = 0 then some (c.chi s prev) else none := by
  rw [place, cols_eq]
  cases g with
  | zero => rfl
  | succ g =>
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.succ_ne_zero, if_false]
    rw [List.getD_eq_getElem?_getD]
    cases e : (List.replicate s.f (none : Option Val))[g]? with
    | none => rfl
    | some o => exact (List.eq_of_mem_replicate (List.mem_of_getElem? e))

theorem place_succ {u g : ℕ} {v : Val} (h : place c s prev (u + 1) g = some v) :
    (u < (c.circ.rows s prev + c.nmask s prev + s.f) / (s.f + 1) ∧ v ∈ freeVals c s prev) ∨
      ((c.circ.rows s prev + c.nmask s prev + s.f) / (s.f + 1) ≤ u ∧ v ∈ heldVals s prev) := by
  have hl : (cut s.f (freeVals c s prev)).length = (c.circ.rows s prev + c.nmask s prev + s.f) / (s.f + 1) := by
    simp [cut, freeVals]
  rw [place, cols_eq, List.getD_cons_succ] at h
  by_cases hu : u < (cut s.f (freeVals c s prev)).length
  · rw [List.getD_append _ _ _ _ hu] at h
    exact .inl ⟨hl ▸ hu, cut_mem h⟩
  · rw [List.getD_append_right _ _ _ _ (not_lt.1 hu)] at h
    exact .inr ⟨hl ▸ not_lt.1 hu, cut_mem h⟩

theorem place_chi {u g : ℕ} (h : place c s prev (u + 1) g = some (c.chi s prev)) : False := by
  rcases place_succ c s prev h with ⟨-, h⟩ | ⟨-, h⟩
  · simp [freeVals, Ctx.chi] at h
  · unfold heldVals at h
    split_ifs at h <;> simp [Ctx.chi] at h

theorem place_free {u g : ℕ} {v : Val} (hu : u < 1 + (c.circ.rows s prev + c.nmask s prev + s.f) / (s.f + 1))
    (h : place c s prev u g = some v) : v.free = true := by
  cases u with
  | zero =>
    rw [place_zero] at h
    split_ifs at h
    cases h
    rfl
  | succ u =>
    rcases place_succ c s prev h with ⟨-, h⟩ | ⟨h, -⟩
    · simp only [freeVals, List.mem_append, List.mem_map] at h
      rcases h with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> rfl
    · omega

theorem score_chi {w : ℕ → A} {W : ℕ → A →ₗ[K] A} (hw : w 0 = 1) (hW : ∀ a, W 0 a = a) (a : A) :
    scoreL c s prev w W (Pi.single (c.chi s prev) a) = a := by
  have hc : (c.cols s prev).length = (c.cols s prev).length - 1 + 1 := by rw [cols_eq]; rfl
  have hg (g : ℕ) : (c.total W s prev (Pi.single (c.chi s prev) a)).getD g 0 = if g = 0 then a else 0 := by
    rw [total_getD, hc, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, place_zero, hW]
    · split_ifs <;> simp
    · intro u _
      cases e : place c s prev (u + 1) g with
      | none => simp
      | some v =>
        have hv : v ≠ c.chi s prev := fun h => place_chi c s prev (h ▸ e)
        simp [Pi.single_eq_of_ne hv]
  rw [scoreL_apply, weighted_eq, total_length, Finset.sum_range_succ']
  simp only [hg]
  simp [hw]

theorem score_cancel {w : ℕ → A} {W : ℕ → A →ₗ[K] A} (hw : w 0 = 1) (hW : ∀ a, W 0 a = a) {d d' : Val → A}
    (h1 : ∀ v, v ≠ c.chi s prev → d' v = d v)
    (h2 : d' (c.chi s prev) = -scoreL c s prev w W (Function.update d (c.chi s prev) 0)) :
    weighted w (c.total W s prev d') = 0 := by
  have e : d' = Function.update d (c.chi s prev) 0 + Pi.single (c.chi s prev) (d' (c.chi s prev)) := by
    funext v
    by_cases hv : v = c.chi s prev
    · subst hv
      simp
    · simp [Function.update_of_ne hv, Pi.single_eq_of_ne hv, h1 v hv]
  rw [← scoreL_apply, e, map_add, score_chi c s prev hw hW, h2, add_neg_cancel]

theorem score_mem (S : Subalgebra K A) {w : ℕ → A} {W : ℕ → A →ₗ[K] A} (hw : ∀ g, w g ∈ S) {x : Val → A}
    (hW : ∀ u g v, place c s prev u g = some v → W u (x v) ∈ S) : scoreL c s prev w W x ∈ S := by
  rw [scoreL_apply, weighted_eq]
  refine sum_mem fun g _ => mul_mem (hw g) ?_
  rw [total_getD]
  refine sum_mem fun u _ => ?_
  cases e : place c s prev u g with
  | none => simp
  | some v => exact hW u g v e

end Gyre.Async.Slices
