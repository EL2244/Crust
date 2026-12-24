import Rime.Estimates.Repair.Proof.ToolManyBase
noncomputable section
namespace Rime.Estimates.Repair.ManyPf
open Classical Function Shared.Games Common
open Common.Hop.Key (lv cell lv_ret lv_draw lv_now lv_cell)
open scoped ENNReal
variable {N P H X α : Type} {Y : X → Type} (places : X → List P) (pos : H → P)

def who (f : H → N) (x : X) (k : ℕ) (n : N) : Option H :=
  if u : ∃ h, f h = n ∧ (places x)[k]? = some (pos h) then some u.choose else none
def markTrue (f : H → N) (x : X) (ns : List N) : List (N ⊕ H) :=
  ns.mapIdx fun k n => (who places pos f x k n).elim (.inl n) .inr
variable {f : H → N}
theorem who_spec {x : X} {k : ℕ} {n : N} {h : H} (e : who places pos f x k n = some h) :
    f h = n ∧ (places x)[k]? = some (pos h) := by
  unfold who at e; split at e
  · next u => cases e; exact u.choose_spec
  · cases e
theorem who_eq (inj : Injective f) {h : H} {x : X} {k : ℕ} (ok : (places x)[k]? = some (pos h)) :
    who places pos f x k (f h) = some h := by
  have u : ∃ h', f h' = f h ∧ (places x)[k]? = some (pos h') := ⟨h, rfl, ok⟩
  rw [who, dif_pos u, inj u.choose_spec.1]
theorem resolve_markTrue (x : X) (ns : List N) : (markTrue places pos f x ns).map (Sum.elim id f) = ns := by
  apply List.ext_getElem?; intro k
  rw [List.getElem?_map, markTrue, List.getElem?_mapIdx]
  cases e : ns[k]? with
  | none => rfl
  | some n =>
    show some (Sum.elim id f ((who places pos f x k n).elim (Sum.inl n : N ⊕ H) Sum.inr)) = some n
    cases w : who places pos f x k n with
    | none => rfl
    | some h => exact congrArg some (who_spec places pos w).1
theorem markTrue_fits (inj : Injective f) {x : X} {ns : List (N ⊕ H)} (ok : Many.Fits places pos x ns) :
    markTrue places pos f x (ns.map (Sum.elim id f)) = ns := by
  apply List.ext_getElem?; intro k
  rw [markTrue, List.getElem?_mapIdx, List.getElem?_map]
  cases e : ns[k]? with
  | none => rfl
  | some c =>
    rcases c with n | h
    · show (some ((who places pos f x k n).elim (Sum.inl n) Sum.inr) : Option (N ⊕ H)) = some (Sum.inl n)
      rw [show who places pos f x k n = none by rw [who, dif_neg fun ⟨h, _, hp⟩ => (ok k).2 n h e hp]]; rfl
    · show (some ((who places pos f x k (f h)).elim (Sum.inl (f h)) Sum.inr) : Option (N ⊕ H)) = some (Sum.inr h)
      rw [who_eq places pos inj ((ok k).1 h e)]; rfl
theorem pick_true (inj : Injective f) {l : List (H × N)} (fit : ∀ q ∈ l, q.2 = f q.1) (x : X) (k : ℕ) (n : N) :
    pick places pos true f l x k n = (who places pos f x k n).elim (.inl n) .inr := by
  unfold pick
  split
  · next y o =>
    have m := List.find?_some o
    simp only [decide_eq_true_eq] at m
    rw [← m.1, fit y (List.mem_of_find?_eq_some o), who_eq places pos inj m.2]; rfl
  · next o =>
    simp only [List.find?_eq_none, decide_eq_true_eq] at o
    split
    · next u =>
      obtain ⟨-, e, ok⟩ := u.2.choose_spec
      rw [(congrArg (who places pos f x k ·) e.symm).trans (who_eq places pos inj ok)]; rfl
    · next u =>
      cases w : who places pos f x k n with
      | none => rfl
      | some h =>
        refine absurd ⟨rfl, h, fun m => ?_, who_spec places pos w⟩ u
        obtain ⟨q, m', rfl⟩ := List.mem_map.1 m
        exact o q m' ⟨(fit q m').trans (who_spec places pos w).1, (who_spec places pos w).2⟩
theorem mark_true (inj : Injective f) {l : List (H × N)} (fit : ∀ q ∈ l, q.2 = f q.1) (x : X) (ns : List N) :
    mark places pos true f l x ns = markTrue places pos f x ns := by
  unfold mark markTrue; congr 1; funext k n; exact pick_true places pos inj fit x k n
structure Rel (f : H → N) (T T' : Tab (Many.Cell.Ans (N := N) (H := H) Y)) : Prop where
  names : ∀ h, T (.name h) = some (f h)
  cells : ∀ x ns, T (.point x (ns.map .inl)) = T' (.point x (markTrue places pos f x ns))
theorem Rel.put {T T' : Tab (Many.Cell.Ans (N := N) (H := H) Y)} (r : Rel places pos f T T') (x : X) (ns : List N)
    (y : Y x) : Rel places pos f (update T (.point x (ns.map .inl)) (some y))
      (update T' (.point x (markTrue places pos f x ns)) (some y)) := by
  refine ⟨fun h => by rw [update_of_ne (by simp), r.names], fun x' ns' => ?_⟩
  by_cases e : x' = x ∧ ns' = ns
  · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
  · have n1 : (Many.Cell.point x' (ns'.map .inl) : Many.Cell N H X) ≠ .point x (ns.map .inl) := fun u => by
      injection u with u1 u2; exact e ⟨u1, List.map_injective_iff.2 Sum.inl_injective u2⟩
    have n2 : (Many.Cell.point x' (markTrue places pos f x' ns') : Many.Cell N H X) ≠
        .point x (markTrue places pos f x ns) := fun u => by
      injection u with u1 u2; subst u1
      have := congrArg (List.map (Sum.elim id f)) u2
      rw [resolve_markTrue, resolve_markTrue] at this
      exact e ⟨rfl, this⟩
    rw [update_of_ne n1, update_of_ne n2, r.cells]
end Rime.Estimates.Repair.ManyPf
