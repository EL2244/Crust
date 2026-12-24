import Refine.Frazil.Statement.Tables
import Refine.Frazil.Proof.Tables.Sim
/-! # A script on gates that return more often gives the same result -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open frazil.tables (Value Table)
variable {α β ι C B : Type}

/-- y gives what x gives, where x returns. -/
def Sub (x y : StateT C Result α) : Prop := ∀ c r, x c = ok r → y c = ok r
namespace Sub
variable {x y : StateT C Result α}
theorem refl (x : StateT C Result α) : Sub x x := fun _ _ h => h
theorem bind {f g : α → StateT C Result β} (h : Sub x y) (h' : ∀ a, Sub (f a) (g a)) : Sub (x >>= f) (y >>= g) := fun c r e => by
  rw [run_bind] at e ⊢
  obtain ⟨a, e1, e2⟩ := bind_inv e
  rw [h c a e1]
  simpa using h' _ _ _ e2
theorem map {f : α → β} (h : Sub x y) : Sub (f <$> x) (f <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ => refl _
theorem ite {p : Prop} [Decidable p] {x' y' : StateT C Result α} (h : Sub x y) (h' : Sub x' y') :
    Sub (if p then x else x') (if p then y else y') := by split <;> assumption
theorem fold {f g : α → ι → StateT C Result α} (h : ∀ a i, Sub (f a i) (g a i)) : ∀ (l : List ι) (a : α), Sub (l.foldlM f a) (l.foldlM g a)
  | [], _ => refl _
  | i :: l, a => by rw [List.foldlM_cons, List.foldlM_cons]; exact (h a i).bind (fold h l)
theorem each {f g : ι → StateT C Result α} (h : ∀ i, Sub (f i) (g i)) : ∀ l : List ι, Sub (l.mapM f) (l.mapM g)
  | [] => refl _
  | i :: l => by rw [List.mapM_cons, List.mapM_cons]; exact (h i).bind fun _ => (each h l).bind fun _ => refl _
end Sub

structure Below (o o' : Ops (StateT C Result) B) : Prop where
  sum : ∀ l one, Sub (o.sum l one) (o'.sum l one)
  keep : ∀ p x, Sub (o.keep p x) (o'.keep p x)
namespace Below
variable [Inhabited B] {o o' : Ops (StateT C Result) B} (h : Below o o')
include h
omit [Inhabited B] in
theorem total (l one) : Sub (total o l one) (total o' l one) := .ite (.refl _) (.map (h.sum _ _))
theorem close (t x) : Sub (close o t x) (close o' t x) := .ite (.refl _) (.map (h.sum _ _))
theorem kept (t) : Sub (kept o t) (kept o' t) := (h.close _ _).bind fun _ => h.keep _ _
theorem settle (t) : Sub (settle o t) (settle o' t) := .ite (h.total _ _) (.map (h.kept _))
theorem products (l) : Sub (products o l) (products o' l) := .fold (fun _ _ => .map (.ite (.refl _) (h.keep _ _))) _ _
theorem function (l f) : Sub (function o l f) (function o' l f) := h.total _ _
theorem prefixes (l) : Sub (prefixes o l) (prefixes o' l) :=
  (h.sum _ _).bind fun _ => .fold (fun _ _ => (h.sum _ _).bind fun _ => .map (h.keep _ _)) _ _
theorem bitForm (a z f) : Sub (bitForm o a z f) (bitForm o' a z f) := .fold (fun _ _ => .map (h.total _ _)) _ _
theorem rows (t i f) : Sub (rows o t i f) (rows o' t i f) :=
  (h.products _).bind fun _ => (h.prefixes _).bind fun _ => .each (fun _ => h.bitForm _ _ _) _
theorem group (T top a f b) : Sub (group o T top a f b) (group o' T top a f b) :=
  (h.prefixes _).bind fun _ => Sub.bind (.fold (fun _ _ => .ite (Sub.bind (.refl _) fun _ => .map (h.function _ _))
    ((h.sum _ _).bind fun _ => .map (h.function _ _))) _ _) fun _ => h.settle _
theorem keeps (T w a f) : Sub (keeps o T w a f) (keeps o' T w a f) := .map (.fold (fun _ _ => .map (h.group _ _ _ _ _)) _ _)
theorem «alias» (T fs i f) : Sub («alias» o T fs i f) («alias» o' T fs i f) :=
  (h.products _).bind fun _ => (h.keeps _ _ _ _).bind fun _ => .each (fun _ => (h.function _ _).bind fun _ => .map (h.function _ _)) _
theorem halves (T k x i f) : Sub (halves o T k x i f) (halves o' T k x i f) :=
  (h.alias _ _ _ _).bind fun _ => Sub.bind (.each (fun _ => h.settle _) _) fun _ => (h.products _).bind fun _ =>
    .map (.each (fun _ => h.function _ _) _)
end Below

end Refine.Frazil.Tables.Proof
