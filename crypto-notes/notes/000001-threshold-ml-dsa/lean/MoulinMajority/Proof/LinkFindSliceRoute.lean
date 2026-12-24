import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.LinkFindSliceRare
import MoulinMajority.Proof.LinkKeepRun
import MoulinMajority.Proof.LinkMachBase
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteBlame.Finding.Slice
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {β ι : Type} (N : ℕ)

abbrev W := Dig ⊕ Fin N
abbrev X := Bool × Bytes
def lab (b : Bool) : Bytes := label (if b then "key" else "seed")
abbrev Z := Ora ⊕ Cell
abbrev V := Two Ora.Ans Cell.Ans
abbrev ν := laws Ora.law Cell.law
variable {N}
def cellOf : X × W N → Z
  | (x, .inl d) => .inr (.pub (.g (lab x.1) (encode [List.ofFn d] ++ x.2))) | (x, .inr c) => .inr (.own (2, c, lab x.1, x.2))
theorem lab_inj {b b' : Bool} (h : lab b = lab b') : b = b' := by revert h; cases b <;> cases b' <;> decide
theorem cellOf_inj : Injective (cellOf (N := N)) := by
  rintro ⟨⟨b, y⟩, d | c⟩ ⟨⟨b', y'⟩, d' | c'⟩ h <;> simp only [cellOf, Sum.inr.injEq, Cell.pub.injEq, Fun.g.injEq, Cell.own.injEq,
    Prod.mk.injEq, reduceCtorEq, true_and] at h
  · have l : (encode [List.ofFn d]).length = (encode [List.ofFn d']).length := by simp [encode_form]
    obtain ⟨e1, e2⟩ := List.append_inj h.2 l
    have e3 : List.ofFn d = List.ofFn d' := List.append_cancel_left (by simpa only [encode_form, List.flatMap_singleton, List.length_ofFn] using e1)
    rw [lab_inj h.1, e2, List.ofFn_injective e3]
  · rw [lab_inj h.2.1, h.2.2, Fin.ext h.1]
theorem cell_type (p : X × W N) : V (cellOf p) = Stream := by rcases p with ⟨x, d | c⟩ <;> rfl
theorem cell_law (p : X × W N) : HEq (ν (cellOf p)) (unif Stream) := by rcases p with ⟨x, d | c⟩ <;> exact HEq.rfl
variable (N)
abbrev Z₁ := Z ⊕ (_ : X) × W N
abbrev V₁ : Z₁ N → Type := Two V fun _ => Stream
abbrev V₂ : Z ⊕ X → Type := Two V fun _ => W N → Stream
instance : Fintype (W N → Stream) := Pi.instFintype
abbrev ν₂ : (z : Z ⊕ X) → PMF (V₂ N z) := laws ν fun _ => unif (W N → Stream)
def place (z : Z) : Z₁ N := if h : ∃ p : X × W N, z = cellOf p then .inr ⟨h.choose.1, h.choose.2⟩ else .inl z
variable {N}
theorem place_cell (p : X × W N) : place N (cellOf p) = .inr ⟨p.1, p.2⟩ := by
  have h : ∃ p' : X × W N, cellOf p = cellOf p' := ⟨p, rfl⟩
  rw [place, dif_pos h, ← cellOf_inj h.choose_spec]
theorem place_cases (z : Z) : (∃ p : X × W N, z = cellOf p) ∨ place N z = .inl z := (Classical.em _).imp_right fun h => dif_neg h
theorem place_inj : Injective (place N) := fun z z' h => by
  rcases place_cases (N := N) z with ⟨p, rfl⟩ | e <;> rcases place_cases (N := N) z' with ⟨p', rfl⟩ | e'
  · rw [place_cell, place_cell] at h
    exact congrArg cellOf (congrArg (fun y : (_ : X) × W N => (y.1, y.2)) (Sum.inr.inj h))
  · rw [place_cell, e'] at h; cases h
  · rw [place_cell, e] at h; cases h
  · rw [e, e'] at h; exact Sum.inl.inj h
theorem place_type (z : Z) : V₁ N (place N z) = V z := by
  rcases place_cases (N := N) z with ⟨p, rfl⟩ | e
  · rw [place_cell, cell_type]
  · rw [e]
theorem cast_map {A B : Type} (h : A = B) {p : PMF A} {q : PMF B} (e : HEq p q) : p.map (cast h) = q := by
  subst h; cases e; exact PMF.map_id _
theorem via_twice {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (r : (x : Q) → Prog Q' R' (R x))
    (r' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R β) : (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x f ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
variable (N)
def route (z : Z) : Prog (Z ⊕ X) (V₂ N) (V z) := (cast (place_type z) <$> call (place N z)).via curried
theorem lazy_route (p : Prog Z V β) : lazy (ν₂ N) (p.via (route N)) (fun _ => none) = lazy ν p fun _ => none := by
  have a := tools.tables.1 Z (Z₁ N) β V (V₁ N) ν (laws ν fun _ => unif Stream) (place N) (fun z => cast (place_type z)) p place_inj fun z => by
    refine cast_map _ ?_
    rcases place_cases (N := N) z with ⟨p, rfl⟩ | e
    · rw [place_cell]; exact (cell_law p).symm
    · rw [e]; exact HEq.rfl
  have b := tools.tables.2.1 Z X β V ν (fun _ => W N) (fun _ _ => Stream) (p.via fun z => cast (place_type z) <$> call (place N z))
  rw [← a, ← b, via_twice]
  have u (i j : Fintype (W N → Stream)) : @unif _ i _ = @unif _ j _ := by cases Subsingleton.elim i j; rfl
  exact congrArg (fun μ => lazy (laws ν fun _ => μ) (p.via (route N)) fun _ => none) (u _ _)
variable {N}
def flatOf (g : (z : Z ⊕ X) → V₂ N z) : (z : Z₁ N) → V₁ N z | .inl z => g (.inl z) | .inr c => g (.inr c.1) c.2
def tableOf (g : (z : Z ⊕ X) → V₂ N z) : Fix' := fun z => cast (place_type z) (flatOf g (place N z))
theorem route_ask (z : Z) : ∃ (z' : Z ⊕ X) (f : V₂ N z' → V z), route N z = .ask z' (fun v => .ret (f v)) ∧ (∀ g, f (g z') = tableOf g z) ∧
    ((¬ ∃ p : X × W N, z = cellOf p) → z'.isRight = false) := by
  unfold route tableOf
  have e : (¬ ∃ p : X × W N, z = cellOf p) → (place N z).isRight = false := fun h => by rw [place, dif_neg h]; rfl
  generalize place_type z = h; revert h e; generalize place N z = y
  rcases y with y | y <;> intro e h
  exacts [⟨.inl y, cast h, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨.inr y.1, fun f => cast h (f y.2), rfl, fun _ => rfl, e⟩]
theorem fixed_route (g : (z : Z ⊕ X) → V₂ N z) (p : Prog Z V β) : fixed g (p.via (route N)) = fixed (tableOf g) p :=
  fixed_via _ _ g (fun z => by obtain ⟨z', f, e, u, -⟩ := route_ask (N := N) z; rw [e, ← u]; rfl) p
def valAt (g : Fix') (p : X × W N) : Stream := cast (cell_type p) (g (cellOf p))
theorem valAt_table (g : (z : Z ⊕ X) → V₂ N z) (x : X) (w : W N) : valAt (tableOf g) (x, w) = g (.inr x) w := by
  refine eq_of_heq ((cast_heq ..).trans ((cast_heq ..).trans ?_))
  rw [place_cell]; exact HEq.rfl
theorem fixed_mapM {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {f : ι → Prog Z V β} {v : ι → β} (h : ∀ i, fixed g (f i) = .pure (v i))
    (L : List ι) : fixed g (L.mapM f) = .pure (L.map v) := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
variable (N)
def testAll (x : X) : Prog Z V Bool := (fun l : List (W N × Stream) => decide (∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ head a.2 = head b.2)) <$>
  (univ : Finset (W N)).toList.mapM fun w => .ask (cellOf (x, w)) fun v => .ret (w, cast (cell_type (x, w)) v)
def testOne (x : X) : Prog (Z ⊕ X) (V₂ N) Bool := .ask (.inr x) fun f => .ret (decide (Rare f))
def tests {Z : Type} {V : Z → Type} (t : X → Prog Z V Bool) (L : List X) : Prog Z V Bool := (·.any id) <$> L.mapM t
theorem fixed_testAll (g : Fix') (x : X) : fixed g (testAll N x) = .pure (decide (Rare fun w : W N => valAt g (x, w))) := by
  rw [testAll, fixed_map, fixed_mapM g (v := fun w => (w, valAt g (x, w))) fun _ => rfl, PMF.pure_map]
  refine congrArg PMF.pure (decide_eq_decide.2 ?_)
  simp only [List.mem_map, mem_toList, mem_univ, true_and, exists_exists_eq_and, Rare]
theorem fixed_tests {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {t : X → Prog Z V Bool} {P : X → Prop}
    (h : ∀ x, fixed g (t x) = .pure (decide (P x))) (L : List X) : fixed g (tests t L) = .pure (decide (∃ x ∈ L, P x)) := by
  rw [tests, fixed_map, fixed_mapM g h, PMF.pure_map]
  congr 1
  rw [Bool.eq_iff_iff]; simp
end MoulinMajority.ByteBlame.Finding.Slice
