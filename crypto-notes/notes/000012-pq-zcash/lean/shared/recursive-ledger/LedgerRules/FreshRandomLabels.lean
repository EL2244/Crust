import LedgerRules.AdaptiveLabelPlay
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Fresh labels (ideal) and labels computed by a random function (real), on one sample space. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Law
open Classical Finset
variable {W G : Type} [DecidableEq W] [Inhabited W] {a : Nat} (U : Finset Term) (c : Term → W) (tg : Nat → Nat → G)
abbrev Pt (W G : Type) (a : Nat) := G × (Fin a → W)
/-- a function on points (tag and arity code, a words) and one word for each term of U -/
abbrev Om (W G : Type) (a : Nat) (U : Finset Term) := (Pt W G a → W) × (U → W)
def atom (Y : U → W) (x : Term) : W := if cst x then c x else if h : x ∈ U then Y ⟨x, h⟩ else default
/-- Ideal: every term that is no constant has its own uniform word -/
def labI (o : Om W G a U) : Term → W := atom U c o.2
def mkPt (g : Nat) (ws : List W) : Pt W G a := (tg g ws.length, fun j => ws.getD j default)
def ev (F : Pt W G a → W) (at_ : Term → W) : Term → W × List W
  | .nil => (at_ .nil, [])
  | .cons x r => (at_ (.cons x r), (ev F at_ x).1 :: (ev F at_ r).2)
  | .h g x => let y := F (mkPt tg g (ev F at_ x).2); (y, [y])
  | t => (at_ t, [at_ t])
/-- Real: atoms are uniform words, a hash is the function at the bytes of its arguments -/
def labR (o : Om W G a U) (x : Term) : W := (ev tg o.1 (atom U c o.2) x).1
theorem ev_args (F : Pt W G a → W) (t) : ∀ x, (ev tg F t x).2 = x.args.map fun y => (ev tg F t y).1 := by
  intro x; induction x with
  | cons x r _ q => simp only [ev, Term.args, List.map_cons, q]
  | _ => rfl
theorem labR_h (o : Om W G a U) (g x) : labR U c tg o (.h g x) = o.1 (mkPt tg g (x.args.map (labR U c tg o))) := by
  simp only [labR, ev, ev_args]; rfl
theorem labR_atom (o : Om W G a U) {x} (n : ∀ g y, x ≠ .h g y) : labR U c tg o x = labI U c o x := by
  cases x <;> first | rfl | exact absurd rfl (n _ _)
theorem coded_I (o : Om W G a U) : Coded c (labI U c o) := fun _ k => if_pos k
theorem coded_R (o : Om W G a U) : Coded c (labR U c tg o) := fun x k => (labR_atom U c tg o (by rintro _ _ rfl; cases k)).trans (if_pos k)
variable {U c} in
theorem labI_mem (o : Om W G a U) {x} (k : cst x = false) (m : x ∈ U) : labI U c o x = o.2 ⟨x, m⟩ := by simp [labI, atom, k, m]
variable [Fintype W] [Fintype G]
theorem cyl_I : Cyl (· ∈ U) (labI (G := G) (a := a) U c) := by
  intro z v u p k
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair (α := {y // y ∈ z}) (β := U) (f := fun y => ⟨y.1.2, (u _ y.2).2⟩) (g := fun y => ⟨y.1.1, (u _ y.2).1⟩)
    (fun x y e => have e := congrArg Subtype.val e; Subtype.ext (Prod.ext ((p _ x.2 _ y.2).2 e) e))
    (fun x y e => have e := congrArg Subtype.val e; Subtype.ext (Prod.ext e ((p _ x.2 _ y.2).1 e)))
  refine card_le_card_of_injOn (fun o => (o.1, o.2 ∘ s)) (fun o m => ?_) fun o _ o' _ e => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m ⊢
    rw [← m]; refine List.map_congr_left fun y my => ?_
    by_cases q : cst y.1 = true ∨ cst y.2 = true
    · have e := k y my q; have q : cst y.1 = true := q.elim id (e ▸ id)
      rw [← e, coded_I _ _ _ _ q, coded_I _ _ _ _ q]
    · simp only [not_or, Bool.not_eq_true] at q
      rw [labI_mem _ q.2 (u y my).2, labI_mem _ q.1 (u y my).1]; exact congrArg o.2 (hs ⟨y, my⟩)
  · injection e with e1 e2; exact Prod.ext e1 (s.surjective.injective_comp_right e2)
/-- S is closed under arguments, lies in U, and its hashes sit at distinct points -/
structure Apart (l : Term → W) (S : Term → Prop) : Prop where
  sub : ∀ x, S x → x ∈ U
  cl : ∀ g x, S (.h g x) → ∀ y ∈ x.args, S y
  pt : ∀ g x g' x', S (.h g x) → S (.h g' x') → mkPt (a := a) tg g (x.args.map l) = mkPt tg g' (x'.args.map l) → Term.h g x = .h g' x'
def ptOf (l : Term → W) : Term → Option (Pt W G a) | .h g x => some (mkPt tg g (x.args.map l)) | _ => none
noncomputable def swap (l : Term → W) (S : Term → Prop) (o : Om W G a U) : Om W G a U :=
  (fun p => if h : ∃ x : U, S x ∧ ptOf tg l x = some p then o.2 h.choose else o.1 p, fun x => if S x then ((ptOf tg l x).map o.1).getD (o.2 x) else o.2 x)
variable {U c tg}
theorem swap_pt {l S} (h : Apart (a := a) U tg l S) (o : Om W G a U) {x : U} {p} (s : S x) (e : ptOf tg l x = some p) : (swap U tg l S o).1 p = o.2 x := by
  have k : ∃ x : U, S x ∧ ptOf tg l x = some p := ⟨x, s, e⟩
  simp only [swap, dif_pos k]
  have := k.choose_spec; generalize k.choose = y at this ⊢; obtain ⟨x, _⟩ := x; obtain ⟨y, _⟩ := y
  cases x <;> cases e; cases y <;> first | cases this.2; done | exact congrArg o.2 (Subtype.ext (h.pt _ _ _ _ this.1 s (Option.some.inj this.2)))
theorem swap_swap {l S} (h : Apart (a := a) U tg l S) (o : Om W G a U) : swap U tg l S (swap U tg l S o) = o := by
  refine Prod.ext (funext fun p => ?_) (funext fun x => ?_)
  · by_cases k : ∃ x : U, S x ∧ ptOf tg l x = some p
    · obtain ⟨x, s, e⟩ := k; rw [swap_pt h _ s e]; simp [swap, s, e]
    · simp only [swap, dif_neg k]
  · by_cases s : S x
    · cases e : ptOf (a := a) tg l x
      · simp [swap, e]
      · have := swap_pt h o s e; conv => lhs; rw [swap]
        simpa [s, e] using this
    · simp [swap, s]
/-- FRESH: the swap carries the ideal labels of S to real ones -/
theorem swap_lab {S} {o : Om W G a U} (h : Apart (a := a) U tg (labI U c o) S) : ∀ x, (S x → labR U c tg (swap U tg (labI U c o) S o) x = labI U c o x) ∧
    ((∀ y ∈ x.args, S y) → ∀ y ∈ x.args, labR U c tg (swap U tg (labI U c o) S o) y = labI U c o y) := by
  have at_ : ∀ x, ptOf (a := a) tg (labI U c o) x = none → labR U c tg (swap U tg (labI U c o) S o) x = labI U c o x := fun x e => by
    rw [labR_atom _ _ _ _ (by rintro _ _ rfl; cases e)]; simp [labI, atom, swap, show ptOf tg (atom U c o.2) x = none from e]
  intro x; induction x with
  | nil => exact ⟨fun _ => at_ _ rfl, fun _ => nofun⟩
  | cons x r p q => exact ⟨fun _ => at_ _ rfl, fun k => List.forall_mem_cons.2 ⟨p.1 (k _ (.head _)), q.2 fun y m => k y (.tail _ m)⟩⟩
  | h g x p =>
    have k : S (.h g x) → labR U c tg (swap U tg (labI U c o) S o) (.h g x) = labI U c o (.h g x) := fun s => by
      rw [labR_h, List.map_congr_left (p.2 (h.cl g x s)), swap_pt h o (x := ⟨_, h.sub _ s⟩) s rfl, labI_mem _ rfl]
    exact ⟨k, fun s y m => by cases List.mem_singleton.1 m; exact k (s _ m)⟩
  | _ => exact ⟨fun _ => at_ _ rfl, fun _ y m => by cases List.mem_singleton.1 m; exact at_ _ rfl⟩
/-- Ideal points whose stopping set S is apart inject into real points with the same labels on S. -/
theorem ideal_real (S : (Term → W) → Term → Prop) (Gd E : (Term → W) → Prop) (ap : ∀ l, Coded c l → Gd l → Apart (a := a) U tg l (S l))
    (st : ∀ l l', Coded c l → Coded c l' → Gd l → (∀ x, S l x → l' x = l x) → S l' = S l ∧ E l') :
    #{o : Om W G a U | Gd (labI U c o)} ≤ #{o : Om W G a U | E (labR U c tg o)} := by
  have k := fun (o : Om W G a U) (g : Gd (labI U c o)) x => (swap_lab (ap _ (coded_I U c o) g) x).1
  have s := fun o g => st _ _ (coded_I U c o) (coded_R U c tg _) g (k o g)
  refine card_le_card_of_injOn (fun o => swap U tg (labI U c o) (S (labI U c o)) o) (fun o m => ?_) fun o m o' m' e => ?_ <;>
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at *
  · exact (s o m).2
  · have e1 : S (labI U c o') = S (labI U c o) := by rw [← (s o m).1, ← (s o' m').1, e]
    have h := ap _ (coded_I U c o) m
    have e2 : ∀ x, S (labI U c o) x → ptOf (a := a) tg (labI U c o') x = ptOf tg (labI U c o) x := fun x q => by
      cases x <;> try rfl
      refine congrArg (fun z => some (mkPt tg _ z)) (List.map_congr_left fun y my => ?_)
      have := h.cl _ _ q y my; rw [← k o m y this, ← k o' m' y (e1 ▸ this), e]
    have e3 : swap U tg (labI U c o') (S (labI U c o)) o' = swap U tg (labI U c o) (S (labI U c o)) o' := by
      have : ∀ p, (fun x : U => S (labI U c o) x ∧ ptOf (a := a) tg (labI U c o') x = some p) = fun x : U => S (labI U c o) x ∧ ptOf tg (labI U c o) x = some p :=
        fun p => funext fun x => propext (and_congr_right fun q => by rw [e2 _ q])
      refine Prod.ext (funext fun p => by simp only [swap, this]) (funext fun x => ?_)
      simp only [swap]; split; rw [e2 _ ‹_›]; rfl
    rw [e1, e3] at e; rw [← swap_swap h o, e, swap_swap h]
/-- Collisions with a word not yet read. A x y does not depend on the label of x. -/
theorem pairs (A : Term → Term → (Term → W) → Prop) (B : Nat)
    (inv : ∀ x y l l', Coded c l → Coded c l' → A x y l → (∀ z, z ≠ x → l' z = l z) → A x y l') (dom : ∀ x y l, Coded c l → A x y l → x ∈ U ∧ y ∈ U ∧ cst x = false ∧ x ≠ y)
    (sz : ∀ l, Coded c l → #{p ∈ U ×ˢ U | A p.1 p.2 l} ≤ B) :
    #{o : Om W G a U | ∃ x y, A x y (labI U c o) ∧ labI U c o x = labI U c o y} * Fintype.card W ≤ B * Fintype.card (Om W G a U) := by
  have each : ∀ p ∈ U ×ˢ U, #{o : Om W G a U | A p.1 p.2 (labI U c o) ∧ labI U c o p.1 = labI U c o p.2} * Fintype.card W ≤ #{o : Om W G a U | A p.1 p.2 (labI U c o)} := by
    rintro ⟨x, y⟩ m; have mx : x ∈ U := (mem_product.1 m).1
    have up : ∀ (o : Om W G a U) w z, z ≠ x → labI U c (o.1, Function.update o.2 ⟨x, mx⟩ w) z = labI U c o z := fun o w z n => by
      simp only [labI, atom]; split; rfl; split; exact Function.update_of_ne (fun e => n (congrArg Subtype.val e)) _ _; rfl
    rw [← card_univ (α := W), ← card_product]
    refine card_le_card_of_injOn (fun q => (q.1.1, Function.update q.1.2 ⟨x, mx⟩ q.2)) (fun q m => ?_) ?_
    · simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m ⊢
      exact inv _ _ _ _ (coded_I U c _) (coded_I U c _) m.1.1 (up _ _)
    · rintro ⟨o, w⟩ m ⟨o', w'⟩ m' e
      simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m m' e
      have d := dom _ _ _ (coded_I U c o) m.1.1
      have ey := (up o w y d.2.2.2.symm).symm.trans (e ▸ up o' w' y d.2.2.2.symm)
      have ex := m.1.2.trans (ey.trans m'.1.2.symm); rw [labI_mem _ d.2.2.1 mx, labI_mem _ d.2.2.1 mx] at ex
      injection e with e1 e2
      refine Prod.ext (Prod.ext e1 (funext fun s => ?_)) (by simpa using congrFun e2 ⟨x, mx⟩)
      by_cases q : s = ⟨x, mx⟩
      · exact q ▸ ex
      · simpa [q] using congrFun e2 s
  calc _ ≤ (∑ p ∈ U ×ˢ U, #{o : Om W G a U | A p.1 p.2 (labI U c o) ∧ labI U c o p.1 = labI U c o p.2}) * Fintype.card W := by
        refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun o m => ?_) card_biUnion_le)
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at m ⊢
        obtain ⟨x, y, p, q⟩ := m; have d := dom _ _ _ (coded_I U c o) p
        exact ⟨(x, y), mem_product.2 ⟨d.1, d.2.1⟩, p, q⟩
    _ ≤ ∑ p ∈ U ×ˢ U, #{o : Om W G a U | A p.1 p.2 (labI U c o)} := by rw [sum_mul]; exact sum_le_sum each
    _ = ∑ o : Om W G a U, #{p ∈ U ×ˢ U | A p.1 p.2 (labI U c o)} := by simp only [card_filter]; exact sum_comm
    _ ≤ _ := by rw [Nat.mul_comm]; exact sum_le_card_nsmul _ _ _ fun o _ => sz _ (coded_I U c o)
end LedgerRules.Law
#print axioms LedgerRules.Law.cyl_I
#print axioms LedgerRules.Law.ideal_real
#print axioms LedgerRules.Law.pairs
