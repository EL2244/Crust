import Ogive.Proof.Pairs.CellsLaw
import Ogive.Proof.Terms.Values
import Common.Tools.Mean
/-! # A family of cells between the two hosts: a nonce is one cell, and so is a commitment -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (failLaw)
variable {slots : Bool} {Γ : Setting} (A : Mat) (s : Pair)

def Hd.kept : Hd slots Γ → Prop | com .. | str _ _ (.nonce ..) => False | _ => True
abbrev Rest (slots : Bool) (Γ : Setting) := Ora slots Γ ⊕ {h : Hd slots Γ // h.kept}
abbrev Rest.Ans : Rest slots Γ → Type := Two Ogive.Ora.Ans fun h => h.1.V
def Rest.law : (z : Rest slots Γ) → PMF z.Ans := Common.laws Ogive.Ora.law fun h => h.1.law
inductive Spot (slots : Bool) (Γ : Setting) | com (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (a K : ℕ) | nonce (pid : Hash) (S : Seats slots Γ) (j : ℕ)
abbrev Spot.Ans : Spot slots Γ → Type | com .. => Hash × Pads Γ | nonce .. => Option Pair
abbrev Spot.Y : Spot slots Γ → Type | com .. => Hash × Pads Γ | nonce .. => Bool
abbrev Spot.Y' : Spot slots Γ → Type | com .. => Hash × Pads Γ | nonce .. => Pair
def Spot.law : (x : Spot slots Γ) → PMF x.Ans | com .. => commitLaw Γ | nonce .. => Γ.D.coins.map (Γ.D.nonce A)
def Spot.μ : (x : Spot slots Γ) → PMF x.Y | com .. => commitLaw Γ | nonce .. => failLaw (.pairs slots) Γ A
def Spot.μ' : (x : Spot slots Γ) → PMF x.Y' | com .. => commitLaw Γ | nonce .. => Γ.D.nonceLaw A
abbrev Between (slots : Bool) (Γ : Setting) := Rest slots Γ ⊕ Spot slots Γ
abbrev Between.Ans : Between slots Γ → Type := Two Rest.Ans Spot.Ans
def Between.law : (z : Between slots Γ) → PMF z.Ans := Common.laws Rest.law (Spot.law A)
instance countableHandle (h : Hd slots Γ) : Countable h.V := by cases h <;> infer_instance
instance countableBetween (z : Between slots Γ) : Countable z.Ans := by rcases z with (z | h) | (_ | _) <;> infer_instance
instance countableCells (c : Cell slots Γ) : Countable c.Ans := by cases c <;> infer_instance

/-! ## From the cells of handles -/
def toBox : Between slots Γ → (terms slots Γ A s).Z ⊕ (terms slots Γ A s).H
  | .inl (.inl z) => .inl z | .inl (.inr h) => .inr h.1 | .inr (.com pid S p a K) => .inr (.com pid S p a K)
  | .inr (.nonce pid S j) => .inr (.str pid S (.nonce pid j))
def ofBox : (z : Between slots Γ) → Two (terms slots Γ A s).W (terms slots Γ A s).V (toBox A s z) → z.Ans
  | .inl (.inl _), x => x | .inl (.inr _), x => x | .inr (.com ..), x => x | .inr (.nonce ..), x => Γ.D.nonce A x
theorem toBox_injective : Injective (toBox (slots := slots) (Γ := Γ) A s) := by
  rintro ((z | ⟨h, m⟩) | (_ | _)) ((z' | ⟨h', m'⟩) | (_ | _)) e <;> cases e <;> first | rfl | exact m.elim | exact m'.elim
theorem keeps_box (p : Prog (Between slots Γ) Between.Ans Bool) : ∃ q : (terms slots Γ A s).Code Bool,
    lazy (Common.laws (terms slots Γ A s).ν (terms slots Γ A s).μ) q (fun _ => none) = lazy (Between.law A) p (fun _ => none) ∧
    ∀ G, fixed G q = fixed (fun z => ofBox A s z (G (toBox A s z))) p := by
  refine ⟨_, tables.1 _ _ _ _ _ _ _ (toBox A s) (ofBox A s) p (toBox_injective A s) ?_, fun G => ?_⟩
  · rintro ((z | h) | (_ | _)); exacts [PMF.map_id _, PMF.map_id _, PMF.map_id _, rfl]
  · rw [fixed_route G fun z => noDraw_map _ (noDraw_call _)]; simp only [eval_map, eval_call]

/-! ## To the cells of the front -/
def shear (c : Fin 64 → Γ.ρ.Half) (K : ℕ) (x : Hash × Pads Γ) : Hash × Pads Γ := (x.1, fun t => if t.val < K then (x.2 t).map (· - c t) else x.2 t)
def merge (K : ℕ) (x : (Hash × Pads Γ) × (Hash × Pads Γ)) : Hash × Pads Γ := (x.1.1, fun t => if t.val < K then x.1.2 t else x.2.2 t)
theorem commitLaw_eq : commitLaw Γ = (unif Hash).bind fun h => (each 64 fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half)).map (h, ·) := rfl
theorem shear_keeps (c : Fin 64 → Γ.ρ.Half) (K : ℕ) : (commitLaw Γ).map (shear c K) = commitLaw Γ := by
  have one (d : Γ.ρ.Half) : (unless' Γ.D.noPad (unif Γ.ρ.Half)).map (Option.map (· - d)) = unless' Γ.D.noPad (unif Γ.ρ.Half) := by
    refine (PMF.map_bind ..).trans (congrArg _ (funext fun b => ?_))
    cases b
    · refine (PMF.map_comp ..).trans ?_
      show (unif Γ.ρ.Half).map (some ∘ (· - d)) = (unif Γ.ρ.Half).map some
      rw [← PMF.map_comp]; exact congrArg _ (unif_map_equiv (Equiv.subRight d))
    · exact PMF.pure_map ..
  have all := each_mapped 64 (fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half)) fun t y => if t.val < K then y.map (· - c t) else y
  have e : (fun t : Fin 64 => (unless' Γ.D.noPad (unif Γ.ρ.Half)).map fun y => if t.val < K then y.map (· - c t) else y) =
      fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half) := funext fun t => by
    split_ifs; exacts [one _, PMF.map_id _]
  rw [e] at all
  rw [commitLaw_eq, PMF.map_bind]
  refine congrArg _ (funext fun h => ?_)
  conv_rhs => rw [← all]
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem merge_keeps (K : ℕ) : ((commitLaw Γ).bind fun y => (commitLaw Γ).map (y, ·)).map (merge K) = commitLaw Γ := by
  have all := each_zip 64 (fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half)) (fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half)) fun t y y' => if t.val < K then y else y'
  have e : (fun t : Fin 64 => (unless' Γ.D.noPad (unif Γ.ρ.Half)).bind fun y => (unless' Γ.D.noPad (unif Γ.ρ.Half)).map fun y' => if t.val < K then y else y') =
      fun _ => unless' Γ.D.noPad (unif Γ.ρ.Half) := funext fun t => by
    split_ifs
    · exact (congrArg _ (funext fun y => PMF.map_const _ y)).trans (PMF.bind_pure _)
    · exact (PMF.bind_const ..).trans (PMF.map_id _)
  rw [e] at all
  rw [commitLaw_eq]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, comp_def, merge, PMF.bind_const]
  refine congrArg _ (funext fun h => ?_)
  conv_rhs => rw [← all]
  simp only [PMF.map_bind, PMF.map_comp, comp_def]
theorem fail_keeps : ((failLaw (.pairs slots) Γ A).bind fun b => (Γ.D.nonceLaw A).map (b, ·)).map (fun x => if x.1 then none else some x.2) =
    Γ.D.coins.map (Γ.D.nonce A) := by
  have e : failLaw (.pairs slots) Γ A = (Γ.D.coins.map (Γ.D.nonce A)).map Option.isNone := by
    rw [PMF.map_comp]
    refine congrArg Γ.D.coins.bind (funext fun c => Eq.trans ?_ (PMF.bind_const Γ.D.noise _))
    exact congrArg Γ.D.noise.bind (funext fun n => congrArg PMF.pure (by cases h : Γ.D.nonce A c <;> simp [h]))
  rw [e, PMF.map_bind]
  simp only [PMF.map_comp]
  exact (congrArg (PMF.bind · _) (PMF.map_comp ..).symm).trans (split_sure _)
def shearBy : (z : Between slots Γ) → Prog (Between slots Γ) Between.Ans {f : z.Ans → z.Ans // (Between.law A z).map f = Between.law A z}
  | .inr (.com pid S p a K) => (fun y => ⟨shear (fun t => partFrom (slots := slots) A (y t) p) K, shear_keeps _ K⟩) <$>
      each 64 fun t => if t.val < K then Common.call (R := Between.Ans) (.inr (.nonce pid S (a + t))) else pure none
  | _ => pure ⟨id, PMF.map_id _⟩
def Lower : Between slots Γ → Prop | .inr (.com ..) => False | _ => True
def joined : (z : Between slots Γ) → Two Rest.Ans (fun x : Spot slots Γ => x.Y × x.Y') z → z.Ans
  | .inl _, x => x | .inr (.com _ _ _ _ K), x => merge K x | .inr (.nonce ..), x => if x.1 then none else some x.2
def toCell : Rest slots Γ ⊕ Spot slots Γ ⊕ Spot slots Γ → Cell slots Γ
  | .inl (.inl z) => .base z | .inl (.inr h) => .own h.1 | .inr (.inl (.com pid S p a K)) => .first pid S p a K | .inr (.inl (.nonce pid S j)) => .fail pid S j
  | .inr (.inr (.com pid S p a K)) => .rest pid S p a K | .inr (.inr (.nonce pid S j)) => .nonce pid S j
def ofCell : (z : Rest slots Γ ⊕ Spot slots Γ ⊕ Spot slots Γ) → (toCell z).Ans → Two Rest.Ans (Two Spot.Y Spot.Y') z
  | .inl (.inl _), x => x | .inl (.inr _), x => x | .inr (.inl (.com ..)), x => x | .inr (.inl (.nonce ..)), x => x
  | .inr (.inr (.com ..)), x => x | .inr (.inr (.nonce ..)), x => x
theorem toCell_injective : Injective (toCell (slots := slots) (Γ := Γ)) := by
  rintro ((z | ⟨h, m⟩) | (_ | _) | (_ | _)) ((z' | ⟨h', m'⟩) | (_ | _) | (_ | _)) e <;> cases e <;> rfl
/-- The table between, from the cells of the front. -/
def midOf (g : (c : Cell slots Γ) → c.Ans) : (z : Between slots Γ) → z.Ans
  | .inl (.inl z) => g (.base z) | .inl (.inr h) => g (.own h.1) | .inr (.com pid S p a K) => eval g (comOf A pid S p a K)
  | .inr (.nonce pid S j) => eval g (nonceOf pid S j)
theorem eval_cell (g : (c : Cell slots Γ) → c.Ans) (c : Cell slots Γ) : eval g (cell c) = g c := rfl
theorem eval_nonceOf (g : (c : Cell slots Γ) → c.Ans) (pid S j) :
    eval g (nonceOf pid S j) = if (g (.fail pid S j) : Bool) then none else some (g (.nonce pid S j) : Pair) := by
  rw [nonceOf, eval_bind]
  show Hop.eval g (if (g (.fail pid S j) : Bool) = true then _ else _) = _
  split_ifs <;> rfl
theorem keeps_cells (p : Prog (Between slots Γ) Between.Ans Bool) : ∃ q : OnCells slots Γ Bool,
    lazy (Between.law A) p (fun _ => none) true = lazy (Cell.law A) q (fun _ => none) true ∧ ∀ g, fixed g q = fixed (midOf A g) p := by
  have only (z : Between slots Γ) : OnlyAt Lower (shearBy A z) := by
    rcases z with _ | _ | _
    exacts [trivial, OnlyAt.bind (OnlyAt.each fun t => by split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]) fun _ => trivial, trivial]
  have a := lazy_sheared (φ := shearBy A) only (by rintro g (_ | _ | _) m; exacts [rfl, m.elim, rfl]) p
  have b := tables.1 _ _ _ _ (Two Rest.Ans fun x : Spot slots Γ => x.Y × x.Y') (Between.law A)
    (Common.laws Rest.law fun x => (Spot.μ A x).bind fun y => (Spot.μ' A x).map (y, ·)) id joined (p.via (sheared _ (shearBy A))) injective_id (by
      rintro (_ | _ | _); exacts [PMF.map_id _, merge_keeps _, fail_keeps A])
  have c := tables.2.2.1 _ _ _ _ Rest.law _ _ (Spot.μ A) (Spot.μ' A) ((p.via (sheared _ (shearBy A))).via fun z => joined z <$> Common.call (id z))
  have d := tables.1 _ _ _ _ _ (Common.laws Rest.law (Common.laws (Spot.μ A) (Spot.μ' A))) (Cell.law A) toCell ofCell
    (((p.via (sheared _ (shearBy A))).via fun z => joined z <$> Common.call (id z)).via halved) toCell_injective (by
      rintro ((_ | _) | (_ | _) | (_ | _)) <;> exact PMF.map_id _)
  refine ⟨_, a.trans (congrArg (· true) (d.trans (c.trans b)).symm), fun g => ?_⟩
  rw [fixed_route g fun z => noDraw_map _ (noDraw_call _), fixed_route _ (by rintro (_ | _) <;> intro _; exacts [trivial, fun _ => trivial]),
    fixed_route (r := fun z => joined z <$> Common.call (id z)) _ fun z => noDraw_map _ (noDraw_call _), fixed_route (r := sheared _ (shearBy A)) _ fun z =>
      noDraw_bind (only z).noDraw fun _ => noDraw_map _ (noDraw_call _)]
  refine congrArg (fixed · p) (funext ?_)
  rintro ((z | h) | ⟨pid, S, l, a, K⟩ | ⟨pid, S, j⟩)
  · rfl
  · rfl
  · simp only [sheared, shearBy, midOf, comOf, eval_bind, eval_map, eval_each, eval_call, eval_pure, shear]
    refine Prod.ext rfl (funext fun t => ?_)
    by_cases m : t.val < K
    · simp only [m, if_true, eval_call, eval_nonceOf]; exact congrArg (Option.map _) (if_pos m)
    · simp only [m, if_false]; exact if_neg m
  · exact (eval_nonceOf g pid S j).symm
end Ogive.Pairs.Sym
