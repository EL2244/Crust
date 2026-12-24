import Graupel.Proof.SignLabelLab
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools)
open Common (Gains Game Layer)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure fixed_told fixed_serve with_map with_call with_via)
open Common.Reprogram (unif_prod)
variable {Q σ β S : Type} {R : Q → Type} (C : Caps) (E : Engine)

theorem Tied.eqs {α : Type} {S : α → β → Prop} {p p' : PMF α} {q q' : PMF β} (e : p = p') (e' : q = q') (h : Tied S p' q') :
    Tied S p q := e ▸ e' ▸ h
instance : ∀ z : Inner, Countable z.Ans
  | .inl (.h _) => inferInstanceAs (Countable Out)
  | .inl (.hide ..) => inferInstanceAs (Countable Fine)
  | .inr _ => inferInstanceAs (Countable LockMatrix)
abbrev Whole := Two Inner.Ans fun _ : Label => Cell
def seen : (z : Mid) → Whole z → z.Ans | .inl _, y => y | .inr z, y => shows z y
def Fits (W : σ → (Label → Option Cell) → Prop) (K : GeneratorSeed) (x : Batch) (c : ℕ) (U : Label → Option Cell)
    (a : Option (Dig × List E.Block × σ)) (b : Made x × Sheet Label Cell) : Prop := (a = none ∧ b = (none, c, U)) ∨
  ∃ u α s U', a = some (u, List.ofFn fun i => E.generate K (α i), s) ∧ b = (some (u, α), c + x.nb + 1, U') ∧ W s U'

def rewritten (μ : PMF (Streams × β)) (x : Batch) (T : Marks) : PMF (Dig × List β × Marks) :=
  (unif (Dig × Dig)).bind fun d => (each (x.nb + 1) fun _ => (unif Seed).bind fun n => μ.map (n, ·)).map fun r =>
    (d.1, List.ofFn fun b => (r b).2.2, (List.finRange _).foldl (fun T b =>
      update (update T (named x d.2 b) (some (r b).1)) (.gen (r b).1) (some (r b).2.1)) (update T (spot x d.1) (some d.2)))
theorem told_rewrite (a : (x : Q) → PMF (R x)) (make : Prog Q R (Streams × β)) (x T) :
    told a (rewrite make x T) = rewritten (told a make) x T := by
  simp only [rewrite, told_bind, told_sample, told_each, told_map, told_pure]; rfl
def making (real : Bool) (K : GeneratorSeed) : PMF (Streams × E.Block) :=
  (unif Streams).bind fun α => (if real then pure (E.generate K α) else E.dist).map (α, ·)
def marks (T : Marks) : (z : Mid) → Prog Mid Mid.Ans z.Ans
  | .inl z => call (Sum.inl z)
  | .inr z => T.read (fun z => call (Sum.inr z)) z
def mixing (real : Bool) (K : GeneratorSeed) (x : Batch) (c : ℕ) (T : Marks) : Prog Mid Mid.Ans (Option (Dig × List E.Block × Marks)) :=
  sample (if c + x.nb < C.blocks then (rewritten (making E real K) x T).map some else .pure none)
theorem Tied.onto {α β : Type} {p : PMF α} {q : PMF β} {f : β → α} (h : q.map f = p) : Tied (fun a b => a = f b) p q := by
  simpa only [PMF.map_id, h] using Tied.maps (S' := fun a b => a = f b) (p := q) (f := f) (g := id) fun _ => rfl
def Shown (T : Marks) (U : Label → Option Cell) : Prop := ∀ z, T z = (U z).map (shows z)
theorem Shown.put {T U} (h : Shown T U) (z : Label) (y : Cell) : Shown (update T z (some (shows z y))) (update U z (some y)) :=
  fun w => by
    by_cases e : w = z
    · subst e; simp
    · rw [update_of_ne e, update_of_ne e, h]
end Graupel.Proof.Sign.Labels
