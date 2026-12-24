import Graupel.Proof.SignLabelLab
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools)
open Common.Hop (Tables)
open Common (Gains Game Layer onBelow)
open Graupel.Lock (told told_map told_via fixed_told fixed_serve own_of calls_none)
open Common (via_call via_sample via_each)
variable {Q Z γ ρ σ : Type} {R : Q → Type} {V : Z → Type} (C : Caps) (E : Engine)

theorem layer_tied (T : Tables) {I α I' Q' α' Z₀ Z₁ σ₀ σ₁ : Type} {R' : Q' → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}
    [∀ z, Countable (Two V₀ V₁ z)] {ν : (z : Z) → PMF (V z)} {ν₀ : (z : Z₀) → PMF (V₀ z)} {ν₁ : (z : Z₁) → PMF (V₁ z)}
    (e : Z → Z₀ ⊕ Z₁) (m : (z : Z) → Two V₀ V₁ (e z) → V z) (inj : Injective e) (law : ∀ z, (laws ν₀ ν₁ (e z)).map (m z) = ν z)
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f₀ : I' → Prog (Q' ⊕ Z₀) (Two R' V₀) (I × σ₀)} {h₀ : (x : Q) → σ₀ → Prog (Q' ⊕ Z₀) (Two R' V₀) (R x × σ₀)}
    {l₀ : α → σ₀ → Prog (Q' ⊕ Z₀) (Two R' V₀) α'} {f₁ : Prog Z₁ V₁ (I' × σ₁)} {h₁ : (x : Q') → σ₁ → Prog Z₁ V₁ (R' x × σ₁)}
    {l₁ : α' → σ₁ → Prog Z₁ V₁ Bool} (Rel : σ → σ₀ → σ₁ → Prop)
    (first : ∀ g, Tied (fun a b => a.1 = b.1.1 ∧ Rel a.2 b.1.2 b.2) (fixed (fun z => m z (g (e z))) f)
      ((fixed (fun z => g (.inr z)) f₁).bind fun y => lawWith (fun y t => fixed g (under V₀ h₁ y t)) (f₀ y.1) y.2))
    (step : ∀ g x s s₀ s₁, Rel s s₀ s₁ → Tied (fun a b => a.1 = b.1.1 ∧ Rel a.2 b.1.2 b.2) (fixed (fun z => m z (g (e z))) (h x s))
      (lawWith (fun y t => fixed g (under V₀ h₁ y t)) (h₀ x s₀) s₁))
    (last : ∀ g a s s₀ s₁, Rel s s₀ s₁ → fixed (fun z => m z (g (e z))) (l a s) =
      (lawWith (fun y t => fixed g (under V₀ h₁ y t)) (l₀ a s₀) s₁).bind fun r => fixed (fun z => g (.inr z)) (l₁ r.1 r.2)) (A) :
    (Game.on ν f h l).chance A = (Game.on ν₁ f₁ h₁ l₁).chance (Layer.run ⟨σ₀, Z₀, V₀, ν₀, f₀, h₀, l₀⟩ A) := by
  rw [comp_on]
  refine on_tied T e m inj law (fun s (t : σ₀ × σ₁) => Rel s t.1 t.2) (fun g => ?_) (fun g x s t r => ?_) (fun g a s t r => ?_) A
  · simp only [fixed_bind, fixed_map, fixed_second, fixed_serve, ← PMF.map_bind]
    simpa only [PMF.map_id] using (first g).map (f := id) fun _ _ u => u
  · simp only [Law.nest, fixed_map, fixed_serve]
    simpa only [PMF.map_id] using (step g x s _ _ r).map (f := id) fun _ _ u => u
  · simp only [fixed_bind, fixed_second, fixed_serve]; exact last g a s _ _ r
def bare (k : Holder) : Code Inner.Ans Inner.Ans E.Block Unit Unit Unit := real C E call (fun _ => call) (fun _ _ _ => pure none) k
def trying (k : Holder) (u : Use) (t : Tries E.Block) : Prog Inner Inner.Ans (Option u.Value × Tries E.Block × Unit) :=
  (bare C E k).serve C k.pk (.use u) (t, ())
def closing (k : Holder) (o : Output) (t : Tries E.Block) : Prog Inner Inner.Ans Bool := (bare C E k).forges k.pk o (t, ())
def after {β : Type} (t r : Tries β) : Tries β := { r with blocks := t.blocks }
variable (up : (z : Inner) → Prog Q R z.Ans) (ora : σ → (z : Z) → Prog Q R (V z))
  (more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))) (k : Holder)
theorem real_use (u : Use) (t : Tries E.Block) (s : σ) : (real C E up ora more k).serve C k.pk (.use u) (t, s) =
    (fun r => (r.1, after t r.2.1, s)) <$> (trying C E k u t).via up := by
  unfold trying
  cases u with
  | moment x =>
    simp only [Code.serve]
    split
    · split_ifs
      · cases x.m
        · simp only [bare, real, Hop.via_map, via_sample, Functor.map_map]; rfl
        · simp only [bare, real, digest, arm, balls, Hop.via_bind, Hop.via_map, Hop.via_pure, via_call, via_sample, via_each, _root_.map_bind,
            map_pure, LawfulMonad.bind_assoc, pure_bind, bind_map_left]
          refine bind_congr fun _ => bind_congr fun _ => bind_congr fun y => bind_congr fun o => bind_congr fun c => ?_
          cases firstGood c <;> simp only [keep, Option.map, Option.elim, Hop.via_map, Hop.via_pure, via_call, pure_bind, bind_map_left] <;> rfl
      · rfl
    · rfl
  | lock x =>
    simp only [Code.serve]
    split
    · simp only [bare, real, locked, covered, Hop.via_bind, Hop.via_map, via_call, via_sample, via_each, Functor.map_map, _root_.map_bind]
      rfl
    · rfl
theorem real_forges (o : Output) (t : Tries E.Block) (s : σ) :
    (real C E up ora more k).forges k.pk o (t, s) = (closing C E k o t).via up := by
  cases o; · rfl
  simp only [closing, Code.forges, Option.elim, bare, real, verify, recompute, digest, Hop.via_bind, Hop.via_pure, via_call]
variable {up} {a : (x : Q) → PMF (R x)} {G : (z : Inner) → z.Ans} (h : ∀ z, told a (up z) = .pure (G z))
include h
theorem told_use (u : Use) (t : Tries E.Block) (s : σ) : told a ((real C E up ora more k).serve C k.pk (.use u) (t, s)) =
    (fixed G (trying C E k u t)).map fun r => (r.1, after t r.2.1, s) := by
  rw [real_use, told_map, told_via, fixed_told, funext h]
theorem told_forges (o : Output) (t : Tries E.Block) (s : σ) :
    told a ((real C E up ora more k).forges k.pk o (t, s)) = fixed G (closing C E k o t) := by
  rw [real_forges, told_via, fixed_told, funext h]
omit h

abbrev Up := Prog (Lab ⊕ Inner) (Two Lab.Reply Inner.Ans)
def inward (z : Inner) : Up z.Ans := call (Sum.inr z)
end Graupel.Proof.Sign.Labels
