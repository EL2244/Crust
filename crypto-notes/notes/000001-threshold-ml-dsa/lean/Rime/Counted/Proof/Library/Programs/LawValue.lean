import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Library.Programs.LawSplit
import Rime.Counted.Proof.Library.Run.Same
import Rime.Counted.Proof.Library.TightLaw
open Common Cost
noncomputable section
namespace Rime.Counted.Library.Programs
open Classical Function Shared.Games Shared.GamesRime Common Cost.Tight
open Common (Layer)
open Quantum (Same)
open scoped ENNReal
variable {I Q α β γ σ I' Q' α' I'' Q'' α'' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V' : Z' → Type}

def worth (F : (z : Z) → V z) : Prog Z V β → Option β | .ret a => some a | .draw .. => none | .ask z k => worth F (k (F z))
variable {A : (x : Q') → R' x → Prop} {F : (z : Z) → V z}
theorem worth_bind (p : Prog Z V β) (k : β → Prog Z V γ) : worth F (p.bind k) = (worth F p).bind fun a => worth F (k a) := by
  induction p with
  | ret => rfl
  | draw => rfl
  | ask x f ih => exact ih _
theorem worth_map {p : Prog Z V β} {a} (h : worth F p = some a) (f : β → γ) : worth F (f <$> p) = some (f a) :=
  (worth_bind p _).trans (by rw [h]; rfl)
theorem worth_each : ∀ {n : ℕ} {f : Fin n → Prog Z V β} {v : Fin n → β}, (∀ i, worth F (f i) = some (v i)) → worth F (each n f) = some v
  | 0, _, _, _ => congrArg some (Subsingleton.elim _ _)
  | n + 1, f, v, h => by
    refine (worth_bind (f 0) _).trans ?_
    rw [h 0]
    exact (worth_map (worth_each fun i => h i.succ) _).trans (congrArg some (Fin.cons_self_tail v))
inductive Returns (A : (x : Q') → R' x → Prop) (F : (z : Z) → V z) : Prog (Q' ⊕ Z) (Two R' V) β → β → Prop
  | ret {a} : Returns A F (.ret a) a
  | own {z k a} : Returns A F (k (F z)) a → Returns A F (.ask (.inr z) k) a
  | down {x k r a} : A x r → Returns A F (k r) a → Returns A F (.ask (.inl x) k) a
namespace Returns
variable {p : Prog (Q' ⊕ Z) (Two R' V) β} {a : β}
theorem value (h : Returns (fun _ _ => False) F p a) : valueBy F p = some a := by
  induction h with
  | ret => rfl
  | own _ ih => exact ih
  | down e => exact e.elim
theorem bind {k : β → Prog (Q' ⊕ Z) (Two R' V) γ} {c} (h : Returns A F p a) (u : Returns A F (k a) c) : Returns A F (p.bind k) c := by
  induction h with
  | ret => exact u
  | own _ ih => exact .own (ih u)
  | down e _ ih => exact .down e (ih u)
theorem map (h : Returns A F p a) (f : β → γ) : Returns A F (f <$> p) (f a) := h.bind .ret
theorem side : ∀ {p : Prog Z V β} {a}, worth F p = some a → Returns A F (p.via fun y => call (R := Two R' V) (Sum.inr y)) a
  | .ret _, _, h => by cases h; exact .ret
  | .ask _ _, _, h => .own (side h)
theorem through {route : (z : Z) → Prog Z' V' (V z)} {F' : (z : Z') → V' z} (e : ∀ z, worth F' (route z) = some (F z))
    (h : Returns A F p a) : Returns A F' (p.via (Programs.through route)) a := by
  induction h with
  | ret => exact .ret
  | own _ ih => exact (side (e _)).bind ih
  | down c _ ih => exact .down c ih
theorem right {F₂ : (z : Z' ⊕ Z) → Two V' V z} (h : Returns A (fun z => F₂ (.inr z)) p a) : Returns A F₂ (Common.right p) a := by
  induction h with
  | ret => exact .ret
  | own _ ih => exact .own ih
  | down c _ ih => exact .down c ih
end Returns
def Yields (L : Layer I R α I' R' α') (s : L.σ) (A : (x : Q') → R' x → Prop) (F : (z : L.Z) → L.V z) (x : Q) (r : R x) : Prop :=
  Returns A F (L.host x s) (r, s)
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {A'' : (x : Q'') → R'' x → Prop}
theorem Returns.inner {F : (z : Z ⊕ L'.Z) → Two V L'.V z} {s : L'.σ} {p : Prog (Q' ⊕ Z) (Two R' V) β} {a}
    (h : Returns (Yields L' s A'' fun z => F (.inr z)) (fun z => F (.inl z)) p a) : Returns A'' F (p.serve (L'.inner V) s) (a, s) := by
  induction h with
  | ret => exact .ret
  | own _ ih => exact .own ih
  | down c _ ih => exact (Returns.right c).bind ih
theorem Yields.comp {F : (z : L.Z ⊕ L'.Z) → Two L.V L'.V z} {s : L.σ × L'.σ} {x r}
    (h : Yields L s.1 (Yields L' s.2 A'' fun z => F (.inr z)) (fun z => F (.inl z)) x r) : Yields (L.comp L') s A'' F x r :=
  (Returns.inner h).map fun r => (r.1.1, r.1.2, r.2)
theorem Yields.limited {o N d} {F : (z : L.Z) → L.V z} {s : ℕ × L.σ} {x r} (e : o x) (h : Yields L s.2 A F x r) :
    Yields (_root_.Cost.limited L o N d) s A F x r := by
  unfold Yields; dsimp only; rw [if_pos e]; exact h.map fun y => (y.1, s.1, y.2)
theorem Yields.split {ν : (z : Z') → PMF (V' z)} {route : (z : L.Z) → Prog Z' V' (L.V z)} {F : (z : L.Z) → L.V z} {F' : (z : Z') → V' z}
    {s x r} (e : ∀ z, worth F' (route z) = some (F z)) (h : Yields L s A F x r) : Yields (Programs.split L ν route) s A F' x r := by
  unfold Yields; rw [split_host]; exact Returns.through e h

def Twin (p p' : Prog (Q' ⊕ Z) (Two R' V) β) : Prop :=
  p = p' ∨ ∀ F, ∃ a, Returns (fun _ _ => False) F p a ∧ Returns (fun _ _ => False) F p' a
theorem serve_via (g : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (p : Prog Q R α) :
    ∀ s, (p.via g).serve h s = p.serve (fun x s => (g x).serve h s) s := by
  have sb : ∀ {β γ : Type} (q : Prog Q' R' β) (k : β → Prog Q' R' γ) s,
      (q.bind k).serve h s = (q.serve h s).bind fun r => (k r.1).serve h r.2 := fun q k => by
    induction q with
    | ret => exact fun _ => rfl
    | draw l f ih => exact fun s => congrArg _ (funext fun b => ih b s)
    | ask x f ih => exact fun s => (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (bind_bind _ _ _).symm
  induction p with
  | ret => exact fun _ => rfl
  | draw l f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x f ih => exact fun s => (sb _ _ s).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem step_same {L₁ : Layer I R α I' R' α'} {B B' : I → Prog Q R α} (h : ∀ i, Same (B i) (B' i)) (e : ∀ i, Same (L.run B i) (L₁.run B i))
    (i : I') : Same (L.run B i) (L₁.run B' i) :=
  Same.trans (e i) (Same.layer L₁ (fun _ => Same.refl _) (fun _ _ => Same.refl _) (fun _ _ => Same.refl _) h i)
theorem limit_same {o N d} {B : I → Prog Q R α} (h : Sends o B N) (i : I') : Same (L.run B i) ((limited L o N d).run B i) :=
  fun _ g s => ((limited_alike h i).lawWith_eq g s).symm
end Rime.Counted.Library.Programs
