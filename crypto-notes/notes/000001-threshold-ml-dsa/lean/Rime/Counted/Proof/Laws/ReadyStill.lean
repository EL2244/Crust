import Rime.Counted.Proof.Laws.Plan
import Rime.Proof.KeyGeneration.EndShapeTop
open Common Cost Rime.Counted.Library.Programs
noncomputable section
namespace Rime.Counted.Laws
open Classical Function Common
open Rime.Counted.Library.Programs (split split_host)
open Common (Layer)
open Common.Hop (Weigh)
open Common.Hop (leaves_bind leaves_true)
open Rime.Keygen.Shape (leaves_right leaves_serve)
open Common (Prog call)
variable {I Q α β σ I' Q' α' I'' Q'' α'' Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type}

theorem leaves_over {P : β → Prop} {g : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R β} (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (p := g x) (leaves_true _) fun r _ => ih r (h r)
theorem leaves_fst {P : β → Prop} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R β} (h : Leaves P p) : ∀ t, Leaves (P ·.1) (p.serve g t) := by
  induction p with
  | ret => exact fun _ => h
  | draw l k ih => exact fun t b => ih b (h b) t
  | ask x k ih => exact fun t => leaves_bind (p := g x t) (leaves_true _) fun r _ => ih r.1 (h _) r.2
def Always (P : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Always P (k b) | .ask x k => P x ∧ ∀ r, Always P (k r)
namespace Always
variable {P : Q → Prop} {P₁ : Q' → Prop} {γ : Type}
theorem all : ∀ p : Prog Q R β, (∀ x, P x) → Always P p
  | .ret _, _ => trivial | .draw _ k, h => fun b => all (k b) h | .ask x k, h => ⟨h x, fun r => all (k r) h⟩
theorem bind {k : β → Prog Q R γ} (u : ∀ a, Always P (k a)) : ∀ {p : Prog Q R β}, Always P p → Always P (p.bind k)
  | .ret a, _ => u a | .draw _ _, h => fun b => bind u (h b) | .ask _ _, h => ⟨h.1, fun r => bind u (h.2 r)⟩
theorem map (f : β → γ) {p : Prog Q R β} (h : Always P p) : Always P (f <$> p) := bind (k := fun a => .ret (f a)) (fun _ => trivial) h
theorem via {g : (x : Q) → Prog Q' R' (R x)} (u : ∀ x, P x → Always P₁ (g x)) : ∀ {p : Prog Q R β}, Always P p → Always P₁ (p.via g)
  | .ret _, _ => trivial | .draw _ _, h => fun b => via u (h b) | .ask x _, h => bind (fun r => via u (h.2 r)) (u x h.1)
theorem side {A : Q' → Prop} (p : Prog Z V β) : Always (Sum.elim A All) (p.via fun z => call (R := Two R' V) (.inr z)) :=
  via (P := All) (g := fun z => call (R := Two R' V) (.inr z)) (fun _ _ => And.intro trivial fun _ => trivial) (all p fun _ => trivial)
theorem right {A : Q' → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Always (Sum.elim A All) p) : Always (Sum.elim A All) (Common.right (V₀ := V₀) p) := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask y k ih => cases y <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem of_weigh {o : Q' → Bool} {k : ℕ} : ∀ {p : Prog (Q' ⊕ Z) (Two R' V) β} {n}, Weigh o k p n → Always (Sum.elim (o ·) All) p
  | .ret _, _, _ => trivial | .ask (.inl _) _, _, h => ⟨h.1, fun r => of_weigh (h.2.2 r)⟩
  | .ask (.inr _) _, _, h => ⟨trivial, fun r => of_weigh (h.2 r)⟩
end Always
def Still (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) : Prop :=
  ∀ x s, o x → Leaves (·.2 = s) (L.host x s) ∧ Always (Sum.elim (o' ·) All) (L.host x s)
variable {L : Layer I R α I' R' α'} {M : Layer I' R' α' I'' R'' α''} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool}
theorem Still.of_profile {c} (h : L.Profile o o' c) : Still L o o' := fun x s e => by
  obtain ⟨f, a, b⟩ := h x s e
  rw [a]; exact ⟨Hop.leaves_map f fun _ => rfl, (Always.of_weigh (b 0)).map _⟩
theorem Still.limited {N d} (h : Still L o o') : Still (_root_.Cost.limited L o N d) o o' := fun x s e => by
  dsimp only; rw [if_pos e]
  exact ⟨leaves_bind (h x s.2 e).1 fun r c => Prod.ext rfl c, (h x s.2 e).2.map _⟩
theorem Still.split (h : Still L o o') (ν : (z : Z) → PMF (V z)) (g) : Still (Library.Programs.split L ν g) o o' := fun x s e => by
  rw [split_host]
  exact ⟨leaves_over (h x s e).1, Always.via (fun | .inl _, c => ⟨c, fun _ => trivial⟩ | .inr _, _ => Always.side _) (h x s e).2⟩
theorem Still.inner (h : Still M o' o'') (p : Prog (Q' ⊕ Z₀) (Two R' V₀) β) {P : β → Prop} : Leaves P p → Always (Sum.elim (o' ·) All) p →
    ∀ t, Leaves (fun r => P r.1 ∧ r.2 = t) (p.serve (M.inner V₀) t) ∧ Always (Sum.elim (o'' ·) All) (p.serve (M.inner V₀) t) := by
  induction p with
  | ret => exact fun l _ _ => ⟨⟨l, rfl⟩, trivial⟩
  | draw l k ih => exact fun l w t => ⟨fun b => (ih b (l b) (w b) t).1, fun b => (ih b (l b) (w b) t).2⟩
  | ask y k ih =>
    intro l w t
    rw [Prog.serve]
    rcases y with y | z
    · exact ⟨leaves_bind (leaves_right (h y t w.1).1) fun r c => c ▸ (ih r.1 (l _) (w.2 _) r.2).1,
        Always.bind (fun r : R' y × M.σ => (ih r.1 (l _) (w.2 _) r.2).2) (h y t w.1).2.right⟩
    · exact ⟨fun r => (ih r (l r) (w.2 r) t).1, trivial, fun r => (ih r (l r) (w.2 r) t).2⟩
theorem Still.comp (h : Still L o o') (h' : Still M o' o'') : Still (L.comp M) o o'' := fun x s e =>
  have := h'.inner _ (h x s.1 e).1 (h x s.1 e).2 s.2
  ⟨leaves_bind this.1 fun _ c => Prod.ext c.1 c.2, this.2.map _⟩
theorem still_none : Still L (fun _ => false) o' := fun _ _ e => nomatch e

def Keeps (L : Layer I R α I' R' α') (Inv : L.σ → Prop) : Prop := ∀ x s, Inv s → Leaves (Inv ·.2) (L.host x s)
theorem Keeps.limited {Inv N d} (h : Keeps L Inv) : Keeps (_root_.Cost.limited L o N d) (Inv ·.2) := fun x s c => by
  dsimp only; split_ifs
  exacts [leaves_bind (h x _ c) fun _ => id, leaves_bind (h x _ c) fun _ => id, c]
theorem Keeps.split {Inv} (h : Keeps L Inv) (ν : (z : Z) → PMF (V z)) (g) : Keeps (Library.Programs.split L ν g) Inv := fun x s c => by
  rw [split_host]; exact leaves_over (h x s c)
theorem Keeps.left {Inv} (h : Keeps L Inv) (M : Layer I' R' α' I'' R'' α'') : Keeps (L.comp M) (Inv ·.1) := fun x s c =>
  leaves_bind (leaves_fst (h x s.1 c) s.2) fun _ => id
theorem Keeps.inner {Inv} (h : Keeps M Inv) : ∀ y t, Inv t → Leaves (Inv ·.2) (M.inner V₀ y t)
  | .inl y, t, c => leaves_right (h y t c) | .inr _, _, c => fun _ => c
theorem Keeps.right {Inv} (h : Keeps M Inv) (L : Layer I R α I' R' α') : Keeps (L.comp M) (Inv ·.2) := fun _ _ c =>
  leaves_bind (leaves_serve h.inner _ c) fun _ => id
theorem starts_left {Pre : I' → Prop} {Inv : L.σ → Prop} {i} (h : Leaves (Pre ·.1) (M.first i)) (u : ∀ j, Pre j → Leaves (Inv ·.2) (L.first j)) :
    Leaves (Inv ·.2.1) ((L.comp M).first i) :=
  leaves_bind (leaves_right h) fun y c => leaves_bind (leaves_fst (u _ c) y.2) fun _ => id
theorem starts_right {Inv : M.σ → Prop} {i} (h : Leaves (Inv ·.2) (M.first i)) (k : Keeps M Inv) : Leaves (Inv ·.2.2) ((L.comp M).first i) :=
  leaves_bind (leaves_right h) fun _ c => leaves_bind (leaves_serve k.inner _ c) fun _ => id
theorem starts_split {P : I × L.σ → Prop} {i} (h : Leaves P (L.first i)) (ν : (z : Z) → PMF (V z)) (g) : Leaves P ((split L ν g).first i) := by
  rw [split_first]; exact leaves_over h
variable {ν : (z : Z) → PMF (V z)} {g : (z : L.Z) → Prog Z V (L.V z)} {s : L.σ} {A : (x : Q') → R' x → Prop} {F : (z : Z) → V z} {x : Q}
theorem yields_one {z v} (m : L.V z → R x) (e : L.host x s = .ask (.inr z) fun v => .ret (m v, s)) (w : worth F (g z) = some v) :
    Yields (split L ν g) s A F x (m v) := by
  unfold Yields; rw [split_host, e]; exact (Returns.side w).bind .ret
theorem yields_now {a} (e : L.host x s = .ret (a, s)) : Yields (split L ν g) s A F x a := by
  unfold Yields; rw [split_host, e]; exact .ret
end Rime.Counted.Laws
