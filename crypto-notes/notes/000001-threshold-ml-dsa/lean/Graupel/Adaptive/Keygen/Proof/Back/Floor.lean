import Graupel.Adaptive.Keygen.Proof.Back.Upper
import Graupel.Adaptive.Keygen.Proof.Back.Eager
/-! # The way back: stacks of layers as hosts, and programs that run alike -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common
open Common (Game Layer)
open scoped ENNReal
variable {I Q α β γ δ I' Q' α' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## Floors -/
/-- A host with a verdict on the output. -/
structure Floor {Q : Type} (R : Q → Type) (α : Type) where
  (σ : Type) (law : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞)
namespace Floor
variable (G : Floor R' α')
def worth (p : Prog Q' R' α') (u : G.σ) : ℝ≥0∞ := mean (lawWith G.law p u) fun r => G.fin r.1 r.2
/-- The host with private random oracles beside it. -/
abbrev side (ν : (z : Z) → PMF (V z)) := under G.law (keeps ν)
/-- The layer L over the floor. -/
@[reducible] def bear (L : Layer I R α I' R' α') : Floor R α where
  σ := L.σ × Tab L.V × G.σ
  law := under (G.side L.ν) L.host
  fin a s := mean (lawWith (G.side L.ν) (L.last a s.1) s.2) fun w => G.fin w.1 w.2.2
theorem worth_aside (ν : (z : Z) → PMF (V z)) (p : Prog (Q' ⊕ Z) (Two R' V) α') (u) :
    G.worth (aside ν p) u = mean (lawWith (G.side ν) p (fun _ => none, u)) fun r => G.fin r.1 r.2.2 :=
  (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
theorem worth_run (L : Layer I R α I' R' α') (X : I → Prog Q R α) (i u) : G.worth (L.run X i) u =
    mean (lawWith (G.side L.ν) (L.first i) (fun _ => none, u)) fun z => (G.bear L).worth (X z.1.1) (z.1.2, z.2) :=
  (worth_aside ..).trans ((mean_lawWith_seq ..).trans (congrArg _ (funext fun _ => (mean_lawWith_seq ..).trans (mean_lawWith_serve ..))))
theorem worth_sample (l : PMF β) (k : β → Prog Q' R' α') (u) : G.worth (sample l >>= k) u = mean l fun b => G.worth (k b) u := mean_bind ..
theorem bear_le (L : Layer I R α I' R' α') (h : ∀ a u, G.fin a u ≤ 1) (a u) : (G.bear L).fin a u ≤ 1 := mean_le_one _ fun _ => h ..
/-- A game as a floor. -/
@[reducible] def ofGame (Γ : Game I R α) : Floor R α := ⟨Γ.σ × Tab Γ.V, Γ.law, Γ.fin⟩
theorem chance_eq (Γ : Game I R α) (X : I → Prog Q R α) : .ofReal (Γ.chance X) =
    mean (lazyT Γ.ν (Hop.raise (Γ.first ())) fun _ => none) fun y => (ofGame Γ).worth (X y.1.1) (y.1.2, y.2) := Hop.valued _ _ _ _ Γ X
end Floor

/-! ## Programs that make the same calls -/
/-- Two programs make the same calls on the same replies, their draws are coupled, and their results are related. -/
inductive Twin (S : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : S a b → Twin S (.ret a) (.ret b)
  | draw {γ δ : Type} {d : PMF γ} {d' : PMF δ} {k k'} (C : γ → δ → Prop) : Coupled C 1 0 d d' → (∀ a b, C a b → Twin S (k a) (k' b)) →
      Twin S (.draw d k) (.draw d' k')
  | ask {x k k'} : (∀ r, Twin S (k r) (k' r)) → Twin S (.ask x k) (.ask x k')
namespace Twin
variable {S S' : α → β → Prop} {p : Prog Q R α} {q : Prog Q R β}
theorem pure {a b} (h : S a b) : Twin S (pure a : Prog Q R α) (pure b) := .ret h
theorem bind {U : γ → δ → Prop} {f : α → Prog Q R γ} {g : β → Prog Q R δ} (h : Twin S p q) (k : ∀ a b, S a b → Twin U (f a) (g b)) :
    Twin U (p >>= f) (q >>= g) := by
  induction h with
  | ret e => exact k _ _ e
  | draw C c _ ih => exact .draw C c ih
  | ask _ ih => exact .ask ih
theorem map {U : γ → δ → Prop} {f : α → γ} {g : β → δ} (h : Twin S p q) (k : ∀ a b, S a b → U (f a) (g b)) : Twin U (f <$> p) (g <$> q) :=
  h.bind fun a b e => .ret (k a b e)
theorem mono (h : Twin S p q) (k : ∀ a b, S a b → S' a b) : Twin S' p q := by
  induction h with
  | ret e => exact .ret (k _ _ e)
  | draw C c _ ih => exact .draw C c ih
  | ask _ ih => exact .ask ih
theorem leaves {P : α → Prop} (l : Leaves P p) : Twin (fun a b => a = b ∧ P a) p p := by
  induction p with
  | ret a => exact .ret ⟨rfl, l⟩
  | draw d k ih => exact .draw Eq (.refl d) fun a _ e => e ▸ ih a (l a)
  | ask x k ih => exact .ask fun r => ih r (l r)
theorem refl (p : Prog Q R α) : Twin Eq p p := (leaves (Hop.leaves_true p)).mono fun _ _ e => e.1
/-- The same program on both sides, and then two others. -/
theorem same {U : γ → δ → Prop} (p : Prog Q R α) {f : α → Prog Q R γ} {g : α → Prog Q R δ} (k : ∀ a, Twin U (f a) (g a)) :
    Twin U (p >>= f) (p >>= g) := (refl p).bind fun a _ e => e ▸ k a
theorem both {U : γ → δ → Prop} (p : Prog Q R α) {f : α → γ} {g : α → δ} (k : ∀ a, U (f a) (g a)) : Twin U (f <$> p) (g <$> p) :=
  same p fun a => .ret (k a)
theorem left {P : α → Prop} (h : Twin S p q) (l : Leaves P p) : Twin (fun a b => S a b ∧ P a) p q := by
  induction h with
  | ret e => exact .ret ⟨e, l⟩
  | draw C c _ ih => exact .draw C c fun a b e => ih a b e (l a)
  | ask _ ih => exact .ask fun r => ih r (l r)
theorem sample {d : PMF α} {d' : PMF β} (c : Coupled S 1 0 d d') : Twin S (sample d : Prog Q R α) (sample d') := .draw S c fun _ _ => .ret
theorem ite {c : Prop} [Decidable c] {p' q'} (h : c → Twin S p q) (h' : ¬ c → Twin S p' q') :
    Twin S (if c then p else p') (if c then q else q') := by split_ifs with e; exacts [h e, h' e]
theorem via (h : Twin S p q) (g : (x : Q) → Prog Q' R' (R x)) : Twin S (p.via g) (q.via g) := by
  induction h with
  | ret e => exact .ret e
  | draw C c _ ih => exact .draw C c ih
  | ask _ ih => exact same (g _) ih
end Twin
/-- Each call keeps the relation between the states of two hosts, with equal replies. -/
def Keeps (H : (x : Q) → σ → PMF (R x × σ)) (H' : (x : Q) → τ → PMF (R x × τ)) (S : σ → τ → Prop) : Prop :=
  ∀ x u u', S u u' → Coupled (fun r r' => r.1 = r'.1 ∧ S r.2 r'.2) 1 0 (H x u) (H' x u')
theorem Coupled.then {S : α → β → Prop} {U : γ → δ → Prop} {p q} {f : α → PMF γ} {g : β → PMF δ} (h : Coupled S 1 0 p q)
    (k : ∀ a b, S a b → Coupled U 1 0 (f a) (g b)) : Coupled U 1 0 (p.bind f) (q.bind g) := fun F F' one le => by
  rw [mean_bind, mean_bind]
  exact h _ _ (fun _ => mean_le_one _ one) fun a b e => (k a b e F F' one le).trans_eq (by rw [one_mul, add_zero])
theorem Coupled.image {S : α → β → Prop} {U : γ → δ → Prop} {p q} {f : α → γ} {g : β → δ} (h : Coupled S 1 0 p q)
    (k : ∀ a b, S a b → U (f a) (g b)) : Coupled U 1 0 (p.map f) (q.map g) := fun F F' one le => by
  rw [mean_map, mean_map]; exact h _ _ (fun _ => one _) fun a b e => le _ _ (k a b e)
theorem Coupled.point {U : γ → δ → Prop} {a b} (h : U a b) : Coupled U 1 0 (.pure a) (.pure b) := fun F F' _ le => by
  rw [mean_pure, mean_pure, one_mul, add_zero]; exact le _ _ h
theorem Coupled.means {S : α → β → Prop} {p q} (h : Coupled S 1 0 p q) {F F'} (one : ∀ a, F a ≤ 1) (le : ∀ a b, S a b → F a ≤ F' b) :
    mean p F ≤ mean q F' := (h F F' one le).trans_eq (by rw [one_mul, add_zero])
section
variable {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q) → τ → PMF (R x × τ)} {S : σ → τ → Prop}
theorem Twin.law {U : α → β → Prop} {p : Prog Q R α} {q : Prog Q R β} (h : Twin U p q) (k : Keeps H H' S) :
    ∀ u u', S u u' → Coupled (fun r r' => U r.1 r'.1 ∧ S r.2 r'.2) 1 0 (lawWith H p u) (lawWith H' q u') := by
  induction h with
  | ret e => exact fun _ _ s => Coupled.point ⟨e, s⟩
  | draw C c _ ih => exact fun u u' s => Coupled.then c fun a b e => ih a b e u u' s
  | ask _ ih => exact fun u u' s => Coupled.then (k _ u u' s) fun ⟨a, v⟩ ⟨_, v'⟩ ⟨rfl, e⟩ => ih a v v' e
/-- Code over two hosts. -/
theorem Keeps.under {σ' τ' : Type} {c : (y : Q') → σ' → Prog Q R (R' y × σ')} {c' : (y : Q') → τ' → Prog Q R (R' y × τ')} {U : σ' → τ' → Prop}
    (k : Keeps H H' S) (h : ∀ y s s', U s s' → Twin (fun r r' => r.1 = r'.1 ∧ U r.2 r'.2) (c y s) (c' y s')) :
    Keeps (under H c) (under H' c') fun a b => U a.1 b.1 ∧ S a.2 b.2 := fun y _ _ e =>
  Coupled.image ((h y _ _ e.1).law k _ _ e.2) fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩
theorem Keeps.side (k : Keeps H H' S) (ν : (z : Z) → PMF (V z)) :
    Keeps (Common.under H (keeps ν)) (Common.under H' (keeps ν)) fun a b => a.1 = b.1 ∧ S a.2 b.2 :=
  k.under fun _ _ _ e => e ▸ (Twin.refl _).mono fun _ _ e => e ▸ ⟨rfl, rfl⟩
end
end Graupel.Adaptive.Keygen.Back
