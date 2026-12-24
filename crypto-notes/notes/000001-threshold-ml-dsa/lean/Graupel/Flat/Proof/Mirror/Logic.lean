import Graupel.Flat.Statement.Protocol
import Graupel.Proof.SignBase
import Graupel.Proof.UpTool
/-! # Flat Graupel: rules for two programs under two hosts -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common
open Common.Hop (val avg_le_avg)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {Q Q' Z σ τ α α' β β' γ γ' δ X : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Under the host H and from the state s, the code p gives a and changes nothing. -/
def Gives (H : (x : Q) → σ → PMF (R x × σ)) (s : σ) (p : Prog Q R α) (a : α) : Prop :=
  ∀ (δ : Type) (F : δ → σ → ℝ≥0∞), Yields (val H F · s) p a
theorem Gives.val {H : (x : Q) → σ → PMF (R x × σ)} {s : σ} {p : Prog Q R α} {a : α} (h : Gives H s p a) (F) :
    val H F p s = F a s := (congrArg (Hop.val H F · s) (bind_pure p).symm).trans ((h _ F Pure.pure).trans (val_pure ..))
theorem gives_of {H : (x : Q) → σ → PMF (R x × σ)} {s : σ} {p : Prog Q R α} {a : α} (h : ∀ F, val H F p s = F a s) :
    Gives H s p a := fun _ _ _ => (val_bind ..).trans (h _)
theorem val_via {H : (x : Q) → σ → PMF (R x × σ)} {s : σ} {r : (z : Z) → Prog Q R (V z)} {g : (z : Z) → V z}
    (h : ∀ z, Gives H s (r z) (g z)) (p : Prog Z V β) (fin : β → σ → ℝ≥0∞) :
    val H fin (p.via r) s = avg (fixed g p) fun b => fin b s := by
  induction p with
  | ret a => exact (val_pure ..).trans (avg_pure a fun b => fin b s).symm
  | draw q k ih => exact (Hop.val_draw ..).trans ((congrArg _ (funext ih)).trans (avg_bind ..).symm)
  | ask z k ih => exact (h z _ fin fun r' => (k r').via r).trans (ih _)
theorem yields_then {ev : Prog Q R δ → X} {p : Prog Q R α} {a} (h : Yields ev p a) (f : α → β) :
    Yields ev (p >>= fun x => pure (f x)) (f a) := h.bind (.pure _)
theorem yields_loop {ev : Prog Q R δ → X} {f : α → Prog Q R β} {v : α → β} (h : ∀ a, Yields ev (f a) (v a)) (l : List α) :
    ∀ acc, Yields ev (List.mapM.loop f l acc) (acc.reverse ++ l.map v) := by
  induction l with
  | nil => exact fun acc => (List.append_nil acc.reverse).symm ▸ .pure _
  | cons a l ih => exact fun acc => (h a).bind (by simpa using ih (v a :: acc))

section
variable (H : (x : Q) → σ → PMF (R x × σ)) (H' : (x : Q') → τ → PMF (R' x × τ))
/-- From states that meet I, the code a under H and the code b under H' end in values and states that meet J. -/
def Tri (I : σ → τ → Prop) (a : Prog Q R α) (b : Prog Q' R' β) (J : α → β → σ → τ → Prop) : Prop :=
  ∀ s t (X : α → σ → ℝ≥0∞) (Y : β → τ → ℝ≥0∞), I s t → (∀ x y s' t', J x y s' t' → X x s' ≤ Y y t') →
    val H X a s ≤ val H' Y b t
/-- The same, where I is kept and the values meet P. -/
def Par (I : σ → τ → Prop) (a : Prog Q R α) (b : Prog Q' R' β) (P : α → β → Prop) : Prop :=
  Tri H H' I a b fun x y s t => P x y ∧ I s t
end
variable {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q') → τ → PMF (R' x × τ)} {I I' : σ → τ → Prop}
  {a : Prog Q R α} {b : Prog Q' R' β} {J J₀ : α → β → σ → τ → Prop} {J' : α' → β' → σ → τ → Prop}
  {P P₀ : α → β → Prop} {P' : α' → β' → Prop} {k : α → Prog Q R α'} {k' : β → Prog Q' R' β'}
theorem Tri.pure {x y} (h : ∀ s t, I s t → J x y s t) : Tri H H' I (Pure.pure x) (Pure.pure y) J := fun _ _ _ _ i e => by
  rw [val_pure, val_pure]; exact e _ _ _ _ (h _ _ i)
theorem Tri.bind (h : Tri H H' I a b J) (h' : ∀ x y, Tri H H' (J x y) (k x) (k' y) J') :
    Tri H H' I (a >>= k) (b >>= k') J' := fun s t X Y i e => by
  rw [val_bind, val_bind]; exact h _ _ _ _ i fun x y s' t' u => h' x y s' t' X Y u e
theorem Tri.mono (h : Tri H H' I a b J) (h' : ∀ x y s t, J x y s t → J₀ x y s t) : Tri H H' I a b J₀ :=
  fun s t X Y i e => h s t X Y i fun _ _ _ _ u => e _ _ _ _ (h' _ _ _ _ u)
theorem Tri.pre (h : Tri H H' I' a b J) (h' : ∀ s t, I s t → I' s t) : Tri H H' I a b J :=
  fun s t X Y i e => h s t X Y (h' s t i) e
theorem Tri.map {f : α → α'} {f' : β → β'} (h : Tri H H' I a b J) (h' : ∀ x y s t, J x y s t → J' (f x) (f' y) s t) :
    Tri H H' I (f <$> a) (f' <$> b) J' := h.bind fun x y => .pure (h' x y)
theorem Par.bind (h : Par H H' I a b P) (h' : ∀ x y, P x y → Tri H H' I (k x) (k' y) J') :
    Tri H H' I (a >>= k) (b >>= k') J' := Tri.bind h fun x y s t X Y i e => h' x y i.1 s t X Y i.2 e
theorem Par.same {b : Prog Q' R' α} {k' : α → Prog Q' R' β'} (h : Par H H' I a b Eq)
    (h' : ∀ x, Tri H H' I (k x) (k' x) J') : Tri H H' I (a >>= k) (b >>= k') J' := h.bind fun x _ e => e ▸ h' x
theorem Par.ends {f : α → α'} {f' : β → β'} (h : Par H H' I a b P)
    (h' : ∀ x y s t, P x y → I s t → J' (f x) (f' y) s t) : Tri H H' I (f <$> a) (f' <$> b) J' :=
  Tri.map h fun x y s t u => h' x y s t u.1 u.2
theorem Par.pure {x y} (h : P x y) : Par H H' I (Pure.pure x) (Pure.pure y) P := Tri.pure fun _ _ i => ⟨h, i⟩
theorem Par.map {f : α → α'} {f' : β → β'} (h : Par H H' I a b P) (h' : ∀ x y, P x y → P' (f x) (f' y)) :
    Par H H' I (f <$> a) (f' <$> b) P' := h.ends fun x y _ _ u i => ⟨h' x y u, i⟩
theorem Par.mono (h : Par H H' I a b P) (h' : ∀ x y, P x y → P₀ x y) : Par H H' I a b P₀ :=
  Tri.mono h fun x y _ _ u => ⟨h' x y u.1, u.2⟩
theorem Par.gives {x y} (u : ∀ s t, I s t → Gives H s a x ∧ Gives H' t b y) (h : P x y) : Par H H' I a b P :=
  fun s t X Y i e => by rw [(u s t i).1.val, (u s t i).2.val]; exact e _ _ _ _ ⟨h, i⟩
theorem Par.sample (p : PMF α) : Par H H' I (Common.sample p) (Common.sample p) Eq := fun s t X Y i e => by
  rw [val_sample, val_sample]; exact avg_le_avg fun v _ => e _ _ _ _ ⟨rfl, i⟩
theorem Par.each {n : ℕ} {a : Fin n → Prog Q R α} {b : Fin n → Prog Q' R' β} {P : Fin n → α → β → Prop}
    (h : ∀ i, Par H H' I (a i) (b i) (P i)) :
    Par H H' I (Common.each n a) (Common.each n b) fun x y => ∀ i, P i (x i) (y i) := by
  induction n with
  | zero => exact .pure fun i => i.elim0
  | succ n ih => exact (h 0).bind fun x y u => (ih fun i => h i.succ).bind fun x' y' u' => Par.pure (Fin.cases u u')
theorem Par.each_eq {n : ℕ} {a : Fin n → Prog Q R α} {b : Fin n → Prog Q' R' α}
    (h : ∀ i, Par H H' I (a i) (b i) Eq) : Par H H' I (Common.each n a) (Common.each n b) Eq :=
  (Par.each h).mono fun _ _ => funext
theorem Par.loop {f : γ → Prog Q R α} {f' : γ → Prog Q' R' α} (h : ∀ v, Par H H' I (f v) (f' v) Eq) (l : List γ) :
    ∀ acc, Par H H' I (List.mapM.loop f l acc) (List.mapM.loop f' l acc) Eq := by
  induction l with
  | nil => exact fun acc => .pure rfl
  | cons v l ih => exact fun acc => (h v).same fun x => ih (x :: acc)
theorem Par.mapM {f : γ → Prog Q R α} {f' : γ → Prog Q' R' α} (h : ∀ v, Par H H' I (f v) (f' v) Eq) (l : List γ) :
    Par H H' I (l.mapM f) (l.mapM f') Eq := Par.loop h l []
/-- A loop over the entries of a list on the left and their images under φ on the right. -/
theorem Par.forEach {n : ℕ} {L : Fin n → Option γ} {L' : Fin n → Option γ'} {f : Fin n → γ → Prog Q R α}
    {f' : Fin n → γ' → Prog Q' R' β} (φ : γ → γ') (ψ : α → β) (P : Fin n → γ → α → Prop) (e : ∀ k, L' k = (L k).map φ)
    (h : ∀ k v, L k = some v → Par H H' I (f k v) (f' k (φ v)) fun x y => y = ψ x ∧ P k v x) :
    Par H H' I (Flat.forEach L f) (Flat.forEach L' f') fun x y =>
      y = (fun k => (x k).map ψ) ∧ ∀ k, Option.Rel (P k) (L k) (x k) := by
  refine (Par.each (P := fun k x y => y = x.map ψ ∧ Option.Rel (P k) (L k) x) fun k => ?_).mono
    fun x y u => ⟨funext fun k => (u k).1, fun k => (u k).2⟩
  rw [e k]
  cases c : L k with
  | none => exact .pure ⟨rfl, .none⟩
  | some v => exact (h k v c).map fun x y u => ⟨congrArg some u.1, .some u.2⟩
theorem Par.forEach_eq {n : ℕ} {L : Fin n → Option γ} {L' : Fin n → Option γ'} {f : Fin n → γ → Prog Q R α}
    {f' : Fin n → γ' → Prog Q' R' α} (φ : γ → γ') (e : ∀ k, L' k = (L k).map φ)
    (h : ∀ k v, L k = some v → Par H H' I (f k v) (f' k (φ v)) Eq) :
    Par H H' I (Flat.forEach L f) (Flat.forEach L' f') Eq :=
  (Par.forEach φ id (fun _ _ _ => True) e fun k v c => (h k v c).mono fun _ _ u => ⟨u.symm, trivial⟩).mono
    fun x y u => by rw [u.1]; simp
theorem Par.digest {hash : Bytes → Prog Q R Out} {hash' : Bytes → Prog Q' R' Out} {v : Bytes → Out}
    (h : ∀ s t, I s t → ∀ y, Gives H s (hash y) (v y) ∧ Gives H' t (hash' y) (v y)) (pk m) :
    Par H H' I (Common.digest hash pk m) (Common.digest hash' pk m) fun x y =>
      x = Proof.Hops.Core.muOf v pk m ∧ y = Proof.Hops.Core.muOf v pk m :=
  .gives (fun s t i => ⟨fun _ _ => Proof.Sign.yields_digest (fun y => (h s t i y).1 _ _) _ _,
    fun _ _ => Proof.Sign.yields_digest (fun y => (h s t i y).2 _ _) _ _⟩) ⟨rfl, rfl⟩
theorem Par.pick {hash : Bytes → Prog Q R Out} {hash' : Bytes → Prog Q' R' Out}
    (h : ∀ y, Par H H' I (hash y) (hash' y) Eq) (A μ w) : Par H H' I (Flat.pick hash A μ w) (Flat.pick hash' A μ w) Eq :=
  (Par.each_eq fun _ => h _).same fun _ =>
    (Par.each_eq fun _ => (h _).map fun _ _ e => congrArg _ e).same fun _ => Par.pure rfl
end Graupel.Flat.Mirror
