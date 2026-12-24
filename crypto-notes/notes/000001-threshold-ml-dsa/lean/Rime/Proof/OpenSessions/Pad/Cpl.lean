import Common.Tools.Prog
import Rime.Proof.OpenSessions.Game
import Rime.Proof.Tools.PrimLaw
import Shared.Games.Base.MeanRime
open Common Common.Hop
noncomputable section
namespace Rime.Sess.Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Tool.Hyb
open scoped ENNReal
variable {Q Q' τ τ' α α' β β' : Type} {R : Q → Type} {R' : Q' → Type}
  (w : (x : Q) → τ → PMF (R x × τ)) (w' : (x : Q') → τ' → PMF (R' x × τ'))

def Cpl (p : Prog Q R α) (t : τ) (p' : Prog Q' R' α') (t' : τ') (I : α → τ → α' → τ' → Prop) : Prop :=
  ∀ F F', (∀ a t a' t', I a t a' t' → F a t ≤ F' a' t') → val w F p t ≤ val w' F' p' t'
variable {w w'} {t : τ} {t' : τ'} {I : α → τ → α' → τ' → Prop} {J : β → τ → β' → τ' → Prop}
theorem Cpl.pure {a : α} {a' : α'} (h : I a t a' t') : Cpl w w' (Pure.pure a) t (Pure.pure a') t' I := fun F F' le => by
  rw [val_pure, val_pure]; exact le _ _ _ _ h
theorem Cpl.bind {p p'} {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'} (h : Cpl w w' p t p' t' I)
    (k : ∀ a t a' t', I a t a' t' → Cpl w w' (f a) t (f' a') t' J) : Cpl w w' (p >>= f) t (p' >>= f') t' J :=
  fun F F' le => by rw [val_bind, val_bind]; exact h _ _ fun a t a' t' i => k a t a' t' i F F' le
theorem Cpl.map {p p'} {f : α → β} {f' : α' → β'} (h : Cpl w w' p t p' t' I)
    (k : ∀ a t a' t', I a t a' t' → J (f a) t (f' a') t') : Cpl w w' (f <$> p) t (f' <$> p') t' J :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun a t a' t' i => .pure (k a t a' t' i)
theorem Cpl.mono {p p'} {I' : α → τ → α' → τ' → Prop} (h : Cpl w w' p t p' t' I)
    (k : ∀ a t a' t', I a t a' t' → I' a t a' t') : Cpl w w' p t p' t' I' :=
  fun F F' le => h F F' fun a t a' t' i => le a t a' t' (k a t a' t' i)
theorem val_leaves {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) {F G : α → τ → ℝ≥0∞} (h : ∀ a t, P a → F a t ≤ G a t)
    (t : τ) : val w F p t ≤ val w G p t := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]; exact h a t l
  | draw q k ih => rw [val_draw, val_draw]; exact avg_mono _ fun b => ih b (l b) t
  | ask x k ih => rw [val_ask, val_ask]; exact avg_mono _ fun r => ih r.1 (l r.1) r.2
theorem Cpl.leaves {p p'} {P : α → Prop} (h : Cpl w w' p t p' t' I) (l : Leaves P p) :
    Cpl w w' p t p' t' fun a t a' t' => I a t a' t' ∧ P a := fun F F' le => by
  refine (val_leaves (G := fun a t => if P a then F a t else 0) l (fun a t c => (if_pos c).ge) t).trans
    (h _ F' fun a t a' t' i => ?_)
  split
  · exact le a t a' t' ⟨i, ‹_›⟩
  · exact zero_le

variable (w w') (t t')
def Twin (p : Prog Q R α) (p' : Prog Q' R' α) : Prop := Cpl w w' p t p' t' fun a s a' s' => a = a' ∧ s = t ∧ s' = t'
variable {w w' t t'}
theorem Twin.pure (a : α) : Twin w w' t t' (Pure.pure a) (Pure.pure a) := Cpl.pure ⟨rfl, rfl, rfl⟩
theorem Twin.sample (q : PMF α) : Twin w w' t t' (Common.sample q) (Common.sample q) := fun F F' le => by
  rw [val_sample, val_sample]; exact avg_mono _ fun a => le _ _ _ _ ⟨rfl, rfl, rfl⟩
theorem Twin.bind {p p'} {f : α → Prog Q R β} {f' : α → Prog Q' R' β} (h : Twin w w' t t' p p')
    (k : ∀ a, Twin w w' t t' (f a) (f' a)) : Twin w w' t t' (p >>= f) (p' >>= f') :=
  Cpl.bind h fun a _ _ _ ⟨e, e1, e2⟩ => by subst e e1 e2; exact k a
theorem Twin.map {p p'} (f : α → β) (h : Twin w w' t t' p p') : Twin w w' t t' (f <$> p) (f <$> p') :=
  h.bind fun a => .pure (f a)
theorem Twin.each {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} (h : ∀ i, Twin w w' t t' (f i) (f' i)) :
    Twin w w' t t' (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => .pure _
theorem Twin.mapM {ι : Type} {f : ι → Prog Q R α} {f' : ι → Prog Q' R' α} (h : ∀ i, Twin w w' t t' (f i) (f' i)) (l : List ι) :
    Twin w w' t t' (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a).bind fun a => ih.bind fun v => .pure _
theorem Twin.value {p p'} {a : α} (h : ∀ F, val w F p t = F a t) (h' : ∀ F, val w' F p' t' = F a t') : Twin w w' t t' p p' :=
  fun F F' le => by rw [h, h']; exact le _ _ _ _ ⟨rfl, rfl, rfl⟩
section Hash
variable {f : Bytes → Prog Q R Out} {f' : Bytes → Prog Q' R' Out} (hf : ∀ y, Twin w w' t t' (f y) (f' y))
include hf
theorem twin_digest (k msg) : Twin w w' t t' (digest f k msg) (digest f' k msg) :=
  (hf _).bind fun _ => (hf _).bind fun _ => .pure _
theorem twin_recompute (k msg s) : Twin w w' t t' (recompute f k msg s) (recompute f' k msg s) :=
  (twin_digest hf k msg).bind fun _ => (hf _).bind fun _ => .pure _
theorem twin_verify (k msg s) : Twin w w' t t' (verify f k msg s) (verify f' k msg s) :=
  (twin_recompute hf k msg s).bind fun ⟨_, _, _⟩ => (hf _).bind fun _ => .pure _
theorem twin_pointOf (k msg y) : Twin w w' t t' (pointOf f k msg y) (pointOf f' k msg y) := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => exact .pure _
  | some s => exact (twin_verify hf k msg s).bind fun _ => (twin_recompute hf k msg s).bind fun _ => .pure _
theorem twin_verdict {G : Setting} (T : Signer G) (c k l ctx M a b) :
    Twin w w' t t' (verdict T c f k l ctx M a b) (verdict T c f' k l ctx M a b) :=
  (twin_pointOf hf _ _ _).bind fun _ => (twin_pointOf hf _ _ _).bind fun _ => .pure _
theorem twin_steer (A s hidden mu W) : Twin w w' t t' (steer f A s hidden mu W) (steer f' A s hidden mu W) :=
  (Twin.each fun _ => (hf _).map _).bind fun _ => (Twin.each fun _ => (hf _).map _).bind fun _ => .pure _
theorem twin_eager {ℓ : Line} {W : World ℓ.n} (g a) (k : Tok ℓ W) (c pad U) :
    Twin w w' t t' (eager f g a k c pad U) (eager f' g a k c pad U) := (Twin.each fun _ => twin_steer hf _ _ _ _ _).map _
end Hash

variable {ℓ : Line} {W : World ℓ.n}
structure Two (ℓ : Line) (W : World ℓ.n) (τ τ' : Type) where (K : Kept ℓ W) (t : τ) (K' : Kept ℓ W) (t' : τ')
variable (w w')
def Both (p : M ℓ W R α) (p' : M ℓ W R' α) (x : Two ℓ W τ τ') (I : α → Two ℓ W τ τ' → Prop) : Prop :=
  Cpl w w' (p x.K) x.t (p' x.K') x.t' fun r t r' t' => r.1 = r'.1 ∧ I r.1 ⟨r.2, t, r'.2, t'⟩
variable {w w'} {x : Two ℓ W τ τ'} {I : α → Two ℓ W τ τ' → Prop} {J : β → Two ℓ W τ τ' → Prop}
theorem Both.pure {a : α} (h : I a x) : Both w w' (Pure.pure a) (Pure.pure a) x I := Cpl.pure ⟨rfl, h⟩
theorem Both.bind {p p'} {f : α → M ℓ W R β} {f' : α → M ℓ W R' β} (h : Both w w' p p' x I)
    (k : ∀ a y, I a y → Both w w' (f a) (f' a) y J) : Both w w' (p >>= f) (p' >>= f') x J :=
  Cpl.bind (f := fun r => f r.1 r.2) (f' := fun r => f' r.1 r.2) h fun ⟨a, K⟩ t ⟨_, K'⟩ t' ⟨e, i⟩ => by
    cases e; exact k a ⟨K, t, K', t'⟩ i
theorem Both.map {p p'} (f : α → β) (h : Both w w' p p' x fun a => J (f a)) : Both w w' (f <$> p) (f <$> p') x J :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f a)) fun _ _ i => .pure i
theorem Both.mono {p p'} {I' : α → Two ℓ W τ τ' → Prop} (h : Both w w' p p' x I) (k : ∀ a y, I a y → I' a y) :
    Both w w' p p' x I' := Cpl.mono h fun _ _ _ _ i => ⟨i.1, k _ _ i.2⟩
theorem Both.up {p : Prog Q R α} {p'} (h : Twin w w' x.t x.t' p p') : Both w w' (Sess.up p) (Sess.up p') x fun _ y => y = x :=
  Cpl.map h fun _ _ _ _ ⟨e, e1, e2⟩ => by subst e e1 e2; exact ⟨rfl, rfl⟩
theorem Both.each {n : ℕ} {f : Fin n → M ℓ W R α} {f' : Fin n → M ℓ W R' α} (S : (i : ℕ) → (Fin i → α) → Two ℓ W τ τ' → Prop)
    (h : ∀ (i : Fin n) v y, S i v y → Both w w' (f i) (f' i) y fun a z => S (i + 1) (Fin.snoc v a) z) (s : S 0 Fin.elim0 x) :
    Both w w' (Common.each n f) (Common.each n f') x (S n) := by
  induction n generalizing x S with
  | zero => exact .pure s
  | succ n ih =>
    refine (h 0 _ x s).bind fun a y i => (ih (fun j v => S (j + 1) (Fin.cons a v)) (fun j v z u => ?_) ?_).bind
      fun v z u => .pure u
    · exact (h j.succ _ z u).mono fun b _ e => by rwa [Fin.cons_snoc_eq_snoc_cons]
    · rwa [show (Fin.cons a Fin.elim0 : Fin 1 → α) = Fin.snoc Fin.elim0 a from
        funext (Fin.cases rfl fun j => j.elim0)]
theorem Both.keep {n : ℕ} {f : Fin n → M ℓ W R α} {f' : Fin n → M ℓ W R' α} (S : Two ℓ W τ τ' → Prop)
    (h : ∀ i y, S y → Both w w' (f i) (f' i) y fun _ => S) (s : S x) :
    Both w w' (Common.each n f) (Common.each n f') x fun _ => S := Both.each (fun _ _ => S) (fun i _ => h i) s
end Rime.Sess.Pair
