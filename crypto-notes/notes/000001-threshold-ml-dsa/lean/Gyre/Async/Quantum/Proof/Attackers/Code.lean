import Quantum.Proof.BuiltSame
open Common.Coin
noncomputable section
namespace Quantum
open Classical Function Common
variable {I U Q A G Z α α' β σ : Type} {C : Type*} {R : Q → Type} {RA : A → Type} {RG : G → Type} {V : Z → Type}

def Bills (p : Common.Prog Q R α) (n : ℕ) (P : α → Prop) : Prop := Law.Spends (fun _ => true) p n fun a _ => P a
structure Code' (I Q : Type) (R : Q → Type) (α G : Type) (RG : G → Type) (β : Type) where
  (σ : Type) (first : Common.Prog G RG (I × σ)) (host : (x : Q) → σ → Common.Prog G RG (R x × σ)) (last : α → σ → Common.Prog G RG β)
  (stop : σ → Bool) (Inv : σ → ℕ → Prop)
def Code'.run (w : Code' I Q R α G RG β) (p : I → Common.Prog Q R α) : Common.Prog G RG β :=
  w.first >>= fun y => (p y.1).serve w.host y.2 >>= fun r => w.last r.1 r.2
structure Code'.Ok (w : Code' I Q R α G RG β) (o : Q → Bool) (pass : Bool → (x : Q) → Common.Prog G RG (R x)) (f c l l' : ℕ) : Prop where
  call : ∀ x s, o x → w.host x s = (·, s) <$> pass (w.stop s) x
  first : Bills w.first f fun y => w.Inv y.2 0
  host : ∀ x s j, ¬ o x → w.Inv s j → Bills (w.host x s) c fun r => w.Inv r.2 (j + 1)
  mono : ∀ s j, w.Inv s j → w.Inv s (j + 1)
  last : ∀ a s j, w.Inv s j → Bills (w.last a s) (l + l' * j) fun _ => True
def RunsOnce (o : Q → Bool) (pass : Bool → (x : Q) → Common.Prog G RG (R x)) (f c l l' : ℕ)
    (F : (I → Coin.Prog Q R α) → Coin.Prog G RG β) : Prop :=
  ∃ w : Code' I Q R α G RG β, w.Ok o pass f c l l' ∧ ∀ p, Same (ofCoins (F p)) (w.run fun i => ofCoins (p i))
def route (pass : (x : A) → Common.Prog G RG (RA x)) (p : Common.Prog A RA α) : Common.Prog G RG α :=
  Prod.fst <$> p.serve (fun x (_ : Unit) => (·, ()) <$> pass x) ()
def routeBeside (pass : (x : A) → Common.Prog G RG (RA x)) (p : Common.Prog (A ⊕ Z) (Two RA V) α) : Common.Prog (G ⊕ Z) (Two RG V) α :=
  Prod.fst <$> p.serve (beside fun x (_ : Unit) => (·, ()) <$> pass x) ()
@[reducible] def Keeps.via (K : Keeps R RA) (pass : Bool → (x : A) → Common.Prog G RG (RA x)) : Keeps R RG :=
  ⟨K.Z, K.V, K.ν, K.T × Bool, fun t => K.fits t.1, fun t x => routeBeside (pass t.2) (K.ans t.1 x)⟩
def Wrap.CountedBy {K : Keeps R RA} (w : Wrap K I α α') (o : Q → Bool) (o' : A ⊕ K.Z → Bool) (p : I → Common.Prog Q R α) (n : ℕ) : Prop :=
  Law.Spends o' w.first n fun y m => w.Own o o' (p y.1) y.2 m
def Above (K : Keeps R RA) (o : Q → Bool) (a : A → Bool) (k n₁ n₂ : ℕ) (P : C → Prop) (view : C → I → Common.Prog Q R α)
    (S : C → Common.Prog A RA α') : Prop :=
  ∃ w : Wrap K I α α', w.Ok o a k ∧ ∀ c, Same (S c) (w.run (view c)) ∧
    (P c → w.CountedBy o Sum.isLeft (view c) n₁ ∧ w.CountedBy o Sum.isRight (view c) n₂)

theorem spends_bind {o : Q → Bool} {p : Common.Prog Q R α} {f : α → Common.Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} :
    Law.Spends o (p.bind f) n P ↔ Law.Spends o p n fun a m => Law.Spends o (f a) m P := by
  induction p generalizing n with
  | ret a => exact Iff.rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem spends_map' {o : Q → Bool} {p : Common.Prog Q R α} {g : α → β} {n : ℕ} {P : β → ℕ → Prop} :
    Law.Spends o (g <$> p) n P ↔ Law.Spends o p n fun a m => P (g a) m := spends_bind
theorem spends_imp {o : Q → Bool} {p : Common.Prog Q R α} {n : ℕ} {P P' : α → ℕ → Prop} (u : Law.Spends o p n P)
    (i : ∀ a m, P a m → P' a m) : Law.Spends o p n P' := by
  induction p generalizing n with
  | ret a => exact i _ _ u
  | draw q k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem calls_of_spends {o : Q → Bool} {p : Common.Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (u : Law.Spends o p n P) :
    Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem spends_of_calls' {o : Q → Bool} {p : Common.Prog Q R α} {n : ℕ} (u : Law.Calls o p n) : Law.Spends o p n fun _ _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem Bills.spends {p : Common.Prog Q R α} {n : ℕ} {P : α → Prop} (u : Bills p n P) (o : Q → Bool) {X m : ℕ} (h : n + X ≤ m) :
    Law.Spends o p m fun a m' => P a ∧ X ≤ m' := by
  induction p generalizing n m with
  | ret a => exact ⟨u, by omega⟩
  | draw q k ih => exact fun b hb => ih b (u b hb) h
  | ask x k ih =>
    have h1 : 1 ≤ n := u.1
    have h2 : (o x).toNat ≤ 1 := Bool.toNat_le _
    exact ⟨by omega, fun r => ih r (u.2 r) (by simp only [Bool.toNat_true]; omega)⟩
theorem Bills.mono {p : Common.Prog Q R α} {n n' : ℕ} {P P' : α → Prop} (u : Bills p n P) (h : n ≤ n') (i : ∀ a, P a → P' a) :
    Bills p n' P' := spends_imp (u.spends _ (X := 0) h) fun a _ v => i a v.1
theorem Bills.bind {p : Common.Prog Q R α} {f : α → Common.Prog Q R β} {n m : ℕ} {P : α → Prop} {P' : β → Prop} (u : Bills p n P)
    (v : ∀ a, P a → Bills (f a) m P') : Bills (p >>= f) (n + m) P' :=
  spends_bind.2 (spends_imp (u.spends _ le_rfl) fun a _ h => (v a h.1).mono h.2 fun _ x => x)
theorem Bills.map {p : Common.Prog Q R α} {g : α → β} {n : ℕ} {P : β → Prop} : Bills (g <$> p) n P ↔ Bills p n fun a => P (g a) :=
  spends_map'
theorem pays_of_plain {o : Q → Bool} {p : Common.Prog Q R α} {n : ℕ} (u : Law.Plain o p n) : Bills p n fun _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact u.elim
  | ask x k ih => exact ⟨u.2.1, fun r => ih r (u.2.2 r)⟩
theorem Bills.up {p : Common.Prog Q R α} {n : ℕ} {P : α → Prop} (u : Bills p n P) : Bills (_root_.Quantum.up p : Common.Prog (Q ⊕ Z) (Two R V) α) n P := by
  induction p generalizing n with
  | ret a => exact u
  | draw q k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
end Quantum
