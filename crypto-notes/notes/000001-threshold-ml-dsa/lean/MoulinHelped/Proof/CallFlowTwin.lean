import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.CallTwin
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {Q α β γ δ : Type} {A : Q → Type}

inductive Par (R : α → β → Prop) : Prog Q A α → Prog Q A β → Prop
  | ret {a b} : R a b → Par R (.ret a) (.ret b)
  | draw {ι : Type} (p : PMF ι) {f f'} : (∀ x, Par R (f x) (f' x)) → Par R (.draw p f) (.draw p f')
  | ask (x : Q) {f f'} : (∀ y, Par R (f y) (f' y)) → Par R (.ask x f) (.ask x f')
theorem Par.bind {R : α → β → Prop} {R' : γ → δ → Prop} {p : Prog Q A α} {q : Prog Q A β} {f f'} (h : Par R p q)
    (u : ∀ a b, R a b → Par R' (f a) (f' b)) : Par R' (p.bind f) (q.bind f') := by
  induction h with
  | ret r => exact u _ _ r
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Par.eq {p q : Prog Q A α} (h : Par Eq p q) : p = q := by
  induction h with
  | ret r => rw [r]
  | draw p _ ih => rw [funext ih]
  | ask x _ ih => rw [funext ih]
def Twins (R : α → β → Prop) (p : Coordinator G α) (q : Coordinator G β) : Prop := ∀ s, Par (fun x y => R x.1 y.1 ∧ x.2 = y.2) (p s) (q s)
theorem Twins.bind {R : α → β → Prop} {R' : γ → δ → Prop} {p : Coordinator G α} {q : Coordinator G β} {f f'} (h : Twins R p q)
    (u : ∀ a b, R a b → Twins R' (f a) (f' b)) : Twins R' (p >>= f) (q >>= f') :=
  fun s => Par.bind (h s) fun ⟨a, x⟩ ⟨b, y⟩ r => by obtain rfl : x = y := r.2; exact u a b r.1 x
theorem Twins.pure {R : α → β → Prop} {a b} (h : R a b) : Twins (G := G) R (Pure.pure a) (Pure.pure b) := fun _ => .ret ⟨h, rfl⟩
theorem Twins.of_eq {p q : Coordinator G α} (h : p = q) : Twins Eq p q := fun s => by
  subst h
  generalize p s = x
  induction x with
  | ret a => exact .ret ⟨rfl, rfl⟩
  | draw p f ih => exact .draw p ih
  | ask x f ih => exact .ask x ih
theorem Twins.then {R' : γ → δ → Prop} {p q : Coordinator G α} {f f'} (h : p = q) (u : ∀ a, Twins R' (f a) (f' a)) :
    Twins R' (p >>= f) (q >>= f') := (Twins.of_eq h).bind fun a _ e => e ▸ u a
theorem Twins.eq {p q : Coordinator G α} (h : Twins Eq p q) : p = q := funext fun s => Par.eq (by
  have := h s
  generalize p s = x, q s = y at this
  induction this with
  | ret r => exact .ret (Prod.ext r.1 r.2)
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih)
theorem twins_oracles {R : β → γ → Prop} (p : X α) {f : α → β} {f' : α → γ} (h : ∀ a, R (f a) (f' a)) :
    Twins (G := G) R (oracles (f <$> p)) (oracles (f' <$> p)) := fun s => by
  induction p with
  | ret a => exact .ret ⟨h a, rfl⟩
  | draw p k ih => exact .draw p ih
  | ask z k ih => exact .ask _ ih

inductive Both (R : α → β → Prop) : PostCommit G α → PostCommit G β → Prop
  | done {a b} : R a b → Both R (.done a) (.done b)
  | fail : Both R .fail .fail
  | fly (s) {k k'} : (∀ r l, Both R (k r l) (k' r l)) → Both R (.send s k) (.send s k')
  | ask (x) {k k'} : (∀ y, Both R (k y) (k' y)) → Both R (.ask x k) (.ask x k')
  | spend {key key' : KeyInfo} (M m) {k k'} : key.pk M = key'.pk M → (∀ y, Both R (k y) (k' y)) →
      Both R (.ask (.spend key M m) k) (.ask (.spend key' M m) k')
theorem Both.refl (p : PostCommit G α) : Both Eq p p := by
  induction p with
  | done a => exact .done rfl
  | fail => exact .fail
  | send s k ih => exact .fly s ih
  | ask x k ih => exact .ask x ih
theorem Both.bind {R' : γ → δ → Prop} (p : PostCommit G α) {f : α → PostCommit G γ} {f' : α → PostCommit G δ} (u : ∀ a, Both R' (f a) (f' a)) :
    Both R' (p >>= f) (p >>= f') := by
  show Both R' (p.bind f) (p.bind f')
  induction p with
  | done a => exact u a
  | fail => exact .fail
  | send s k ih => exact .fly s ih
  | ask x k ih => exact .ask x ih
variable (S : Finset (Party G)) (K : Size) (key : KeyInfo) (x y : ℕ × ℕ) (i : Party G)
abbrev lk (x : ℕ × ℕ) (l : Link G) : Link G := { l with task := tk S K key x }
abbrev pk' (x : ℕ × ℕ) (p : ReadyBatch) : ReadyBatch := { p with key := rk key x }
theorem shows_twin (P : Plan) (p : Program Affine β) : ∀ at' seen n b,
    P.openings (tk S K key x) i p at' seen n b = P.openings (tk S K key y) i p at' seen n b := by
  rcases K with ⟨K, _ | k, w, T⟩
  all_goals
    induction p with
    | done b => exact fun _ _ _ _ => rfl
    | fail => exact fun _ _ _ _ => rfl
    | step c k ih => exact fun _ _ _ _ => congrArg (PartySteps.send _) (funext₂ fun _ _ => ih ..)

theorem engine_twin (P : Plan) : P.engine (tk S K key x) i = P.engine (tk S K key y) i := by
  rcases K with ⟨K, _ | k, w, T⟩
  all_goals
    unfold Plan.engine
    simp only [shows_twin S _ key x y, Twin.field S _ key x y, Twin.paudit S _ key x y]
    rfl

theorem member_twin : (tk S K key x).plan.party (tk S K key x) i = (tk S K key y).plan.party (tk S K key y) i := by
  unfold Plan.party
  rw [engine_twin S K key x y, Twin.engine S K key x y]
  rcases K with ⟨K, _ | k, w, T⟩ <;> rfl

theorem loading_twin (word told) : Both (fun p p' => ∃ u, p = pk' key x u ∧ p' = pk' key y u)
    (openMaskedKey (tk S K key x) i (rk key x) word told) (openMaskedKey (tk S K key y) i (rk key y) word told) :=
  Both.bind _ fun _ => .ask _ fun _ => .done ⟨⟨key, _, _, _⟩, rfl, rfl⟩
theorem signing_twin (p : ReadyBatch) (ts m) :
    Both Eq (signing (tk S K key x) i (pk' key x p) ts m) (signing (tk S K key y) i (pk' key y p) ts m) := by
  rw [signing_eq, signing_eq]
  exact .spend _ _ rfl fun _ => Both.refl _
theorem short_twin (p : ReadyBatch) (ts m) :
    Both Eq (fastSigning (tk S K key x) i (pk' key x p) ts m) (fastSigning (tk S K key y) i (pk' key y p) ts m) :=
  .spend _ _ rfl fun _ => Both.refl _
end MoulinHelped.ByteBlame.Road
