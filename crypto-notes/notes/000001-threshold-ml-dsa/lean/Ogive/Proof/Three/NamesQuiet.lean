import Ogive.Proof.Three.NamesStable
import Ogive.Proof.Three.BaseHop
/-! # Calls other than Score and Release run alike in both games -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type} (st : Γ.Party × Hash → List (Scored Γ)) (cl : Hash → List (Closed Γ))

/-- The books and notes of the game that reads requests. -/
def lift (β : Books Γ) : Books Γ := { β with stages := st, closed := cl }
def strip (e : Extra Γ) : Extra Γ := { e with digs := fun _ => [], lbs := fun _ => none }
def both (y : Both Γ α) : Both Γ α := (y.1, lift st cl y.2.1, strip y.2.2)
theorem map_ite {M : Type → Type 1} [Monad M] {γ : Type} (f : α → γ) (c : Prop) [Decidable c] (p q : M α) : f <$> (if c then p else q) = if c then f <$> p else f <$> q := apply_ite ..
theorem map_elim {M : Type → Type 1} [Monad M] {γ δ : Type} (f : α → γ) (o : Option δ) (p : M α) (q : δ → M α) : f <$> o.elim p q = o.elim (f <$> p) fun b => f <$> q b := by cases o <;> rfl
variable {A : Mat} {β : Books Γ} {e : Extra Γ} {i : Γ.Party} {P : Pool Γ} {pid d₁ : Hash} {a K : ℕ}
theorem quiet_commit : commit named A (lift st cl β) (strip e) i P pid a K = both st cl <$> commit tabled A β e i P pid a K := by
  simp only [commit, _root_.map_bind, map_elim, map_ite, LawfulApplicative.map_pure, apply_ite (both st cl)]; rfl
theorem quiet_open {cm sum} : «open» named A (lift st cl β) (strip e) i P pid a K cm sum = both st cl <$> «open» tabled A β e i P pid a K cm sum := by
  simp only [«open», _root_.map_bind, map_ite, oddly, LawfulApplicative.map_pure, Functor.map_map, lift, strip, both, Books.Complete, complete, Books.strings, Books.found,
    show named.strings = false from rfl, show tabled.strings = false from rfl, Bool.false_eq_true, if_false]
theorem quiet_take {o sd} : take (lift st cl β) (strip e) i P pid a K o sd = both st cl <$> take β e i P pid a K o sd := by
  simp only [take, _root_.map_bind, map_ite, map_elim, oddly, LawfulApplicative.map_pure]; rfl
theorem quiet_list {s t pk r places} : list named A (lift st cl β) (strip e) i P s t pk r places = both st cl <$> list tabled A β e i P s t pk r places := by
  simp only [list, _root_.map_bind, map_ite, oddly, LawfulApplicative.map_pure, Functor.map_map, show named.direct = false from rfl, show tabled.direct = false from rfl,
    Bool.false_eq_true, if_false, pure_bind, lift, strip, both, SameList, Books.Opens]
theorem quiet_coin {c} : coin (lift st cl β) (strip e) i P pid d₁ c = both st cl <$> coin β e i P pid d₁ c := by
  simp only [coin, _root_.map_bind, map_ite, oddly, LawfulApplicative.map_pure, Functor.map_map, apply_ite (both st cl)]; rfl
/-- All such calls but shows. -/
theorem quiet_step (a₀ x₀) {x : Op Γ} (o : Other x) (ns : ∀ i d v, x ≠ .shows i d v) :
    step named a₀ x₀ x (lift st cl β) (strip e) = both st cl <$> step tabled a₀ x₀ x β e := by
  cases x with
  | score | release => exact o.elim
  | shows => exact absurd rfl (ns _ _ _)
  | ora | toss => simp only [step, Functor.map_map, lift, strip, both]
  | name => simp only [step, Functor.map_map]; rfl
  | deal => rfl
  | commit i pid b K => simp only [step, map_elim, ← quiet_commit]; rfl
  | «open» i pid b K cm sum => simp only [step, map_elim, ← quiet_open]; rfl
  | take i pid b K sd =>
    simp only [step, show (lift st cl β).seat i pid = β.seat i pid from rfl, show (lift st cl β).opens = β.opens from rfl]
    split
    · exact quiet_take st cl
    · rfl
  | list i r places =>
    simp only [step, show (lift st cl β).seat i r.pid = β.seat i r.pid from rfl, show (lift st cl β).key = β.key from rfl]
    split
    · exact quiet_list st cl
    · rfl
  | coin i d c => simp only [step, map_elim, ← quiet_coin]; rfl
end Ogive.Three.Proof.Naming
