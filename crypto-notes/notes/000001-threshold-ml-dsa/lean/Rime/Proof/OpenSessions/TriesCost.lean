import Rime.Proof.OpenSessions.Base
import Rime.Proof.OpenSessions.Plan
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q α β ι : Type} {R : Q → Type} {c : Q → Bool} {n n' : ℕ}
def Cost (c : Q → Bool) (p : M ℓ W R α) (n : ℕ) : Prop := ∀ K, Law.Calls c (p K) n
theorem Cost.pure (a : α) : Cost c (Pure.pure a : M ℓ W R α) n := fun _ => trivial
theorem Cost.mono {p : M ℓ W R α} (h : Cost c p n) (l : n ≤ n') : Cost c p n' := fun K => Law.calls_mono (h K) l
theorem Cost.bind {p : M ℓ W R α} {f : α → M ℓ W R β} (h : Cost c p n) (h' : ∀ a, Cost c (f a) n') : Cost c (p >>= f) (n + n') :=
  fun K => calls_add (h K) fun r => h' r.1 r.2
theorem Cost.map {p : M ℓ W R α} (f : α → β) (h : Cost c p n) : Cost c (f <$> p) n := fun K => Law.calls_map.2 (h K)
theorem Cost.ite {b : Prop} [Decidable b] {p p' : M ℓ W R α} (h : Cost c p n) (h' : Cost c p' n) : Cost c (if b then p else p') n := by
  split <;> assumption
theorem Cost.up {p : Prog Q R α} (h : Law.Calls c p n) : Cost c (Sess.up p : M ℓ W R α) n := fun _ => Law.calls_map.2 h
theorem Cost.number (k : ℕ) : Cost c (Sess.number k : M ℓ W R ℕ) 0 := fun _ => trivial
theorem Cost.modify (f : Kept ℓ W → Kept ℓ W) : Cost c (_root_.modify f : M ℓ W R Unit) 0 := fun _ => trivial
theorem Cost.each {k : ℕ} {f : Fin k → M ℓ W R α} (h : ∀ i, Cost c (f i) n) : Cost c (Common.each (M := M ℓ W R) k f) (k * n) := by
  induction k with
  | zero => exact Cost.pure _
  | succ k ih =>
    rw [each_succ]
    exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind (n' := 0) fun _ => Cost.pure _).mono (by rw [Nat.succ_mul]; omega)
theorem Cost.mapM {l : List ι} {f : ι → M ℓ W R α} (h : ∀ i, Cost c (f i) 0) : Cost c (l.mapM f) 0 := by
  induction l with
  | nil => exact Cost.pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind (n' := 0) fun _ => Cost.pure _
theorem calls_mapM {l : List ι} {f : ι → Prog Q R α} (h : ∀ i, Law.Calls c (f i) n) : Law.Calls c (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact calls_le (h a) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem calls_steer' {f : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (f y) n) (A t hd mu w) : Law.Calls c (steer f A t hd mu w) (16 * n) :=
  calls_le (calls_each fun _ => Law.calls_map.2 (h _)) (fun _ => calls_add (m := 0) (calls_each fun _ => Law.calls_map.2 (h _))
    fun _ => trivial) (by omega)
theorem calls_resultsOf {f : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (f y) n) (g : Group (setting ℓ W)) (a k ct pad dv u) :
    Law.Calls c (resultsOf f g a k ct pad dv u) (ℓ.K * (16 * n)) := Law.calls_map.2 (calls_each fun _ => calls_steer' h ..)
structure Sim.Priced (m : Sim ℓ W R) (c : Q → Bool) (a b s d e r : ℕ) : Prop where
  h : ∀ x K, Law.Calls c (m.h x K) a
  f : ∀ y, Law.Calls c (m.f y) b
  seeds : ∀ g i, Cost c (m.seeds g i) s
  coins : ∀ i t, Law.Calls c (m.coins i t) (4 * s)
  close : ∀ st x n, Cost c (m.close st x n) s
  «show» : ∀ st n v, Cost c (m.show st n v) 0
  sign : ∀ i k y x, Law.Calls c (m.sign i k y x) d
  tries : Law.Calls c m.tries e
  deal : ∀ A x y, Law.Calls c (m.deal A x y) e
  check : ∀ j x y, Law.Calls c (m.check j x y) e
  renew : ∀ g i k ct, Cost c (m.renew g i k ct) r
  results : ∀ g a k ct pad U, Law.Calls c (m.results g a k ct pad U) (max e (ℓ.K * (16 * b)))
variable {m : Sim ℓ W R} {a b s d e r : ℕ} (hm : m.Priced c a b s d e r) (C' : PieceSet (setting ℓ W))
include hm
theorem Sim.Priced.ask (x) : Cost c (Sess.ask m x) a := fun K => Law.calls_map.2 (hm.h x K)
theorem Sim.Priced.look (x) : Cost c (Sess.look m x) a := fun K => Law.calls_map.2 (hm.h x K)
theorem Sim.Priced.mu (k msg) : Cost c (muOf m.f k msg : M ℓ W R Dig) (b + b) := fun _ =>
  calls_add (hm.f _) fun _ => calls_add (m := 0) (hm.f _) fun _ => trivial
theorem Sim.Priced.offer (g y) : Cost c (Sess.offer m g y) (s + ((ℓ.K + 4) * (s + s) + a)) :=
  ((hm.seeds _ _).bind fun _ => (Cost.number _).bind fun _ => (Cost.each fun _ => (hm.close _ _ _).bind fun _ =>
    (hm.close _ _ _).bind (n' := 0) fun _ => Cost.pure _).bind fun _ => (hm.look _).bind (n' := 0) fun _ => Cost.pure _).mono (by simp)
theorem Sim.Priced.commit (g y o salt S) : Cost c (Sess.commit m C' g y o salt S) (a + ((ℓ.K + 4) * a + (4 * s + (0 + (s + a))))) := by
  refine Cost.bind (hm.look _) fun _ => Cost.bind (Cost.each fun _ => hm.ask _) fun _ => Cost.bind (Cost.up (hm.coins ..)) fun _ =>
    Cost.ite (Cost.bind (Cost.number _) fun _ => Cost.ite ?_ ?_) (Cost.pure _)
  · exact Cost.mono (Cost.bind (n' := 0) (hm.close _ _ _) fun _ => Cost.pure _) (Nat.le_add_right s a)
  · exact Cost.mono (Cost.bind (n' := 0) (hm.look _) fun _ => Cost.pure _) (Nat.le_add_left a s)
theorem Sim.Priced.shows (g y k pick) : Cost c (Sess.shows m C' g y k pick) 0 :=
  Cost.ite ((hm.show _ _ _).bind fun _ => (Cost.mapM fun _ => hm.show _ _ _).bind (n' := 0) fun _ => Cost.pure _)
    ((Cost.pure (n := 0) _).bind fun _ => (Cost.mapM fun _ => hm.show _ _ _).bind (n' := 0) fun _ => Cost.pure _)
theorem Sim.Priced.outcomes (g y k ct fl x) : Cost c (Sess.outcomes m g y k ct fl x) 0 := by
  refine (Cost.each (n := 0) fun j => ?_).mono (by simp)
  dsimp only; split
  · exact Cost.pure _
  · exact Cost.pure _
  · exact Cost.map _ (hm.show _ _ _)
  · exact Cost.pure _
theorem Sim.Priced.step {w : ℕ} (g y room x l) (h1 : 2 * a + (ℓ.K + 4) * a + 6 * s + (ℓ.K + 4) * (s + s) + 2 * a ≤ w)
    (h2 : 2 * b + a + d + r ≤ w) (h3 : ℓ.n * a + ℓ.K * a + max e (ℓ.K * (16 * b)) ≤ w) : Cost c (Sess.step m C' g y room x l) w := by
  obtain ⟨so, st⟩ := l
  cases x with
  | offer => exact Cost.ite (((hm.offer g y).bind (n' := 0) fun _ => Cost.pure _).mono (by omega)) (Cost.pure _)
  | commit u salt S =>
    rcases so with _ | o
    · exact Cost.pure _
    refine Cost.ite (((hm.commit C' g y o salt S).bind (n' := s + ((ℓ.K + 4) * (s + s) + a)) fun k => ?_).mono (by omega)) (Cost.pure _)
    rcases k with _ | k
    · exact Cost.pure _
    · exact (hm.offer g y).bind (n' := 0) fun _ => Cost.pure _
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | ct⟩ <;> [exact Cost.pure _; skip; exact Cost.pure _]
    refine Cost.ite (Cost.ite (((hm.mu _ _).bind fun mu => (hm.look _).bind (n' := d + r) fun ct => Cost.ite
      ((Cost.up (hm.sign ..)).bind fun sig => ?_) (Cost.pure _)).mono (by omega)) (Cost.pure _)) (Cost.pure _)
    rcases sig with _ | sig
    · exact Cost.pure _
    refine Cost.ite ((hm.renew _ _ _ _).bind (n' := 0) fun k => ?_) (((Cost.pure (n := 0) _).bind (n' := 0) fun k => ?_).mono (Nat.zero_le _)) <;>
      rcases k with _ | k
    · exact Cost.pure _
    · exact (hm.shows C' _ _ _ _).bind (n' := 0) fun _ => Cost.pure _
    · exact Cost.pure _
    · exact (hm.shows C' _ _ _ _).bind (n' := 0) fun _ => Cost.pure _
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | ct⟩ <;> [exact Cost.pure _; exact Cost.pure _; skip]
    refine Cost.ite (Cost.mono (n := ℓ.n * a + (0 + (ℓ.K * a + (max e (ℓ.K * (16 * b)) + (0 + 0))))) ?_ (by omega)) (Cost.pure _)
    refine Cost.bind (Cost.each fun _ => Cost.ite (hm.look _) (Cost.pure _)) fun o => Cost.ite (Cost.bind (Cost.modify _) fun _ =>
      Cost.bind (Cost.each fun _ => hm.ask _) fun _ => Cost.bind (Cost.up ?_) fun _ =>
        Cost.ite (Cost.bind (hm.outcomes _ _ _ _ _ _) fun _ => Cost.pure _) (Cost.pure _)) (Cost.pure _)
    exact calls_ite (hm.results ..) (Law.calls_mono (calls_resultsOf hm.f ..) (le_max_right _ _))
omit hm in
theorem length_hidden (i) : (hiddenSets C' i).length ≤ 2 ^ ℓ.n := by
  rw [hiddenSets, Finset.length_toList]
  exact (card_le_univ _).trans ((Fintype.card_subtype_le _).trans (by simp))
theorem Sim.Priced.answer {w : ℕ} (x) (hx : ¬ isOra x) (t : State ℓ W)
    (h1 : 2 * a + (ℓ.K + 4) * a + 6 * s + (ℓ.K + 4) * (s + s) + 2 * a ≤ w) (h2 : 2 * b + a + d + r ≤ w)
    (h3 : ℓ.n * a + ℓ.K * a + max e (ℓ.K * (16 * b)) ≤ w) (h4 : 2 ^ ℓ.n * e ≤ w) : Law.Calls c (Sess.answer m C' x t) w := by
  have he : e ≤ w := (Nat.le_mul_of_pos_left _ (by positivity)).trans h4
  cases x with
  | s x => exact absurd rfl hx
  | f y => exact absurd rfl hx
  | tries => exact calls_ite (Law.calls_map.2 (Law.calls_mono hm.tries he)) trivial
  | deal img => simp only [Sess.answer]; split <;> [exact Law.calls_map.2 (Law.calls_mono (hm.deal ..) he); trivial]
  | load i E k =>
    simp only [Sess.answer]; split <;> [skip; trivial]
    exact calls_ite (calls_ite (calls_le (m := 0) (calls_mapM fun _ => Law.calls_map.2 (hm.check ..)) (fun _ => trivial)
      ((Nat.mul_le_mul_right _ (length_hidden C' i)).trans h4)) trivial) trivial
  | name gid vs => trivial
  | request i l free x =>
    simp only [Sess.answer]; split <;> [skip; trivial]
    exact Law.calls_map.2 (hm.step C' _ _ _ x _ h1 h2 h3 _)
end Rime.Sess
