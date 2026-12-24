import Common.OracleGames.Proof.CountLaw
import Common.Tools.Prog
import Rime.Model.Protocol
import Shared.Games.Base.MeanRime
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

def Few (p : Prog Q R α) (n : ℕ) : Prop := Law.Calls (fun _ => true) p n
theorem Few.mono {p : Prog Q R α} {n m : ℕ} (h : Few p n) (l : n ≤ m) : Few p m := Law.calls_mono h l
theorem few_pure (a : α) (n : ℕ) : Few (pure a : Prog Q R α) n := trivial
theorem few_call (x : Q) : Few (call x : Prog Q R (R x)) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem few_sample (p : PMF α) : Few (sample p : Prog Q R α) 0 := fun _ _ => trivial
theorem few_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : Few p a) (h' : ∀ x, Few (f x) b) :
    Few (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (h' x).mono (Nat.le_add_left ..)
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨le_trans h1 (Nat.le_add_right ..), fun r => Few.mono (ih r (h2 r)) ?_⟩
    simp only [Bool.toNat_true] at h1 ⊢; omega
theorem few_map {p : Prog Q R α} (f : α → β) {a : ℕ} (h : Few p a) : Few (f <$> p) a :=
  few_bind (b := 0) h fun _ => trivial
theorem few_each {n : ℕ} {f : Fin n → Prog Q R α} {a : ℕ} (h : ∀ i, Few (f i) a) : Few (each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (few_bind (h 0) fun _ => few_bind (ih fun i => h i.succ) fun _ => few_pure _ 0).mono (by
      rw [Nat.succ_mul]; omega)
theorem few_mapM {f : α → Prog Q R β} {a : ℕ} (h : ∀ x, Few (f x) a) (l : List α) : Few (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (few_bind (h x) fun _ => few_bind ih fun _ => few_pure _ 0).mono (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem few_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} {a : ℕ} (h : Few p a) (h' : Few p' a) :
    Few (if c then p else p') a := by split <;> assumption
theorem few_via {p : Prog Q R α} {g : (x : Q) → Prog Q' R' (R x)} {a : ℕ} (h : Few p a) (hg : ∀ x, Few (g x) 1) :
    Few (p.via g) a := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    refine Few.mono (few_bind (hg x) fun r => ih r (h2 r)) ?_
    simp only [Bool.toNat_true] at h1 ⊢; omega
theorem spends_of {p : Prog Q R α} {P : α → Prop} (o : Q → Bool) {a n : ℕ} (h : Few p a) (h' : Leaves P p) (l : a ≤ n) :
    Law.Spends o p n fun x m => P x ∧ n - a ≤ m := by
  induction p generalizing a n with
  | ret x => exact ⟨h', Nat.sub_le ..⟩
  | draw q k ih => exact fun x hx => ih x (h x hx) (h' x) l
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    have := Bool.toNat_le (o x)
    simp only [Bool.toNat_true] at h1 h2
    refine ⟨by omega, fun r => (ih r (h2 r) (h' r) (n := n - (o x).toNat) (by omega)).imp fun y m c => ⟨c.1, by omega⟩⟩

section Fail
variable {G : Setting} {T : Signer G}
theorem run_bind (y : Y T α) (f : α → Y T β) :
    (y >>= f).run = y.run >>= fun | some a => (f a).run | none => pure none := rfl
theorem fewY_bind {y : Y T α} {f : α → Y T β} {a b : ℕ} (h : Few y.run a) (h' : ∀ x, Few (f x).run b) :
    Few (y >>= f).run (a + b) := by
  rw [run_bind]; exact few_bind h fun | some x => h' x | none => trivial
theorem fewY_pure (x : α) (n : ℕ) : Few (pure x : Y T α).run n := trivial
theorem fewY_H (x : Point G) : Few (H (T := T) x).run 1 := few_bind (b := 0) (few_call _) fun _ => trivial
theorem fewY_expand (x : Key) : Few (expandA (T := T) x).run 1 := few_bind (b := 0) (few_call _) fun _ => trivial
theorem fewY_test (p : Prop) : Few (test (T := T) p).run 0 := by unfold test; split <;> trivial
theorem fewY_need (o : Option α) : Few (need (T := T) o).run 0 := trivial
theorem fewY_all {ι : Type} (l : List ι) {f : ι → Y T Unit} {a : ℕ} (h : ∀ x, Few (f x).run a) :
    Few (all l f).run (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact (fewY_bind (h x) fun _ => ih).mono (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem fewY_mapM {ι : Type} (l : List ι) {f : ι → Y T α} {a : ℕ} (h : ∀ x, Few (f x).run a) :
    Few (l.mapM f).run (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (fewY_bind (h x) fun _ => fewY_bind ih fun _ => fewY_pure _ 0).mono (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem fewY_step {y : Y T α} {f : α → Y T β} {a n : ℕ} (h : Few y.run a) (l : a ≤ n) (h' : ∀ x, Few (f x).run (n - a)) :
    Few (y >>= f).run n := (fewY_bind h h').mono (by omega)
theorem few_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : Few (pieceTries (T := T) key sid C l).run l.length := by
  induction l with
  | nil => trivial
  | cons r l ih =>
    unfold pieceTries
    refine fewY_step (fewY_H _) (Nat.le_add_left ..) fun lab => ?_
    generalize G.dist.draw (G.W.prf.use key (.piece lab)) = o
    refine fewY_step (fewY_need o) (Nat.zero_le _) fun _ => ?_
    split
    · trivial
    · exact ih
theorem few_piece (seed : Key) (sid : Dig) (C : PieceSet G) : Few (piece (T := T) seed sid C).run 65 :=
  fewY_step (fewY_H _) (by omega) fun _ => (few_tries _ _ _ _).mono (List.length_finRange (n := 64)).le
theorem few_keyId (K : Key) (sid : Dig) (i j : Party G) : Few (keyId (T := T) K sid i j).run 1 :=
  fewY_bind (b := 0) (fewY_H _) fun _ => trivial
theorem length_held (i : Party G) : (held i).length ≤ 2 ^ G.n :=
  (List.length_filter_le ..).trans ((List.length_filterMap_le ..).trans (by simp))
theorem length_others (i : Party G) : (others i).length ≤ G.n := (List.length_filter_le ..).trans (by simp)
theorem few_check (p : Description G) (r : RecoveryData G) : Few (check (T := T) p r).run (G.n + 4) := by
  have : (parties G).length = G.n := by simp [parties]
  unfold check
  refine fewY_step (fewY_test _) (by omega) fun _ => fewY_step (fewY_H _) (by omega) fun _ =>
    fewY_step (fewY_H _) (by omega) fun _ => fewY_step (fewY_H _) (by omega) fun _ =>
    fewY_step (fewY_all (a := 1) _ fun _ => fewY_step (fewY_H _) le_rfl fun _ => fewY_test _) (by omega) fun _ =>
    fewY_step (fewY_expand _) (by omega) fun _ => trivial
theorem few_load (P : Public G) (i : Party G) (secret : List Key) :
    Few (load (T := T) P i secret).run (65 * 2 ^ G.n + G.n + 3) := by
  have h1 := length_held i; have h2 := length_others i
  unfold load
  refine fewY_step (fewY_H _) (by omega) fun x => ?_
  refine fewY_step (fewY_expand _) (by omega) fun A => fewY_step (few_keyId ..) (by omega) fun _ =>
    fewY_step (fewY_test _) (by omega) fun _ => ?_
  dsimp only
  split
  · exact fewY_step (fewY_all (a := 1) _ fun _ => fewY_step (few_keyId ..) le_rfl fun _ => fewY_test _) (by omega) fun _ =>
      fewY_step (fewY_mapM _ fun _ => few_piece ..) (by omega) fun _ => fewY_step (fewY_test _) (by omega) fun _ =>
      fewY_step (fewY_test _) (by omega) fun _ => trivial
  · exact fewY_step (fewY_mapM _ fun _ => few_piece ..) (by omega) fun _ => fewY_step (fewY_test _) (by omega) fun _ =>
      fewY_step (fewY_test _) (by omega) fun _ => trivial
end Fail
end Rime.OpenForm.Blame
