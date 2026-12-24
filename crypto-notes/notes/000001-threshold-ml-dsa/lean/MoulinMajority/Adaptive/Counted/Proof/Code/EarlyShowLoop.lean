-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShowLoop`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.Play
import MoulinMajority.Counted.Proof.Programs.AlgVals
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {σ O Q A : Type} {R : Q → Type} {β : ℕ} {get : (x : Q) → A → R x} {t : Task G} {o : O} {rQ : _root_.Cost.Rep Q} {rA : _root_.Cost.Rep A} {r : _root_.Cost.Rep γ}

def rest (get : (x : Q) → A → R x) (F : σ → PartySteps G O Q R γ) (y : PartySteps G O Q R (γ ⊕ σ) × List (Event G A)) :
    PartySteps G O Q R γ × List (Event G A) :=
  match y with | (.done x, h) => play get h (Sum.elim .done F x) | (p, h) => (p.bind (Sum.elim .done F), h)
abbrev again' (c : Code) : Code := .ite (.comp .fst (.comp .fst .snd)) .snd (.ite (.comp .fst (.comp .snd (.comp .fst .snd)))
  (.comp c (.pair (.comp .snd (.comp .snd (.comp .fst .snd))) (.comp .snd .snd))) .snd)
abbrev last' : Code := .ite (.comp .fst .fst) .id (.pair (.pair (.num 0) (.comp .snd (.comp .snd .fst))) .snd)
abbrev rounds' (D : ℕ) (c : Code) : Code :=
  .comp last' (upToBy (.num D) (.pair (.pair (.num 0) (.pair (.num 1) .fst)) .snd) (again' c))
theorem rounds (F : σ → PartySteps G O Q R γ) (f : σ → PartySteps G O Q R (γ ⊕ σ)) (hF : ∀ x, F x = (f x).bind (Sum.elim .done F))
    (S : ℕ → _root_.Cost.Rep σ) (h0 : ∀ x w, ¬ S 0 x w) (h : ∀ d x w, S (d + 1) x w → Plays β E get t o rQ rA w (f x) (either r (S d)) c m)
    {D : ℕ} (hD : D < 16) {x : σ} (hx : S D x v) : Plays β E get t o rQ rA v (F x) r (rounds' D c) (D * (m + 60) + 50) := ⟨fun l w e => by
  have hs : D.size ≤ 4 := Nat.size_le.2 hD
  refine (Ev.comp (m' := 16) (e := ()) (r := fun _ u => ∃ y, front β t o rQ rA (either r (S 0)) y u ∧ play get l (F x) = rest get F y)
    (Ev.upToBy (N := D) (n := D) (m := m + 30) (m' := 9) (m'' := 5) (x := ()) (r := fun _ u => u = pair (pair (num 0) (pair (num 1) v)) w)
      (fun i u => ∃ y, front β t o rQ rA (either r (S (D - i))) y u ∧ play get l (F x) = rest get F y)
      ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by omega⟩ ⟨_, _, rfl, rfl, by simp [Nat.size_one]⟩
      (fun _ u => ⟨(.done (.inr x), l), u ▸ ⟨e, rfl, rfl, hx⟩, rfl⟩) (fun i hi u ⟨y, p, q⟩ => ?_) fun _ u => by simpa using u)
    fun u ⟨y, p, q⟩ => ?_).le (by have := Nat.mul_le_mul_left D (show m + 30 + 2 * D.size + 17 ≤ m + 60 by omega); omega)
  · obtain ⟨d, hd⟩ : ∃ d, D - i = d + 1 := ⟨D - i - 1, by omega⟩
    rw [show D - (i + 1) = d by omega]; rw [hd] at p
    have s1 : Ev E (pair (pair (pair v w) (num i)) u) () (fun _ z => z = u) .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have s2 : Ev E (pair (pair (pair v w) (num i)) u) () (fun _ z => z = u.fst.fst) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have s3 : Ev E (pair (pair (pair v w) (num i)) u) () (fun _ z => z = u.fst.snd.fst) (.comp .fst (.comp .snd (.comp .fst .snd))) 7 :=
      ⟨_, _, rfl, rfl, le_rfl⟩
    obtain ⟨(b | x') | _ | _ | _, l'⟩ := y
    · exact (s2.branch (p := False) (m' := 0) (fun _ g => by simp [g, p.2.1]) False.elim fun _ =>
        s3.branch (p := False) (m' := 0) (fun _ g => by simp [g, p.2.2.1]) False.elim fun _ =>
          s1.as fun _ g => ⟨(.done (.inl b), l'), g ▸ p, q⟩).le (by omega)
    · exact (s2.branch (p := False) (m' := 0) (fun _ g => by simp [g, p.2.1]) False.elim fun _ =>
        s3.branch (p := True) (m'' := 0) (fun _ g => by simp [g, p.2.2.1]) (fun _ =>
          Ev.comp (m := 11) (e := ()) (r := fun _ z => z = pair u.fst.snd.snd u.snd) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ g => by
            subst g; exact ((h d x' _ p.2.2.2).out l' _ p.1).as fun _ g' => ⟨_, g', by rw [q, rest, Sum.elim_inr, hF, play_bind]; rcases play get l' (f x') with ⟨_ | _ | _ | _, _⟩ <;> rfl⟩)
          fun g => (g trivial).elim).le (by omega)
    · exact (s2.branch (p := True) (m'' := 0) (fun _ g => by simp [g, show u.fst.fst = _ from p.2]) (fun _ =>
        s1.as fun _ g => ⟨(.fail, l'), g ▸ p, q⟩) fun g => (g trivial).elim).le (by omega)
    all_goals exact (s2.branch (p := True) (m'' := 0) (fun _ g => by simp [g, p.2.1]) (fun _ =>
        s1.as fun _ g => by subst g; refine ⟨_, ?_, q⟩; exact p) fun g => (g trivial).elim).le (by omega)
  · have s1 : Ev E u () (fun _ z => z = u) .id 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have s2 : Ev E u () (fun _ z => z = u.fst.fst) (.comp .fst .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    rw [q]
    obtain ⟨(b | x') | _ | _ | _, l'⟩ := y
    · exact (s2.branch (p := False) (m' := 0) (m'' := 9) (fun _ g => by simp [g, p.2.1]) False.elim fun _ =>
        ⟨_, _, rfl, by rw [rest, Sum.elim_inl, play_done]; exact ⟨p.1, rfl, p.2.2.2⟩, le_rfl⟩).le (by omega)
    · exact (h0 _ _ p.2.2.2).elim
    · exact (s2.branch (p := True) (m'' := 0) (fun _ g => by simp [g, show u.fst.fst = _ from p.2]) (fun _ =>
        s1.as fun _ g => g ▸ p) fun g => (g trivial).elim).le (by omega)
    all_goals exact (s2.branch (p := True) (m'' := 0) (fun _ g => by simp [g, p.2.1]) (fun _ =>
        s1.as fun _ g => by subst g; exact p) fun g => (g trivial).elim).le (by omega)⟩

abbrev loadCell : Code := .pair (ap .add (.comp .fst (.comp .snd .fst)) (.num 1))
  (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd .fst)) .snd))
theorem ev_load {l : List γ} {x : γ} (h : Ev E v l (many r k) c m) [z : Blank r x] : Ev E v (fun i => l.getD i x) (table r)
    (.comp .snd (walk c (.pair (.num 0) (.num 0)) loadCell)) (m + k * (4 * k.size + 60) + 25) :=
  ((h.walk (m'' := 3 * k.size + 37) (m' := 3) (x := ()) (s₀ := fun _ s => s = pair (num 0) (num 0)) (e := ())
    (s₁ := fun _ s => table r (fun i => l.getD i x) s.snd)
    (fun d s => ∃ T, s = pair (num d.length) T ∧ table r (fun i => d.getD i x) T) ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ u => ⟨_, u, fun _ => (get_zero _).symm ▸ z.out⟩) (fun d y t e u s p ⟨T, e₀, p'⟩ => by
      subst e₀
      have := Nat.size_le_size (done_lt e h.long).le
      refine ⟨pair (num (d.length + 1)) (T.put (num d.length).path u),
        5 + (Nat.size 1 + 1) + 1 + (d.length.size + Nat.size 1 + 1) + 1 + (5 + (5 + 1 + 1) + 1 + 2 * (d.length.size + 1) + 1) + 1, rfl,
        ⟨_, by rw [List.length_append]; rfl, fun i => ?_⟩, by rw [Nat.size_one]; omega⟩
      show r ((d ++ [y]).getD i x) ((T.put (num d.length).path u).get (num i).path)
      rw [get_put]; split_ifs with e'
      · obtain rfl := Val.num.inj e'; simpa using p
      · have : r (d.getD i x) _ := p' i
        rcases lt_or_gt_of_ne (show i ≠ d.length from fun g => e' (congrArg num g)) with g | g
        · rwa [List.getD_append _ _ _ _ g]
        · rw [List.getD_eq_default _ _ (by simp; omega)]; rwa [List.getD_eq_default _ _ g.le] at this)
    fun _ ⟨_, e, u⟩ => e ▸ u).comp (m' := 1) fun _ u => ⟨_, _, rfl, u, le_rfl⟩).le
    (by rw [show 3 * k.size + 37 + k.size + 23 = 4 * k.size + 60 by omega]; omega)
end MoulinMajority.Adaptive.Code.Early
