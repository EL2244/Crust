import Cost.Proof.ShapeSet
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {α β ι Q : Type} {E : Library} {v w : Val} {c c' : Code} {m m' n N s : ℕ} {r : _root_.Cost.Rep β}

def upTill (n b : ℕ) (r : _root_.Cost.Rep β) : _root_.Cost.Rep (ℕ → β) := fun g w =>
  w.size ≤ b ∧ (∀ i < n, r (g i) (w.get (num i).path)) ∧ ∀ i, n ≤ i → w.get (num i).path = num 0
abbrev tabCode (c' c : Code) : Code := upToBy c' (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))
theorem Ev.tabulate {g : ℕ → β} (hn : Ev E v n (upto N) c' m') (h : ∀ i < n, Ev E (pair v (num i)) (g i) r c m)
    (hs : ∀ y u, r y u → u.size ≤ s) : Ev E v g (upTill n (N * (4 * wd N + s) + 1) r) (tabCode c' c)
      (N * (m + 4 * N.size + 28) + 1 + m' + 9) := by
  refine (Ev.upToBy (m := m + 2 * N.size + 11) (x := ()) (r := fun _ u => u = num 0) (fun i u => upTill i (i * (4 * wd N + s) + 1) r g u) hn
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ ⟨by simp [Val.size], fun _ e => absurd e (Nat.not_lt_zero _), fun _ _ => get_zero _⟩)
    (fun i e t u => ?_) fun _ u => ⟨u.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hn.most)), u.2⟩).le (le_of_eq (by simp only [Nat.size_zero]; ring))
  obtain ⟨y, j, h1, h2, h3⟩ := (h i e).out
  have := Nat.size_le_size (e.le.trans hn.most)
  refine ⟨t.put (num i).path y, 1 + (3 + (1 + j + 1) + 1) + 1 + 2 * (i.size + 1) + 1, ?_, ⟨?_, fun z hz => ?_, fun z hz => ?_⟩, by omega⟩
  · simp only [run]; show ((((run E c (pair v (num i))).bind _).bind _).bind _).bind _ = _
    rw [show run E c (pair v (num i)) = _ from h1]; rfl
  · have := size_put y (num i).path t; have := length_path (num i); have := hs _ _ h2; have := u.1
    simp only [Val.size, wd_eq, Nat.succ_mul] at *; omega
  · rw [get_put]; split_ifs with e'
    · rw [Val.num.inj e']; exact h2
    · exact u.2.1 z (lt_of_le_of_ne (by omega) fun e'' => e' (congrArg num e''))
  · rw [get_put, if_neg (by simp; omega)]; exact u.2.2 z (by omega)
theorem ev_cell {t : Val} {i : ℕ} {y : β} (h : r y (t.get (num i).path)) (hi : i ≤ N) :
    Ev E (pair t (num i)) y r (.op .get) (2 * wd N) :=
  ⟨_, _, rfl, h, by have := Nat.size_le_size hi; simp only [Val.snd, Val.size, wd_eq]; omega⟩
abbrev refitCode (n : ℕ) : Code := tabCode (.num n) (.op .get)
theorem ev_refit {f : Fin n → β} [Zero β] (h : table r f w) (hs : ∀ y u, r y u → u.size ≤ s) :
    Ev E w (nth f) (upTill n (n * (4 * wd n + s) + 1) r) (refitCode n) (n * (2 * wd n + 4 * n.size + 28) + 1 + wd n + 9) :=
  Ev.tabulate ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq n).ge⟩ (fun i hi => ev_cell (by rw [nth, dif_pos hi]; exact h ⟨i, hi⟩) hi.le) hs
theorem upTill.fin {f : Fin n → β} [Zero β] {b : ℕ} (h : upTill n b r (nth f) w) : fits b (table r) f w :=
  ⟨fun i => by have := h.2.1 i i.isLt; rwa [nth, dif_pos i.isLt] at this, h.1⟩
theorem upTill.nat {g : ℕ → β} [Zero β] {b : ℕ} (h : upTill n b r g w) (h0 : r 0 (num 0)) (hg : ∀ i, n ≤ i → g i = 0) :
    fits b (table r) g w := ⟨fun i => by
  by_cases e : i < n
  · exact h.2.1 i e
  · change r _ (w.get (num i).path); rw [h.2.2 i (by omega), hg i (by omega)]; exact h0, h.1⟩
end MoulinMajority.Counted.Programs.Simulator
