-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateAsk`.
import MoulinMajority.Adaptive.Counted.Proof.Code.LateSpreadMore
open Common Cost Shared.Gauss
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

abbrev gotCode (j d : ℕ) : Code := .ite (ap .eq (.comp .fst .snd) (.num j)) (.comp .snd .snd) (.num d)
theorem ev_got (j d : ℕ) {y : γ} {r : _root_.Cost.Rep γ} {u : Val} (i : ℕ) (e : u.fst = Val.num i) (h : i = j → r y u.snd) (h' : i ≠ j → r y (Val.num d))
    (l : i < 8 ∧ j < 8 ∧ d < 2 := by decide) : Ev E (pair v u) y r (gotCode j d) 30 := by
  have s (x : ℕ) (l : x < 8) : x.size ≤ 3 := Nat.size_le.2 l
  have h1 : Ev E (pair v u) i (sized 4) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨e, e ▸ Nat.succ_le_succ (s i l.1)⟩, le_rfl⟩
  have h2 : Ev E (pair v u) j (sized 4) (.num j) 4 := ev_num j 4 (Nat.succ_le_succ (s j l.2.1))
  exact ((inferInstance : Ev E (pair v u) (i = j) _ _ _).branch (m' := 3) (m'' := 4) (fun _ => test_zero)
    (fun g => ⟨_, _, rfl, h g, le_rfl⟩) fun g => ⟨_, _, rfl, h' g, Nat.succ_le_succ (s d (by omega))⟩).le (by omega)
variable (z : _root_.Cost.Held answer)
theorem got_matrix (rho : Key) : Ev E (pair v z.w) (Answer.get (.matrix rho) z.a) matrix (gotCode 0 0) 30 := by
  obtain ⟨a, u, g⟩ := z
  cases a
  · exact ev_got 0 0 0 g.1 (fun _ => g.2) fun e => absurd rfl e
  · exact ev_got 0 0 1 g.1 (by decide : 1 ≠ 0).elim fun _ => Blank.out (x := (0 : Mat))
  · exact ev_got 0 0 2 g.1 (by decide : 2 ≠ 0).elim fun _ => Blank.out (x := (0 : Mat))
  · exact ev_got 0 0 3 g.1 (by decide : 3 ≠ 0).elim fun _ => Blank.out (x := (0 : Mat))
  · exact ev_got 0 0 4 g (by decide : 4 ≠ 0).elim fun _ => Blank.out (x := (0 : Mat))
theorem weights_zero : table (table (sized 9)) (0 : Weights) (Val.num 0) := fun _ _ => by rw [get_zero, get_zero]; exact ⟨rfl, by decide⟩
theorem got_weights (rid ω) : Ev E (pair v z.w) (Answer.get (.weights rid ω) z.a) (table (table (sized 9))) (gotCode 1 0) 30 := by
  obtain ⟨a, u, g⟩ := z
  cases a
  · exact ev_got 1 0 0 g.1 (by decide : 0 ≠ 1).elim fun _ => weights_zero
  · exact ev_got 1 0 1 g.1 (fun _ => g.2) fun e => absurd rfl e
  · exact ev_got 1 0 2 g.1 (by decide : 2 ≠ 1).elim fun _ => weights_zero
  · exact ev_got 1 0 3 g.1 (by decide : 3 ≠ 1).elim fun _ => weights_zero
  · exact ev_got 1 0 4 g (by decide : 4 ≠ 1).elim fun _ => weights_zero
theorem empty_bytes : sized 520 ([] : Bytes) (Val.num 1) := ⟨rfl, by decide⟩
theorem got_mu (key A m) : Ev E (pair v z.w) (Answer.get (.spend key A m) z.a) (sized 520) (gotCode 2 1) 30 := by
  obtain ⟨a, u, g⟩ := z
  cases a
  · exact ev_got 2 1 0 g.1 (by decide : 0 ≠ 2).elim fun _ => empty_bytes
  · exact ev_got 2 1 1 g.1 (by decide : 1 ≠ 2).elim fun _ => empty_bytes
  · exact ev_got 2 1 2 g.1 (fun _ => g.2) fun e => absurd rfl e
  · exact ev_got 2 1 3 g.1 (by decide : 3 ≠ 2).elim fun _ => empty_bytes
  · exact ev_got 2 1 4 g (by decide : 4 ≠ 2).elim fun _ => empty_bytes
theorem picks_none : table (maybe pick) (fun _ : ℕ => none) (Val.num 0) := fun _ => get_zero _
theorem got_picks (r A mu wt) : Ev E (pair v z.w) (Answer.get (.offsets r A mu wt) z.a) (table (maybe pick)) (gotCode 3 0) 30 := by
  obtain ⟨a, u, g⟩ := z
  cases a
  · exact ev_got 3 0 0 g.1 (by decide : 0 ≠ 3).elim fun _ => picks_none
  · exact ev_got 3 0 1 g.1 (by decide : 1 ≠ 3).elim fun _ => picks_none
  · exact ev_got 3 0 2 g.1 (by decide : 2 ≠ 3).elim fun _ => picks_none
  · exact ev_got 3 0 3 g.1 (fun _ => g.2.1) fun e => absurd rfl e
  · exact ev_got 3 0 4 g (by decide : 4 ≠ 3).elim fun _ => picks_none
theorem picks_end (r A mu wt) (τ : ℕ) (e : 32 ≤ τ) : Answer.get (.offsets r A mu wt) z.a τ = none := by
  obtain ⟨a, u, g⟩ := z
  cases a <;> first | rfl | exact g.2.2 τ e
omit z
theorem ev_counts (a b : ℕ) (h : a ≤ most ∧ b ≤ most := by decide) : Ev E v (a, b) counts (.pair (.num a) (.num b)) 40 := by
  have s (x : ℕ) (l : x ≤ most) : x.size ≤ 16 := Nat.size_le.2 (l.trans_lt (by decide))
  have := s a h.1; have := s b h.2
  exact ⟨_, _, rfl, ⟨⟨rfl, h.1⟩, rfl, h.2⟩, by omega⟩
scoped instance : Ev E v Step.other step (.num 0) 1 := ev_other
scoped instance {o : OutputShares} : Ev E v ((0 : OutputShares → Vals) o) vals (.num 0) 1 := ev_vals0
scoped instance {p : ReadyBatch} [h : Ev E v p pool c m] : Ev E v p.key record (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, e, g, _⟩ => e ▸ g
scoped instance {p : ReadyBatch} [h : Ev E v p pool c m] : Ev E v p.A matrix (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, _, e, _, g, _⟩ => e ▸ g
scoped instance {p : ReadyBatch} [h : Ev E v p pool c m] : Ev E v p.maskedKey vecP (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, e, _, _, g, _⟩ => e ▸ g
scoped instance {p : ReadyBatch} [h : Ev E v p pool c m] : Ev E v p.image (table (maybe vecQ)) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, e, _, _, _, g, _⟩ => e ▸ g
theorem ev_rho {key : KeyInfo} (h : Ev E v key record c m) : Ev E v key.rho (sized 258) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ g => g.1.1 ▸ ⟨rfl, Small.out key.rho⟩
theorem ask_matrix {o : OutputShares} {rho : Key} (h : Ev E v rho (sized a) c m) :
    Ev E v (Ask.matrix rho) (asked β o) (.pair (.num 0) c) (m + 2) := (h.tag 0 fun _ g => by rw [g.1]; rfl).le (by simp; omega)
theorem narrowQ (n : ℕ) (hn : n ≤ 6) : Made (2 ^ 8) fun c => ∀ E (x : Vec n Fq) w, table fq x w → Ev E w x vecQ c (2 ^ 19) := by
  apply Exists.intro
  refine ⟨fun E x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have h1 : Ev E w (n * 256) (upto 1536) (.num (n * 256)) 12 :=
      ⟨_, _, rfl, ⟨rfl, by omega⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
    exact ((ev_fin_fits (r := fq) h1 fun _ => Ev.want).as fun _ u => ⟨u.1, u.2.trans (by decide +kernel)⟩).le (by decide +kernel)
  · refine Sized.out.trans ?_
    have : (n * 256).size ≤ 11 := Nat.size_le.2 (by omega)
    simp only [Nat.size_zero, Nat.size_one]; omega
end MoulinMajority.Adaptive.Code.Late
