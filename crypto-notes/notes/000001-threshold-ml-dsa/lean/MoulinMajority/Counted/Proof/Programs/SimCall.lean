import MoulinMajority.Counted.Proof.Programs.Plan
import MoulinMajority.Counted.Proof.Programs.SeatCode
open Cost MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
open MoulinMajority.IdealSigner (Call)
open Moulin.Proof.Box (Ora)
variable {Q α γ : Type} {δ : ℝ≥0∞} {E : Library} {v : Val} {β : ℕ} {φ : Fees} {c c' c'' d e : Code}
  {m m' m'' j k s b : ℕ}

def marked (φ : Fees) : Fees := ⟨φ.move + 70, 0, 0, φ.ora + 70⟩
theorem sim_lowered {P : α → γ → ℕ → Prop} {p : OverIdeal α} {M : _root_.Cost.Run γ} (h : Sim δ (boxPort β (marked φ)) P p M) :
    Sim δ (atop E (boxPort β φ)) P (lowered p) M := by
  induction h with
  | ret h => exact .ret h
  | @ask P x u k k' hc _ ih =>
    refine Sim.ask (J := atop E (boxPort β φ)) (x := Sum.inl x) hc fun r w hr => (ih r w hr).mono fun a y g h => ?_
    have : (atop E (boxPort β φ)).fee (.inl x) = (boxPort β (marked φ)).fee x := by
      simp only [ontoPort, boxPort, port, marked]; split_ifs <;> rfl
    rwa [this]
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih

theorem ex_box {x : Call} {y : α} {r : _root_.Cost.Rep α} (h : Ev E v y r c m)
    (H : ∀ w, r y w → (boxPort β φ).call x (.inl w) ∧ w.size ≤ s) :
    _root_.Cost.Ex E δ (boxPort β φ) v (call x) ((boxPort β φ).reply x) (.comp .ask c) (m + s + (if x.isOra then φ.ora else φ.move) + 1) :=
  Ex.call (r := fun _ => r y) (h := h.as fun _ => id) (a := ⟨fun w g => ⟨(H w g).1, (H w g).2, le_rfl⟩⟩)
theorem ex_ora {z : Ora} {w : Val} (h : oraCall β z w) :
    _root_.Cost.Ex E δ (boxPort β φ) w (call (Call.ora z)) (oraReply z) (.comp .ask .id) (big β + φ.ora + 8) := by
  refine (ex_box (x := .ora z) (y := ()) (r := fun _ u => u = w) (s := big β + 2) (m := 1) ⟨_, _, rfl, rfl, le_rfl⟩ ?_).mono (fun _ _ => id)
    (by simp only [Call.isOra, if_true]; omega)
  rintro _ rfl
  refine ⟨⟨_, rfl, h, by simp [h.1, Call.isOra]⟩, ?_⟩
  have := h.2.2
  rw [size_split (.inr (by rw [h.2.1]; cases z <;> exact Val.noConfusion)), h.1]; simp only [size_num, Nat.size_zero]; omega
theorem ex_key {x : Moulin.Proof.Class} (h : Ev E v x (sized b) c m) :
    _root_.Cost.Ex E δ (boxPort β φ) v (call (Call.key x)) (maybe cnt) (.comp .ask (.pair (.num 1) c)) (m + φ.move + 10) :=
  (ex_box (x := .key x) (s := 5) ((evTag 1).two h) fun _ ⟨_, _, e, g, g'⟩ => by
    subst e; subst g; rw [g'.1]
    exact ⟨⟨_, rfl, rfl, by simp [Val.fst, Call.isOra]⟩, by cases x <;> decide⟩).mono (fun _ _ => id)
    (by simp only [Call.isOra, Nat.size_one, Bool.false_eq_true, if_false]; omega)
abbrev underCode (c c' : Code) : Code := .comp .ask (.pair (.num 2) (.pair c (.pair c' (.num 0))))
theorem ex_under {of : ℕ} {x : IdealSigner.Step} (h : Ev E v of (sized (2 ^ 16)) c m) (h' : Ev E v x (fits s (stepCall β)) c' m') :
    _root_.Cost.Ex E δ (boxPort β φ) v (MoulinMajority.under of x) (maybe (stepValue x)) (underCode c c') (m + m' + s + 2 ^ 16 + φ.move + 20) :=
  (ex_box (x := .under of x) (s := s + 2 ^ 16 + 7) ((evTag 2).two (h.two (h'.two evEnd))) fun _ ⟨_, _, e, g, a, _, e', g', y, _, e'', g'', g₃⟩ => by
    subst e; subst e'; subst e''; subst g; subst g₃
    refine ⟨⟨_, rfl, ⟨a, y, rfl, g', g''.1⟩, by simp [Val.fst, Call.isOra]⟩, ?_⟩
    have := g'.2; have := g''.2; have : Nat.size 2 = 2 := by decide +kernel
    simp only [Val.size, Nat.size_zero]; omega).mono (fun _ _ => id) (by
    have : Nat.size 2 = 2 := by decide +kernel
    simp only [Call.isOra, Bool.false_eq_true, if_false]; omega)

theorem ev_move1 {rid : Dig} (h : Ev E v rid (sized b) c m) :
    Ev E v (Step.mask 0 rid) (fits 600 (stepCall β)) (.pair (.num 0) (.pair (.num 0) c)) (m + 4) :=
  (((evTag 0).two ((evTag 0).two h)).as fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => by
    subst e; subst e'; subst g; subst g'; rw [g''.1]
    have := Small.out rid
    exact ⟨⟨rfl, rfl⟩, by simp only [Val.size, Nat.size_zero]; omega⟩).le (by simp only [Nat.size_zero]; omega)
theorem ev_omega : Ev E v (Step.seed 0) (fits 8 (stepCall β)) (.pair (.num 1) (.num 0)) 4 :=
  ⟨_, _, rfl, ⟨⟨rfl, rfl⟩, by decide⟩, by decide⟩
theorem ev_move2 : Ev E v (Step.sums 0) (fits 8 (stepCall β)) (.pair (.num 2) (.num 0)) 5 :=
  ⟨_, _, rfl, ⟨⟨rfl, rfl⟩, by decide +kernel⟩, by decide +kernel⟩
theorem ev_opens : Ev E v Step.publish (fits 8 (stepCall β)) (.pair (.num 3) (.num 0)) 5 :=
  ⟨_, _, rfl, ⟨rfl, by decide +kernel⟩, by decide +kernel⟩
theorem sizes : Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 := by decide +kernel
variable {no : ℕ} {i : Fin 4}
theorem ev_block {a : Fin 4 → Both Moulin.Fp} (h : Ev E v no (sized 320) c m)
    (h' : Ev E v a (fits (2 ^ 22) (table (_root_.Cost.both (table fp) (table fp)))) c' m') :
    Ev E v (Step.use (.block no a)) (fits (2 ^ 22 + 400) (stepCall β))
      (.pair (.num 4) (.pair (.num 0) (.pair c (.pair c' (.num 0))))) (m + m' + 10) :=
  (((evTag 4).two ((evTag 0).two (h.two (h'.two evEnd)))).as fun _ ⟨_, _, e, g, _, _, e1, g1, x, _, e2, g2, y, _, e3, g3, g4⟩ => by
    subst e; subst e1; subst e2; subst e3; subst g; subst g1; subst g4
    have := g2.2; have := g3.2; have := sizes
    exact ⟨⟨rfl, x, y, rfl, g2, g3⟩, by simp only [Val.size, Nat.size_zero]; omega⟩).le (by have := sizes; simp only [Nat.size_zero]; omega)
theorem ev_next3 (h : Ev E v no (sized 320) c m) (h' : Ev E v i (sized b) c' m') :
    Ev E v (Step.use (.release no i)) (fits 400 (stepCall β))
      (.pair (.num 4) (.pair (.num 3) (.pair c (.pair c' (.num 0))))) (m + m' + 12) :=
  (((evTag 4).two ((evTag 3).two (h.two (h'.two evEnd)))).as fun _ ⟨_, _, e, g, _, _, e1, g1, x, _, e2, g2, y, _, e3, g3, g4⟩ => by
    subst e; subst e1; subst e2; subst e3; subst g; subst g1; subst g4; rw [g3.1]
    have := g2.2; have := size_le_of_lt (d := 2) i.isLt; have := sizes
    exact ⟨⟨rfl, x, rfl, g2⟩, by simp only [Val.size, Nat.size_zero, code] at *; omega⟩).le (by have := sizes; omega)
theorem ev_next2 {x : Shared.Gauss.Chal} (h : Ev E v no (sized 320) c m) (h' : Ev E v i (sized b) c' m') (h'' : Ev E v x chal c'' m'') :
    Ev E v (Step.use (.test no i x)) (fits (2 ^ 16) (stepCall β))
      (.pair (.num 4) (.pair (.num 2) (.pair c (.pair c' (.pair c'' (.num 0)))))) (m + m' + m'' + 13) :=
  (((evTag 4).two ((evTag 2).two (h.two (h'.two (h''.two evEnd))))).as
    fun _ ⟨_, _, e, g, _, _, e1, g1, x, _, e2, g2, _, _, e3, g3, y, _, e4, g4, g5⟩ => by
    subst e; subst e1; subst e2; subst e3; subst e4; subst g; subst g1; subst g5; rw [g3.1]
    have := g2.2; have := g4.2; have := size_le_of_lt (d := 2) i.isLt; have := sizes
    exact ⟨⟨rfl, x, y, rfl, g2, g4⟩, by simp only [Val.size, Nat.size_zero, code] at *; omega⟩).le (by have := sizes; omega)
theorem ev_next1 {y : Bytes} {W : Vec 6 Fq} (h : Ev E v no (sized 320) c m) (h' : Ev E v i (sized b) c' m')
    (h'' : Ev E v y (sized β) c'' m'') (hW : Ev E v W vecQ d j) :
    Ev E v (Step.use (.commit no i y W)) (fits (β + 2 ^ 19) (stepCall β))
      (.pair (.num 4) (.pair (.num 1) (.pair c (.pair c' (.pair c'' (.pair d (.num 0))))))) (m + m' + m'' + j + 14) :=
  (((evTag 4).two ((evTag 1).two (h.two (h'.two (h''.two (hW.two evEnd)))))).as
    fun _ ⟨_, _, e, g, _, _, e1, g1, x, _, e2, g2, _, _, e3, g3, y, _, e4, g4, z, _, e5, g5, g6⟩ => by
    subst e; subst e1; subst e2; subst e3; subst e4; subst e5; subst g; subst g1; subst g6; rw [g3.1]
    have := g2.2; have := g4.2; have := g5.2; have := size_le_of_lt (d := 2) i.isLt; have := sizes
    exact ⟨⟨rfl, x, y, z, rfl, g2, g4, g5⟩, by simp only [Val.size, Nat.size_zero, Nat.size_one, code] at *; omega⟩).le
    (by have := sizes; simp only [Nat.size_one]; omega)
end MoulinMajority.Counted.Programs.Simulator
