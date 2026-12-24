import MoulinHelped.Counted.Proof.Programs.GameHost
import MoulinHelped.Counted.Proof.Programs.SimBank
import MoulinHelped.Counted.Proof.Programs.SimHooks
import MoulinHelped.Counted.Proof.Programs.SimLast
import MoulinHelped.Counted.Proof.Programs.SimPad
import MoulinHelped.Counted.Proof.Programs.SimPrices
open Cost MoulinHelped.Sim
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
open MoulinMajority.IdealSigner (Call)
variable {G : Setup} (k : Kit G) {E : Library} {β π : ℕ} {δ : ℝ≥0∞}

set_option maxRecDepth 8000
set_option exponentiation.threshold 400
abbrev oraCode : Code := .comp (.comp .ask .id) (.pair (.num 0) .snd)
abbrev wideCode : Code := .ite .snd (.num 0) wide_made.code
theorem hooked [Lends E G k β π] [Gauss E δ π] (φ : Fees) : Hooked β E δ (boxPort β φ) true (Sim.hooks (G := G)) firstCommit (num 0) oraCode wideCode
    (before_made k).code (first_made k).code (big β + φ.ora + 30) (2 ^ 33 + 2) (beforeFee π φ.move)
    (firstFee π φ.move) where
  lift p v r c n e := lift_via β (J := boxPort β φ) (f := big β + φ.ora + 30) (fun t => Vias.of (fun _ _ g => by cases g.1) fun z u g => by
    obtain rfl := Sum.inl.inj g.1
    exact ⟨_, (ex_ora (w := pair (num 0) (code z)) ⟨rfl, rfl, g.2⟩).after (v := pair t (code z)) (c' := .pair (.num 0) .snd) rfl,
      by simp only [oraPort, Nat.size_zero]; omega⟩) p v r c n e
  wide h := by
    have T : Ev E (pair (num 0) (code h)) (h = true) (sized 2) .snd 1 := ⟨_, _, rfl, by cases h <;> exact ⟨by simp [code, Val.snd], by decide⟩, le_rfl⟩
    refine ⟨Sim.test T (fun m hm e => ?_) fun m hm e => ?_⟩
    · subst e; exact .ret ⟨Blank.out, by simp only [Nat.size_zero]; omega⟩
    · obtain rfl : h = false := by simpa using e
      exact (wide_made.spec E _ _ δ _ _).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩
  before := (before_made k).spec E β π δ φ
  first := (first_made k).spec E β π δ φ
theorem fee_move {x : Move G} (φ : Fees) (h : ¬ x.isOra) : moveFee φ x = if isLook x then φ.ora else φ.move := by
  cases x with
  | online y => cases y <;> first | rfl | exact absurd rfl h
  | _ => rfl
abbrev hostCode : Code := (host_made k oraCode wideCode (before_made k).code (first_made k).code (padHook_made k).code).code
def simSolver : Reduction := ⟨.pair (.num 0) (.num 0), .comp (.comp .ask .id) .fst, .comp (hostCode k) (.pair (.num 0) .id),
  .comp (last_made k).code (.pair .fst (.comp .snd .snd))⟩
theorem sim_size : (simSolver k).size ≤ 2 ^ 31 + 2 ^ 28 := by
  have h1 := (inferInstance : Sized (hostCode k) _).out
  have h2 := (inferInstance : Sized (last_made k).code _).out
  have h3 := (inferInstance : Sized (before_made k).code _).out
  have h4 := (inferInstance : Sized (first_made k).code _).out
  have h5 := (inferInstance : Sized wide_made.code _).out
  have h6 := (inferInstance : Sized (padHook_made k).code _).out
  have e1 : oraCode.size = 7 := by decide
  have e2 : wideCode.size = wide_made.code.size + 3 := by simp only [Code.size, Nat.size_zero]; omega
  have e3 : (simSolver k).size = (hostCode k).size + (last_made k).code.size + 18 := by
    simp only [simSolver, Reduction.size, Code.size, Nat.size_zero]; omega
  rw [e3]; rw [e1, e2] at h1; omega
def share (π f : ℕ) : ℕ := shareSteps + shareBoxes * π + 8 * f
theorem share_pays (π f : ℕ) : Pays (G := G) (share π f) (tableSteps + 2 ^ 32)
    (fun t => firstFee π f t + (2 ^ 33 + 2) + beforeFee π f + (passSteps + passBoxes * π)) (worth (share π f) (tableSteps + 2 ^ 32)) :=
  pays (by unfold share shareSteps; omega) fun t => by
    unfold firstFee beforeFee share ahead Early.outsFor shareSteps shareBoxes passSteps passBoxes; split_ifs <;> omega
theorem sim_ge (π : ℕ) : lateSteps + 1844 * 2 ^ 38 ≤ simSteps ∧ replySteps + shareSteps + 2 ^ 10 ≤ simSteps ∧
    lateBoxes * π + 235734 * π ≤ simBoxes * π ∧ replyBoxes * π + shareBoxes * π ≤ simBoxes * π :=
  ⟨le_max_left .., le_max_right .., Nat.add_mul .. ▸ Nat.mul_le_mul_right π (le_max_left ..), Nat.add_mul .. ▸ Nat.mul_le_mul_right π (le_max_right ..)⟩
theorem banks_le (C : ℕ) (x : Move G) : banks C x ≤ C ∧ (isLook x ∨ (∃ y, x = .online y) → banks C x = 0) := by
  rcases x with _ | _ | _ | _ | _ <;> simp [banks, isLook]
def banked (β s j c : ℕ) : _root_.Cost.Rep (GameState G) := fun z w => (∃ n ≤ 4 * j, wholly β true n z w) ∧
  (∀ a ∈ z.1.runs, Green z.1.tables a) ∧ c = bank (worth s (tableSteps + 2 ^ 32)) z.1.runs
variable {k} in
theorem sim_host {j : ℕ} (l : Lends E G k β π) [Gauss E δ π] (φ : Fees) (x : Move G) (v : Val) (s : GameState G) (t : Val) (c n : ℕ) (hj : j < 2 ^ 290)
    (hx : ¬ x.isOra) (hc : moveCall β x v) (hn : n ≤ 4 * j) (hS : wholly β true n s t)
    (hG : ∀ a ∈ s.1.runs, Green s.1.tables a) (hk : c = bank (worth (share π (φ.move + 70)) (tableSteps + 2 ^ 32)) s.1.runs) :
    Sim δ (atop E (boxPort β φ)) (fun y (z : Val × ℕ) g => moveReply x y.1 z.1.fst ∧ ∃ k', banked β (share π (φ.move + 70)) (j + 1) k' y.2 z.1.snd ∧
      z.2 + g + k' ≤ moveFee (⟨simSteps + simBoxes * π + 32 * φ.move + 2 ^ 11 * φ.ora, 0, 0, 2 ^ 29 + 8 * π + φ.ora⟩ : Fees) x + c)
      ((simM G).host x s) (run E (.comp (hostCode k) (.pair (.num 0) .id)) (pair v t)) := by
  have := l.large.2.1
  have H := (host_made k _ _ _ _ _).spec E β π δ _ _ _ true _ _ _ _ _ _ _ (hooked k (marked φ)) _ n x s v t
    (fun _ => (padHook_made k).spec E β π δ (marked φ)) (by omega) hc hx (by simp) hS
  refine (sim_lowered (sim_meets (H.after (v := pair v t) (c' := .pair (.num 0) .id) rfl).out
    (leaves_host (share_pays π (φ.move + 70)) x s _ hG))).left _ ?_
  rintro y w g ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
  refine ⟨h1, _, ⟨⟨_, by split_ifs <;> omega, h2⟩, h4, rfl⟩, ?_⟩
  have h8 := banks_le (share π (φ.move + 70)) x
  have h9 := sim_ge π
  rw [← hk] at h5
  clear H h1 h2 h4 hk
  rw [fee_move _ hx]
  dsimp only [marked, big] at h3 ⊢
  generalize passFee _ x s.1 = b₀ at *
  generalize banks (share π (φ.move + 70)) x = b₃ at *
  generalize bank _ y.2.1.runs = b₁ at *
  simp only [share, beforeFee, padFee, Nat.size_zero] at h3 h8
  generalize lateBoxes * π = X₁, replyBoxes * π = X₂, shareBoxes * π = X₃, simBoxes * π = X₄ at *
  split_ifs at h3 ⊢ with e e' e''
  · have := h8.2 (.inl e); omega
  · have := h8.2 (.inr (by clear y; cases x <;> first | exact ⟨_, rfl⟩ | cases e')); omega
  · have := h8.2 (.inr (by clear y; cases x <;> first | exact ⟨_, rfl⟩ | cases e')); omega
  · omega
theorem sim_cert : SimCert k (2 ^ 31 + 2 ^ 28) simPrices simLast := by
  refine ⟨simSolver k, sim_size k, fun E β π l δ hG φ N u hN => ⟨banked β (share π (φ.move + 70)), ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ _ _ => .ret ⟨trivial, 0, ⟨⟨0, le_rfl, init_held β true⟩, nofun, rfl⟩, by simp only [Price.at, Nat.size_zero]; omega⟩
  · rintro j - x v s t c hx ⟨_, ⟨⟩, hc, -⟩ -
    obtain ⟨z, rfl⟩ : ∃ z, x = .online (.ora z) := by
      cases x with
      | online y => cases y <;> first | exact ⟨_, rfl⟩ | cases hx
      | _ => cases hx
    have e : (simM G).host (.online (.ora z)) s = (lowered (call (Call.ora z))).bind fun y => .ret (y, s) := by
      change _ <$> lowered (host _ _ s) = _
      rw [show host (mode Sim.hooks firstCommit) (.online (.ora z)) s = _ from host_ora Sim.hooks firstCommit z s]; rfl
    rw [e]
    have := l.large.2.1
    refine (sim_lowered ((ex_ora (δ := 0) (φ := marked φ) hc).after (v := pair v t) (c' := .fst) rfl).out).left _ ?_
    rintro y w g ⟨h1, h2⟩
    exact ⟨h1, rfl, by simp only [movePort, port, moveFee, Prices4.at, Price.at, marked, big] at *; omega⟩
  · rintro j hj x v s t c hx ⟨_, ⟨⟩, hc, -⟩ ⟨⟨n, hn, hS⟩, hg, hk⟩
    have := hG rfl
    refine (sim_host l φ x v s t c n (hj.trans hN) hx hc hn hS hg hk).mono fun y z g ⟨h1, k', h2, h3⟩ => ⟨h1, k', h2, h3.trans ?_⟩
    change _ ≤ moveFee _ x + c
    rw [fee_move _ hx, fee_move _ hx]
    simp only [Prices4.at, Price.at]
    split_ifs <;> omega
  · rintro j hj a w s t c ha ⟨⟨n, hn, hS⟩, -⟩
    have H := (last_made k).spec E β π δ (marked φ) n a s.2 w _ (by omega) ha hS.2
    refine (sim_lowered (H.after (v := pair w t) (c' := .pair .fst (.comp .snd .snd)) rfl).out).mono ?_
    rintro y w g ⟨h1, h2⟩
    exact ⟨h1, by simp only [Price.at, marked] at h2 ⊢; omega⟩
end MoulinHelped.Counted.Programs.Simulator
