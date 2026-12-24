import ConstructionCore
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The probability of a one-layer break: Lemma 8, Theorem 3(2) and Theorem 5, with the error of each
cryptographic tool as a hypothesis. -/
set_option linter.deprecated false
namespace ViolationRecursion

/-- All that the argument uses of a probability: monotone, subadditive, zero on the empty set. -/
structure SubP (Ω : Type*) where
  pr : Set Ω → ℝ
  mono : ∀ {A B : Set Ω}, A ⊆ B → pr A ≤ pr B
  union_le : ∀ A B : Set Ω, pr (A ∪ B) ≤ pr A + pr B
  empty : pr ∅ = 0

/-- Every finite (in particular every probability) measure is one; no measurability is needed. -/
noncomputable def SubP.ofMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] : SubP Ω where
  pr := μ.real
  mono := fun h => MeasureTheory.measureReal_mono h
  union_le := fun A B => MeasureTheory.measureReal_union_le A B
  empty := MeasureTheory.measureReal_empty

namespace SubP
variable {Ω : Type*} (P : SubP Ω)

theorem le_zero {A : Set Ω} (h : ∀ ω, ω ∉ A) : P.pr A ≤ 0 := by
  have : A ⊆ ∅ := fun ω hω => absurd hω (h ω)
  have := P.mono this
  rwa [P.empty] at this

theorem cover2 {A B C : Set Ω} (h : A ⊆ B ∪ C) : P.pr A ≤ P.pr B + P.pr C :=
  (P.mono h).trans (P.union_le _ _)

theorem biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set Ω) :
    P.pr (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, P.pr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have := P.union_le (f a) (⋃ i ∈ s, f i)
    linarith
end SubP

namespace Bridge
open SelfIncriminating
variable {T K : ℕ} {KI DI YI NI PI CT Pa Wt Rn Ω : Type}

/-- what decrypting the outer proof returns: a witness of kind (i), (ii) or (iii), without its batch proof -/
inductive Wit (K : ℕ) (DI YI Wt Rn : Type)
  | fresh (w : Wt)
  | hop (ys : Fin (K+1) → YI → Bool) (hs : Fin (K+1) → DI → Bool) (w : Wt)
  | trapdoor (rho : Rn)

/-- One run under the extraction setup: the circuits and evaluation functions that the string fixes, the key, the cell c*, and the adversary's
header and claim. The system is closed at the key, and c* encrypts 1. -/
structure Run (T K : ℕ) (KI DI YI NI PI CT Pa Wt Rn : Type) where
  X : Sys T K KI DI YI NI PI CT Pa Wt
  E : Ev T K KI DI YI NI CT Pa Rn
  s : KI → Bool
  cstar : CT
  tau : Tau YI DI PI
  nu : Nu T KI DI CT Pa
  wf : X.WF
  dec_exact : X.DecExact E s
  closed : X.Closed s
  one : ∃ rho, cstar = E.fresh true rho

namespace Run
variable (d : Run T K KI DI YI NI PI CT Pa Wt Rn)
/-- the output is a one-layer break -/
def Break : Prop := d.X.Rec d.s d.X.dgs d.tau d.nu
/-- the hash binds the table's root at g, and the array's root at the three positions that g names -/
def Binds (g : Fin T) : Prop := d.X.BindW d.X.dgs g ∧ ∀ i, d.X.BindC d.tau.h ((d.X.Wir g).p g i)
/-- x is a witness for the header's statement, where P says what a hop's witness shows of its step circuit:
that the batch proof is accepted (the statement Phi), or that all instances are satisfiable (the set K) -/
def Holds (P : (Fin (K+1) → YI → Bool) → (Fin (K+1) → DI → Bool) → Prop) : Wit K DI YI Wt Rn → Prop
  | .fresh w => d.X.Base d.tau.y w
  | .hop ys hs w => d.X.Mrg d.tau.y ys w ∧ P ys hs
  | .trapdoor rho => d.cstar = d.E.fresh false rho
/-- instance g of the step circuit for the header's root is satisfiable -/
def Inst (g : Fin T) (ys : Fin (K+1) → YI → Bool) (hs : Fin (K+1) → DI → Bool) : Prop :=
  d.X.OneInst d.E d.X.dgs d.tau.h ys hs g
/-- the event Win_g of Lemma 8, for the decrypted witness x and the batch verifier's decision VB -/
def Win (VB : (Fin (K+1) → YI → Bool) → (Fin (K+1) → DI → Bool) → Prop) (x : Wit K DI YI Wt Rn) (g : Fin T) : Prop :=
  d.nu.g = g ∧ d.X.Viol d.s d.X.dgs d.tau.h d.nu ∧
    ∃ ys hs w, x = .hop ys hs w ∧ d.X.Good d.s (ys (d.X.J d.s ys)) = false ∧ VB ys hs
/-- under the extraction setup no witness of kind (iii) exists: c* decrypts to 1, and A rho to 0 -/
theorem trapdoor_closed (rho : Rn) : d.cstar ≠ d.E.fresh false rho := fun h0 => by
  obtain ⟨r, h1⟩ := d.one
  simpa using (d.dec_exact.fresh true r).symm.trans ((congrArg (d.X.Dec d.s) (h1.symm.trans h0)).trans (d.dec_exact.fresh false rho))
/-- a hop on valid children has a witness for the set K of Theorem 5 -/
theorem hop_holds [NeZero T] (os : Fin (K+1) → Obj T YI DI PI CT) (rho : Fin T → Rn) (w : Wt) (hc : ∀ j, d.X.Check (os j))
    (m : d.X.Mrg d.tau.y (Sys.kidY os) w) (hh : d.tau.h = d.X.HT (d.X.hopArray d.E os rho)) :
    d.Holds (fun ys hs => ∀ g, d.Inst g ys hs) (.hop (Sys.kidY os) (Sys.kidH os) w) :=
  ⟨m, fun g => by unfold Inst; rw [hh]; exact ⟨_, Sys.one_inst_complete rho d.wf hc g⟩⟩
variable {d}
/-- a witness for the statement of a break is a hop's witness, with a bad child -/
theorem win_of_break {P x} (b : d.Break) (hx : d.Holds P x) : d.Win P x d.nu.g := by
  refine ⟨rfl, b.2.2, ?_⟩
  cases x with
  | fresh w => exact absurd ((d.closed.1 _ _ hx).symm.trans b.2.1) (by simp)
  | hop ys hs w =>
    exact ⟨ys, hs, w, rfl, Sys.J_bad fun hj => absurd ((d.closed.2 _ _ _ hx.1 hj).symm.trans b.2.1) (by simp), hx.2⟩
  | trapdoor rho => exact absurd hx (d.trapdoor_closed rho)
theorem unsat_of_win {P x g} (hw : d.Win P x g) (hb : d.Binds g) : ∃ ys hs w, x = .hop ys hs w ∧ P ys hs ∧ ¬ d.Inst g ys hs := by
  obtain ⟨rfl, hv, ys, hs, w, e, hJ, p⟩ := hw
  exact ⟨ys, hs, w, e, p, Sys.one_inst_false d.wf d.dec_exact hJ hv hb.1 hb.2⟩
end Run

theorem sum_over_index (P : SubP Ω) (W : Fin T → Set Ω) {e : ℝ} (h : ∀ g, P.pr (W g) ≤ e) :
    P.pr {ω | ∃ g, ω ∈ W g} ≤ T * e := by
  refine le_trans (P.mono fun ω ⟨g, hg⟩ => ?_) ((P.biUnion_le Finset.univ W).trans ?_)
  · simp only [Set.mem_iUnion]; exact ⟨g, Finset.mem_univ _, hg⟩
  · exact le_trans (Finset.sum_le_sum (g := fun _ => e) fun g _ => h g) (by simp)

/-- Lemma 8. P0 is the extraction setup, P1 g has the hash key binding at P(g), and P2 g also aims the batch argument at g. -/
theorem one_layer_prob (P0 : SubP Ω) (P1 P2 : Fin T → SubP Ω) (d : Ω → Run T K KI DI YI NI PI CT Pa Wt Rn)
    (x : Ω → Wit K DI YI Wt Rn) (VB : Ω → (Fin (K+1) → YI → Bool) → (Fin (K+1) → DI → Bool) → Prop) {eci eh ei ess : ℝ}
    (hci : P0.pr {ω | (d ω).X.V (d ω).X.dgs (d ω).tau = true ∧ ¬ (d ω).Holds (VB ω) (x ω)} ≤ eci)
    (hh : ∀ g, P0.pr {ω | (d ω).Win (VB ω) (x ω) g} ≤ (P1 g).pr {ω | (d ω).Win (VB ω) (x ω) g} + eh)
    (hi : ∀ g, (P1 g).pr {ω | (d ω).Win (VB ω) (x ω) g} ≤ (P2 g).pr {ω | (d ω).Win (VB ω) (x ω) g} + ei)
    (hb : ∀ g, (P2 g).pr {ω | (d ω).nu.g = g ∧ ¬ (d ω).Binds g} ≤ 0)
    (hss : ∀ g, (P2 g).pr {ω | ∃ ys hs w, x ω = .hop ys hs w ∧ VB ω ys hs ∧ ¬ (d ω).Inst g ys hs} ≤ ess) :
    P0.pr {ω | (d ω).Break} ≤ eci + T * (eh + ei + ess) := by
  have one : ∀ g, P0.pr {ω | (d ω).Win (VB ω) (x ω) g} ≤ eh + ei + ess := fun g => by
    have c := (P2 g).cover2 (A := {ω | (d ω).Win (VB ω) (x ω) g}) (B := {ω | (d ω).nu.g = g ∧ ¬ (d ω).Binds g})
      (C := {ω | ∃ ys hs w, x ω = .hop ys hs w ∧ VB ω ys hs ∧ ¬ (d ω).Inst g ys hs}) fun ω hw => by
        by_cases b : (d ω).Binds g
        · exact Or.inr (Run.unsat_of_win hw b)
        · exact Or.inl ⟨hw.1, b⟩
    linarith [hh g, hi g, hb g, hss g]
  have c := P0.cover2 (A := {ω | (d ω).Break})
    (B := {ω | (d ω).X.V (d ω).X.dgs (d ω).tau = true ∧ ¬ (d ω).Holds (VB ω) (x ω)})
    (C := {ω | ∃ g, ω ∈ {ω | (d ω).Win (VB ω) (x ω) g}}) fun ω b => by
      by_cases hx : (d ω).Holds (VB ω) (x ω)
      · exact Or.inr ⟨_, Run.win_of_break b hx⟩
      · exact Or.inl ⟨b.1, hx⟩
  linarith [sum_over_index P0 _ one]

/-- Theorem 5, soundness. Q0 is the extraction setup, and Q g has the hash key binding at P(g). -/
theorem false_record_prob (Q0 : SubP Ω) (Q : Fin T → SubP Ω) (d : Ω → Run T K KI DI YI NI PI CT Pa Wt Rn) {eh esnd : ℝ}
    (hh : ∀ g, Q0.pr {ω | (d ω).Break ∧ (d ω).nu.g = g} ≤ (Q g).pr {ω | (d ω).Break ∧ (d ω).nu.g = g} + eh)
    (hb : ∀ g, (Q g).pr {ω | (d ω).nu.g = g ∧ ¬ (d ω).Binds g} ≤ 0)
    (hsnd : ∀ g, (Q g).pr {ω | (d ω).X.V (d ω).X.dgs (d ω).tau = true ∧
      ¬ ∃ x, (d ω).Holds (fun ys hs => ∀ g', (d ω).Inst g' ys hs) x} ≤ esnd) :
    Q0.pr {ω | (d ω).Break} ≤ T * (eh + esnd) := by
  refine le_trans (Q0.mono fun ω b => ?_) (sum_over_index Q0 (fun g => {ω | (d ω).Break ∧ (d ω).nu.g = g}) fun g => ?_)
  · exact ⟨_, b, rfl⟩
  · have c := (Q g).cover2 (A := {ω | (d ω).Break ∧ (d ω).nu.g = g}) (B := {ω | (d ω).nu.g = g ∧ ¬ (d ω).Binds g})
      (C := {ω | (d ω).X.V (d ω).X.dgs (d ω).tau = true ∧
        ¬ ∃ x, (d ω).Holds (fun ys hs => ∀ g', (d ω).Inst g' ys hs) x}) (by
        rintro ω ⟨b, rfl⟩
        by_cases hb : (d ω).Binds (d ω).nu.g
        · refine Or.inr ⟨b.1, fun ⟨x, hx⟩ => ?_⟩
          obtain ⟨ys, hs, w, -, p, n⟩ := Run.unsat_of_win (Run.win_of_break b hx) hb
          exact n (p _)
        · exact Or.inl ⟨rfl, hb⟩)
    linarith [hh g, hb g, hsnd g]

open Classical in
/-- The step in Theorem 3(2). The adversary outputs a list of objects. If the run's header and claim are those that B makes
from the first valid bad object, then a list with a valid bad object gives a break. -/
theorem valid_bad_prob (P : SubP Ω) (d : Ω → Run T K KI DI YI NI PI CT Pa Wt Rn) (os : Ω → List (Obj T YI DI PI CT))
    (hB : ∀ ω o, (os ω).find? (fun o => decide ((d ω).X.Check o ∧ (d ω).X.Good (d ω).s o.tau.y = false)) = some o →
      ((d ω).tau, (d ω).nu) = (d ω).X.B (d ω).s o) :
    P.pr {ω | ∃ o ∈ os ω, (d ω).X.Check o ∧ (d ω).X.Good (d ω).s o.tau.y = false} ≤ P.pr {ω | (d ω).Break} :=
  P.mono fun ω ⟨o, ho, h⟩ => by
    cases hf : (os ω).find? (fun o => decide ((d ω).X.Check o ∧ (d ω).X.Good (d ω).s o.tau.y = false)) with
    | none => exact absurd (decide_eq_true h) (List.find?_eq_none.1 hf o ho)
    | some o' =>
      have h1 := List.find?_some hf
      have h' := of_decide_eq_true h1
      have := Sys.check_gives_record (d ω).wf h'.1 h'.2
      rw [← hB ω o' hf] at this; exact this

/-- The system for R of Section E.1 is closed. The maps are (Fx, Fw), with none for ⊥. A witness xi of Base holds w and the
vectors rho, and one of Mrg holds alpha and rho. evw is Ev[psi_w] + A rho, and hw is Lemma 1 for it. -/
theorem maps_closed {Xs NW Al : Type} (X : Sys T K KI DI YI NI PI CT Pa Wt) (E : Ev T K KI DI YI NI CT Pa Rn)
    (s : KI → Bool) (F : X.DecExact E s)
    (x : (YI → Bool) → Xs) (ct : (YI → Bool) → NW → CT) (R : Xs → (NW → Bool) → Bool)
    (Fx : (Fin (K+1) → Xs) → Al → Option Xs) (Fw : (Fin (K+1) → Xs) → (Fin (K+1) → NW → Bool) → Al → NW → Bool)
    (preserve : ∀ xs ws al x', Fx xs al = some x' → (∀ j, R (xs j) (ws j) = true) → R x' (Fw xs ws al) = true)
    (w : Wt → NW → Bool) (al : Wt → Al) (rho : Wt → NW → Rn) (evw : (Fin (K+1) → YI → Bool) → Al → NW → Rn → CT)
    (hw : ∀ ys a i r, X.Dec s (evw ys a i r) = Fw (fun j => x (ys j)) (fun j k => X.Dec s (ct (ys j) k)) a i)
    (hG : ∀ y, X.Good s y = R (x y) (fun i => X.Dec s (ct y i)))
    (hB : ∀ y xi, X.Base y xi → R (x y) (w xi) = true ∧ ∀ i, ct y i = E.fresh (w xi i) (rho xi i))
    (hM : ∀ y ys xi, X.Mrg y ys xi → Fx (fun j => x (ys j)) (al xi) = some (x y) ∧
      ∀ i, ct y i = evw ys (al xi) i (rho xi i)) : X.Closed s := by
  refine ⟨fun y xi b => ?_, fun y ys xi m hj => ?_⟩
  · rw [hG, funext fun i => (congrArg _ ((hB y xi b).2 i)).trans (F.fresh ..)]; exact (hB y xi b).1
  · rw [hG, funext fun i => (congrArg _ ((hM y ys xi m).2 i)).trans (hw ..)]
    exact preserve _ _ _ _ (hM y ys xi m).1 fun j => (hG _).symm.trans (hj j)

/-! A toy game that meets the hypotheses. The toy system's verifier is deliberately unsound. With probability 10^-6 the
output is a forgery, and otherwise it is an honest hop on two honest children. -/
open Classical in
noncomputable def coin : SubP Bool where
  pr A := (if true ∈ A then 1/10^6 else 0) + if false ∈ A then 1 - 1/10^6 else 0
  mono := fun {A B} h => by
    have := @h true; have := @h false
    split_ifs <;> first | (norm_num; done) | tauto
  union_le := fun A B => by
    simp only [Set.mem_union]
    split_ifs <;> first | (norm_num; done) | tauto
  empty := by simp
theorem coin_le {A : Set Bool} (h : false ∉ A) : coin.pr A ≤ 1/10^6 := by
  unfold coin; dsimp only; rw [if_neg h]; split <;> norm_num
open SelfIncriminating.WiredExample
noncomputable def run : Bool → Run 128 1 U U U (Fin 31) U Bool Unit Unit Unit
  | true => ⟨X, E, sk, false, (X.B sk forged).1, (X.B sk forged).2, wf, dec_exact, closed, (), rfl⟩
  | false => ⟨X, E, sk, false, ⟨fun _ => false, X.HT arrGood, fun _ => true⟩, X.nuAt arrGood 0, wf, dec_exact, closed, (), rfl⟩
/-- what the outer proof decrypts to -/
def wit : Bool → Wit 1 U U Unit Unit
  | true => .hop (Sys.kidY kids) (Sys.kidH kids) ()
  | false => .hop (Sys.kidY fun _ => fine) (Sys.kidH fun _ => fine) ()
theorem honest_holds : (run false).Holds (fun ys hs => ∀ g, (run false).Inst g ys hs) (wit false) :=
  (run false).hop_holds (fun _ => fine) (fun _ => ()) () (fun _ => ⟨rfl, rfl⟩) rfl rfl
/-- Every output is accepted, and a break has probability 10^-6. The hypotheses of both bounds hold in this one game, with
10^-6 as the soundness error and every other error zero. -/
theorem toy_game :
    coin.pr {ω | (run ω).X.V (run ω).X.dgs (run ω).tau = true} = 1 ∧ coin.pr {ω | (run ω).Break} = 1/10^6 ∧
    coin.pr {ω | (run ω).X.V (run ω).X.dgs (run ω).tau = true ∧ ¬ (run ω).Holds (fun _ _ => True) (wit ω)} ≤ 0 ∧
    (∀ g, coin.pr {ω | (run ω).nu.g = g ∧ ¬ (run ω).Binds g} ≤ 0) ∧
    (∀ g, coin.pr {ω | ∃ ys hs w, wit ω = .hop ys hs w ∧ True ∧ ¬ (run ω).Inst g ys hs} ≤ 1/10^6) ∧
    coin.pr {ω | (run ω).X.V (run ω).X.dgs (run ω).tau = true ∧
      ¬ ∃ x, (run ω).Holds (fun ys hs => ∀ g, (run ω).Inst g ys hs) x} ≤ 1/10^6 := by
  have b1 : (run true).Break := Sys.check_gives_record wf (o := forged) ⟨rfl, rfl⟩ rfl
  have b0 : ¬ (run false).Break := fun b => absurd b.2.1 (by decide +kernel)
  refine ⟨?_, ?_, coin.le_zero fun ω h => h.2 ?_, fun g => coin.le_zero ?_, fun g => coin_le ?_, coin_le fun h => h.2 ⟨_, honest_holds⟩⟩
  · unfold coin; dsimp only; rw [if_pos (show true ∈ _ from b1.1), if_pos (show false ∈ _ from rfl)]; norm_num
  · unfold coin; dsimp only; rw [if_pos (show true ∈ _ from b1), if_neg (show false ∉ _ from b0)]; norm_num
  · cases ω
    · exact ⟨rfl, trivial⟩
    · exact ⟨(by show (run true).tau.y 0 = _; decide +kernel), trivial⟩
  · rintro ω ⟨rfl, h⟩
    have z : (run ω).nu.g = 0 := by cases ω; exacts [rfl, forged_at_zero]
    rw [z] at h; cases ω <;> exact h (binds_zero _)
  · rintro ⟨ys, hs, w, e, -, n⟩
    cases e; exact n (honest_holds.2 g)
example : coin.pr {ω | (run ω).Break} ≤ 0 + ((128 : ℕ) : ℝ) * (0 + 0 + 1/10^6) :=
  one_layer_prob coin (fun _ => coin) (fun _ => coin) run wit (fun _ _ _ => True) toy_game.2.2.1
    (fun _ => by simp) (fun _ => by simp) toy_game.2.2.2.1 toy_game.2.2.2.2.1
example : coin.pr {ω | (run ω).Break} ≤ ((128 : ℕ) : ℝ) * (0 + 1/10^6) :=
  false_record_prob coin (fun _ => coin) run (fun _ => by simp) toy_game.2.2.2.1 fun _ => toy_game.2.2.2.2.2
/-- the toy system is the system for R(x,w) = w, with the AND of two witnesses as its map -/
example : X.Closed sk :=
  maps_closed (Xs := Unit) (NW := Unit) (Al := Unit) X E sk dec_exact (fun _ => ()) (fun y _ => y 0) (fun _ w => w ())
    (fun _ _ => some ()) (fun _ ws _ _ => ws 0 () && ws 1 ()) (fun _ ws _ _ _ h => by simp [h 0, h 1])
    (fun _ _ => true) (fun _ => ()) (fun _ _ => ()) (fun ys _ _ _ => xor (xor (ys 0 0) true && xor (ys 1 0) true) true)
    (fun _ _ _ _ => xx _) (fun _ => rfl) (fun _ _ h => ⟨rfl, fun _ => h⟩) (fun _ _ _ h => ⟨rfl, fun _ => h⟩)
#print axioms one_layer_prob
#print axioms false_record_prob
#print axioms valid_bad_prob
#print axioms maps_closed
#print axioms Run.trapdoor_closed
#print axioms Run.hop_holds
#print axioms toy_game
end Bridge
end ViolationRecursion
