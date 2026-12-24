import RobustTables.Proof.Joined.Game.CountsDeed

/-! # The calls of the simulator, and the signatures of a forger -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal Costs costs_iff)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Sworn.Counting (costs_foldlM costs_lift costs_talk signs forger_calls)
namespace Counting
variable (U : Sets p.Party p.f)

/-- Costs of the calls of the simulator. -/
structure Rated (c : J.Inner C → ℕ) (a b d e u : ℕ) : Prop where
  move : ∀ x : X.Move ⊕ J.R.Turn C, c (.inl (.inr x)) ≤ if Course.Calls.Tries (.inr x : J.R.Calls C) then a else b
  keys : c (.inr (.inr ())) = 0
  step : ∀ r g y, c (.inr (.inl (.step r g y))) = 0
  name : ∀ j y, c (.inr (.inl (.name j y))) ≤ d
  sketch : ∀ j y, c (.inr (.inl (.sketch j y))) ≤ d
  summary : ∀ z, c (.inr (.inl (.summary z))) ≤ e
  extra : ∀ z, c (.inr (.inl z)) ≤ u
  tries : a ≤ u
variable {c : J.Inner C → ℕ} {a b d e u : ℕ}
theorem costs_play (x : X.Move ⊕ J.R.Turn C) {n} (h : c (.inl (.inr x)) ≤ n) : Costs c (play x) n := ⟨h, fun _ => trivial⟩
theorem costs_own (z : J.Extra C) {n} (h : c (.inr z) ≤ n) : Costs c (own (V := Extra.Val) z : Prog (J.Inner C) Inner.Val _) n := ⟨h, fun _ => trivial⟩
theorem Rated.priced (h : Rated c a b d e u) (B : J.Board) : Priced (falsePorts (J := J) (C := C) B) c a b d e u where
  early z := costs_play _ (h.move (.inl (.ask z)))
  late z := costs_play _ (h.move (.inl (.late (.ask z))))
  extra z := by
    cases z with
    | pad l y k =>
      exact (costs_own _ h.keys.le).bind (fun _ => Costs.ite (costs_play _ ((h.move (.inl (.late (.ask (.known l))))).trans h.tries)).map (costs_own _ (h.extra _)))
        (zero_add _).le
    | _ => exact costs_own _ (h.extra _)
  keys := costs_own _ h.keys.le
  name j y := costs_own _ (h.name j y)
  sketch j y := costs_own _ (h.sketch j y)
  summary z := costs_own _ (h.summary z)
  world src runs side := (costs_own _ h.keys.le).bind (fun _ => (costs_foldlM (fun _ y => (costs_play _ (h.move (.inl (.late (.masks y))))).map) _ _).map) (zero_add _).le
  told j y := by
    cases y with
    | inl y => exact costs_play _ (h.move (.inl (.judge j y)))
    | inr y => exact costs_play _ (h.move (.inl (.late (.judge j y))))
  holds j n l := costs_play _ (h.move (.inl (.late (.sign j n l))))
  chain z := costs_play _ (h.move (.inr (.ask z)))
/-- The cost of the simulator, from costs `c'` of the calls of its adversary. -/
theorem costs_core (h : Rated c a b d e u) {α : Type} {c' : Bytes ⊕ J.Deed C → ℕ} (h₀ : ∀ z, c (.inl (.inl z)) ≤ c' (.inl z))
    (h₁ : ∀ x : J.Deed C, (if x.Tries then u else a + (J.Y.most + 2) * b + d + e) ≤ c' (.inr x)) {A : J.Player C α} {n} (hA : Costs c' A n) :
    Costs c (core U A) n := by
  refine (Costs.sample _ 0).bind (fun k => Costs.bind (a := n) (b := 0) (costs_lowered (fun r g y => costs_own _ (h.step r g y).le) (Costs.serve ?_ hA _) _ _)
    (fun _ => trivial) le_rfl) (zero_add _).le
  have one : b ≤ (J.Y.most + 2) * b := Nat.le_mul_of_pos_left b (by omega)
  have rest (x : J.Deed C) (s : J.Board × Set Item × Prop) (O) : Costs (atop J C c 0) ((fun r => (r.1, s, r.2)) <$> deed U (falsePorts s.1) s.1 O True x) (c' (.inr x)) :=
    ((costs_deed (h.priced s.1) U s.1 O 0 True x).le (h₁ x)).map
  rintro (z | x) ⟨s, O⟩
  · exact (costs_port (x := call _) ⟨h₀ z, fun _ => trivial⟩).map
  · cases x with
    | move x =>
      refine (costs_port ((costs_moving (h.priced s.1) s.1 (fun y => (costs_play y (h.move y)).map) s x).le (le_trans ?_ (h₁ (.move x))))).map
      have := h.tries
      show _ ≤ if Course.Calls.Tries (.inr x : J.R.Calls C) then u else _
      split_ifs <;> omega
    | _ => exact rest _ s O

/-- The weights of the two classes of moves. -/
theorem weighed {α : Type} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (i j : ℕ) :
    Costs (fun | .inl _ => 0 | .inr x => if x.Tries then i else j) A (i * h' + j * m) :=
  (((costs_iff.2 hA.2.1).times i).add ((costs_iff.2 hA.2.2).times j)).mono (by
    rintro (z | x)
    · exact Nat.zero_le _
    · dsimp only; cases x.Tries <;> simp) le_rfl
theorem unsworn_calls {α : Type} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) : (unsworn U A).Calls h (h' + m) ((J.Y.most + 2) * m) := by
  rw [unsworn_eq]
  refine unpassed_calls ⟨costs_iff.1 (After.costs_aside _ (costs_core U (a := 0) (b := 0) (d := 0) (e := 0) (u := 0) ?_ ?_ ?_ (costs_iff.2 hA.1))),
    costs_iff.1 (After.costs_aside _ ((costs_core U (a := 1) (b := 0) (d := 0) (e := 0) (u := 1) ?_ ?_ ?_ (weighed hA 1 1)).le (by omega))),
    costs_iff.1 (After.costs_aside _ ((costs_core U (a := 0) (b := 1) (d := 0) (e := 0) (u := 0) ?_ ?_ ?_ (weighed hA 0 (J.Y.most + 2))).le (by omega)))⟩
  · constructor <;> intros <;> simp
  · intros; simp
  · intros; simp
  · refine ⟨fun x => ?_, rfl, fun _ _ _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => Nat.zero_le _, le_rfl⟩
    dsimp only [Sum.elim]; cases Course.Calls.Tries (.inr x : J.R.Calls C) <;> simp
  · exact fun _ => le_rfl
  · intro x; dsimp only; cases x.Tries <;> simp
  · refine ⟨fun x => ?_, rfl, fun _ _ _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => Nat.zero_le _, le_rfl⟩
    dsimp only [Sum.elim]; cases Course.Calls.Tries (.inr x : J.R.Calls C) <;> simp
  · exact fun _ => le_rfl
  · intro x; dsimp only; cases x.Tries <;> simp

/-! ## Signatures -/
variable (Q : ℕ) (key : Key) {w : (J.R.words C).Table} {t : (J.R.tallying C).Table}
theorem true_priced (s : J.Inside C) : Priced (truePorts w t key s) (fun _ => 0) 0 0 0 0 0 :=
  ⟨fun _ => Costs.zero .., fun _ => Costs.zero .., fun _ => Costs.zero .., Costs.zero .., fun _ _ => Costs.zero .., fun _ _ => Costs.zero ..,
    fun _ => Costs.zero .., fun _ _ _ => Costs.zero .., fun _ _ => Costs.zero .., fun _ _ _ => Costs.zero .., fun _ => Costs.zero ..⟩
theorem costs_host {α : Type} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (s) :
    Costs (atop J C (fun _ => 0) 1) (A.serve (host U w t Q key) s) m := by
  refine (Costs.serve ?_ (weighed hA 0 1) _).le (by omega)
  have rest (x : J.Deed C) (s : J.Inside C) (K : Records J) (B O) : Costs (atop J C (fun _ => 0) 1)
      ((fun r => (r.1, s, K, r.2)) <$> deed U (truePorts w t key s) B O False x) (if x.Tries then 0 else 1) :=
    ((costs_deed (true_priced key s) U B O 1 False x).le (by simp)).map
  rintro (z | x) ⟨s, K, O⟩
  · exact (costs_port (Costs.zero ..)).map
  · cases x with
    | move x => exact (costs_port (Costs.zero ..)).map
    | _ => exact rest _ s K _ O
theorem costs_tested {α : Type} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (test) :
    Costs (Sum.elim (fun _ => 0) (signs J.Y 1)) (tested U Q key A test) m := by
  refine (Costs.sample _ 0).bind (fun w => (Costs.sample _ 0).bind (fun t => (Costs.sample _ 0).bind (fun k =>
    Costs.bind (a := m) (b := 0) (Costs.via ?_ (costs_host U Q key hA _)) (fun _ => Costs.map (Costs.via ?_ (Costs.zero ..))) le_rfl)
    (zero_add _).le) (zero_add _).le) (zero_add _).le
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩)
    · exact Costs.call le_rfl
    · exact Costs.ite (costs_talk (flat C S) (fun r g e => costs_lift (Costs.zero ..)) (fun _ => Costs.pure _ 0) ..) trivial
    · trivial
  · exact fun _ => costs_lift (Costs.zero ..)
end Counting
open Counting

theorem counts : Counts := fun _ _ _ _ _ _ U Q _ _ _ _ _ hA => ⟨unsworn_calls U hA, fun key test => forger_calls (costs_tested U Q key hA test)⟩

end RobustTables.Knitting
