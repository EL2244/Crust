import RobustTables.Proof.Sworn.CountsDeed

/-! # The calls of the simulator, and the signatures of a forger -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal Costs costs_iff)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Counting
variable (C' : Finset p.Party)

/-- Costs of the calls of the simulator. -/
structure Rated (c : Y.Inner C → ℕ) (a b d e u : ℕ) : Prop where
  move : ∀ x : X.Move, c (.inl (.inr x)) ≤ if x.Tries then a else b
  keys : c (.inr (.inr ())) = 0
  step : ∀ r g y, c (.inr (.inl (.step r g y))) = 0
  name : ∀ j y, c (.inr (.inl (.name j y))) ≤ d
  sketch : ∀ j y, c (.inr (.inl (.sketch j y))) ≤ d
  summary : ∀ z, c (.inr (.inl (.summary z))) ≤ e
  extra : ∀ z, c (.inr (.inl z)) ≤ u
  tries : a ≤ u
variable {c : Y.Inner C → ℕ} {a b d e u : ℕ}
theorem costs_play (x : X.Move) {n} (h : c (.inl (.inr x)) ≤ n) : Costs c (play (Y := Y) (C := C) x) n := ⟨h, fun _ => trivial⟩
theorem costs_own (z : Y.Extra C) {n} (h : c (.inr z) ≤ n) : Costs c (own (V := Extra.Val) z : Prog (Y.Inner C) Inner.Val _) n := ⟨h, fun _ => trivial⟩
theorem Rated.priced (h : Rated c a b d e u) (F : X.Front) : Priced (falsePorts (Y := Y) (C := C) F) c a b d e u where
  early z := costs_play _ (h.move (.ask z))
  late z := costs_play _ (h.move (.late (.ask z)))
  extra z := by
    cases z with
    | pad l y k =>
      exact (costs_own _ h.keys.le).bind (fun _ => Costs.ite (costs_play _ ((h.move (.late (.ask (.known l)))).trans h.tries)).map (costs_own _ (h.extra _)))
        (zero_add _).le
    | _ => exact costs_own _ (h.extra _)
  keys := costs_own _ h.keys.le
  name j y := costs_own _ (h.name j y)
  sketch j y := costs_own _ (h.sketch j y)
  summary z := costs_own _ (h.summary z)
  world src side := (costs_own _ h.keys.le).bind (fun _ => costs_foldlM (fun _ y => (costs_play _ (h.move (.late (.masks y)))).map) _ _) (zero_add _).le
  told j y := by
    cases y with
    | inl y => exact costs_play _ (h.move (.judge j y))
    | inr y => exact costs_play _ (h.move (.late (.judge j y)))
  holds j n l := costs_play _ (h.move (.late (.sign j n l)))
/-- The cost of the simulator, from costs `c'` of the calls of its adversary. -/
theorem costs_core (h : Rated c a b d e u) {α : Type} {c' : Bytes ⊕ Y.Deed C → ℕ} (h₀ : ∀ z, c (.inl (.inl z)) ≤ c' (.inl z))
    (h₁ : ∀ x : Y.Deed C, (if x.Tries then u else a + (Y.most + 2) * b + d + e) ≤ c' (.inr x)) {A : Y.Player C α} {n} (hA : Costs c' A n) :
    Costs c (core C' A) n := by
  refine (Costs.sample _ 0).bind (fun k => Costs.bind (a := n) (b := 0) (costs_lowered (fun r g y => costs_own _ (h.step r g y).le) (Costs.serve ?_ hA _) _ _)
    (fun _ => trivial) le_rfl) (zero_add _).le
  have two : 2 * b ≤ (Y.most + 2) * b := Nat.mul_le_mul_right b (by omega)
  have rest (x : Y.Deed C) (s : X.Front × Set Item × Prop) (O) : Costs (atop Y C c 0) ((fun r => (r.1, s, r.2)) <$> deed C' (falsePorts s.1) s.1 O True x) (c' (.inr x)) :=
    ((costs_deed (h.priced s.1) C' s.1 O 0 True x).le (h₁ x)).map
  rintro (z | x) ⟨⟨F, made⟩, O⟩
  · exact (costs_port (x := lift (call _)) ⟨h₀ z, fun _ => trivial⟩).map
  · cases x with
    | move x =>
      have one (y : X.Move) (e : y.Tries = x.Tries) : Costs (atop Y C c 0) (port (Y := Y) (C := C) (play (Y := Y) (C := C) y)) (c' (.inr (.move x))) := by
        refine costs_port (costs_play _ ((h.move y).trans (le_trans ?_ (h₁ (.move x)))))
        have := h.tries
        rw [e]
        show _ ≤ if x.Tries then u else _
        split_ifs <;> omega
      refine Costs.ite trivial ?_
      cases x with
      | name y m k => exact (one (trimmed (.name y m k)) rfl).map
      | _ => exact (one _ rfl).map
    | _ => exact rest _ (F, made) O

/-- The weights of the two classes of moves. -/
theorem weighed {α : Type} {A : Y.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (i j : ℕ) :
    Costs (fun | .inl _ => 0 | .inr x => if x.Tries then i else j) A (i * h' + j * m) :=
  (((costs_iff.2 hA.2.1).times i).add ((costs_iff.2 hA.2.2).times j)).mono (by
    rintro (z | x)
    · exact Nat.zero_le _
    · dsimp only; cases x.Tries <;> simp) le_rfl
theorem unsworn_calls {α : Type} {A : Y.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) : (unsworn C' A).Calls h (h' + m) ((Y.most + 2) * m) := by
  rw [unsworn_eq]
  refine ⟨costs_iff.1 (After.costs_aside _ (costs_core C' (a := 0) (b := 0) (d := 0) (e := 0) (u := 0) ?_ ?_ ?_ (costs_iff.2 hA.1))),
    costs_iff.1 (After.costs_aside _ ((costs_core C' (a := 1) (b := 0) (d := 0) (e := 0) (u := 1) ?_ ?_ ?_ (weighed hA 1 1)).le (by omega))),
    costs_iff.1 (After.costs_aside _ ((costs_core C' (a := 0) (b := 1) (d := 0) (e := 0) (u := 0) ?_ ?_ ?_ (weighed hA 0 (Y.most + 2))).le (by omega)))⟩
  all_goals first
    | (constructor <;> intros <;> simp; done)
    | (refine ⟨fun x => ?_, rfl, fun _ _ _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => Nat.zero_le _, le_rfl⟩
       dsimp only [Sum.elim]; cases x.Tries <;> simp)
    | (intro x; dsimp only; cases x.Tries <;> simp)
    | (intros; simp)

/-! ## Signatures -/
variable (Q : ℕ)
theorem true_priced (key : Key) (s : X.State) : Priced (truePorts (Y := Y) (C := C) key s) (fun _ => 0) 0 0 0 0 0 :=
  ⟨fun _ => Costs.zero .., fun _ => Costs.zero .., fun _ => Costs.zero .., Costs.zero .., fun _ _ => Costs.zero .., fun _ _ => Costs.zero ..,
    fun _ => Costs.zero .., fun _ _ => Costs.zero .., fun _ _ => Costs.zero .., fun _ _ _ => Costs.zero ..⟩
theorem costs_host (key : Key) {α : Type} {A : Y.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (s) :
    Costs (atop Y C (fun _ => 0) 1) (A.serve (host C' Q key) s) m := by
  refine (Costs.serve ?_ (weighed hA 0 1) _).le (by omega)
  have rest (x : Y.Deed C) (s : X.State) (O) : Costs (atop Y C (fun _ => 0) 1) ((fun r => (r.1, s, r.2)) <$> deed C' (truePorts key s) s.1 O False x)
      (if x.Tries then 0 else 1) := ((costs_deed (true_priced key s) C' s.1 O 1 False x).le (by simp)).map
  rintro (z | x) ⟨s, O⟩
  · exact (costs_port (Costs.zero ..)).map
  · cases x with
    | move x =>
      refine Costs.ite trivial ?_
      cases x <;> exact (costs_port (Costs.zero ..)).map
    | _ => exact rest _ s O
theorem costs_tested (key : Key) {α : Type} {A : Y.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (test) :
    Costs (Sum.elim (fun _ => 0) (signs Y 1)) (tested C' Q key A test) m := by
  refine (Costs.sample _ 0).bind (fun t =>
    Costs.bind (a := m) (b := 0) (Costs.via ?_ (costs_host C' Q key hA _)) (fun _ => costs_lift (Costs.zero ..)) le_rfl) (zero_add _).le
  rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩)
  · exact Costs.call le_rfl
  · exact Costs.ite (costs_talk S (fun r g e => costs_lift (Costs.zero ..)) (fun _ => Costs.pure _ 0) ..) trivial
  · trivial
theorem costs_sworn {A : KeyShown → Y.Player C (Bytes × Sig)} {h h' m : ℕ} (hA : ∀ w, (A w).Calls h h' m) :
    Costs (Sum.elim (fun _ => 0) (signs Y 1)) (sworn C' Q A) m := by
  rw [sworn_eq]
  exact (Costs.sample _ 0).bind (fun key => (Costs.sample _ 0).bind (fun w => costs_tested C' Q key (hA w) _) (zero_add _).le) (zero_add _).le
theorem forger_calls {G : Type} {R : G → Type} {B : Prog (G ⊕ Y.Γ.Call p.N) (Two R (Scheme.Call.Reply Y.Γ p.N)) Prop} {m : ℕ}
    (h : Costs (Sum.elim (fun _ => 0) (signs Y 1)) B m) (j k) : Law.Calls Sum.isRight (Scheme.forger B j k) m := by
  refine costs_iff.1 ((Costs.sample _ 0).bind (fun b => Costs.bind (a := m) (b := 0) (Costs.serve ?_ h _) (fun _ => trivial) le_rfl) (zero_add _).le)
  rintro (z | x) s
  · exact (Costs.call le_rfl).map
  · cases x with
    | sign i y => exact Costs.map (Costs.map (Costs.ite (Costs.sample _ _) (Costs.ite trivial (Costs.call le_rfl))))
    | _ => trivial
end Counting
open Counting

theorem counts : Counts := fun _ _ _ _ C' Q _ _ _ _ => ⟨fun _ _ hA => ⟨unsworn_calls C' hA, fun key test => forger_calls (costs_tested C' Q key hA test)⟩,
  fun _ hA => forger_calls (costs_sworn C' Q hA)⟩

end RobustTables.Sworn
