import RobustTables.Proof.Coded.CountsDeed

/-! # Accounts on finite data: counts of reads, moves and signatures -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Costs costs_iff)
open RobustTools (Checks Accounting)
open RobustTables.Sworn.Counting (costs_foldlM costs_lift signs forger_calls)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
namespace Counting
variable (C' : Finset p.Party) (Q : ℕ) {α : Type} {k a s : ℕ}
/-- The cost of a call, at `j` for each label and `s` for a signature. -/
def weight (j s : ℕ) (x : Bytes ⊕ Deed Y C) : ℕ := Deed.reads x * j + match x with | .inl _ => 0 | .inr y => if y.Tries then 0 else s

/-! ## The game -/
section Game
variable {c : Inside Y C → ℕ} (h₀ : ∀ z, c (.inl z) = 0) (h₁ : ∀ z, c (.inr (.inl z)) ≤ k) (h₂ : ∀ z, c (.inr (.inr z)) ≤ a)
theorem costs_inside (z : Inside Y C) {n} (h : c z ≤ n) : Costs c (inside z) n := ⟨h, fun _ => trivial⟩
include h₀
theorem costs_kept (x : Y.Code C α) : Costs c (kept x) 0 := by
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero ..)
  rintro (z | z | z)
  · exact costs_inside _ (h₀ _).le
  · cases z with
    | pad => exact costs_inside _ (h₀ _).le
    | _ => exact Costs.sample _ _
  · exact costs_inside _ (h₀ _).le
include h₁ in
theorem true_priced (key : Key) (t : X.State) : Priced (truePorts (Y := Y) (C := C) key t) c k :=
  ⟨fun _ => costs_kept h₀ _, fun _ => costs_kept h₀ _, fun _ => costs_inside _ (h₀ _).le, fun z => costs_inside _ (h₁ z), fun _ _ => costs_kept h₀ _,
    fun _ _ => trivial, fun _ _ _ => trivial⟩
include h₁ in
theorem costs_host (key : Key) (x : Bytes ⊕ Deed Y C) (t) : Costs (atop Y C c s a) (host C' Q key x t) (weight (k + a) s x) := by
  obtain ⟨t, O⟩ := t
  have rest (y : Deed Y C) : Costs (atop Y C c s a) ((fun r => (r.1, t, r.2)) <$> deed C' (truePorts key t) t.1 O False y) (weight (k + a) s (.inr y)) :=
    (costs_deed (true_priced h₀ h₁ key t) C' t.1 O False y).map
  rcases x with z | x
  · exact ((costs_port (costs_inside _ (h₀ _).le)).le (Nat.zero_le _)).map
  · cases x with
    | move x b =>
      refine Costs.ite trivial ?_
      cases x <;> exact ((costs_port (costs_kept h₀ _)).le (Nat.zero_le _)).map
    | _ => exact rest _
include h₂ in
theorem costs_steps {x : Over Y C (Inside Y C) Inside.Val α} {n} (hx : Costs (atop Y C c s a) x n) : Costs (Sum.elim c (signs Y s)) (steps x) n := by
  refine Costs.via ?_ hx
  rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, L, y⟩)
  · exact Costs.call le_rfl
  · refine (costs_lift (costs_inside _ (h₂ _))).bind (b := 0) (fun _ => ?_) le_rfl
    exact Costs.ite (costs_talk S (fun r g e => costs_lift (costs_inside _ (h₀ _).le)) (fun _ => Costs.pure _ 0) ..) trivial
  · refine (costs_reads (fun z => costs_lift (costs_inside _ (h₂ _))) L).bind (b := a) (fun _ => ?_) (le_of_eq (by simp only [Sum.elim_inr, acts]; ring))
    exact (costs_lift (costs_inside _ (h₂ _))).bind (b := 0) (fun _ => trivial) le_rfl
end Game

/-! ## The simulator -/
section Sim
variable {c : Inner Y C → ℕ} (h₀ : ∀ z, c (.inl (.inl z)) = 0) (h₁ : ∀ x, Bare x → c (.inl (.inr x)) = 0) (h₂ : ∀ z, c (.inr (.inl z)) = 0)
  (h₃ : ∀ z, c (.inr (.inr z)) ≤ k)
theorem costs_inner (z : Inner Y C) {n} (h : c z ≤ n) : Costs c (inner z) n := ⟨h, fun _ => trivial⟩
include h₁ in
theorem costs_play (x : X.Move) (h : Bare x) : Costs c (play (Y := Y) (C := C) x) 0 := costs_inner _ (h₁ x h).le
include h₁ h₂ h₃ in
theorem false_priced (F : X.Front) : Priced (falsePorts (Y := Y) (C := C) F) c k where
  early z := costs_play h₁ _ trivial
  late z := costs_play h₁ _ trivial
  extra z := by
    rcases z with z | z
    · cases z with
      | pad l y t =>
        exact (costs_inner _ (h₂ _).le).bind (fun _ => Costs.ite (costs_play h₁ (.late (.ask (.known l))) trivial).map (costs_inner _ (h₂ _).le)) (zero_add _).le
      | _ => exact costs_inner _ (h₂ _).le
    · exact costs_inner _ (h₂ _).le
  known z := costs_inner _ (h₃ z)
  world src side := (costs_inner _ (h₂ _).le).bind (fun _ => costs_foldlM (a := 0) (fun _ y => (costs_play h₁ (.late (.masks y)) trivial).map) _ _) le_rfl
  told j y := by cases y <;> exact costs_play h₁ _ trivial
  holds j n l := costs_play h₁ _ trivial
include h₀ h₁ h₂ h₃ in
theorem costs_feigned (x : Bytes ⊕ Deed Y C) (t) : Costs (atop Y C c 0 0) (feigned C' x t) (weight k 0 x) := by
  obtain ⟨⟨F, made⟩, O⟩ := t
  have rest (y : Deed Y C) : Costs (atop Y C c 0 0) ((fun r => (r.1, (F, made), r.2)) <$> deed C' (falsePorts F) F O True y) (weight k 0 (.inr y)) :=
    (costs_deed (false_priced h₁ h₂ h₃ F) C' F O True y).map
  rcases x with z | x
  · exact ((costs_port (costs_inner _ (h₀ _).le)).le (Nat.zero_le _)).map
  · cases x with
    | move x b =>
      refine Costs.ite trivial ?_
      cases x with
      | name y m n => exact ((costs_port (costs_play h₁ (Ledger.trimmed (.name y m n)) b)).le (Nat.zero_le _)).map
      | _ => exact ((costs_port (costs_play h₁ _ b)).le (Nat.zero_le _)).map
    | _ => exact rest _
include h₂ in
theorem costs_feignedSteps {x : Over Y C (Inner Y C) Inner.Val α} {n} (hx : Costs (atop Y C c 0 0) x n) (L b) : Costs c (feignedSteps x L b) n := by
  refine Costs.serve (c := Sum.elim c (signs Y 0)) ?_ (Costs.serve ?_ hx _) _
  · rintro (z | z) b
    · exact (costs_inner _ le_rfl).map
    · cases z with
      | sign => exact (Costs.sample _ _).map
      | _ => trivial
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, L, y⟩) L
    · exact (Costs.call le_rfl).map
    · exact (costs_talk S (fun r g e => costs_lift (costs_inner _ (h₂ _).le)) (fun _ => Costs.sample _ _) ..).map
    · exact fun _ _ => trivial
end Sim

theorem weight_one (x : Bytes ⊕ Deed Y C) : weight 1 0 x = Deed.reads x := by cases x <;> simp [weight]
theorem weight_zero (x : Bytes ⊕ Deed Y C) : weight 0 0 x = 0 := by cases x <;> simp [weight]

/-! ## Signatures -/
theorem costs_tested (key : Key) {A : Player Y C α} {h h' m : ℕ} (hA : A.Calls h h' m) (test) :
    Costs (Sum.elim (fun _ => 0) (signs Y 1)) (tested C' Q key A test) m := by
  refine After.costs_aside _ (Costs.via (c := Sum.elim (fun _ => 0) (signs Y 1)) ?_ ?_)
  · rintro ((z | z) | z)
    · exact costs_lift (Costs.call le_rfl)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact costs_lift (Costs.call le_rfl)
  · refine Costs.bind (a := m) (b := 0) (costs_steps (a := 0) (fun _ => rfl) (fun _ => le_rfl) (Costs.serve (fun x t => ?_) (costs_iff.2 hA.2.2) _))
      (fun _ => costs_lift (Costs.zero ..)) le_rfl
    refine (costs_host C' Q (k := 0) (fun _ => rfl) (fun _ => le_rfl) key x t).le ?_
    rcases x with z | x
    · simp [weight]
    · simp only [weight]; cases x.Tries <;> simp

/-! ## The decoded adversary -/
theorem costs_decoded {c : Bytes ⊕ Y.Deed C → ℕ} {c' : Bytes ⊕ Deed Y C → ℕ} (g : Bool → ℕ) (h₀ : ∀ z, c (.inl z) ≤ c' (.inl z))
    (h₁ : ∀ x, c (.inr x) = g x.Tries) (h₂ : ∀ x, c' (.inr x) = g x.Tries) {A : Player Y C α} {n} (hA : Costs c' A n) : Costs c (decoded A) n := by
  refine (Costs.sample _ 0).bind (fun T => Costs.via ?_ hA) (zero_add _).le
  have go (x : Y.Deed C) (y : Deed Y C) (e : x.Tries = y.Tries) : Costs c (own (V := Ledger.Deed.Reply) x : Y.Player C x.Reply) (c' (.inr y)) :=
    ⟨by rw [h₁, h₂, e], fun _ => trivial⟩
  rintro (z | x)
  · exact Costs.call (h₀ z)
  · cases x with
    | ask z => cases z <;> exact go _ _ rfl
    | known z => cases z <;> trivial
    | prove j y => exact (go _ _ rfl).map
    | _ => exact go _ _ rfl
end Counting
open Counting

theorem decodedCalls : DecodedCalls := fun _ _ _ _ _ _ _ _ _ _ _ hA =>
  ⟨costs_iff.1 (costs_decoded (fun _ => 0) (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl) (costs_iff.2 hA.1)),
    costs_iff.1 (costs_decoded Bool.toNat (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl) (costs_iff.2 hA.2.1)),
    costs_iff.1 (costs_decoded (fun b => (!b).toNat) (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl) (costs_iff.2 hA.2.2))⟩

theorem bareOnly : BareOnly := fun _ _ _ _ _ _ C' _ A => by
  refine costs_iff.1 (After.costs_aside _ ((Costs.sample _ 0).bind (fun b => Costs.map (costs_feignedSteps (fun _ => rfl)
    (Costs.serve (c := fun _ => 0) (fun x t => ?_) (Costs.zero A 0) _) _ _)) le_rfl))
  exact (costs_feigned C' (k := 0) (fun _ => rfl) (fun x h => by simp [h]) (fun _ => rfl) (fun _ => le_rfl) x t).le (weight_zero x).le

theorem forgerSigns : ForgerSigns := fun _ _ _ _ _ _ C' Q _ _ _ _ _ hA => forger_calls
  ((Costs.sample _ 0).bind (fun key => (Costs.sample _ 0).bind (fun w => costs_tested C' Q key (hA w) _) (zero_add _).le) (zero_add _).le)

end RobustTables.Coded.Sworn
namespace RobustTables
open Coded.Sworn Coded.Sworn.Counting
open MoulinCores (Costs costs_iff)

theorem codedReads : CodedReads := fun _ _ _ _ _ _ C' Q key x => by
  refine ⟨fun s => ⟨costs_iff.1 ?_, costs_iff.1 ?_⟩, fun s L b => costs_iff.1 ?_⟩
  · refine (costs_steps (c := fun | .inr (.inl _) => 1 | _ => 0) (s := 0) (a := 0) (fun _ => rfl) (fun _ => le_rfl)
      (costs_host C' Q (k := 1) (fun _ => rfl) (fun _ => le_rfl) key x s)).mono ?_ (weight_one x).le
    rintro ((z | z | z) | z) <;> simp
  · refine (costs_steps (c := fun | .inr (.inr _) => 1 | _ => 0) (s := 0) (a := 1) (fun _ => rfl) (fun _ => le_rfl)
      (costs_host C' Q (k := 0) (fun _ => rfl) (fun _ => le_rfl) key x s)).mono ?_ (weight_one x).le
    rintro ((z | z | z) | z) <;> simp
  · exact (costs_feignedSteps (fun _ => rfl) (costs_feigned C' (k := 1) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl) x s) L b).le
      (weight_one x).le

end RobustTables
