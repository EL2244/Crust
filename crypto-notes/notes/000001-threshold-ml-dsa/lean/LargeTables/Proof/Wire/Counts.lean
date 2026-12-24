import LargeTables.Statement.Wire.Translator
import MoulinTables.Proof.Wire.Ends.Counts

/-! # The counts of calls of the translator -/
noncomputable section
namespace LargeTables.Wire.Counts
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff)
open MoulinTables.Wire.Ends (costs_foldlM each0)
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)
attribute [local irreducible] Common.each

theorem costs_aside {X : Type} {Y : X → Type} {c : X → ℕ} {d : With R X Y α} {n}
    (h : Costs (Sum.elim c fun _ => 0) d n) : Costs c (aside Table.law d) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map
section Own
variable {X : Type} {Y : X → Type} {c : X → ℕ}
theorem costs_look (z : Table R) : Costs (Sum.elim c fun _ => 0) (look (Y := Y) z) 0 := Costs.call le_rfl
theorem seq0 {β : Type} {c : X → ℕ} {a : Prog X Y α} {f : α → Prog X Y β} {n : ℕ} (h : Costs c a 0) (k : ∀ x, Costs c (f x) n) : Costs c (a >>= f) n :=
  h.bind k (by omega)
theorem seq1 {β : Type} {c : X → ℕ} {a : Prog X Y α} {f : α → Prog X Y β} {n : ℕ} (h : Costs c a n) (k : ∀ x, Costs c (f x) 0) : Costs c (a >>= f) n :=
  h.bind k (by omega)
theorem costs_chain (v i j) : Costs (Sum.elim c fun _ => 0) (chain (R := R) (Y := Y) v i j) 0 :=
  by
  refine seq0 (costs_look _) fun _ => seq0 ?_ fun _ => by trivial
  exact (MoulinTables.Wire.Ends.Tally.mapM (a := 0) (f := fun n => look (.key .next (home v n) n j)) (fun _ => costs_look _) _).le (by simp)
theorem costs_bodies (j l) : Costs (Sum.elim c fun _ => 0) (bodies (R := R) (Y := Y) j l) 0 := by
  cases l with
  | release v => exact Costs.map (each0 fun _ => Costs.ite (seq0 (costs_chain ..) fun _ => costs_look _) trivial)
  | _ => trivial
theorem costs_macs (v j y) : Costs (Sum.elim c fun _ => 0) (macs (R := R) (Y := Y) C v j y) 0 := each0 fun _ => Costs.ite (costs_look _) trivial
theorem costs_holds (π : Proof R) (v j y) : Costs (Sum.elim c fun _ => 0) (π.holds (Y := Y) C v j y) 0 :=
  seq0 (each0 fun _ => Costs.ite (costs_look _) trivial) fun _ => by trivial
end Own

variable {c : Bytes ⊕ Call p → ℕ}
theorem costs_keys (S u v i) : Costs (Sum.elim c fun _ => 0) (keysOf (R := R) C S u v i) 0 := each0 fun _ => Costs.ite (costs_look _) trivial
theorem costs_fake (M : Notes R) (chals j l total) : Costs (Sum.elim c fun _ => 0) (M.fake C chals j l total) 0 :=
  seq0 (Costs.sample _ 0) fun _ => seq0 (Costs.sample _ 0) fun _ => seq0 (costs_bodies ..) fun _ => by trivial
theorem costs_unwrap (M : Notes R) (o D) : Costs (Sum.elim c fun _ => 0) (M.unwrap C C' o D) 0 := by
  unfold Notes.unwrap
  refine seq0 (each0 fun i => ?_) fun _ => ?_
  · exact fun _ _ => trivial
  refine Costs.le (costs_foldlM (a := 0) (fun _ _ => ?_) _ _) (by simp)
  exact seq0 (costs_look _) fun _ => seq0 (costs_macs C _ _ _) fun _ => by trivial
theorem costs_unlock (M : Notes R) (o i z) : Costs (Sum.elim c fun _ => 0) (M.unlock C C' o i z) 0 :=
  (costs_foldlM (a := 0) (fun _ _ => seq0 (costs_look _) fun _ => by trivial) _ _).le (by simp)

variable {w a n : ℕ} (hw : ∀ x, c (.inr x) ≤ w) (hr : ∀ j k D m, c (.inr (.release j k D m)) ≤ a) (ha : ∀ k, c (.inr (.ask k)) ≤ a) (h₁ : w ≤ n) (h₂ : 17 * a ≤ n)
include hw hr ha h₁ h₂
theorem costs_move (M : Notes R) (x : Move R) : Costs (Sum.elim c fun _ => 0) (M.move C Q C' x) (match x with | .hash _ => 0 | _ => n) := by
  have ps (x) : Costs (Sum.elim c fun _ => 0) (pass (R := R) x) n := Costs.call ((hw x).trans h₁)
  cases x with
  | hash z =>
    refine Costs.map ?_
    cases M.set z with
    | none => exact costs_look _
    | some v => trivial
  | commit j b =>
    refine Costs.ite (seq1 ?_ fun _ => Costs.map (costs_fake C _ _ _ _ _)) trivial
    cases (M.named (.attempt b)).bind (Named.split C C') with
    | none => trivial
    | some s => exact ps _
  | release j k D m π =>
    simp only [Notes.move]
    cases M.desk.book.next j k D m with
    | none => trivial
    | some o =>
      simp only [Option.elim_some]
      refine Costs.ite (seq0 ?_ fun ok => ?_) (seq0 trivial fun ok => ?_)
      · cases M.opened (numbered o.view) with
        | none => trivial
        | some y => exact Costs.map (costs_holds C π _ _ _)
      all_goals
        refine Costs.ite (Costs.bind (a := a) (b := 16 * a) (Costs.call (hr ..)) (fun _ => seq1
          (MoulinTables.Wire.Ends.Tally.each fun _ => Costs.ite (Costs.call (ha _)) trivial) fun z =>
            seq0 (Costs.sample _ 0) fun u => seq0 (each0 fun i => ?_) fun _ => seq0 (costs_fake C _ _ _ _ _) fun _ => Costs.map ?_) (by omega)) trivial
        · split
          · exact Costs.map (costs_keys C _ _ _ _)
          · exact Costs.map (costs_keys C _ _ _ _)
          · trivial
        · refine Costs.le (costs_foldlM (a := 0) (fun _ i => ?_) _ _) (by simp)
          cases (z i).join with
          | none => trivial
          | some y => exact costs_unlock C C' _ _ _ _
  | «show» j k i y =>
    simp only [Notes.move]
    cases M.desk.shown j k i with
    | none => trivial
    | some v => exact seq0 (costs_look _) fun _ => Costs.ite (ps _).map trivial
  | late x =>
    cases x with
    | list j l =>
      refine seq1 (ps _) fun r => ?_
      cases r with
      | none => trivial
      | some κ => exact Costs.map (costs_fake C _ _ _ _ _)
    | number j k toss =>
      refine seq1 (ps _) fun r => ?_
      rcases r with _ | ⟨o, D⟩
      · trivial
      · dsimp only
        refine Costs.ite (seq0 (costs_keys C _ _ _ _) fun _ => ?_) (seq0 (Costs.sample _ 0) fun _ => ?_)
        all_goals
          refine seq0 (costs_fake C _ _ _ _ _) fun _ => Costs.map ?_
          generalize (if M.toss k = some toss then D else none) = D'
          cases D' with
          | none => trivial
          | some y => exact costs_unwrap C C' _ _ _
    | take j b y => exact Costs.ite (ps _).map trivial
    | plus | close | spend | restart => exact (ps _).map
    | _ => trivial
theorem costs_translate {u : ℕ} (hu : ∀ z, c (.inl z) ≤ u) {c' : Bytes ⊕ Turn R → ℕ} (k₁ : ∀ z, u ≤ c' (.inl z))
    (k₂ : ∀ x, (∀ z, x ≠ .move (.hash z)) → n ≤ c' (.inr x)) {A : Player R α} {N} (hA : Costs c' A N) : Costs c (translate C Q C' A) N := by
  refine Costs.map (costs_aside (Costs.serve ?_ hA _))
  have ps (x) : Costs (Sum.elim c fun _ => 0) (pass (R := R) x) n := Costs.call ((hw x).trans h₁)
  rintro (z | x) M
  · exact Costs.map (Costs.call ((hu z).trans (k₁ z)))
  · cases x with
    | key => exact Costs.map ((ps _).le (k₂ _ nofun))
    | share y => trivial
    | make y => exact Costs.map ((ps _).le (k₂ _ nofun))
    | hold j y => exact Costs.ite (Costs.map ((ps _).le (k₂ _ nofun))) trivial
    | move x =>
      refine (costs_move C C' Q hw hr ha h₁ h₂ M x).le ?_
      cases x <;> first | exact Nat.zero_le _ | exact k₂ _ nofun
omit hw hr ha h₁ h₂
theorem _root_.LargeTables.Wire.translatorCalls : TranslatorCalls := fun _ _ C C' Q _ A h h' m hA => by
  refine ⟨costs_iff.1 (costs_translate C C' Q (u := 1) (w := 0) (a := 0) (n := 0) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) le_rfl le_rfl
      (fun _ => le_rfl) ?_ ?_ (costs_iff.2 hA.1)),
    costs_iff.1 ((costs_translate C C' Q (u := 0) (w := 1) (a := 1) (n := 17) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (by omega) le_rfl
      (fun _ => le_rfl) ?_ ?_ ((costs_iff.2 hA.2.2).times 17))),
    costs_iff.1 (costs_translate C C' Q (u := 0) (w := 1) (a := 0) (n := 1) (fun x => by cases x <;> simp) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) le_rfl
      (by omega) (fun _ => le_rfl) ?_ ?_ (costs_iff.2 hA.2.2))⟩
  · intros; simp
  · intros; simp
  · intros; simp
  · intro x hx
    rcases x with _ | _ | _ | _ | x
    iterate 4 simp
    cases x <;> first | exact (hx _ rfl).elim | simp
  · intros; simp
  · intro x hx
    rcases x with _ | _ | _ | _ | x
    iterate 4 simp
    cases x <;> first | exact (hx _ rfl).elim | simp

end LargeTables.Wire.Counts
