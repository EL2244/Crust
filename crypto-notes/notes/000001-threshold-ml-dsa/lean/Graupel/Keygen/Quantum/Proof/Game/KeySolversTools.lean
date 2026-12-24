import Graupel.Keygen.Quantum.Proof.Named
import Graupel.Keygen.Quantum.Statement.Solvers
/-! # The wrappers for keys pass calls of oracles on -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Graupel.Keygen.Quantum.Keys
open Classical Function Common Common.Channels MoulinUnaided Links

section
variable {I Q α I' Q' α' γ σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {m : ℕ}
theorem via_congr {g g' : (x : Q) → Prog Q' R' (R x)} {p p' : Prog Q R α} (e : ∀ x, g x = g' x) (h : p = p') : p.via g = p'.via g' := by
  rw [h, funext e]
theorem one {x : Q'} {k : R' x → γ} (h : o' x) : Law.Plain o' (.ask x fun r => .ret (k r) : Prog Q' R' γ) 1 := ⟨h, one_pos, fun _ => trivial⟩
theorem passed {x : Q'} {k : R' x → γ} {s : σ} (h : o' x) : ∃ f : Prog Q' R' γ, Law.Plain o' f 1 ∧
    (.ask x fun r => .ret (k r, s) : Prog Q' R' (γ × σ)) = (·, s) <$> f := ⟨_, one h, rfl⟩
theorem few {x : Q'} {k : R' x → γ} {c : Q' → Bool} (h : (c x).toNat ≤ m) : Law.Calls c (.ask x fun r => .ret (k r) : Prog Q' R' γ) m :=
  ⟨h, fun _ => trivial⟩
theorem off {x : Q} (h : ¬ o x) : (o x).toNat ≤ 0 := by simp [h]
theorem either {p p' : Prog Q R α} {b : Prop} {_ : Decidable b} (h : Law.Calls o p m) (h' : Law.Calls o p' m) :
    Law.Calls o (if b then p else p') m := by split_ifs <;> assumption
theorem looked {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x) : Law.Calls o (Suite.lookup T x : Prog Q R _) m := by
  unfold Suite.lookup; split
  exacts [trivial, fun _ _ => trivial]
theorem stored {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z T) : Law.Calls o (keeps (V := R) ν (.inr z) T) m := by
  rw [keeps]; split
  exacts [trivial, fun _ _ => trivial]
/-- Tables in the state, which the last step may read. -/
theorem kept {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : α × Tab V → α') : Is (behind (keeps ν) (fun _ => none) f)
    (fun (A : I → Prog (Q ⊕ Z) (Two R V) α) i => f <$> (A i).serve (keeps ν) fun _ => none) (onBelow o) o 0 0 1 :=
  .behind (by rintro (x | _) T hx; exacts [passed hx, (by cases hx)]) (by rintro (x | z) T hx; exacts [few (off hx), stored ..])
    (by rintro (x | z) T hx; exacts [few (Bool.toNat_le _), stored ..])
end

/-! ## Keys of pairs -/
section
open Crossed KeyChain
variable {O K₀ K X Y Z α : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (o : O → Bool) (party : Fin σ.U → π.Id) [Inhabited Y]
theorem gating {I : Type} : Is (Solvers.gated party) (fun (D : I → Crossed.Reader π κ σ O RO Z K Y) i => Crossed.gated party (D i))
    (onBelow (onBelow o)) (onBelow (onBelow o)) 0 0 1 := by
  refine .behind ?_ ?_ ?_
  · rintro ((y | _) | _) T hx
    exacts [passed hx, (by cases hx), (by cases hx)]
  all_goals rintro ((y | y | y) | y) T hx
  exacts [few (off hx), few le_rfl, either (few le_rfl) trivial, (by simp only [Crossed.gate]; split; exacts [few le_rfl, trivial]),
    few (Bool.toNat_le _), few le_rfl, either (few le_rfl) trivial, (by simp only [Crossed.gate]; split; exacts [few le_rfl, trivial])]
variable [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X)
theorem keying : Is (Solvers.keys party F₀ F hashed) (fun (D : Unit → Crossed.Reader π κ σ O RO Z K Y) _ => Crossed.real party F₀ F hashed (D ()))
    (onBelow (onBelow o)) o 0 0 2 := by
  refine ((gating o party).comp (.relayed (w := 0) (m := 1) (by exact fun _ _ _ _ => trivial) ?_ ?_ ?_)).congr fun D _ => bind_congr fun _ => via_congr ?_ rfl
  iterate 3 rintro _ ((y | _ | _ | _) | _) hx <;> first | trivial | exact one hx | exact few (off hx) | exact few (Bool.toNat_le _)
  rintro ((y | _ | _ | _) | _) <;> rfl
theorem networking : Is (Solvers.network party F hashed) (fun (D : Unit → Crossed.Reader π κ σ O RO Z K Y) => Crossed.network party F hashed (D ()))
    (onBelow (onBelow o)) (onBelow o) 0 0 4 := by
  refine ((gating o party).comp (.relayed (w := 0) (m := 2) (by exact fun _ _ => trivial) ?_ ?_ ?_)).congr fun D _ => via_congr ?_ rfl
  iterate 3 rintro _ ((y | _ | _ | _) | _) hx <;> first
    | trivial | exact one hx | exact few (off hx) | exact few ((Bool.toNat_le _).trans one_le_two) | exact ⟨le_rfl, fun _ => few le_rfl⟩
    | exact ⟨one_le_two, fun _ => few le_rfl⟩
  rintro ((y | _ | _ | _) | _) <;> rfl
theorem siding {I Q : Type} {R : Q → Type} : Is (Solvers.sided F₀) (fun (p : I → Prog ((O ⊕ Public κ σ Z) ⊕ Q) (Two (Two RO (Public.Ans κ σ K)) R) α)
    i => sided F₀ (p i)) (onBelow (onBelow o)) (onBelow o) 0 0 1 := by
  have pub (c : O ⊕ Q → Bool) (w y T m) : Law.Calls c (KeyChain.publicSide (R := Two RO R) F₀ w y T) m := by
    rcases y with _ | _ | _
    exacts [trivial, trivial, (by simp only [KeyChain.publicSide, byOrigin]; cases slotOf _ _ _ _; exacts [trivial, looked ..])]
  refine (Is.hosted (by exact fun _ _ _ _ => trivial) ?_ ?_ ?_).congr fun _ _ => rfl
  all_goals rintro _ ((y | y) | y) T hx
  exacts [passed hx, (by cases hx), (by cases hx), few (off hx), pub .., few le_rfl, few (Bool.toNat_le _), pub .., few le_rfl]
theorem session : Is (Solvers.toSession party F₀ F hashed) (fun (D : Unit → Crossed.Reader π κ σ O RO Z K Y) _ =>
    Crossed.toSession party F₀ F hashed (D ())) (onBelow (onBelow o)) (onBelow o) 0 0 3 := by
  refine (((gating o party).comp (siding o F₀)).comp (.renamed (w := 0) (m := 1) ?_ ?_ ?_)).congr fun D _ => via_congr ?_ rfl
  iterate 3 rintro (y | ⟨_, _, _ | _, _⟩) hx <;> first | exact one hx | exact few (off hx) | exact few (Bool.toNat_le _)
  rintro (y | ⟨_, _, _ | _, _⟩) <;> rfl
theorem storing : Is (Solvers.toStored party F₀ hashed) (fun (D : Unit → Crossed.Reader π κ σ O RO Z K Y) _ =>
    Crossed.toStored party F₀ hashed (D ())) (onBelow (onBelow o)) (onBelow o) 0 4 4 := by
  refine ((((gating o party).comp (siding o F₀)).comp (.renamed (o' := onBelow (onBelow o)) (w := 0) (m := 1) ?_ ?_ ?_)).comp (.holding _)).congr
    fun D _ => congrArg (aside _) (via_congr ?_ rfl)
  iterate 3 rintro (y | ⟨_, _, _ | _, _⟩) hx <;> first | exact one hx | exact few (off hx) | exact few (Bool.toNat_le _)
  rintro (y | ⟨_, _, _ | _, _⟩) <;> rfl
omit [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] [Inhabited Y] in
theorem judging {I : Type} : Is (behind (Crossed.judge (κ := κ) (O := O) (RO := RO) (Z := Z) (K := K) (Y := Y) party) (fun _ => none) Prod.fst)
    (fun (D : I → Prog _ _ α) i => Prod.fst <$> (D i).serve (Crossed.judge party) fun _ => none) (onBelow (onBelow o)) (onBelow (onBelow o)) 0 0 2 := by
  refine .behind ?_ ?_ ?_
  all_goals rintro ((y | y | y) | y) T hx
  exacts [passed hx, (by cases hx), (by cases hx), (by cases hx), few (off hx), few le_rfl,
    either ⟨le_rfl, fun _ => Law.calls_map.2 (either (few le_rfl) trivial)⟩ trivial, few le_rfl,
    few ((Bool.toNat_le _).trans one_le_two), few one_le_two,
    either ⟨one_le_two, fun _ => Law.calls_map.2 (either (few le_rfl) trivial)⟩ trivial, few one_le_two]
theorem clashing (x₀) (f : π.H × π.H → α) : Is (Solvers.toClash party F₀ hashed x₀ f) (fun (D : Unit → Crossed.Reader π κ σ O RO Z K Y) _ =>
    f <$> Crossed.toClash hashed (Crossed.apart (Crossed.judged party F₀ (D ()))) x₀) (onBelow (onBelow o)) o 0 0 5 := by
  refine ((((judging o party).comp (siding o F₀)).comp (.behind (o' := onBelow o) (w := 0) (m := 1) ?_ ?_ ?_)).comp (kept _ _)).congr
    fun D _ => by rw [Crossed.toClash, _root_.map_bind]; rfl
  all_goals rintro (y | y | y) T hx
  exacts [passed hx, (by cases hx), (by cases hx), few (off hx), trivial, few le_rfl, few (Bool.toNat_le _), trivial, few le_rfl]
end
section
variable {O K Y X : Type} {RO : O → Type} {κ : Capsule K} {σ : Slots} (o : O → Bool) [AddCommGroup Y] [Fintype Y] [Fintype K] [Inhabited K]
  (F : K → Half κ σ X → Y)
theorem sparing {Q : Type} {R : Q → Type} {c : Q → Bool} {ct mine dec m} (h : ∀ s x, Law.Calls c (mine s x : Prog Q R Y) m)
    (h' : ∀ j d, Law.Calls c (dec j d : Prog Q R K) m) (j d t x) : Law.Calls c (spared F ct mine dec j d t x) m := by
  unfold spared; cases slotOf ct j d t
  exacts [Law.calls_map.2 (h' ..), h ..]
theorem exchanging {Q : Type} {R : Q → Type} {c : Q → Bool} {ct ora mine theirs m} (y : Exchange κ σ X) (h : ∀ s x, Law.Calls c (mine s x : Prog Q R Y) m)
    (h' : ∀ j d t x, Law.Calls c (theirs j d t x : Prog Q R Y) m) : Law.Calls c (exchange (RO := RO) ct ora mine theirs (.inr y)) (m + m) := by
  cases y
  exacts [trivial, Hop.calls_le (h ..) (fun _ => Hop.calls_le (m := 0) (h' ..) (fun _ => trivial) le_rfl) le_rfl, Law.calls_mono (h' ..) le_self_add]
theorem cca (a) : Is (Solvers.toCca F a) (fun D : Network κ σ O RO X Y => toCca F D a) (onBelow o) (onBelow o) 0 0 2 := by
  refine (Is.relayed (by exact fun _ _ _ _ _ _ _ _ => trivial) ?_ ?_ ?_).congr fun _ _ => rfl
  all_goals rintro _ (y | y) hx
  exacts [one hx, (by cases hx), few (off hx), exchanging (m := 0) y (fun _ _ => trivial) (sparing F (fun _ _ => trivial) fun _ _ => either (few le_rfl) trivial),
    few ((Bool.toNat_le _).trans one_le_two), exchanging (m := 1) y (fun _ _ => trivial) (sparing F (fun _ _ => trivial) fun _ _ => either (few le_rfl) trivial)]
theorem slots : Is (Solvers.toSlots F) (fun (D : Network κ σ O RO X Y) _ => toPrfOfSlots F D) (onBelow o) (onBelow o) 0 0 2 := by
  refine (Is.relayed (by exact fun _ _ _ _ => trivial) ?_ ?_ ?_).congr fun _ _ => rfl
  all_goals rintro _ (y | y) hx
  exacts [one hx, (by cases hx), few (off hx), exchanging (m := 0) y (fun _ _ => few le_rfl) (sparing F (fun _ _ => few le_rfl) fun _ _ => trivial),
    few ((Bool.toNat_le _).trans one_le_two), exchanging (m := 1) y (fun _ _ => few le_rfl) (sparing F (fun _ _ => few le_rfl) fun _ _ => trivial)]
end

/-! ## Keys of coins -/
section
variable {Λ : Tools} {O : Type} {RO : O → Type}
theorem rooting : Is Solvers.rooted (fun (Y : Unit → Drawer Λ RO) _ => rooted (Y ())) Sum.isLeft Sum.isLeft 0 3 3 := by
  refine ((Is.renamed (o' := onBelow Sum.isLeft) (w := 0) (m := 2) ?_ ?_ ?_).comp (.holding _)).congr fun _ _ => congrArg (aside _) (via_congr ?_ rfl)
  iterate 3 rintro (y | _ | _ | _ | _) hx <;> first
    | exact one rfl | exact absurd rfl hx | cases hx; done | exact few le_rfl | exact few one_le_two | exact ⟨le_rfl, fun _ => few le_rfl⟩
    | exact ⟨one_le_two, fun _ => few le_rfl⟩
  rintro (y | _ | _ | _ | _) <;> rfl
theorem running : Is Solvers.toRuns (fun (Y : Unit → Drawer Λ RO) _ => toRuns (Y ())) Sum.isLeft Sum.isLeft 0 2 2 := by
  refine ((Is.renamed (o' := onBelow Sum.isLeft) (w := 0) (m := 1) ?_ ?_ ?_).comp (.holding _)).congr fun _ _ => congrArg (aside _) (via_congr ?_ rfl)
  iterate 3 rintro (y | _ | _ | _ | _) hx <;> first | exact one rfl | exact absurd rfl hx | cases hx; done | exact few le_rfl
  rintro (y | _ | _ | _ | _) <;> rfl
theorem reader : Is Solvers.reader (fun (Y : Unit → Drawer Λ RO) _ => Drawer.reader (Y ())) Sum.isLeft Sum.isLeft 0 0 1 := by
  refine (Is.renamed ?_ ?_ ?_).congr fun _ _ => via_congr ?_ rfl
  iterate 3 rintro (y | _) hx <;> first | exact one rfl | exact absurd rfl hx | cases hx; done | exact few le_rfl
  rintro (y | _) <;> rfl
theorem erring : Is Solvers.toErrors (fun (X : Unit → Reader Λ Λ.Name Λ.Hist RO Prop) _ => toErrors (X ())) Sum.isLeft Sum.isLeft 0 3 3 := by
  refine (((Is.renamed (o' := Sum.isLeft) (w := 0) (m := 1) ?_ ?_ ?_).comp
    (.renamed (o' := onBelow Sum.isLeft) (w := 0) (m := 1) ?_ ?_ ?_)).comp (.holding _)).congr fun _ _ => congrArg (aside _) (via_congr ?_ (via_congr ?_ rfl))
  iterate 6 rintro (y | _ | _ | _ | _ | _) hx <;> first | exact one rfl | exact absurd rfl hx | cases hx; done | exact few le_rfl
  all_goals rintro (y | _ | _ | _ | _ | _) <;> rfl
theorem colliding : Is Solvers.toHash (fun (X : Unit → Reader Λ Λ.Name Λ.Hist RO Prop) _ => Links.toHash (X ())) Sum.isLeft (fun _ => true) 0 0 0 := by
  refine (Is.behind ?_ ?_ ?_).congr fun _ _ => rfl
  all_goals rintro (y | y) T hx
  exacts [passed rfl, (by cases hx), absurd rfl hx, stored .., absurd rfl hx, stored ..]
theorem keyed (Φ : Rooted Λ) : Is (behind (underKeys (H := Party) Φ.F) (fun _ => none) Prod.fst) (fun (Y : Unit → Prog (O ⊕ _) (Two RO _) Prop) i =>
    Prod.fst <$> (Y i).serve (underKeys Φ.F) fun _ => none) Sum.isLeft (fun _ => true) 0 0 0 := by
  refine .behind ?_ ?_ ?_
  all_goals rintro (y | y) T hx
  exacts [passed rfl, (by cases hx), absurd rfl hx, Law.calls_map.2 (looked ..), absurd rfl hx, Law.calls_map.2 (looked ..)]
end
end Graupel.Keygen.Quantum.Keys
