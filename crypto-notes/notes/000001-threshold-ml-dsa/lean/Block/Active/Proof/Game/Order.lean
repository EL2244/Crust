import Block.Active.Proof.Game.Counts
import Common.Channels.Proof.Apart.Calls
/-! # The order of moves and the counts of calls pass down to the engine's network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.EngineWire (Limits compileParts)
open MoulinBlock.EngineWire.Join
set_option linter.unusedSectionVars false
section
variable {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
/-- The move over the board that the simulator makes for a move on real messages, beside its looks. -/
def boardMark (o : Move P.onBoard → Bool) : Move (Real P Γ) ⊕ Apart.Cut (τ := τ) Γ → Bool
  | .inl (.oracle z) => o (.oracle z) | .inl (.step i n x) => o (.step i n (x.map id (·.1))) | .inl (.ideal c (.inl y)) => o (.ideal c (.inl y))
  | _ => false
theorem answer_calls {o : Move P.onBoard → Bool} (ho : ∀ x, o (.ideal none (.inr (.inr x))) = false) (bad b x s) :
    (Apart.answer (P := P) (Γ := Γ) bad b x s).Calls o (boardMark o x).toNat := by
  have look {β : Type} (p : Looks ρ β) : (looking (P := P) p).Calls o 0 := by
    induction p with
    | ret a => trivial
    | draw p k ih => exact ih
    | ask x k ih => exact ⟨(congrArg Bool.toNat (ho x)).le, fun _ => (ih _).mono (Nat.zero_le _)⟩
  rcases x with (x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩) | p
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine (look _).bind_le (fun r => ⟨le_rfl, fun o => ?_⟩) (zero_add _).le
    cases o with
    | none => trivial
    | some o => exact (look _).bind_le (fun _ => Prog.Calls.pure _ 0) (Nat.zero_le _)
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [Apart.answer, Sim.answer]
    split_ifs
    exacts [(look _).map.map, trivial]
  · trivial
end
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32} {A : Player Q T L n κ σ X (Forgery τ)}
def commandMark {β : Type} : Command τ ⊕ β → Mark | .inl (.other (.coin c _)) => .join c | _ => .other
def baseMark : (face Q Z C R).Q → Mark | .inl x => onScheme Q x | _ => .other
abbrev askedMark : Asked Q T.engine → Mark := wireMark baseMark fun c v => v.1 = c
def wantMark : Want Q T.engine → Mark
  | .engine (.inl (.reply c ..)) => .reply c | .engine (.inl (.pass c v _)) => if v.1 = c then .other else .bad | _ => .other
def heardMark : Move (Real (heard Q T L n) T.suite) ⊕ Apart.Cut (τ := τ) T.suite → Mark
  | .inl (.step _ _ x) => commandMark x | .inl (.ideal _ (.inl y)) => wantMark y | _ => .other
def onBoardMark : Move (heard Q T L n).onBoard → Mark | .step _ _ x => commandMark x | .ideal _ (.inl y) => wantMark y | _ => .other
theorem command_map {β γ : Type} (f : β → γ) (x : Command τ ⊕ β) : commandMark (x.map id f) = commandMark x := by
  rcases x with (_ | _ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> rfl
theorem step_mark (i k) (x : Command τ ⊕ In) : onScheme Q (.step i k x) = commandMark x := by
  rcases x with (_ | _ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> rfl
theorem wire_step (i k x) : onWire (Q := Q) (T := T) (L := L) (n := n) (κ := κ) (σ := σ) (X := X) (.inl (.step i k x)) = commandMark x := by
  rcases x with (_ | _ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> rfl
theorem wire_want (c y) : onWire (Q := Q) (T := T) (L := L) (n := n) (κ := κ) (σ := σ) (X := X) (.inl (.ideal c (.inl y))) = wantMark y := by
  rcases y with _ | _ | _ | ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl
/-- A test on marks that spares `other` is met by each handler as often as by its move. -/
structure Down (f : Mark → Bool) : Prop where
  alone : ∀ v y U, (passing (Q := Q) (T := T) (L := L) (n := n) party F₀ v y U).Calls (fun z => f (heardMark z)) (f (onWire y)).toNat
  board : ∀ bad b x s, (Apart.answer (P := heard Q T L n) (Γ := T.suite) bad b x s).Calls (fun z => f (onBoardMark z)) (f (heardMark x)).toNat
  lower : ∀ s x w, (lowering (Q := Q) (T := T) (L := L) (n := n) s x w).Calls (fun z => f (Sum.elim askedMark (fun _ => .other) z)) (f (onBoardMark x)).toNat
theorem down {f : Mark → Bool} (h0 : f .other = false) : Down (Q := Q) (L := L) (n := n) (party := party) (F₀ := F₀) f := by
  have z {m} : (f .other).toNat ≤ m := by rw [h0]; exact Nat.zero_le _
  refine ⟨fun v y U => ?_, fun bad b x s => (answer_calls (τ := τ) (fun _ => h0) bad b x s).mono ?_, fun s x w => ?_⟩
  · rcases y with (y | ⟨i, k, x⟩ | y | ⟨c, y | y⟩) | y | ⟨s, a, u, c⟩
    · exact ⟨z, fun _ => trivial⟩
    · exact ⟨by rw [wire_step]; exact le_rfl, fun _ => trivial⟩
    · trivial
    · exact ⟨by rw [wire_want]; exact le_rfl, fun _ => trivial⟩
    · exact ⟨z, fun _ => trivial⟩
    · exact ((public_calls ..).mono (Nat.zero_le _)).map
    · exact .ite (Prog.Calls.map (.ite ⟨z, fun _ => ⟨z, fun _ => trivial⟩⟩ trivial)) trivial
  · rcases x with (y | ⟨i, k, x⟩ | y | ⟨c, y | y⟩) | y
    · exact z
    · exact (congrArg (fun m => (f m).toNat) (command_map _ x)).le
    · exact Nat.zero_le _
    · exact le_rfl
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · rcases x with (y | (y | y) | y) | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
    · exact ⟨z, fun _ => trivial⟩
    · exact ⟨z, fun _ => trivial⟩
    · trivial
    · trivial
    · simp only [lowering]; split_ifs
      exacts [trivial, ⟨(congrArg (fun m => (f m).toNat) (step_mark j k x)).le, fun _ => trivial⟩, trivial]
    · trivial
    · simp only [lowering]; split_ifs
      · rcases y with _ | _ | _ | y | _ <;> first | trivial | skip
        dsimp only; split_ifs with h
        · trivial
        · refine ⟨?_, fun _ => trivial⟩
          rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact absurd rfl h | (simp only [Sum.elim_inl, wireMark, onBoardMark, wantMark]; apply le_of_eq; congr)
      · trivial
    · exact ⟨z, fun _ => trivial⟩
theorem net_marks : netOrder (baseMark (Q := Q) (Z := Z) (C := C) (R := R)) (fun c v => v.1 = c) = onNet Q := by
  funext x
  rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | (simp only [netOrder, onNet]; congr)
theorem orderly_alone (hA : ∀ x, Orderly onWire (A x) ∅) (x) : Orderly heardMark (alone party F₀ A x) ∅ :=
  .sample_bind fun v => .map (.serve (κ := onWire) (fun y w => ((down (f := fun m => decide (m ≠ onWire y ∧ m ≠ .other)) (by simp)).alone v y w).mono
    (by simp)) (hA _) _)
include party F₀ in
theorem orderly_board {B : Apart.Cutter (heard Q T L n) T.suite (Forgery τ)} (hB : ∀ x, Orderly heardMark (B x) ∅) (x) :
    Orderly onBoardMark (Apart.simulator 2 B x) ∅ :=
  .map (.serve (κ := heardMark) (fun y w => ((down (party := party) (F₀ := F₀) (f := fun m => decide (m ≠ heardMark y ∧ m ≠ .other))
    (by simp)).board _ _ y w).mono (by simp)) (hB _) _)
theorem orderly_lower (hA : ∀ x, Orderly onWire (A x) ∅) (x) : Orderly (Sum.elim askedMark fun _ => .other) (lower party F₀ A x) ∅ :=
  .map (.serve (κ := onBoardMark) (fun y w => ((down (party := party) (F₀ := F₀) (f := fun m => decide (m ≠ onBoardMark y ∧ m ≠ .other))
    (by simp)).lower _ y w).mono (by simp)) (orderly_board (party := party) (F₀ := F₀) (orderly_alone hA) _) _)
attribute [local irreducible] Orderly compileParts lower EngineWire.Apart.guarded in
theorem orderly (hA : ∀ x, Orderly onWire (A x) ∅) (i) : Orderly (onNet Q) (compileParts L (plainly party F₀ A) i) ∅ := by
  rw [← net_marks]
  exact orderly_compileParts L (fun x => orderly_guarded T.wider (orderly_lower hA) x) i
attribute [local irreducible] Law.Calls compileParts plainly
variable (hS : Apart.SameCalls) (hM : EngineWire.Apart.SameMoves)
include hM
theorem plainly_calls {o : Asked Q T.engine → Bool} {k} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t)))
    (h : ∀ i, (lower party F₀ A i).Calls (Sum.elim o fun _ => false) k) (i) : (plainly party F₀ A i).Calls o k := by
  unfold plainly; exact hM _ _ _ _ T.wider _ o k ho h i
theorem joins {m} (hA : ∀ x, (A x).Calls (fun y => (onWire y).isJoin) m) (i) :
    Law.Calls (fun x => (onNet Q x).isJoin) (compileParts L (plainly party F₀ A) i) m := by
  have d := down (Q := Q) (L := L) (n := n) (party := party) (F₀ := F₀) (f := Mark.isJoin) rfl
  have one {a : ℕ} : a ≤ 1 * a := (one_mul a).ge
  have low (i) : (lower party F₀ A i).Calls (Sum.elim (fun y => (askedMark y).isJoin) fun _ => false) m :=
    ((((Prog.Calls.serve (k := 1) (fun y w => (d.lower _ y w).mono one) (Prog.Calls.map (Prog.Calls.serve (k := 1) (fun y w => (d.board _ _ y w).mono one)
      (.sample_bind fun v => Prog.Calls.map (Prog.Calls.serve (k := 1) (fun y w => (d.alone v y w).mono one) (hA _) _)) _)) _).mono
        (by simp)).of_le fun y => by cases y <;> exact id)).map
  have e : (fun x => (onNet Q x).isJoin) = netMark (F := face Q Z C R) (fun y => (baseMark y).isJoin) false := by
    funext x
    rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | (simp only [onNet, netMark]; split_ifs <;> rfl)
  rw [e, ← one_mul m]
  exact calls_compileParts L (k := 1) (fun x => by cases x <;> first | exact one | exact Nat.zero_le _)
    (fun i => (plainly_calls hM (fun _ _ _ _ _ _ => rfl) low i).law) i
include hS
theorem draws : Draws := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ _ A k s h m w q d hA x => by
  have ms := plainly_calls (party := party) (F₀ := F₀) hM (fun _ _ _ _ _ _ => rfl) (lower_messages hS hA)
  refine ⟨by unfold compileParts; rfl, ?_, ?_⟩
  · refine ((serve_both (whole_compiling L x.2) (toss_wired L (fun y => by rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> exact le_rfl)
      (plainly_calls hM (fun _ _ _ _ _ _ => rfl) (lower_whole hS hA)) _) (toss_wired L (fun y => by
        rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono
      (b := w + 2 * m) (by omega)
    rcases y with _ | y; exacts [id, by cases y <;> exact id]
  · refine ((Prog.Calls.serve (coin_compiling L x.2) (toss_wired L (fun y => by
      rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono (one_mul m).le
    rcases y with y | _; exacts [by cases y <;> exact id, id]
theorem counted (hN : NetCounted) : Counted := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ _ A k s h m w q d hA => by
  let b (a : Bool) : (face Q Z C R).Q → Bool := Sum.elim (fun x => bif x.isOracle then a else !a) fun _ => false
  let o (a : Bool) : Asked Q T.engine → Bool | .inl (.base x) => b a x | _ => false
  have h1 : ∀ i, (lower party F₀ A i).Calls (Sum.elim (o true) fun _ => false) k :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ _ _ _ rounds (heard Q T L n) T.suite (alone party F₀ A) 2 k).1 Sum.isLeft false (fun _ => false) (alone_calls (fun x => by
        rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA.oracles))
  have h2 : ∀ i, (lower party F₀ A i).Calls (Sum.elim (o false) fun _ => false) (5 * s) :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ _ _ _ rounds (heard Q T L n) T.suite (alone party F₀ A) 2 s).2 fun w =>
        (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id)
  have base (a) {k} (h : ∀ i, (lower party F₀ A i).Calls (Sum.elim (o a) fun _ => false) k) (i) :
      Law.Calls (netMark (b a) false) (compileParts L (plainly party F₀ A) i) k :=
    one_mul k ▸ calls_compileParts L (k := 1) (o := o a) (fun x => by cases x <;> first | exact (one_mul _).ge | exact le_rfl)
      (fun i => (plainly_calls hM (fun _ _ _ _ _ _ => rfl) h i).law) i
  have ms (i) : Law.Calls (netMark (fun _ => false) true) (compileParts L (plainly party F₀ A) i) (2 * m) :=
    calls_compileParts L (k := 2) (fun x => by cases x <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
      (fun i => (plainly_calls hM (fun _ _ _ _ _ _ => rfl) (lower_messages hS hA) i).law) i
  have e1 {X : Type} (f : X → Bool) : (fun x => bif f x then true else false) = f := funext fun x => by cases f x <;> rfl
  have e2 {X : Type} (f : X → Bool) : (fun x => bif f x then false else true) = (!f ·) := funext fun x => by cases f x <;> rfl
  refine ⟨fun i => e1 Move.isOracle ▸ hN Q Z C R _ n _ true false k (fun i => ?_) i,
    fun i => e2 Move.isOracle ▸ hN Q Z C R _ n _ false true _ (fun i => law_or (fun x => ?_) (base false h2 i) (ms i)) i⟩
  · exact law_or (b := 0) (fun x => by rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | exact .inl | exact nofun) (base true h1 i)
      (Prog.Calls.none _ 0).law
  · rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | exact .inl | exact .inr
end MoulinBlock.Active
