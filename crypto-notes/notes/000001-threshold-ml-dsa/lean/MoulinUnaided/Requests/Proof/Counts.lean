import MoulinUnaided.Requests.Proof.Board
/-! # The calls of the reduction under an active network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol' unlist)
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open EngineWire (Limits compileParts)
open EngineWire.Join
open JoinedWhole (calls_compileParts)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32} {A : Player Q T L n κ σ X (Forgery τ')}
open Moulin.Engine (Crs Top Mid crs) in
attribute [local irreducible] Engine.Shared.trapdoors Engine.Shared.answer Joined.names in
theorem translate_calls {c : Move (lists Q) → Bool} {t : Bool} (h2 : ∀ sid u N, c (.ideal none (.inl (.name sid u N))) = t)
    {ν : Engine.Shared.Naming (Z.setup C R)} {B : (rest Q Z C R).face.I × Crs ν.N → EngineWire.Net (rest Q Z C R).face (Forgery τ')} {k}
    (hA : ∀ i, Law.Calls (netMark (F := (rest Q Z C R).face) (Sum.elim c fun _ => t) t) (B i) k) (i) :
    Law.Calls c (translate Q (Z := Z) (C := C) (R := R) ((Engine.Shared.simulator (F := (rest Q Z C R).face) ν (rules n)).run B) i) k := by
  let d : (rest Q Z C R).Call → Bool := Sum.elim c fun _ => t
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (lists Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
      cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨(h2 ..).symm ▸ le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x u => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    exact JoinedReal.cnt_shared (F := (rest Q Z C R).face) (e := e) (b := d) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _
def isOracle : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine → Bool | .inl (.base (.inl (.oracle _))) => true | _ => false
abbrev Asked (Q : Caps) (T : Tools (Z.setup C R)) := EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine
omit [Fintype K₀] [Inhabited K₀] in
theorem public_calls {Q : Type} {R : Q → Type} (o : Q → Bool) (w y U) : (KeyChain.publicSide (R := R) F₀ w y U).Calls o 0 := by
  rcases y with _ | _ | ⟨j, c, x⟩
  any_goals trivial
  simp only [KeyChain.publicSide, byOrigin, Suite.lookup]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; · trivial
  simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
/-- A mark that spares cuts, and that a move keeps when it is lifted. -/
theorem alone_calls {o o' m} (h : ∀ x, (up x).Calls o' (o x).toNat) (hc : ∀ p, o' (.oracle (.inr (.inl (.inl p)))) = false)
    (hA : ∀ w, (A w).Calls (Sum.elim o fun _ => false) m) (w) : (alone party F₀ A w).Calls (Sum.elim o' fun _ => false) m := by
  refine .sample_bind fun v => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) (hA w) _).mono (one_mul m).le)
  rw [one_mul]
  rcases y with y | y | ⟨s, a, u, c⟩
  · exact ((Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y)).mono (one_mul _).le).map
  · exact (public_calls ..).map
  · refine .ite (Prog.Calls.map (.ite ⟨?_, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩ trivial)) trivial
    exact (congrArg Bool.toNat (hc _)).le
theorem lower_calls {c : Asked Q T → Bool} {d : Move (heard Q T L n).onBoard → Bool}
    (h1 : ∀ z, (c (.inl (.base (.inl (.oracle z))))).toNat ≤ (d (.oracle (.inl z))).toNat)
    (h2 : ∀ i k x, (c (.inl (.base (.inl (.step i k x))))).toNat ≤ (d (.step i k x)).toNat)
    (h3 : ∀ e y, (c (.inl (.base (.inl (.ideal e (.inr y)))))).toNat ≤ (d (.ideal e (.inr y))).toNat)
    (h4 : ∀ e y, ¬ isBase Q T.engine y → (c y).toNat ≤ (d (.ideal e (.inl (.engine y)))).toNat) {k}
    (hB : ∀ i, (Apart.simulator (τ := τ') 2 (alone party F₀ A) i).Calls d k) (i) :
    (lower party F₀ A i).Calls (Sum.elim c fun _ => false) k := by
  refine ((Prog.Calls.serve (k := 1) (fun x w => ?_) (hB _) _).mono (one_mul k).le).map
  rw [one_mul]
  rcases x with (z | (p | z) | z) | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact ⟨h1 z, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
  · trivial
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨h2 .., fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y <;> first | trivial | skip
      dsimp only; split_ifs with h
      exacts [trivial, ⟨h4 _ _ h, fun _ => trivial⟩]
    · trivial
  · exact ⟨h3 .., fun _ => trivial⟩
variable (hS : Apart.SameCalls)
include hS
/-- Moves in the engine that `a` marks reach the network as often. -/
theorem lower_wants {a : Want Q T.engine → Bool} {k}
    (hA : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ') (fun _ => false) false a) fun _ => false) k)
    {c : Asked Q T → Bool} (hb : ∀ x, c (.inl (.base x)) = false) (hc : ∀ y, (c y).toNat ≤ (a (.engine y)).toNat) (i) :
    (lower party F₀ A i).Calls (Sum.elim c fun _ => false) k :=
  lower_calls (fun _ => by rw [hb]; rfl) (fun _ _ _ => by rw [hb]; rfl) (fun _ _ => by rw [hb]; rfl) (fun _ y _ => hc y)
    ((hS τ' _ _ _ rounds' (heard Q T L n) T.suite (alone party F₀ A) 2 k).1 (fun _ => false) false a (alone_calls (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA)) i
variable {k s m w p d : ℕ} (hA : Bounded A k s m w p d)
include hA
omit hS in
theorem alone_steps (x) : (alone party F₀ A x).Calls (Sum.elim OneKey.isStep fun _ => false) s :=
  alone_calls (o := OneKey.isStep) (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
    (fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id) x
theorem lower_messages (i) : (lower party F₀ A i).Calls
    (Sum.elim (fun y : Asked Q T => y matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) fun _ => false) m :=
  lower_wants hS hA.messages (fun _ => rfl) (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) i
theorem lower_whole (i) : (lower party F₀ A i).Calls (Sum.elim (fun y => isWhole (.engine y)) fun _ => false) w :=
  lower_wants hS hA.whole (fun _ => rfl) (fun _ => le_rfl) i
omit hA
theorem asking : Asking := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ _ A k s m w p d hA =>
  ⟨alone_calls (o := fun _ => false) (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
      (fun _ => rfl) fun x => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id,
    ⟨fun w => (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id, fun x => (alone_calls (o := (· matches .ideal _ (.inr (.G ..)))) (o' := (· matches .ideal _ (.inr (.G ..))))
        (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
        (fun w => (hA.hashes w).of_le fun y => by rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id) x).of_le fun y => by
          rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id,
      fun i k x c z => by
        rw [heard_step]
        exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
          (acts_closed i k x c z)⟩,
    fun i => (lower_messages hS hA i).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
    fun i => ((lower_whole hS hA i).or (lower_wants hS (c := fun y => isSmall (.engine y)) hA.parts (fun _ => rfl) (fun _ => le_rfl) i)).of_le
      fun y => by rcases y with ((_ | _ | _ | _ | _ | (_ | _ | _) | _) | _) | _ <;> exact id, hA.caps.2⟩
attribute [local irreducible] Law.Calls compileParts plainly in
theorem counted (hM : EngineWire.Apart.SameMoves) : Counted := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ _ A k s m w p d hA => by
  have down {o : Asked Q T → Bool} {k} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t)))
      (h : ∀ i, (lower party F₀ A i).Calls (Sum.elim o fun _ => false) k) (i) : (plainly party F₀ A i).Calls o k := by
    unfold plainly; exact hM _ _ _ _ T.wider _ o k ho h i
  have h1 : ∀ i, (lower party F₀ A i).Calls (Sum.elim isOracle fun _ => false) k :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ' _ _ _ rounds' (heard Q T L n) T.suite (alone party F₀ A) 2 k).1 Sum.isLeft false (fun _ => false) (alone_calls (fun x => by
        rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA.oracles))
  let b : (rest Q Z C R).face.Q → Bool := Sum.elim (!Move.isOracle ·) fun _ => true
  let o : Asked Q T → Bool | .inl (.base x) => b x | _ => false
  have h2 : ∀ i, (lower party F₀ A i).Calls (Sum.elim o fun _ => false) (5 * s) :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ' _ _ _ rounds' (heard Q T L n) T.suite (alone party F₀ A) 2 s).2 fun w =>
        (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id)
  have ms := down (fun _ _ _ _ _ _ => rfl) (lower_messages (party := party) (F₀ := F₀) hS hA)
  refine ⟨fun i => translate_calls (t := false) (fun _ _ _ => rfl) (fun i => one_mul k ▸ calls_compileParts L (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) (fun i => (down (fun _ _ _ _ _ _ => rfl) h1 i).law) i) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => law_or (o₁ := netMark b false)
      (o₂ := netMark (fun _ => false) true) (fun x => by cases x <;> first | exact .inl | exact .inr) ?_ ?_) i, fun x => ⟨by unfold compileParts; rfl, ?_, ?_⟩⟩
  · exact one_mul (5 * s) ▸ calls_compileParts L (k := 1) (o := o) (fun x => by cases x <;> first | exact (one_mul _).ge | exact le_rfl)
      (fun i => (down (fun _ _ _ _ _ _ => rfl) h2 i).law) i
  · exact calls_compileParts L (k := 2) (fun x => by cases x <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
      (fun i => (ms i).law) i
  · refine ((serve_both (whole_compiling L x.2) (toss_wired L (fun y => by rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> exact le_rfl)
      (down (fun _ _ _ _ _ _ => rfl) (lower_whole hS hA)) _) (toss_wired L (fun y => by
        rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono
      (b := w + 2 * m) (by omega)
    rcases y with _ | y; exacts [id, by cases y <;> exact id]
  · refine ((Prog.Calls.serve (coin_compiling L x.2) (toss_wired L (fun y => by
      rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono (one_mul m).le
    rcases y with y | _; exacts [by cases y <;> exact id, id]
end MoulinUnaided.Requests
