import MoulinUnaided.Requests.Tries.Proof.Split
import MoulinUnaided.Requests.Many.Statement
/-! # The calls of the reductions and of the game -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
open Suite
open EngineWire (Limits compileParts naming)
open EngineWire.Join
open JoinedWhole (calls_compileParts)
open Moulin.Engine (Crs Top Mid)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants taskOf
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {β : Type} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
attribute [local irreducible] Joined.names in
theorem translator_calls {c : Move (lists Q) → Bool} {d : (rest Q Z C R).Call → Bool} (h1 : ∀ x, d (.inl x) = c x)
    (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat) (x w) :
    Law.Calls c (Many.translator G Q Z C R x w) (d x).toNat := by
  have ite {β : Type} {P : Prop} {i : Decidable P} {p q : Prog (Move (lists Q)) Move.Reply β} {m} (h : Law.Calls c p m) (h' : Law.Calls c q m) :
      Law.Calls c (@ite _ P i p q) m := by split_ifs; exacts [h, h']
  rcases x with x | ⟨_ | v, _ | _⟩
  · rw [h1]
    have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (lists Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
    cases x
    exacts [this, ite this trivial, this, ite this trivial]
  · exact ite (fun _ _ => trivial) trivial
  · trivial
  · trivial
  · exact ite (ite ⟨h2 .., fun _ => trivial⟩ trivial) trivial
attribute [local irreducible] Engine.Shared.trapdoors Engine.Shared.answer Joined.names in
theorem translate_calls {c : Move (lists Q) → Bool} {c' : Move (Lists.Keys.lists G Q) → Bool} {t : Bool} (h0 : ∀ x, Law.Calls c' (Lists.Keys.toMany x) (c x).toNat)
    (h2 : ∀ sid u N, c (.ideal none (.inl (.name sid u N))) = t)
    {ν : Engine.Shared.Naming (Z.setup C R)} {B : (rest Q Z C R).face.I × Crs ν.N → EngineWire.Net (rest Q Z C R).face (Forgery τ')} {k}
    (hA : ∀ i, Law.Calls (netMark (F := (rest Q Z C R).face) (Sum.elim c fun _ => t) t) (B i) k) (i) :
    Law.Calls c' (Many.translate G (Z := Z) (C := C) (R := R) ((Engine.Shared.simulator (F := (rest Q Z C R).face) ν (rules n)).run B) i) k := by
  let d : (rest Q Z C R).Call → Bool := Sum.elim c fun _ => t
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold Many.translate Layer.run aside
  refine via_calls h0 (Law.calls_map.2 (serve_calls (c := d) (translator_calls (fun _ => rfl) fun _ _ _ _ => (congrArg Bool.toNat (h2 ..)).le)
    (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _))
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x u => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    exact JoinedReal.cnt_shared (F := (rest Q Z C R).face) (e := e) (b := d) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _
/-- A step calls the oracles 1,248 times at most and makes no move in the engine. -/
theorem heard_calls {c : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F → Bool} {a} (h1 : ∀ z, (c (.inl (.inl (.inl z)))).toNat ≤ a)
    (h2 : ∀ sid t new, c (.inl (.inr (.fetch sid t new))) = false) (h3 : ∀ sid x, c (.inl (.inr (.live sid x))) = false) (h4 : ∀ y, c (.inr y) = false)
    (i k x e m) : ((heard G Q T L n).step i k x e m).Calls c (1248 * a) := by
  let c₁ : (Oracle ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F → Bool
    | .inl (.inl z) => c (.inl (.inl (.inl z))) | .inl (.inr y) => c (.inl (.inr y)) | .inr y => c (.inr y)
  rw [heard_step]
  refine (Prog.Calls.via (o := c₁) (k := 1) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le
  refine .ite trivial (Prog.Calls.bind_le (a := 0) (b := 1248 * a) ?_ (fun _ => .ite (Prog.Calls.map ?_) trivial) (by simp))
  · cases asked x
    exacts [trivial, ⟨(congrArg Bool.toNat (h3 ..)).le, fun _ => trivial⟩]
  · refine (Prog.Calls.via (o := fun | .inl (.inl z) => c (.inl (.inl (.inl z))) | _ => false) (k := 1) (fun y => ?_)
      (calls_lists (a := a) h1 (fun _ => rfl) (fun _ => rfl) i k m.1 x)).mono (by simp)
    rcases y with (z | _ | _) | y
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial, ⟨(congrArg Bool.toNat (h2 ..)).le, fun _ => trivial⟩,
      ⟨(congrArg Bool.toNat (h4 _)).le, fun _ => trivial⟩]
theorem upward_calls {α : Type} {A : Player Q T L n κ σ X α} {o o' e m} (h : ∀ x, (up G x).Calls o' (o x).toNat)
    (hA : ∀ w, (A w).Calls (Sum.elim o e) m) (w) : (upward G A w).Calls (Sum.elim o' e) m := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) (hA w)).mono (one_mul m).le
  rcases y with y | y
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y))
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem setup_free (o : Ora (Z.setup C R) → Bool) : (heard G Q T L n).setup.Calls o 0 :=
  (EngineWire.Apart.constants_free o).bind (b := 0) fun _ => trivial
theorem last_calls {o : Ora (Z.setup C R) → Bool} {c : Oracle → Bool} {l : ℕ} (e : ∀ z, o (.inl z) = c z)
    (h : ∀ u v x y, ((protocol Q).verify u v x y).Calls c l) (a : Forgery τ') (w : Log (heard G Q T L n).onBoard) :
    (logged ((board G Q T L n).bearing.unanswered 4) a w).Calls o l :=
  Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (inner_calls e (h w.pub ..)) fun _ => trivial) fun _ => trivial
theorem upward_none {α : Type} (A : Player Q T L n κ σ X α) {o' : Move (Real (heard G Q T L n) T.suite) → Bool} (h : ∀ x, (up G x).Calls o' 0) (w) :
    (upward G A w).Calls (Sum.elim o' fun _ => false) 0 :=
  upward_calls (o := fun _ => false) h (fun w => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id) w
theorem game_asks {A : Player Q T L n κ σ X (Forgery τ')} {k s m w p d : ℕ} (hA : Bounded A k s m w p d) :
    Crossed.Asking (game ((board G Q T L n).bearing.unanswered 4) A) (k + 1248 * s + 5) (1280 * (s + m)) d := by
  have steps := upward_calls (G := G) (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ') (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ') (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) (upward G A) (o := Sum.isLeft) (b := fun _ => false)
    (a := 1248) (u := 0) (l := 5) (k := k) (m := 0) (setup_free _)
    (last_calls (c := fun _ => true) (fun _ => rfl) fun _ _ _ _ => Prog.Calls.bind (a := 1) (.call_one _) fun _ => .accepts (k := 1) (fun _ => .call_one _) ..)
    (heard_calls (a := 1) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (fun _ => rfl) (fetch_free ..)).map
      · trivial
      · trivial
      show Prog.Calls _ (ite _ _ _) _
      split_ifs with h; · trivial
      refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x u => ?_) (EngineWire.quiet_lines (e := outer) _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) (y := y) (fun x e => h (by rw [e]; rfl)) _) _)
      rcases x with x | x
      swap; · exact ⟨le_rfl, fun _ => trivial⟩
      refine inner_calls (c := fun _ => true) (fun _ => rfl) ?_
      rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
      any_goals trivial
      exacts [⟨le_rfl, fun _ => trivial⟩, .ite (fun _ => trivial) trivial, fun _ => trivial, .ite (fun _ => trivial) trivial])
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles) steps
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
  have early := read_counts (τ := τ') (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) (upward G A)
    (o := (· matches .inr (.inr _))) (b := Want.isMessage) (a := 0) (u := 1280) (l := 0) (k := 0) (setup_free _)
    (last_calls (c := fun _ => false) (fun _ => rfl) fun _ _ _ _ => .none _ 0)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _)).map
      · trivial
      · trivial
      refine .ite trivial (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x u => ?_) (EngineWire.reads_lines _ _ _ _ y _) _).mono ?_))
      · rcases x with x | x
        exacts [inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _), ⟨le_rfl, fun _ => trivial⟩]
      · rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl)
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) steps
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.messages)
  have later := read_streams (τ := τ') (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) (upward G A) (b := 2) (fun i k x c z => by
    rw [heard_step]
    exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (acts_closed i k x c z)) steps
  refine ⟨(Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp), (Prog.Calls.via (k := 1) (fun y => ?_) (early.or later)).mono
    (le_of_eq (by show _ * (_ + (2 * 2 + 1) * 256 * s) = _; ring)), fun j => (Prog.Calls.via (k := 1) (fun y => ?_)
    (read_further (τ := τ') (board G Q T L n) C _ (upward G A) (upward_calls (o := fun _ => false)
      (fun x => (Prog.Calls.none _ 0)) (hA.opens j)))).mono (one_mul d).le⟩
  all_goals rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32} {A : Player Q T L n κ σ X (Forgery τ')}
/-- A mark that spares cuts, and that a move keeps when it is lifted. -/
theorem alone_calls {o o' m} (h : ∀ x, (up G x).Calls o' (o x).toNat) (hc : ∀ p, o' (.oracle (.inr (.inl (.inl p)))) = false)
    (hA : ∀ w, (A w).Calls (Sum.elim o fun _ => false) m) (w) : (alone G party F₀ A w).Calls (Sum.elim o' fun _ => false) m := by
  refine .sample_bind fun v => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) (hA w) _).mono (one_mul m).le)
  rw [one_mul]
  rcases y with y | y | ⟨s, a, u, c⟩
  · exact ((Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y)).mono (one_mul _).le).map
  · exact (public_calls ..).map
  · refine .ite (Prog.Calls.map (.ite ⟨?_, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩ trivial)) trivial
    exact (congrArg Bool.toNat (hc _)).le
theorem lower_calls {c : Requests.Asked Q T → Bool} {d : Move (heard G Q T L n).onBoard → Bool}
    (h1 : ∀ z, (c (.inl (.base (.inl (.oracle z))))).toNat ≤ (d (.oracle (.inl z))).toNat)
    (h2 : ∀ i k x, (c (.inl (.base (.inl (.step i k x))))).toNat ≤ (d (.step i k x)).toNat)
    (h3 : ∀ e y, (c (.inl (.base (.inl (.ideal e (.inr y)))))).toNat ≤ (d (.ideal e (.inr y))).toNat)
    (h4 : ∀ e y, ¬ isBase Q T.engine y → (c y).toNat ≤ (d (.ideal e (.inl (.engine y)))).toNat) {k}
    (hB : ∀ i, (Apart.simulator (τ := τ') 2 (alone G party F₀ A) i).Calls d k) (i) :
    (lower G party F₀ A i).Calls (Sum.elim c fun _ => false) k := by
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
    {c : Requests.Asked Q T → Bool} (hb : ∀ x, c (.inl (.base x)) = false) (hc : ∀ y, (c y).toNat ≤ (a (.engine y)).toNat) (i) :
    (lower G party F₀ A i).Calls (Sum.elim c fun _ => false) k :=
  lower_calls (fun _ => by rw [hb]; rfl) (fun _ _ _ => by rw [hb]; rfl) (fun _ _ => by rw [hb]; rfl) (fun _ y _ => hc y)
    ((hS τ' _ _ _ rounds' (heard G Q T L n) T.suite (alone G party F₀ A) 2 k).1 (fun _ => false) false a (alone_calls (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA)) i
variable {k s m w p d : ℕ} (hA : Bounded A k s m w p d)
include hA
omit hS in
theorem alone_steps (x) : (alone G party F₀ A x).Calls (Sum.elim OneKey.isStep fun _ => false) s :=
  alone_calls (o := OneKey.isStep) (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
    (fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id) x
theorem lower_messages (i) : (lower G party F₀ A i).Calls
    (Sum.elim (fun y : Requests.Asked Q T => y matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) fun _ => false) m :=
  lower_wants hS hA.messages (fun _ => rfl) (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) i
theorem lower_whole (i) : (lower G party F₀ A i).Calls (Sum.elim (fun y => isWhole (.engine y)) fun _ => false) w :=
  lower_wants hS hA.whole (fun _ => rfl) (fun _ => le_rfl) i
theorem asking : Quiet (alone G party F₀ A) ∧ Apart.Budget (alone G party F₀ A) s (2 ^ 190) 2 ∧ EngineWire.Apart.Asks (lower G party F₀ A) m (w + p) :=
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
theorem reduce_calls (hM : EngineWire.Apart.SameMoves) : Calls G party F₀ A k s m w := by
  have down {o : Requests.Asked Q T → Bool} {k} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t)))
      (h : ∀ i, (lower G party F₀ A i).Calls (Sum.elim o fun _ => false) k) (i) : (plainly G party F₀ A i).Calls o k := by
    unfold plainly; exact hM _ _ _ _ T.wider _ o k ho h i
  have h1 : ∀ i, (lower G party F₀ A i).Calls (Sum.elim isOracle fun _ => false) k :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ' _ _ _ rounds' (heard G Q T L n) T.suite (alone G party F₀ A) 2 k).1 Sum.isLeft false (fun _ => false) (alone_calls (fun x => by
        rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA.oracles))
  let b : (rest Q Z C R).face.Q → Bool := Sum.elim (!Move.isOracle ·) fun _ => true
  let o : Requests.Asked Q T → Bool | .inl (.base x) => b x | _ => false
  have h2 : ∀ i, (lower G party F₀ A i).Calls (Sum.elim o fun _ => false) (5 * s) :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ' _ _ _ rounds' (heard G Q T L n) T.suite (alone G party F₀ A) 2 s).2 fun w =>
        (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id)
  have ms := down (fun _ _ _ _ _ _ => rfl) (lower_messages (party := party) (F₀ := F₀) hS hA)
  refine ⟨fun i => translate_calls (t := false) (c := Move.isOracle) (fun x => by unfold Law.Calls; cases x <;> exact ⟨le_rfl, fun _ => by unfold Law.Calls; trivial⟩) (fun _ _ _ => rfl) (fun i => one_mul k ▸ calls_compileParts L (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) (fun i => (down (fun _ _ _ _ _ _ => rfl) h1 i).law) i) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun x => by unfold Law.Calls; cases x <;> exact ⟨le_rfl, fun _ => by unfold Law.Calls; trivial⟩) (fun _ _ _ => rfl) (fun i => law_or (o₁ := netMark b false)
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
end MoulinUnaided.Requests.Tries
