import MoulinUnaided.Requests.Proof.Board
/-! # The calls of the game under an active network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol' unlist)
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
theorem calls_lists {c : (Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V F → Bool} {a} (h1 : ∀ z, (c (.inl (.inl z))).toNat ≤ a)
    (h2 : ∀ y, c (.inl (.inr y)) = false) (h3 : ∀ y, c (.inr y) = false) (i n) (s : State) (x) : (Lists.step i n s x).Calls c (1248 * a) := by
  let c₁ : (Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool | .inl (.inl z) => c (.inl (.inl z)) | _ => false
  have one (m : Machine) (k y) : (m.step i k y).Calls c₁ (39 * a) :=
    (Machine.calls_step (a := a) (b := 0) h1 (fun _ => le_rfl) (fun _ => le_rfl) i k m y).mono (by simp)
  have as (y) : (Lists.aside i n s y).Calls c (1248 * a) := by
    refine .map ((Prog.Calls.via (k := 1) (o := c₁) (fun y => ?_) (one ..)).mono (by omega))
    rcases y with (_ | _) | _ | _ | _ | _ | _
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ⟨by rw [h2]; rfl, fun _ => trivial⟩, ⟨by rw [h3]; rfl, fun _ => trivial⟩, ⟨by rw [h3]; rfl, fun _ => trivial⟩,
      ⟨by rw [h3]; rfl, fun _ => trivial⟩, ⟨by rw [h3]; rfl, fun _ => trivial⟩, ⟨by rw [h3]; rfl, fun _ => trivial⟩]
  have tu (y : Slot → Command τ ⊕ In) (l : List Slot) (m : Machine) : (Lists.turns (fun b m => Lists.caught (m.step i (Lists.run n b) (y b))) l m).Calls
      (fun z => c (.inl (.inl z))) (l.length * (39 * a)) := by
    induction l generalizing m with
    | nil => trivial
    | cons b l ih =>
      rw [Lists.turns]
      refine Prog.Calls.bind_le (a := 39 * a) (b := l.length * (39 * a)) (.map ((Prog.Calls.serve (k := 1) (fun y u => ?_) (one ..) _).mono (one_mul _).le))
        (fun r => Prog.Calls.bind_le (b := 0) (ih r.2) (fun _ => trivial) le_rfl) (by rw [List.length_cons]; exact le_of_eq (by ring))
      rcases y with (_ | _ | _) | _
      exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial, trivial, trivial]
  have ro (o y l) : (Lists.round i n s o y l).Calls c (1248 * a) := by
    have le : o.list.length ≤ 32 := by simpa using o.once.length_le_card
    refine Prog.Calls.bind_le (b := 0) (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (tu y o.list s.1)) (fun r => ?_)
      (by nlinarith)
    dsimp only
    split
    · trivial
    · cases Lists.follows r.1
      exacts [⟨by rw [h3]; rfl, fun _ => trivial⟩, ⟨by rw [h3]; rfl, fun _ => ⟨by rw [h3, h3]; rfl, fun _ => trivial⟩⟩]
  unfold Lists.step
  split
  · split_ifs; exacts [ro .., trivial]
  · rename_i c _; cases Lists.plain c; exacts [trivial, as _]
  · exact as _
  · cases s.2 n; exacts [trivial, ro ..]
/-- A step calls the oracles 1,248 times at most and makes no move in the engine. -/
theorem heard_calls {c : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F → Bool} {a} (h1 : ∀ z, (c (.inl (.inl (.inl z)))).toNat ≤ a)
    (h2 : ∀ sid t new, c (.inl (.inr (.fetch sid t new))) = false) (h3 : ∀ sid x, c (.inl (.inr (.live sid x))) = false) (h4 : ∀ y, c (.inr y) = false)
    (i k x e m) : ((heard Q T L n).step i k x e m).Calls c (1248 * a) := by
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
theorem upward_calls {α : Type} {A : Player Q T L n κ σ X α} {o o' e m} (h : ∀ x, (up x).Calls o' (o x).toNat)
    (hA : ∀ w, (A w).Calls (Sum.elim o e) m) (w) : (upward A w).Calls (Sum.elim o' e) m := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) (hA w)).mono (one_mul m).le
  rcases y with y | y
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y))
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem setup_free (o : Ora (Z.setup C R) → Bool) : (heard Q T L n).setup.Calls o 0 :=
  (EngineWire.Apart.constants_free o).bind (b := 0) fun _ => trivial
theorem last_calls {o : Ora (Z.setup C R) → Bool} {c : Oracle → Bool} {l : ℕ} (e : ∀ z, o (.inl z) = c z)
    (h : ∀ u v x y, ((protocol Q).verify u v x y).Calls c l) (a : Forgery τ') (w : Log (heard Q T L n).onBoard) :
    (logged ((board Q T L n).bearing.unanswered 4) a w).Calls o l :=
  Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (inner_calls e (h w.pub ..)) fun _ => trivial) fun _ => trivial
theorem upward_none {α : Type} (A : Player Q T L n κ σ X α) {o' : Move (Real (heard Q T L n) T.suite) → Bool} (h : ∀ x, (up x).Calls o' 0) (w) :
    (upward A w).Calls (Sum.elim o' fun _ => false) 0 :=
  upward_calls (o := fun _ => false) h (fun w => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id) w
theorem game_asks {A : Player Q T L n κ σ X (Forgery τ')} {k s m w p d : ℕ} (hA : Bounded A k s m w p d) :
    Crossed.Asking (game ((board Q T L n).bearing.unanswered 4) A) (k + 1248 * s + 5) (1280 * (s + m)) d := by
  have steps := upward_calls (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ') (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ') (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (o := Sum.isLeft) (b := fun _ => false)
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
  have early := read_counts (τ := τ') (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A)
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
  have later := read_streams (τ := τ') (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (b := 2) (fun i k x c z => by
    rw [heard_step]
    exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (acts_closed i k x c z)) steps
  refine ⟨(Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp), (Prog.Calls.via (k := 1) (fun y => ?_) (early.or later)).mono
    (le_of_eq (by show _ * (_ + (2 * 2 + 1) * 256 * s) = _; ring)), fun j => (Prog.Calls.via (k := 1) (fun y => ?_)
    (read_further (τ := τ') (board Q T L n) C _ (upward A) (upward_calls (o := fun _ => false)
      (fun x => (Prog.Calls.none _ 0)) (hA.opens j)))).mono (one_mul d).le⟩
  all_goals rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
theorem solvers (hK : Crossed.Solvers) : Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d hA =>
  have c := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) _ _ _ (game_asks hA)
  ⟨c, (c.clash _).map⟩
end MoulinUnaided.Requests
