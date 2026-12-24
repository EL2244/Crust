import Pingo.Game.Wire.SimInner

/-! # Pingo: under fresh draws, each handler of the mirror is the handler of the outer layer over the true game -/
noncomputable section
namespace Pingo.Game.Sim
open Classical Finset Function
open Common Common.Threshold
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Party Γ → Finset (Party Γ) → Part}

theorem guess (z : Other Γ) : Sim C key part (M.guess C key part z) (guess z) := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _
  all_goals first | exact pure _ | exact inner _ | exact bind (inner _) fun _ => pure _
theorem again (P : Other Γ → Prop) : Sim C key part (M.again C key part P) (again P) :=
  book fun _ => bind (change _) fun _ => forM _ fun z => bind (guess z) fun _ => pure _
theorem fresh {z : Ora Γ} (h : ¬ IsFips z) : Sim C key part (M.fresh C key part z) (fresh z) := by
  cases z
  case other y => exact bind (change _) fun _ => bind (guess y) fun o => elim o (mint h) fun _ => pure _
  all_goals exact mint h
theorem oracle (z : Ora Γ) : Sim C key part (M.oracle C key part z) (oracle z) := by
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y)
  case other.fips => exact fips y
  all_goals
    refine book fun _ => elim _ (bind (fresh ?_) fun _ => bind (change _) fun _ => pure _) fun _ => pure _
    rintro ⟨_, ⟨⟩⟩
theorem other (z : Other Γ) : Sim C key part (M.other C key part z) (other z) := oracle _

variable (L : Layout Γ) (j : Place Γ)
theorem opening (x m lst a) : Sim C key part (M.opening C key part L x m lst a) (Pingo.opening C L x m lst a) := by
  refine book fun _ => bind (elim _ (mint ?_) fun _ => pure _) fun tr => bind (program _ _) fun _ => bind (change _) fun _ =>
    forM _ fun b => forM _ fun k => ite (book fun s => bind (inner _) fun ω => forM _ fun p => ite (program _ _) (pure _)) (pure _)
  rintro ⟨_, ⟨⟩⟩
theorem enter (pid ct b) : Sim C key part (M.enter C key part j pid ct b) (enter j pid ct b) :=
  book fun _ => ite (bind (inner _) fun _ => bind (again _) fun _ => ite (bind (inner _) fun _ => change _) (change _))
    (ite (bind (inner _) fun _ => change _) (change _))
theorem closing (pid ct b p) : Sim C key part (M.closing C key part L pid ct b p) (closing C L pid ct b p) := by
  unfold M.closing Pingo.closing
  refine book fun s => ?_
  rcases s.source ct with _ | (_ | _ | _ | _ | _ | _ | _ | ⟨tr, _, _, cm, g⟩)
  any_goals exact pure _
  dsimp only
  rcases s.source g with _ | (_ | _ | _ | _ | _ | _ | _ | _)
  any_goals exact pure _
  exact ite (map _ (mapM _ fun k => bind (mapM _ fun a => ite (pure _) (other _)) fun _ => pure _)) (pure _)
theorem expose (pid ct b msg p) : Sim C key part (M.expose C key part L pid ct b msg p) (expose C L pid ct b msg p) :=
  book fun _ => ite (bind (closing L pid ct b p) fun _ => bind (inner _) fun _ => bind (program _ _) fun _ =>
    bind (forM _ fun _ => ite (program _ _) (pure _)) fun _ => change _) (pure _)
theorem folding (ct n l h v) : Sim C key part (M.folding C key part j ct n l h v) (folding j ct n l h v) := by
  induction n generalizing l h v with
  | zero => exact pure _
  | succ n ih =>
    refine bind (oracle (.level l h v)) fun a => bind (inner _) fun r => ?_
    cases r
    · exact map _ (ih _ _ _)
    · exact pure _
theorem vault (y z msg x) : Sim C key part (M.vault C key part L j y z msg x) (vault C L j y z msg x) := by
  cases x
  case fresh => exact bytes
  case start => exact book fun _ => ite (bind (inner _) fun _ => change _) (change _)
  case result => exact book fun _ => elim _ (pure _) fun _ => map _ (inner _)
  case kappa => exact inner _
  case score => exact inner _
  case leaf =>
    refine bind (inner _) fun _ => bind (again _) fun _ => get fun s => bind ?_ fun _ => bind (change _) fun _ => pure _
    cases s.truth.att _ _ _ _ with
    | none => exact draw _
    | some a => refine mint (z := .other (.digest _)) ?_; rintro ⟨_, ⟨⟩⟩
  case point =>
    rcases y with _ | y
    · exact pure _
    cases y
    case toss m =>
      cases z
      case rooted x _ =>
        refine note _ (book fun _ => ite (bind (inner _) fun _ => bind (again _) fun _ => ?_) ?_)
        all_goals
          refine bind (change _) fun _ => bind (inner _) ?_
          rintro ⟨v, _ | a⟩
          · exact pure _
          · exact book fun _ => ite (bind (opening L _ _ _ _) fun _ => bind (change _) fun _ => pure _) (bind (change _) fun _ => pure _)
      all_goals exact pure _
    all_goals exact pure _
  case commit =>
    refine bind (inner _) fun _ => bind (again _) fun _ => get fun s => bind (mint (z := .other (.digest _)) ?_) fun _ =>
      bind (change _) fun _ => pure _
    rintro ⟨_, ⟨⟩⟩
  case cells => exact bind (inner _) fun _ => bind (change _) fun _ => pure _
  case gate =>
    rcases y with _ | y
    · exact pure _
    cases y
    case reveal =>
      cases z
      case ready =>
        exact bind (enter j _ _ _) fun _ => dite (fun _ => bind (inner _) fun _ => bind (program _ _) fun _ => bind (change _) fun _ =>
          bind (expose L _ _ _ _ _) fun _ => pure _) fun _ => inner _
      all_goals exact pure _
    all_goals exact pure _
  case reply =>
    cases z
    case ready =>
      exact bind (enter j _ _ _) fun _ => bind (mapM _ fun _ => ite (bind (inner _) fun _ => other _) (pure _)) fun _ =>
        bind (inner _) fun _ => bind (change _) fun _ => bind (expose L _ _ _ _ _) fun _ => pure _
    all_goals exact pure _
  case prove n y =>
    exact bind (inner _) fun o => elim o (pure _) fun _ => book fun _ => bind (program _ _) fun _ =>
      bind (oracle (.first _)) fun _ => bind (inner _) fun _ => bind (folding j _ _ _ _ _) fun _ => pure _
  case answer =>
    refine book fun _ => ite (bind (inner _) fun _ => bind (again _) fun _ => ?_) ?_
    all_goals
      refine bind (change _) fun _ => ite (bind (map _ (inner _)) fun _ => ?_) (bind (pure _) fun _ => ?_)
      all_goals exact bind (mapM _ fun _ => ite (map _ (inner _)) (pure _)) fun _ => pure _

variable {p : Public Γ.X}
theorem stepping (i n x) : Sim C p.key part (M.stepping C p part i n x) (stepping C p i n x) := by
  unfold M.stepping Pingo.stepping
  refine book fun s => ?_
  dsimp only
  rcases Desk.step p i n (s.desk i) x with d | ⟨L, j, code⟩
  · exact bind (pure _) fun _ => bind (change _) fun _ => pure _
  rcases x with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _)
  all_goals
    dsimp only
    first | with_reducible refine note _ ?_ | skip
    refine bind (serve ?_ code) ?_
    · rintro (c | a)
      · exact oracle c
      · exact vault L j _ _ _ a
    · rintro ⟨o, z⟩
      cases z
      case ready => exact bind (change _) fun _ => bind (pure _) fun _ => bind (change _) fun _ => pure _
      all_goals exact bind (pure _) fun _ => bind (change _) fun _ => pure _
theorem resource (who x) : Sim C p.key part (M.resource C p part who x) (resource C who x) := by
  cases x
  case read => exact ite (inner _) (pure _)
  case start => exact pure _
  case result => exact book fun _ => elim _ (pure _) fun _ => map _ (inner _)
  case peek => exact book fun _ => ite (map _ (inner _)) (pure _)
  case pass =>
    rw [M.resource, Pingo.resource]
    convert change _ using 3
theorem move (x) : Sim C p.key part (M.move C p part x) (move C p x) := by
  cases x
  case oracle => exact oracle _
  case step => exact book fun _ => ite (map _ (stepping _ _ _)) (pure _)
  case corrupt => exact pure _
  case ideal => exact ite (map _ (resource _ _)) (pure _)
end Pingo.Game.Sim
