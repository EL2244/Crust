import OutsideTables.ReadsOn.Statement
import OutsideTables.Proof.Ideal.Counts
import MoulinCores.ReadsOn.Proof
noncomputable section
namespace OutsideTables.ReadsOn
open Common Common.KeyOnly SeedEngine SeedEngine.Setting _root_.ReadsOn Wire Run Run.Frame Classical
open MoulinCores (Costs costs_iff)
open MoulinCores.ReadsOn (onH costs_forM)
open MoulinTables.Counted (costs_each elim_of)
attribute [local irreducible] each

section Wire
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q α β : Type} {A : Q → Type} {c : Q ⊕ Wire.Table R → ℕ}
theorem free {Z : Type} {V : Z → Type} {c : Z → ℕ} {x : Prog Z V α} {f : α → Prog Z V β} {n} (a : Costs c x 0) (b : ∀ y, Costs c (f y) n) :
    Costs c (x >>= f) n := a.bind b (Nat.zero_add n).le
theorem free_each {Z : Type} {V : Z → Type} {c : Z → ℕ} {k : ℕ} {f : Fin k → Prog Z V α} (a : ∀ i, Costs c (f i) 0) : Costs c (each k f) 0 := costs_each a
variable (hc : ∀ z, c (.inr z) = 0)
include hc
theorem looks (z : Wire.Table R) : Costs c (look z : With R Q A _) 0 := .call (hc z).le
theorem free_hand (m ν M a noise b x) : Costs c (hand C Cs m ν M a noise b x : With R Q A _) 0 := by
  have k (z) := looks (A := A) hc z
  refine free (free_each fun _ => .ite (free (.sample _ 0) fun y => ?_) trivial) fun _ => free (free_each fun _ => .ite (k _).map trivial) fun _ =>
    free (free_each fun _ => .ite ?_ trivial) fun _ => free (free_each fun _ => .ite (k _) trivial) fun _ => trivial
  · exact free (k _) fun _ => free (k _) fun _ => free (k _) fun _ =>
      .ite (free (k _) fun _ => free (k _) fun _ => free (k _) fun _ => free (k _) fun _ => trivial) trivial
  · exact .ite (free (k _) fun _ => k _) trivial
theorem free_send (j l) : Costs c (send C Cs j l : With R Q A _) 0 :=
  free (free_each fun _ => looks hc _) fun _ => free (looks hc _) fun _ => free (looks hc _) fun _ => free (looks hc _) fun _ => trivial
omit hc
/-- The calls of H beside the private oracles. -/
abbrev low : Bytes ⊕ Wire.Table R → ℕ := Sum.elim (fun _ => 1) fun _ => 0
theorem costs_booked (cap key gate x) (s : Desk R × Vault p) : Costs low (booked C Cs cap key gate x s) 34 := by
  refine Costs.map (Costs.serve (c := Sum.elim (fun _ => 1) fun _ => 0) ?_ (Ideal.costs_step (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => Nat.zero_le _) le_rfl gate x _) _)
  rintro (z | z) V
  exacts [Costs.map (.call le_rfl), .ite (.sample _ _) trivial]
theorem costs_sending (cap key x e) (s : Desk R × Vault p) : Costs low (sending C Cs cap key x e s) 34 :=
  (costs_booked ..).bind (b := 0) (fun _ => elim_of (P := (Costs low · 0)) trivial fun _ => (free_send (fun _ => rfl) ..).map) le_rfl
theorem costs_move (D cap key) (x : Move R) (hx : ∀ a b ν, x ≠ .hand a b ν) (s : Desk R × Vault p) : Costs low (move C D Cs cap key x s) 34 := by
  have k (z : Wire.Table R) := looks (A := fun _ : Bytes => Common.Out) (c := low) (fun _ => rfl) z
  obtain ⟨W, V⟩ := s
  cases x <;> simp only [Wire.move]
  case oracle => exact (k _).map.le (Nat.zero_le _)
  case key => exact (costs_booked ..).bind (b := 0) (fun _ => trivial) le_rfl
  case enrol => exact .ite (free (free (k _) fun _ => free (free_each fun _ => k _) fun _ => trivial) fun _ => (k _).map.map.le (Nat.zero_le _)) trivial
  case hand => exact absurd rfl (hx _ _ _)
  case take => exact free (elim_of (P := (Costs low · 0)) trivial fun _ => (free_each fun _ => by exact .ite trivial (k _)).map) fun _ => costs_booked ..
  case seeds => exact free (elim_of (P := (Costs low · 0)) trivial fun _ => (free_each fun _ => by exact k _).map) fun _ => costs_booked ..
  case answer => exact (costs_sending ..).map
  case «show» => exact free (elim_of (P := (Costs low · 0)) trivial fun _ => (free_each fun _ => by exact k _).map) fun _ => costs_booked ..
  case call => exact .ite (costs_sending ..) trivial
end Wire

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {Q Z β α : Type} {A : Q → Type} {B : Z → Type}
theorem costs_port (x : Prog Q A α) : Costs onH (port (F := F) x) 0 := by
  refine Costs.via (c := fun _ => 0) ?_ (.zero x 0)
  exact fun _ => Costs.call (le_refl 0)
theorem costs_wired (cap key) (x : Move F.R) (hx : ∀ a b ν, x ≠ .hand a b ν) (s : F.Home) : Costs onH (wired C C' Cs cap key x s : F.Code Q A _) 34 := by
  refine Costs.map (Costs.via ?_ (costs_move _ cap key x hx _))
  rintro (z | z) <;> exact .call le_rfl
/-- The price of a move in calls of H. -/
def price : Bytes ⊕ F.Turn C C' Z → ℕ | .inl _ => 1 | .inr (.late (.oracle _)) | .inr (.engine _) => 0 | _ => 34
theorem costs_turn (cap) (E : Ports F C C' Q A Z β B) (key υ) (x : F.Turn C C' Z) (s : F.Home) : Costs onH (turn Cs cap E key υ x s) (price (.inr x)) := by
  have k (z : Wire.Table F.R) : Costs onH (look z : F.Code Q A _) 0 := .call le_rfl
  cases x with
  | key named ring =>
    refine (costs_wired cap key _ (fun _ _ _ e => by cases e) _).bind (b := 0) (fun r => ?_) le_rfl
    dsimp only; split
    exacts [free (costs_forM (fun _ => costs_port _) _) fun _ => trivial, trivial]
  | fix => exact .ite trivial ((costs_port _).map.le (Nat.zero_le _))
  | read => trivial
  | draw => exact .ite trivial ((costs_port _).map.le (Nat.zero_le _))
  | start => exact .ite ((costs_port _).map.le (Nat.zero_le _)) trivial
  | hand a n ν =>
    refine Costs.le (a := 0) (elim_of (P := (Costs onH · 0)) trivial fun r => .ite trivial (free (costs_port _) fun out => ?_)) (Nat.zero_le _)
    exact elim_of (P := (Costs onH · 0)) trivial fun _ => .ite (free (k _) fun _ => (free_hand (fun _ => rfl) ..).map) trivial
  | join => exact .ite trivial (free (costs_port _) fun _ => (costs_wired cap key _ (fun _ _ _ e => by cases e) _).map)
  | late x =>
    have a : Costs onH (turn Cs cap E key υ (.late x) s) 34 := by
      simp only [turn]; split
      · next l => exact costs_wired cap key x (by rintro _ _ _ rfl; exact l) _
      · trivial
    cases x
    case oracle => exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
    all_goals exact a
  | engine => exact (costs_port _).map

theorem step : Step := fun p F C C' Cs X cap P h g h' m u b c => by
  have e : Frame.play Cs cap (F.mailPorts C C') P = aside (fun _ => unif Common.Out) (body Cs cap P) := by
    unfold Frame.play body
    refine congrArg _ (congrArg _ (congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))))
    congr 2
    funext x s; cases x <;> rfl
  rw [onMessages, e]
  refine ⟨rfl, within_hosted _ alone (calls_aside (costs_iff.1 fun key _ υ _ => ?_))⟩
  have a : Costs price P (h + 34 * m) := ((Costs.of_calls c.1).add ((Costs.of_calls c.2.2.2.1).times 34)).mono
    (by rintro (z | _ | _ | _ | _ | _ | _ | _ | x | z) <;> (try cases x) <;> simp [price]) le_rfl
  show Costs onH (Prog.serve _ P _ >>= _) _
  refine Costs.bind (b := 4) (Costs.serve ?_ a _) (fun r => Costs.bind (b := 0)
    (.of_calls (Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) ..)) (fun _ => trivial) le_rfl) le_rfl
  rintro (z | x) t
  exacts [Costs.map (.call le_rfl), costs_turn cap _ key υ x t]
theorem lead_of (l : UnforgeableOnEngine) : Lead := fun p F C C' Cs X cap P k h g h' m u b ε ε' a j n c =>
  let s := (step p F C C' Cs X cap P h g h' m u b c).2; let y := l p F C C' Cs X cap P k h g h' m u b ε ε' a j n c
  ⟨s.mono (add_le_add y.1 le_rfl), s.mono (add_le_add y.2 le_rfl)⟩
end OutsideTables.ReadsOn
