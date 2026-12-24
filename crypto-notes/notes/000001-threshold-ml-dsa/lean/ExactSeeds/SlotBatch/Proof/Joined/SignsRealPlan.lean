import ExactSeeds.SlotBatch.Proof.Joined.SignsDefs
import ExactSeeds.SlotBatch.Proof.Prep.Passes
import SeedEngine.Proof.Honest
/-! # The batch of the honest coordinator as a plan of the engine, and its ties -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.OnEngine
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Program Plan)
open SeedEngine.Proof.Honest (follows_iff plain_true)
open Prep.Design (program)
open Prep.Proof.Rules

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (x : J.Session) (ν : J.E.H → J.E.Dg)
  (src : (s : J.E.S) → J.E.Car s → J.E.Dg × J.E.Out s) (lead : J.E.H)
/-- The plan for the salts `ν` and the sources `src`. The reply at a sum place is the sum of the messages. -/
def plan : J.E.Plan where
  prog := program x.y
  known := x.table
  lasting := fun _ _ => none
  priv := fun _ => ()
  salt := ν
  name := x.name
  source := src
  first := fun _ _ => ()
  entry := fun _ _ _ => ()
  rule := fun _ _ m => ∑ j, m j
  write := x.write
  lead := lead
  back := x.back
/-- The profile that reads each input with the program and sources of the plan, and with its salts outside the honest targets. -/
def profile : J.E.Profile :=
  { J.X with parse := fun n => (J.X.parse n).map fun w =>
      ⟨program x.y, fun j => if (plan x ν src lead).Honest j then w.salt j else ν j, src⟩ }

variable {x ν src lead} {A : Mat} {C : Finset G.H} {k k' : ℕ}
theorem no_target (y : J.D.Order) (p : J.E.Place) : (program y).target p = none := Prep.Proof.no_target y p
theorem no_reads (F : x.Lays C k) (s c) : (program x.y).reads s c = none := by
  refine Option.map_eq_none_iff.2 (if_neg fun ⟨_, lt, ne⟩ => ne ?_)
  rw [F.attempts.1] at lt ⊢
  have lt' : c.1.val < k := by simpa using lt
  rw [List.getD_eq_getElem _ _ lt]
  simp
/-- The facts on the program of the session. -/
theorem parsed (f : J.Fits A C k') {C' : Finset G.H} (F : x.Lays C' k) (ν) : ∃ salt src, J.X.parse (x.name ν) = some ⟨program x.y, salt, src⟩ ∧
    (∀ j ∈ (program x.y).targets, salt j = ν j) ∧ J.π.get (program x.y) = some x.y ∧
    J.online (x.name ν) = (if Γ.fixed then some x.O else none) ∧ (program x.y).Shape J.X ∧ (program x.y).Separates ∧
    (program x.y).targets = (program x.y).preparers := by
  obtain ⟨⟨P, salt, src⟩, e, same, get, onl⟩ := F.parse ν
  obtain rfl : program x.y = P := (J.π.ok _ _ get).2
  obtain ⟨-, -, sh, sep, -, t⟩ := f.programs _ _ e
  exact ⟨salt, src, e, same, get, onl, sh, sep, t⟩
theorem shape' (sh : (program x.y).Shape J.X) : (program x.y).Shape (profile x ν src lead) := { sh with }
theorem fits (f : J.Fits A C k') {C' : Finset G.H} (F : x.Lays C' k) : (plan x ν src lead).Fits (profile x ν src lead) where
  parse ν' off := by
    obtain ⟨salt, src', e, same, -⟩ := parsed f F ν'
    show (J.X.parse (x.name ν')).map _ = _
    rw [e, Option.map_some]
    refine congrArg (fun s => some (⟨program x.y, s, src⟩ : J.E.Request)) (funext fun j => ?_)
    split_ifs with c
    exacts [same j c.1, (off j c).symm]
  fresh := no_reads F
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m one last w := F.read r m one last w.1
  back := F.back

/-- On replies of honest code all ties hold. -/
theorem gap_zero (ok : J.D.Ok) (sh : (program x.y).Shape J.X) {t a}
    (h : (plan x ν src lead).Follows t a (program x.y).span) :
    (program x.y).gap ((plan x ν src lead).hand t) ((program x.y).inView a) = 0 :=
  Prep.Proof.gap_zero (p := plan x ν src lead) ok sh h
end ExactSeeds.SlotBatch.Joined.Proof.OnEngine
