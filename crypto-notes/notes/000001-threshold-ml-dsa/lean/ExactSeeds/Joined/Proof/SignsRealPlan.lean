import ExactSeeds.Joined.Proof.SignsDefs
import ExactSeeds.Prep.Proof.Matching
import SeedEngine.Proof.Honest
/-! # The batch of the honest coordinator as a plan of the engine, and its ties -/
noncomputable section
namespace ExactSeeds.Joined.Proof.OnEngine
open Classical Finset Function Common Setup
open Shares (Engine)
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
/-- The profile that reads each input with the program and sources of the plan, and with its salts outside the honest targets. -/
def profile : J.E.Profile :=
  { J.X with parse := fun n => (J.X.parse n).map fun w =>
      ⟨program x.y, fun j => if (plan x ν src lead).Honest j then w.salt j else ν j, src⟩ }

variable {x ν src lead} {A : Mat} {C : Finset G.H} {k k' : ℕ}
theorem no_target (y : J.D.Order) (p : J.E.Place) : (program y).target p = none := by
  cases p <;> simp only [Program.target, program, Prep.Design.role] <;> (try split_ifs) <;> rfl
theorem no_reads (F : x.Lays C k) (s c) : (program x.y).reads s c = none := by
  refine if_neg fun ⟨_, lt, ne⟩ => ne ?_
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
  back p b e := by rw [show (plan x ν src lead).prog.bundle p = none from F.unpacked p] at e; cases e

/-- On replies of honest code all ties hold. -/
theorem gap_zero (ok : J.D.Ok) (sh : (program x.y).Shape J.X) {t a}
    (h : (plan x ν src lead).Follows t a (program x.y).span) :
    (program x.y).gap ((plan x ν src lead).hand t) ((program x.y).inView a) = 0 := by
  have view : (program x.y).inView a = a := funext fun p => if_pos (no_target _ p)
  funext ι
  obtain ⟨_, c | l, rfl⟩ := ι
  · by_cases hc : J.D.Used x.y.r c
    · rw [gap_column x.y _ _ ok.times hc]
      exact sub_eq_zero.2 (entered_honest x.y _ _ ok.times hc (fun _ => ()) fun p value e =>
        plain_true (p := plan x ν src lead) sh h (.inr (.inl ⟨_, _, e⟩)))
    · exact gap_column' x.y _ _ hc
  · by_cases hl : l < 1536 * x.y.r.gates
    · obtain ⟨d, -, hd⟩ := follows_iff.1 h
      obtain ⟨e₁, e₂⟩ := (hd (.sum l) (sh.places _).2).sum _ _ _ _ _ (role_sum x.y hl)
      have e₃ : a (.sum l) = ∑ j ∈ insert (x.y.further l) (univ.map (x.y.leader l)), d j (.sum l) :=
        e₂.trans ((sum_ite_mem univ _ _).trans (by rw [univ_inter]; rfl))
      rw [gap_gate x.y _ _ ok.times hl]
      refine sub_eq_zero.2 (eq_sub_of_add_eq ?_)
      refine Eq.trans ?_ (congrFun view (.sum l)).symm
      rw [e₃, e₁]
      refine congrArg (· + _) ?_
      simp only [Program.privately, show (plan x ν src lead).prog = program x.y from rfl, role_sum x.y hl]
      rw [← sum_fiberwise_of_maps_to (s := univ) (g := x.y.leader l) (t := insert (x.y.further l) (univ.map (x.y.leader l))) (by simp)]
      refine sum_congr rfl fun j _ => sum_congr rfl fun d hd => ?_
      rw [(mem_filter.1 hd).2]
      rfl
    · exact gap_gate' x.y _ _ hl
end ExactSeeds.Joined.Proof.OnEngine
