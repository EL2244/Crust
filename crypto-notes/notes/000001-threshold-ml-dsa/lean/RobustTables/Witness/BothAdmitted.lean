import RobustTables.Witness.BothMet
import RobustTables.Witness.BothRecords
import RobustTables.Witness.BothAccount

/-! # Accounts beside the run: the caps admit each honest statement -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTables.Both (Fns Hid statedOf)
open RobustTables.Rowing (Roomy)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

variable (J C) in
/-- The caps admit the account on each record at each end of each adversary from the first state, whatever answers its calls, and the four statements on values of the game below. -/
def AdmitsAll (U : Sets p.Party p.f) : Prop :=
  (∀ w t N key (α : Type) (A : J.Player C α), Leaves (fun y => ∀ j b r, y.2.2.1 j b = some r → Admitted C (onRun b j r))
    (A.serve (host U w t N key) (Both.first J C, fun _ _ => none, {}))) ∧
  ∀ a F j c, Admitted C (wider (J := J) (Sworn.statementOf J.Y a F j c))
theorem admitsAll {U : Sets p.Party p.f} {ε : ℝ} (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Roomy J) : AdmitsAll J C U :=
  ⟨fun w t N key _ A => records_admitted U w t N key ok room A, fun a F j c => Rowing.widerAdmitted p X J C U.1 ε a F j c fine ok⟩

/-- **The premises of the joined game are met, and its caps refuse no honest statement,** among 4 holders beside 1 and among 25 beside 8, for each scheme, each length of digests and
each set of at most `f` corrupt holders. -/
theorem both_premises_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧
      ∀ (Γ : Scheme) (n : ℕ) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Joint), JointFits J C U Γ n ∧ AdmitsAll J C U := fun x hx =>
  let ⟨p, d, X, i, k, e, h, all⟩ := joint_met x hx
  ⟨p, d, X, i, k, e, h, fun Γ n C hC => let ⟨U, J, fits⟩ := all Γ n C hC; ⟨U, J, fits, admitsAll fits.fine fits.ok fits.roomy⟩⟩
/-- **With caps that have room, each account of an honest party is given and answered.** Let any adversary run from the first state, under fixed oracles, streams and keys. At its end
let the known streams be named, and let the honest party `j` have sent the values of the matter `c`, a claim or the record of a run, and given no account on it. Then on request `j` sends a
message with a signature, and each honest holder sends values on the summary. It needs coins that meet no node, and a signer whose signatures pass. -/
theorem each_account_given {U : Sets p.Party p.f} {ε : ℝ} (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Roomy J) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C)
    (t : J.Streams C) (b : Keys J.Y) {α : Type} (A : J.Player C α) {j l : p.Party} (hj : j ∉ C) (hl : l ∉ C) (c : J.Matter) (S : J.Statement) :
    ∀ y ∈ (run U w Q key g t A (State.first J C) b).support, let s := y.1.2.1; let K := y.1.2.2.1; let O := y.1.2.2.2
      O.fixed ≠ none → s.1.2.1.known ≠ none → O.proved j c = none → statedOf (routes g).low s K j c = some S → Far g S → Signs y.2.1 j →
        ∀ z ∈ (run U w Q key g t (account S j l c) (s, K, O) y.2.1).support, Served z.1.1 := fun y hy fix known new claim => by
  refine both_account_given fine ok w Q key g t b A hj hl c S y hy fix known new claim ?_
  obtain ⟨runs, told⟩ := admitsAll fine ok room
  have := lawWith_leaves (runs w.1 w.2 Q key α A) _ y (run_eq (U := U) (w := w) (Q := Q) (key := key) (g := g) (t := t) (b := b) A _ ▸ hy)
  rcases c with c | c <;> simp only [statedOf] at claim <;> split_ifs at claim with h <;> cases claim
  exacts [told .., this _ _ _ h]

end RobustTables.Witness
