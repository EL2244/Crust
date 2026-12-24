import SeedEngine.Specified.Proof.WorkReads
import SeedEngine.Witness.GameSmall
/-! # Control: the simulator does read streams

In the small setting of four holders a program has an output whose value the corrupt holder knows. At a test of Verdict that passes, the
simulator computes this value from the seeds under the name of the run. So the count of `TableReads` cannot be zero. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Reads
open Common Finset Function Classical Setting
open SeedEngine.Witness.Small
open SeedEngine.Keyed.Proof (entries Ends.map' Ends.via Ends.seq Ends.pure Ends.and)

section General
variable {Q L α : Type} {R : Q → Type} {V : L → Type}

/-- A program that asks for no entry does not depend on the table. -/
theorem same_of_zero {p : ((l : L) → V l) → Prog Q R α} (h : Reads 0 p) (t t' : (l : L) → V l) : p t = p t' := by
  obtain ⟨a, c, e⟩ := h
  rw [e, e]
  clear e
  induction a with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (c b))
  | ask x k ih =>
    cases x with
    | inl x => exact congrArg (Prog.ask x) (funext fun r => ih r (c.2 r))
    | inr l => exact absurd c.1 (show ¬ 1 ≤ 0 by decide)

/-- If each call has an answer, a program has a result. -/
theorem leaf (g : (x : Q) → R x) {P : α → Prop} {p : Prog Q R α} (h : Common.Leaves P p) : ∃ a, P a := by
  induction p with
  | ret a => exact ⟨a, h⟩
  | draw q k ih => exact ih _ (h q.support_nonempty.some)
  | ask x k ih => exact ih _ (h (g x))
end General

/-- A value from the seeds of the sets without holder 0, which this holder knows. -/
def own : G.Wire res := wire (fun U t => if 0 ∈ U.1 then 0 else t) false 0

/-- The program with this value as its outputs. -/
abbrev program : G.Program := prog {0, 1, 2} Role.idle.get none fun _ => some ⟨own, none, {0}⟩

/-- Each name has this program. -/
abbrev rules : G.Profile := profile fun _ => program

theorem rules_ok : rules.Ok matching := profile_ok fun _ => good_plain (ρ := .idle) nofun (Subset.refl _) _ fun o u e => by
  obtain rfl := Option.some.inj e
  refine ⟨⟨by simp [own, wire], fun _ l => l.elim⟩, fun j hj => ⟨fun U t x e m => ?_, by simp [own, wire]⟩⟩
  obtain rfl := mem_singleton.1 hj
  exact if_pos m

/-- The view after the one round. -/
def view : G.View := ⟨default, [(⟨0, 0, 0, 0⟩, default)]⟩

/-- The track of the name, with this view as the main view. -/
def track : G.Track := ⟨0, fun _ _ => none, fun _ => none, view, False, 1, 0, fun _ => none, none⟩

/-- A state in which the runs hold this view and all messages of Verdict are sent. -/
def state : G.Sim :=
  ⟨none, fun _ _ => .live ⟨⟨program, fun _ => default, fun _ _ => (default, false)⟩, view, 0, fun _ => none⟩, fun _ => some track,
    fun _ _ _ => none, fun _ _ => some 0, fun _ _ _ => (0, none)⟩

/-- The set of holder 1. -/
def one : G.Sets := ⟨{1}, rfl⟩

/-- The stream of its seed under the name of the run is `a`, and all other entries are zero. -/
def table (a : Z) : G.Table := { zero with src := fun n U => if n = default ∧ U = one then a else 0 }

/-- A step of the simulator on a table, as in `TableReads`. -/
def step {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim)
    (t : (y : G.Program × G.Use) → Use.Ans G y.2) : Prog G.Both (Both.Ans G) (Call.Ans G c × G.Sim) :=
  (fun r => (r.1, { r.2 with known := none })) <$> front X M c { s with known := some fun P => Answers.table fun u => t (P, u) }

theorem sound (t : G.Table) (sums : G.Replies) : track.Sound (matching program) program t view sums := by
  refine ⟨id, fun y h => absurd ?_ h.1, fun c l => ?_, fun h => absurd h not_linked⟩
  · cases y with
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | level c i m => exact i.elim0
    | bundle b => exact b.elim
    | _ => simp [Program.when, Program.Linked, Program.Folds]
  · cases l with
    | claim n => exact n.elim
    | layer j i => exact i.elim0
    | place p => exact if_neg (by simp [Program.Checked, Program.Opens])
    | coin b => rcases c with _ | _ | r; exacts [if_neg not_linked, rfl, r.elim]
    | leaves j =>
      simp only [Track.rowValue, Option.map_some, Option.getD_some, row_eq]
      rcases c with _ | _ | r <;> simp [Row.value]

theorem shows (a : Z) : Common.Leaves (fun r => (r.2.made view.now () false).2 = some a)
    (step rules matching (.verdict 1 1 0) state fun y => entries (table a) y.2) := by
  refine Ends.map' (P := fun r => (r.2.made view.now () false).2 = some a) (Ends.via ?_ _) fun _ h => h
  refine Ends.seq _ fun las => ?_
  dsimp only
  split_ifs with h
  · refine Ends.seq _ fun _ => Ends.pure ?_
    have ex : ∃ l ∈ G.plus.1, l ∈ ({0} : Finset (Fin 4)) := ⟨0, mem_singleton_self _, mem_singleton_self _⟩
    simp only [update_self, Option.bind_some, dif_pos ex, own]
    rw [wire_none (ρ := .idle), sum_eq_single one]
    · simp [Program.mine, Track.world, Sim.table, Answers.table, entries, table, view, one]
    · intro U _ hU
      simp [Program.mine, Track.world, Sim.table, Answers.table, entries, table, hU]
    · simp
  · refine absurd ⟨(last_eq (ρ := .idle)).symm, nofun, fun _ _ => rfl, sound _ _, fun c hc => ?_⟩ h
    obtain rfl := mem_singleton.1 hc
    simp [Program.offsetTo, blinded_zero (ρ := .idle) nofun, Sim.toward, state, Sim.table, Answers.table, entries, table, zero, signed]

/-- **A step reads a seed under the name of its run.** The setting and the profile meet the premises of the theorem. Two tables differ at one
label only, a seed under the name in the view of the run, and a test of Verdict is another program on each. -/
theorem reads_seed : G.Ok ∧ rules.Ok matching ∧ ∃ t t' : (y : G.Program × G.Use) → Use.Ans G y.2,
    (∀ y, y.2 ≠ .seed view.rid one → t y = t' y) ∧
    step rules matching (.verdict 1 1 0) state t ≠ step rules matching (.verdict 1 1 0) state t' := by
  refine ⟨ok, rules_ok, fun y => entries (table 0) y.2, fun y => entries (table 1) y.2, fun y hy => ?_, fun e => ?_⟩
  · rcases y with ⟨P, ⟨n, U⟩ | _ | _ | _ | _⟩ <;> try rfl
    have ne : ¬ (n = default ∧ U = one) := fun c => hy (by rw [c.1, c.2]; rfl)
    simp only [entries, table, if_neg ne]
  · let g : (x : G.Both) → Both.Ans G x
      | .inl (.store ..) | .inl (.give ..) | .inr (.fix _) | .inr (.go ..) | .inr (.name ..) | .inr (.judge ..) => ()
      | .inl (.draw _) | .inl (.start ..) | .inl (.result ..) | .inl (.peek ..) | .inr (.spoil _) => none
      | .inr (.hash z) => (Hash.law G z).support_nonempty.some
      | .inr .points | .inr (.show ..) | .inr (.enter ..) => 0
    obtain ⟨r, a, b⟩ := leaf g (Ends.and (e ▸ shows 0) (shows 1))
    exact zero_ne_one (Option.some.inj (a.symm.trans b))

/-- **The count of `TableReads` is not zero.** -/
theorem not_zero : ¬ ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim),
    Reads (V := fun y : G.Program × G.Use => Use.Ans G y.2) 0 fun t =>
      (fun r => (r.1, { r.2 with known := none })) <$> front X M c { s with known := some fun P => Answers.table fun u => t (P, u) } :=
  fun h =>
    let ⟨_, _, t, t', _, ne⟩ := reads_seed
    ne (same_of_zero (h G rules matching (.verdict 1 1 0) state) t t')

end SeedEngine.Specified.Witness.Reads
