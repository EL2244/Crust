import RimeCapped.Levers.Proof.Any.End.Games
import RimeCapped.Proof.End.Steps
/-! # Any T of N: the answers of the late box -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {S : Source G} (A : Mat) (b : Box.State S)

/-- The test of a draw. -/
def Fits (i : Party G) (ℓ : ℕ) (arm : Option (Box.Arm G)) : Prop :=
  (b.books i).MayDraw ℓ ∧ ∀ x ∈ arm, Peak G.ρ.P x.c ∧ Injective (fun l => (x.members (i, (b.books i).att) l).1) ∧
    x.h < min G.ρ.T (holders G) ∧ ∀ l, ∃ u ∈ b.entries (x.mates l), u.lead = none ∧ u.refined = none
/-- An armed attempt before its response. -/
def unused (x : Box.Arm G) : Box.Armed G := ⟨x, 0, none, none⟩
def drawnBox (i : Party G) (ℓ : ℕ) (arm : Option (Box.Arm G)) (k : G.ρ.Index) : Box.State S := { b with
  books := update b.books i ((b.books i).drawn 1)
  entries := fun m => (update b.entries (i, (b.books i).att) (some ⟨ℓ, k, none, none, false⟩) m).map fun u =>
    if ∃ x ∈ arm, ∃ l, x.members (i, (b.books i).att) l = m then { u with lead := some (i, (b.books i).att) } else u
  armed := update b.armed (i, (b.books i).att) (arm.map unused) }
theorem box_draw (i : Party G) (ℓ : ℕ) (arm : Option (Box.Arm G)) : Box.answer false S A (.draw i ℓ arm) b =
    if Fits b i ℓ arm then (unif G.ρ.Index).map fun k => (some (some k), drawnBox b i ℓ arm k) else .pure (none, b) := by
  rw [Box.answer]
  refine if_congr Iff.rfl (ext_mean fun φ => ?_) rfl
  simp only [RimeCapped.End.filter_false, Option.elim_none, mean_map', mean_map]
  cases arm <;> rfl

def refinedBox (n : Name G) (e : Box.Entry G) (r : Option (G.ρ.Places × Vec 6 ℤ)) : Box.State S :=
  { b with entries := update b.entries n (some { e with refined := some r }) }
theorem box_refine (h : ∀ m x, b.armed m = some x → x.plan = none) (n : Name G) (I : G.ρ.Places) :
    Box.answer false S A (.refine n I) b = ((b.entries n).filter (·.refined = none)).elim (.pure (none, b)) fun e =>
      (idealFiner e.k I).map fun r => (r, refinedBox b n e (r.map (I, ·))) := by
  rw [Box.answer]
  congr 1; funext e
  have p : (e.lead.bind b.armed).bind (·.plan) = none := Option.bind_eq_none_iff.2 fun x hx => by
    obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.1 hx; exact h m x hm
  refine ext_mean fun φ => ?_
  simp only [Bool.false_eq_true, false_and, decide_false, RimeCapped.End.filter_false, Option.elim_none, mean_bind', mean_pure', p, Option.filter_none,
    mean_map]
  rfl

/-- The entry and the set of a response that passes its tests. -/
def ready (n : Name G) (c : Challenge) : Option (Box.Entry G × G.ρ.Places) :=
  ((b.entries n).filter fun u => ¬ u.responded ∧ (b.books n.1).MayAnswer u.slot ∧ Peak G.ρ.P c).bind fun u => u.refined.join.map fun x => (u, x.1)
/-- The summed response, which is drawn when the armed attempt responds on its arm. -/
def summed (n : Name G) (u : Box.Entry G) (I : G.ρ.Places) (c : Challenge) : PMF (Option (Box.Armed G × Pair)) :=
  (((b.armed n).filter (·.arm.c = c)).bind fun x => (b.kept n x.arm I).map (x, ·)).elim (pure none) fun (x, r) => (fun z => some (x, z)) <$>
    onCoset (ρ := G.ρ.summed (x.arm.h + 1)) (S.e / (x.arm.h + 1)) A (b.centre n u.slot x.arm) I
      (x.arm.t + ∑ l, point (b.index (x.arm.members n l)) + modq r)
def answeredBox (n : Name G) (u : Box.Entry G) (I : G.ρ.Places) (c : Challenge) (z : Option (Box.Armed G × Pair)) : Box.State S := { b with
  books := update b.books n.1 ((b.books n.1).answered u.slot I c), entries := update b.entries n (some { u with responded := true })
  armed := z.elim b.armed fun (x, z) => update b.armed n (some { x with response := some z })
  src := z.elim (S.closed (n.1, u.slot) b.src) fun (x, z) => S.answered (n.1, u.slot) (x.arm.h + 1) I c x.arm.shift z b.src }
/-- What a response shows. -/
def shows (u : Box.Entry G) : Option Pair := u.lead.bind fun m => (b.armed m).bind fun x =>
  x.response.filter fun _ => ∀ l, ∃ v ∈ b.entries (x.arm.members m l), v.responded
theorem box_respond (n : Name G) (c : Challenge) : Box.answer false S A (.respond n c) b = (ready b n c).elim (.pure (none, b)) fun x =>
    (summed A b n x.1 x.2 c).map fun z => (some (shows (answeredBox b n x.1 x.2 c z) x.1), answeredBox b n x.1 x.2 c z) := by
  rw [Box.answer, ready]
  cases (b.entries n).filter _ with
  | none => rfl
  | some u =>
    simp only [Option.elim_some, Option.bind_some]
    cases u.refined.join with
    | none => rfl
    | some x => rfl
theorem mem_summed {n u I c z} (h : z ∈ (summed A b n u I c).support) : ∀ x ∈ z, b.armed n = some x.1 := by
  unfold summed at h
  cases e : ((b.armed n).filter (·.arm.c = c)).bind fun x => (b.kept n x.arm I).map (x, ·) <;> rw [e] at h
  · rw [(PMF.mem_support_pure_iff _ _).1 h]; nofun
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rintro _ ⟨⟩; exact (Option.filter_eq_some_iff.1 hx).1
theorem ready_some {n c x} (h : ready b n c = some x) : b.entries n = some x.1 := by
  obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (Option.filter_eq_some_iff.1 hu).1
end RimeCapped.Levers.Any.End
