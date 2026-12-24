import Refine.Yedoma.Proof.Deal.Lanes
import Refine.Yedoma.Proof.Deal.Planes
import Refine.Yedoma.Proof.Lines.Mix
import Refine.Mldsa.Proof.Scalar
/-! # Running the calls on a run -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine.program (Wire)
variable {σ α β γ : Type}

theorem reads_iff {f : σ → Result β} {g : β → Option α} {s : σ} {r : α × σ} :
    reads f g s = some r ↔ ∃ b, f s = ok b ∧ g b = some r.1 ∧ r.2 = s := by
  obtain ⟨a, t⟩ := r
  simp only [reads, Option.map_eq_some_iff, Option.bind_eq_some_iff, returns_eq_some, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨b, h1, h2⟩, h3, h4⟩ => ⟨b, h1, h3 ▸ h2, h4.symm⟩, fun ⟨b, h1, h2, h3⟩ => ⟨a, ⟨b, h1, h2⟩, rfl, h3.symm⟩⟩
theorem changes_iff {p : Prop} {f : σ → Result σ} {s : σ} {r : Unit × σ} : changes p f s = some r ↔ p ∧ f s = ok r.2 := by
  obtain ⟨a, t⟩ := r
  unfold changes; split <;> simp [*, returns_eq_some]
theorem under_iff {m : ℕ} {l : Slice U32} {a : List ℕ} :
    someUnder m l = some a ↔ l.val.length < lanes ∧ (∀ x ∈ l.val, x.val < m) ∧ a = nats l.val := by
  unfold someUnder; split <;> simp_all [eq_comm]
theorem forM_as_fold (l : List γ) (g : γ → Does σ PUnit) : l.forM g = l.foldlM (fun _ c => g c) ⟨⟩ := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.foldlM_cons]; exact congrArg (g c >>= ·) (funext fun _ => ih)
/-- A map of steps that only read. -/
theorem mapM_reads {g : γ → Does σ α} {s : σ} (same : ∀ c a t, g c s = some (a, t) → t = s) {l : List γ} {m : List α} {t : σ}
    (run : l.mapM g s = some (m, t)) : t = s ∧ List.Forall₂ (fun c a => g c s = some (a, s)) l m := by
  induction l generalizing m with
  | nil => cases run; exact ⟨rfl, .nil⟩
  | cons c l ih =>
    obtain ⟨a, u, e, m', t', e', h⟩ := run_mapM_cons.1 run
    cases h
    obtain rfl := same c a u e
    exact ⟨(ih e').1, .cons e (ih e').2⟩
theorem mapM_of_reads {g : γ → Does σ α} {s : σ} {P : γ → α → Prop} {l : List γ} (h : ∀ c ∈ l, Reads (g c) s (P c)) :
    Reads (l.mapM g) s (List.Forall₂ P l) := by
  induction l with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons c l ih =>
    obtain ⟨a, e, ha⟩ := h c (by simp)
    obtain ⟨m, e', hm⟩ := ih fun c hc => h c (by simp [hc])
    exact ⟨a :: m, run_mapM_cons.2 ⟨a, s, e, m, s, e', rfl⟩, .cons ha hm⟩

variable [X : Engine]
/-- A read of points or of known values. -/
theorem read_iff {m : ℕ} {w : Wire} {values : Bool} {r : X.Run} {a : List ℕ × X.Run} :
    (if values then Play.knownResidues m w else Play.residues m w) r = some a ↔
      ∃ l, deal.read r w values = ok l ∧ l.val.length < lanes ∧ (∀ x ∈ l.val, x.val < m) ∧ a = (nats l.val, r) := by
  obtain ⟨a, t⟩ := a
  cases values <;>
    simp [Play.knownResidues, Play.residues, reads_iff, under_iff, deal.read, yedoma.seed_engine.run.Run.residues,
      yedoma.seed_engine.run.Run.known_residues, and_assoc]
theorem known_iff {m : ℕ} {w : Wire} {r : X.Run} {a : List ℕ × X.Run} : Play.knownResidues m w r = some a ↔
    ∃ l, yedoma.seed_engine.run.Run.known_residues r w = ok l ∧ l.val.length < lanes ∧ (∀ x ∈ l.val, x.val < m) ∧ a = (nats l.val, r) :=
  read_iff (values := true)
theorem points_iff {m : ℕ} {w : Wire} {r : X.Run} {a : List ℕ × X.Run} : Play.residues m w r = some a ↔
    ∃ l, yedoma.seed_engine.run.Run.residues r w = ok l ∧ l.val.length < lanes ∧ (∀ x ∈ l.val, x.val < m) ∧ a = (nats l.val, r) :=
  read_iff (values := false)

omit X in
theorem entries_eq {d D} (h : IsDealing d D) : D.entries = d.entries.val.map .of ∧ D.bins = d.bins.val.map .of := by
  obtain ⟨-, -, -, e⟩ := h
  exact ⟨by rw [e], by rw [e]⟩

end Refine.Yedoma.Deal
