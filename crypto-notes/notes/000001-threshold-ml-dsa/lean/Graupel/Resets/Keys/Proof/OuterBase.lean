import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.OuterBase
/-! # Graupel under copies, after influenced keys: the three stages over the moves of one stage, and events -/
noncomputable section
namespace Graupel.Resets.After.Events
open Classical Finset Function Common Common.Hop Graupel.Proof
open Common (Game avg)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc via_twice)
open Graupel.Resets.Upper (mu listed hosting_via hosting_onto)
open Graupel.Falls.Mirror (pure_le leaves_fixed)
open scoped ENNReal
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (signed : Rule E)
  {Z Z' α σ τ : Type} {V : Z → Type} {V' : Z' → Type}
attribute [local irreducible] Tamper.Short

/-! ## Programs that make no call -/
/-- The program makes no call, and each result meets P. -/
def Quiet (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Quiet P (k b)
  | .ask .. => False
section
variable {P : α → Prop} {p : Prog Z V α}
theorem Quiet.leaves (h : Quiet P p) : Leaves P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact h.elim
theorem Quiet.serve (h : Quiet P p) (h' : (z : Z) → τ → Prog Z' V' (V z × τ)) (t : τ) :
    Leaves (fun r => P r.1 ∧ r.2 = t) (p.serve h' t) := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact h.elim
theorem Quiet.costs (h : Quiet P p) (w : Z → ℕ) (n : ℕ) : Whole.Costs w p n := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact h.elim
end

/-! ## Routes and projections -/
section
variable (ora : (z : Oracle) → Prog Z V z.Ans) (answer : Secrets → (x : Graupel.Call E) → σ → Prog Z V (x.Ans × σ))
/-- The dealer draws the keys of all pairs last. -/
theorem dealer_eq : ∃ (X : Type) (pre : Prog Oracle Oracle.Ans X) (κ : X → Keys) (own : X → Party → Secrets),
    (∀ x i, (own x i).id = i) ∧ Tamper.dealer F T N = pre >>= fun x => (fun K : Party × Party → Key => (κ x, fun i =>
      ⟨{ own x i with keys := fun j => K (min i j, max i j) }, fun _ => .idle, fun _ => none⟩)) <$> sample (unif _) :=
  ⟨_, keyGen >>= fun κ => (κ, ·) <$> sample (unif (Fin (T - 1) → RQ)), fun x => x.1,
    fun x i => ⟨i, T, N, x.1.table, F.hash (.sharing x.1.table.toPublished T N),
      ringElement x.1.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x.2 k, 0⟩, fun _ _ => rfl,
    by simp only [then_assoc, map_then]; rfl⟩
/-- Answers that keep more than others serve the three stages as these do. -/
theorem answering_onto {answer' : Secrets → (x : Graupel.Call E) → τ → Prog Z V (x.Ans × τ)} (π : σ → τ)
    (e : ∀ p x u, (fun r => (r.1, π r.2)) <$> answer p x u = answer' p x (π u)) (x s u) :
    (fun r => (r.1, r.2.1, π r.2.2)) <$> answering S F T N C ora answer x (s, u) = answering S F T N C ora answer' x (s, π u) := by
  rcases x with (x | d) | c <;> simp only [answering]
  · split_ifs
    · rw [← hosting_onto C ora answer π e, map_twice, map_twice]
    · exact map_twice ..
  · rfl
  · split_ifs <;> rfl
variable (r : (z : Z) → Prog Z' V' (V z))
theorem opening_via : (opening F T N C ora).via r = opening F T N C fun z => (ora z).via r := by
  simp only [opening, Hop.via_map, via_twice]
theorem answering_via (x g) : (answering S F T N C ora answer x g).via r =
    answering S F T N C (fun z => (ora z).via r) (fun p x u => (answer p x u).via r) x g := by
  obtain ⟨s, u⟩ := g
  rcases x with (x | d) | c <;> simp only [answering]
  · split_ifs
    · rw [Hop.via_map, hosting_via]
    · cases x <;> exact Hop.via_map ..
  · rfl
  · split_ifs <;> rfl
theorem verdict_via (f s) : (verdict C ora signed f s).via r = verdict C (fun z => (ora z).via r) signed f s := by
  simp only [verdict, accepts, verify, recompute, digest, Hop.via_map, Hop.via_bind, Hop.via_pure]
end

/-! ## The host on random functions -/
/-- The state of the game in one stage, and the way back. -/
def down (s : Real E) : Resets.Real E := ⟨s.play.world, s.notes, s.msgs⟩
def up (s : Real E) (t : Resets.Real E) : Real E := ⟨{ s.play with world := t.world }, t.notes, t.msgs⟩
theorem host_late (x : Move) (s : Real E) (h : s.play.changed) :
    host S F N C T (.inl (.inl x)) s = (fun r => (r.1, up s r.2)) <$> Resets.host F C x (down s) := by
  rw [Upper.host_eq, map_twice, host]
  simp only [answering, if_pos h, map_twice]
  rcases x with _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
theorem host_oracle (z : Oracle) (s : Real E) : host S F N C T (.inl (.inl (.oracle z))) s = (·, s) <$> ora z := by
  simp only [host, answering]
  split_ifs <;> rfl
/-- The world stays, or the change is made. -/
def Next (s s' : Play E) : Prop := (s'.world = s.world ∧ s'.changed = s.changed) ∨
  ¬ s.changed ∧ s'.changed ∧ ∃ d, s'.world = changed F T N C d s.κ s.world
/-- A move is served as in one stage, or it makes no call and leaves the lists as they are. -/
theorem host_cases (x : Call S) (hx : ¬ isOracle x) (s : Real E) : (∃ m, ¬ m.isOracle ∧ s.play.changed ∧ x = .inl (.inl m)) ∨
    Quiet (fun r => r.2.notes = s.notes ∧ r.2.msgs = s.msgs ∧ Next F T N C s.play r.2.play) (host S F N C T x s) := by
  rcases x with (x | d) | c
  · by_cases h : s.play.changed
    · exact .inl ⟨x, hx, h, rfl⟩
    refine .inr ?_
    simp only [host, answering, if_neg h]
    rcases x with _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> first | exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ | exact (hx rfl).elim
  · refine .inr ⟨rfl, rfl, ?_⟩
    dsimp only
    split_ifs with h
    exacts [.inr ⟨h.2, rfl, d, rfl⟩, .inl ⟨rfl, rfl⟩]
  · refine .inr ?_
    simp only [host, answering]
    split_ifs
    exacts [⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩]
theorem host_avg (g) (x) (s : Real E) {G : _ → ℝ≥0∞} {G' : _ → ℝ≥0∞} (le : ∀ r p n l, G (r, p, n) ≤ G' (r, ⟨p, n, l⟩)) :
    avg (fixed g (answering S F T N C ora (noting F C) x (s.play, s.notes))) G ≤ avg (fixed g (host S F N C T x s)) G' := by
  rw [host, fixed_map, avg_map]; exact avg_le_avg fun _ _ => le ..
theorem avg_host (g) (x) (s : Real E) {G : _ → ℝ≥0∞} {G' : _ → ℝ≥0∞} (le : ∀ r p n l, G' (r, ⟨p, n, l⟩) ≤ G (r, p, n)) :
    avg (fixed g (host S F N C T x s)) G' ≤ avg (fixed g (answering S F T N C ora (noting F C) x (s.play, s.notes))) G := by
  rw [host, fixed_map, avg_map]; exact avg_le_avg fun _ _ => le ..

/-! ## Events -/
def first : Prog Cell Cell.Ans (Given E × Real E) := (fun y => (y.1, ⟨y.2, ⟨[], [], []⟩, []⟩)) <$> opening F T N C ora
/-- What the last step reads: the verdict, μ, and the values μ of the other messages. -/
abbrev Read (E : Evaluator) := ((Bytes × Sig) × Real E) × Bool × Bytes × List Bytes
def closing (f : Bytes × Sig) (s : Real E) : Prog Cell Cell.Ans (Read E) :=
  verdict C ora signed f s.play >>= fun ok => mu s.play.world.table.pk f.1 >>= fun own =>
    (s.msgs.filter (· ≠ f.1)).mapM (mu s.play.world.table.pk) >>= fun os => pure ((f, s), ok, own, os)
/-- The game whose verdict is the event P. -/
def event (P : Read E → Prop) : Game (Given E) (Reply S) (Bytes × Sig) :=
  .on Cell.dist (first F T N C) (host S F N C T) fun f s => (fun r => decide (P r)) <$> closing C signed f s
theorem event_split (A : Adversary S E) {P P₁ P₂ : Read E → Prop} (h : ∀ r, P r → P₁ r ∨ P₂ r) :
    (event S F T N C signed P).chance A ≤ (event S F T N C signed P₁).chance A + (event S F T N C signed P₂).chance A := by
  have e (P : Read E → Prop) : event S F T N C signed P = { event S F T N C signed fun _ => True with
      last := fun f s => (fun r => decide (P r)) <$> lower (closing C signed f s) } := by
    unfold event Game.on; congr 1; funext f s; exact Hop.via_map ..
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (event S F T N C signed fun _ => True) A _ (fun f s => lower (closing C signed f s)) _ _ _
    fun r u => by simpa using h r (by simpa using u)
theorem checked_eq : event S F T N C signed (fun r => r.2.1 ∧ Apart F r.1.2.notes.hashed ∧ r.1.2.notes.Binding ∧
    r.1.2.notes.Distinct ∧ r.2.2.1 ∉ r.2.2.2) = checked S F N C T signed := by
  unfold event checked
  congr 1
  funext f s
  simp only [closing, last, mu, then_map]
  refine congrArg _ (funext fun ok => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg Prog.ret ?_)))
  cases ok <;> simp
/-- The last step returns the forgery and the state, and its verdict holds only within the budget and the caps. -/
theorem leaves_closing (f s) : Leaves (fun r => r.1 = (f, s) ∧ (r.2.1 → s.play.world.Within C)) (closing C signed f s) := by
  have ok : Leaves (fun ok : Bool => ok → s.play.world.Within C) (verdict C ora signed f s.play) :=
    leaves_map _ fun _ h => by simp only [decide_eq_true_eq] at h; exact h.2.2.2.2
  refine leaves_bind ok fun _ h => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
  exact ⟨rfl, h⟩
/-- An event that implies a property of the last state. -/
theorem event_state (g) {P : Read E → Prop} {B : Prop} (f s) (inst : ∀ r, Decidable (P r)) (i : Decidable B)
    (h : ∀ r, r.1 = (f, s) → (r.2.1 → s.play.world.Within C) → P r → B) :
    fixed g ((fun r => @decide (P r) (inst r)) <$> closing C signed f s) true ≤ PMF.pure (@decide B i) true := by
  rw [fixed_map, show ∀ (p : PMF (Read E)) φ, p.map φ = p.bind fun r => PMF.pure (φ r) from fun _ _ => rfl, bind_true]
  exact le_trans (by exact avg_le_avg fun r m => pure_le (h r (leaves_fixed g (leaves_closing C signed f s) r m).1
    (leaves_fixed g (leaves_closing C signed f s) r m).2)) (avg_const ..).le
end Graupel.Resets.After.Events
