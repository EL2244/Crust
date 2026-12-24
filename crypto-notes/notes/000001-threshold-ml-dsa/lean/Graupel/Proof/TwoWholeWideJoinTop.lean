import Graupel.Proof.TwoWholeWideJoinEnds
import Graupel.Proof.UpMoreFive
open Common.Hop Graupel.Proof.Up Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys Part avg_under compare' fix_comp kept_law)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide
export Graupel.Proof.Whole.Wide (Lowers)
end Graupel.Proof.Two.Whole.Wide
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val once)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends added)
open Graupel.Proof.Two.Up.Held (Rosters Look Disks)
open scoped ENNReal
variable {E : Engine} {S : Up.Setup E} {C : Caps} {α β : Type}

namespace Ground
theorem before (G : Ground C S) (d) (x : Call C S) {F F'} (same : ∀ r, F (r, empty none) (left₀ G.κ d) ≤
    F' (r, empty none) (right₀ G.κ.table G.κ d)) (next : ∀ r e, let G' := { G with e := e }
      F (r, empty (some e)) (G'.left (world e d)) ≤ F' (r, empty (some e)) (G'.right (world e d))) (T) :
    Hop.val G.HL F (answer G.R G.N T x (empty none)) (left₀ G.κ d) ≤
      Hop.val G.HR F' (answer G.R G.N T x (empty none)) (right₀ G.κ.table G.κ d) := by
  have no (r) : Hop.val G.HL F (pure (r, empty none)) (left₀ G.κ d) ≤ Hop.val G.HR F' (pure (r, empty none)) (right₀ G.κ.table G.κ d) := by
    rw [val_pure, val_pure]; exact same r
  cases x
  case ora z => rw [answer, val_map, val_map]; exact ora_le z _ _ rfl same
  case b1 => rw [answer, if_neg fun c => nomatch c.1]; exact no _
  case pass x =>
    rcases x with e | q | ⟨p, ρ⟩
    rotate_left
    · exact no none
    · exact no none
    rw [answer]; split_ifs with c
    swap; · exact no _
    have add : (Held.State.start (S := S) (Y := Vec 5 Fq)).add G.R e = (true, ⟨e, true, 0, .start⟩) := if_pos ⟨nofun, c.2⟩
    rw [val_map, val_map]
    refine (G.left_any (.pass (.add e)) ..).trans_le (le_of_le_of_eq ?_ (G.right_any (.pass (.add e)) ..).symm)
    rw [waiting, imitating, val_map, val_map]
    refine le_of_le_of_eq ?_ (G.ask_any (.add e) ..).symm
    rw [Held.handing, Held.handing, add, val_pure, val_pure]
    exact next _ e
  all_goals exact no _
variable (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (H : ℕ) (look : Look S α β) (v : Ends E β)
theorem step_left (G : Ground C S) (x T s t F) : avg ((leftGame G.R G.N G.g H look v).host x ((T, s), t)) F =
    Hop.val G.HL (fun r t => F (r.1, (T, r.2), t)) (answer G.R G.N (added T (s.e.getD 0)) x s) t := (avg_under ..).trans (val_map ..)
theorem step_right (G : Ground C S) (x T s t F) : avg ((rightGame G.R G.N G.g H look v).host x ((T, s), t)) F =
    Hop.val G.HR (fun r t => F (r.1, (T, r.2), t)) (answer G.R G.N (added T (s.e.getD 0)) x s) t := (avg_under ..).trans (val_map ..)
theorem signed_mem {G : Ground C S} {s mu} (h : G.Signed s mu) : mu ∈ signedMus G.R s.log :=
  let ⟨e, m, u, v⟩ := h; List.mem_map.2 ⟨e, List.mem_filter.2 ⟨m, decide_eq_true v⟩, u⟩

theorem worth_le (nm : Names) (low : Lowers v) (A) : (leftGame R N g H look v).worth A ≤ (rightGame R N g H look v).worth A := by
  refine Up.Fix.le (leftGame R N g H look v) (rightGame R N g H look v) (fun L L' => ∃ κ : Up.Keys E,
    (∃ a, let d := (R.targets.shared (S.whole κ) a).2
      L = ((κ.table, empty none), left₀ κ d) ∧ L' = ((κ.table, empty none), right₀ κ.table κ d)) ∨
    ∃ e s w, L = ((κ.table, s), left ⟨R, N, g, κ, e⟩ w) ∧ L' = ((κ.table, s), right ⟨R, N, g, κ, e⟩ w) ∧ Inv ⟨R, N, g, κ, e⟩ s w)
    (fun L => Dead R N L.2 ∨ C.tries < (Wide.opened N L.1.2.log).ncard) ?_ ?_ ?_ ?_ ?_ A
  · intro x s d r m
    obtain ⟨u, mu, e⟩ := (PMF.mem_support_map_iff ..).1 m
    subst e
    let G : Ground C S := ⟨R, N, g, s.2.1.1, 0⟩
    have := kept_law (H := G.HL) (P := fun t => Dead R N s.2 → Dead R N t) (P' := fun r => s.1.2.log ⊆ r.2.2.log)
      (fun y t e r m d => G.stay y t (e d) r m) (Commit.leaves_then (answer_log R N _ x s.1.2) fun _ k => k) s.2 id u mu
    exact d.imp this.1 fun l => l.trans_le (Set.ncard_le_ncard (fun _ ⟨e, m, v⟩ => ⟨e, this.2 m, v⟩) (Set.toFinite _))
  · exact fun o s d => (val_pure ..).trans ((left_fin ..).trans (if_neg fun c => d.elim c.2 c.1.2.2.not_gt))
  · intro F F' le _
    rw [left_first, right_first]
    refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
    simp only [start_table g m]
    exact le _ _ _ ⟨κ, .inl ⟨a, rfl, rfl⟩⟩
  · rintro x _ _ F F' ⟨κ, ⟨a, rfl, rfl⟩ | ⟨e, s, w, rfl, rfl, z⟩⟩ le zero
    · refine (step_left H look v ⟨R, N, g, κ, 0⟩ ..).trans_le (le_of_le_of_eq ?_ (step_right H look v ⟨R, N, g, κ, 0⟩ ..).symm)
      exact before ⟨R, N, g, κ, 0⟩ _ x (fun r => le _ _ _ ⟨κ, .inl ⟨a, rfl, rfl⟩⟩)
        (fun r e => le _ _ _ ⟨κ, .inr ⟨e, _, _, rfl, rfl, inv_start ⟨R, N, g, κ, e⟩ _ a⟩⟩) _
    refine (step_left H look v ⟨R, N, g, κ, e⟩ ..).trans_le (le_of_le_of_eq ?_ (step_right H look v ⟨R, N, g, κ, e⟩ ..).symm)
    rw [z.ran.errors]
    refine kept nm z x _ _ (fun r w' p => ?_) fun r t d => zero _ _ (.inl d)
    by_cases a : Alive ⟨R, N, g, κ, e⟩ r.2 w'
    · exact le _ _ _ ⟨κ, .inr ⟨e, r.2, w', rfl, rfl, p a⟩⟩
    · refine (zero _ _ ?_).trans_le zero_le
      by_contra n
      simp only [Dead, not_or, not_not, not_lt] at n
      exact a ⟨n.1.2, n.1.1, n.2⟩
  · rintro o _ _ ⟨κ, ⟨a, rfl, rfl⟩ | ⟨e, s, w, rfl, rfl, z⟩⟩ <;> refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (val_pure ..).symm)
    · exact fin_le R N g H look v low _ _ _ _ _ _ _ _ _ _ _ _ _ _ (List.nil_subset _) .nil
    · exact fin_le R N g H look v low _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun mu m => signed_mem (z.boxed.mus mu m)) z.drawn.once
theorem cells_countable : ∀ z : Cells C E, Countable (z.Ans S)
  | .inl (_, _, .noise _ n) => inferInstanceAs (Countable (Fin n → ℤ))
  | .inl (_, _, .sd) => inferInstanceAs (Countable Key)
  | .inr (.inl (.inl z)) => Up.Sums.top_countable z
  | .inr (.inl (.inr _)) => inferInstanceAs (Countable (S.Share × Held.Values))
  | .inr (.inr (.inl _)) => inferInstanceAs (Countable Dig)
  | .inr (.inr (.inr _)) => inferInstanceAs (Countable (Dig × Rounded))
variable (C)
def leftPart : Up.Part ((middle R N C H look v).comp (Up.Pad.ideal (pads R N))) (Cells.law (C := C) S) :=
  ⟨Sum.elim id Empty.elim, fun | .inl _ => id | .inr e => e.elim, by
    rintro (a | a) (b | b) h; exacts [congrArg _ h, b.elim, a.elim, a.elim], fun | .inl _ => PMF.map_id _ | .inr e => e.elim⟩
def rightPart : Up.Part ((toHanded R N C α).comp ((holders R C H look v).comp (once Draws.dist false))) (Cells.law (C := C) S) :=
  ⟨Sum.elim (.inr ∘ .inr) (Sum.elim (.inr ∘ .inl) .inl), fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id, by
    rintro (a | a | a) (b | b | b) h <;> cases h <;> rfl,
    fun | .inl _ => PMF.map_id _ | .inr (.inl _) => PMF.map_id _ | .inr (.inr _) => PMF.map_id _⟩
end Ground
theorem agrees : Agrees := fun nm C H E S R N α β look v A _ low _ => by
  have := @Ground.cells_countable E S C
  have : IsEmpty (Reductions.control R N C α).Z := inferInstanceAs (IsEmpty Empty)
  beta_reduce
  rw [← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp, ← chance_comp]
  refine compare' ((Ground.leftPart C R N H look v).bare _) ((Ground.rightPart C R N H look v).bare _) A A fun g => ?_
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  convert Ground.worth_le R N g H look v nm low A using 2
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (fix_comp ..))) (none _))
end Graupel.Proof.Two.Whole.Wide
