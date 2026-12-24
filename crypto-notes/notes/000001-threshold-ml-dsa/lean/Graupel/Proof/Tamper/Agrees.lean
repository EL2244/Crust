import Graupel.Proof.Tamper.Waits
import Graupel.Proof.TwoWholeWideJoinTop
import Graupel.Proof.TwoWholeWideMoreCount
import Graupel.Proof.TwoWholeWideName
import Graupel.Proof.Top.NumGains
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # Graupel after a tampered key generation: the honest parties' steps from sums over honest signers -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.Proof.Two.Whole.Wide.Ground
open Graupel.Proof.Up.Held (Ends val_le_dead)
open Graupel.Proof.Two.Up.Held (Rosters Look Disks Ask)
variable {α β D : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps} (H : ℕ)
  (look : Look S α β) (v : Ends E β)

/-- The honest parties of the first committee hold a record, and no process has started. -/
def Begun (d : Disks S) : Prop := (∀ r name j, (d.disk r name j).isSome ↔ r = 0 ∧ name = 0 ∧ R.targets.Honest 0 j) ∧
  d.proc = fun _ => .gone
theorem begun_shared (x a) : Begun R (R.targets.shared x a).2 := ⟨fun _ _ _ => by simp [Offsets.Setting.shared], rfl⟩
theorem inv_begun (G : Ground C S) {d} (h : Begun G.R d) : G.Inv (empty (some G.e)) (world G.e d) :=
  ⟨⟨nofun, nofun, by simp [Wide.opened]⟩, ⟨⟨nofun, nofun⟩, nofun, nofun⟩,
    ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => rfl, Nat.zero_le _, by simp [world, Wide.Run.size], rfl, nofun, nofun⟩,
    ⟨rfl, fun _ _ ⟨⟨k, m⟩, a⟩ => (nomatch a k m), fun _ _ _ _ _ _ ⟨⟨k, m⟩, a⟩ => (nomatch a k m)⟩, ⟨fun _ _ _ => rfl, nofun, nofun⟩,
    ⟨fun _ _ ⟨k, m⟩ f => (nomatch f k m), fun _ e => (e rfl).elim, nofun, Nat.zero_le _, nofun⟩, ⟨.nil, nofun⟩,
    rfl, fun _ _ _ => by simp [world, h.1], fun p _ _ _ e => nomatch (congrFun h.2 p).symm.trans e⟩
section
variable (g : (z : Cells C E) → z.Ans S)
theorem agrees_val (low : Lowers v) (κ : Up.Keys E) {d} (h : Begun R d) (p) :
    val (leftGame R N g H look v).host (leftGame R N g H look v).fin p ((κ.table, empty none), left₀ κ d) ≤
      val (rightGame R N g H look v).host (rightGame R N g H look v).fin p ((κ.table, empty none), right₀ κ.table κ d) := by
  refine val_le_dead (σ := (leftGame R N g H look v).σ) (τ := (rightGame R N g H look v).σ) (fun L L' =>
    (L = ((κ.table, empty none), left₀ κ d) ∧ L' = ((κ.table, empty none), right₀ κ.table κ d)) ∨
    ∃ e s w, L = ((κ.table, s), left ⟨R, N, g, κ, e⟩ w) ∧ L' = ((κ.table, s), right ⟨R, N, g, κ, e⟩ w) ∧ Inv ⟨R, N, g, κ, e⟩ s w)
    (fun L => Dead R N L.2 ∨ C.tries < (Wide.opened N L.1.2.log).ncard) ?_ ?_ ?_ ?_ p _ _ (.inl ⟨rfl, rfl⟩)
  · intro x s d r m
    obtain ⟨u, mu, e⟩ := (PMF.mem_support_map_iff ..).1 m
    subst e
    let G : Ground C S := ⟨R, N, g, s.2.1.1, 0⟩
    have := kept_law (H := G.HL) (P := fun t => Dead R N s.2 → Dead R N t) (P' := fun r => s.1.2.log ⊆ r.2.2.log)
      (fun y t e r m d => G.stay y t (e d) r m) (Commit.leaves_then (answer_log R N _ x s.1.2) fun _ k => k) s.2 id u mu
    exact d.imp this.1 fun l => l.trans_le (Set.ncard_le_ncard (fun _ ⟨e, m, v⟩ => ⟨e, this.2 m, v⟩) (Set.toFinite _))
  · exact fun o s d => (val_pure ..).trans ((left_fin ..).trans (if_neg fun c => d.elim c.2 c.1.2.2.not_gt))
  · rintro x _ _ F F' (⟨rfl, rfl⟩ | ⟨e, s, w, rfl, rfl, z⟩) le zero
    · refine (step_left H look v ⟨R, N, g, κ, 0⟩ ..).trans_le (le_of_le_of_eq ?_ (step_right H look v ⟨R, N, g, κ, 0⟩ ..).symm)
      exact before ⟨R, N, g, κ, 0⟩ _ x (fun r => le _ _ _ (.inl ⟨rfl, rfl⟩))
        (fun r e => le _ _ _ (.inr ⟨e, _, _, rfl, rfl, inv_begun ⟨R, N, g, κ, e⟩ h⟩)) _
    refine (step_left H look v ⟨R, N, g, κ, e⟩ ..).trans_le (le_of_le_of_eq ?_ (step_right H look v ⟨R, N, g, κ, e⟩ ..).symm)
    rw [z.ran.errors]
    refine kept names z x _ _ (fun r w' p => ?_) fun r t d => zero _ _ (.inl d)
    by_cases a : Alive ⟨R, N, g, κ, e⟩ r.2 w'
    · exact le _ _ _ (.inr ⟨e, r.2, w', rfl, rfl, p a⟩)
    · refine (zero _ _ ?_).trans_le zero_le
      by_contra n
      simp only [Dead, not_or, not_not, not_lt] at n
      exact a ⟨n.1.2, n.1.1, n.2⟩
  · rintro o _ _ (⟨rfl, rfl⟩ | ⟨e, s, w, rfl, rfl, z⟩) <;> refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (val_pure ..).symm)
    · exact fin_le R N g H look v low _ _ _ _ _ _ _ _ _ _ _ _ _ _ (List.nil_subset _) .nil
    · exact fin_le R N g H look v low _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun mu m => signed_mem (z.boxed.mus mu m)) z.drawn.once
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E)
section
variable (g : (z : Cells C E) → z.Ans S)
abbrev leftMove (d : D) (s : (leftGame (α := α) R N g H look v).σ) : Bool × (leftGame (α := α) R N g H look v).σ :=
  (pass d s.2.1.1, (tab d s.1.1, s.1.2), (low d s.2.1.1, (s.2.1.2.1.1, disks d s.2.1.1 s.2.1.2.1.2), s.2.1.2.2), s.2.2)
abbrev rightMove (d : D) (s : (rightGame (α := α) R N g H look v).σ) : Bool × (rightGame (α := α) R N g H look v).σ :=
  (pass d s.2.2.1.1, (tab d s.1.1, s.1.2), (tab d s.2.1.1, s.2.1.2),
    (low d s.2.2.1.1, s.2.2.1.2.1, disks d s.2.2.1.1 s.2.2.1.2.2), s.2.2.2)
theorem agrees_worth (lowers : Lowers v) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x))
    (B : Up.Given S → Prog (Wide.Call C S ⊕ D) (Named Wide.Call.Reply D) α) :
    (avg (leftGame R N g H look v).first fun y => since _ Wide.Call.isOra any (leftMove R N H look v pass low disks tab g) (B y.1) y.2) ≤
      avg (rightGame R N g H look v).first fun y =>
        since _ Wide.Call.isOra any (rightMove R N H look v pass low disks tab g) (B y.1) y.2 := by
  rw [left_first, right_first]
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
  simp only [start_table g m]
  refine early_all (M := leftGame R N g H look v) (M' := rightGame R N g H look v) (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _
  · refine (step_left H look v ⟨R, N, g, κ, 0⟩ ..).trans_le (le_of_le_of_eq ?_ (step_right H look v ⟨R, N, g, κ, 0⟩ ..).symm)
    cases x <;> try cases hx
    rw [Wide.answer, val_map, val_map]; exact ora_le _ _ _ rfl le
  · have := agrees_val R N H look v g lowers (low d κ) (keep d κ _ (begun_shared R (S.whole κ) a)) q
    rw [table] at this
    exact this
end
theorem agrees_le (lowers : Lowers v) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x))
    (lost : α) (B) :
    (Up.Pad.ideal (pads R N)).chance ((late (Wide.middle R N C H look v) Op.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, (s.2.1.1, disks d s.1 s.2.1.2), s.2.2)).run ((controlling R N tab C lost).run B)) ≤
    (once Up.Draws.dist false).chance ((late (Wide.holders R C H look v) Ask.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)).run ((passing (Reductions.toHanded R N C α) Op.isOra any lost id
        fun (d : D) s => pure (tab d s.1, s.2)).run ((controlling R N tab C lost).run B))) := by
  have := @cells_countable E S C
  have : IsEmpty (Reductions.control R N C α).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (counts_control R N C α).profile
  refine (chance_box _ (Up.Pad.ideal (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s.1)) (fun _ _ => rfl)
    (fun _ => rfl) _ _).trans_le (le_of_le_of_eq ?_
    (chance_box _ (once Up.Draws.dist false) (fun b s => b && decide s.Nodup) (fun _ _ => rfl) (fun _ => rfl) _ _).symm)
  refine le_of_le_of_eq ?_ (chance_passing _ _ (counts_toHanded R N C α).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine (chance_passing _ _ pr (fun _ => trivial) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_passing _ _ pr (fun _ => trivial) _ _ _ _ _).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  refine late_compare' ((leftPart C R N H look v).bare _) ((rightPart C R N H look v).bare _) B (leftGame R N · H look v)
    (rightGame R N · H look v) (fun g => ?_) (fun g => ?_) (leftMove R N H look v pass low disks tab)
    (rightMove R N H look v pass low disks tab) (fun _ => .rfl) (fun _ => .rfl)
    fun g => agrees_worth R N H look v pass low disks tab g lowers table keep B
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (fix_comp ..))) (none _))
theorem agrees : Agrees := fun E _ T N C _ B => agrees_le _ _ _ _ _ _ _ (Change.records E T N C) _ (fair _).1 (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩) _ B
end Graupel.Tamper
