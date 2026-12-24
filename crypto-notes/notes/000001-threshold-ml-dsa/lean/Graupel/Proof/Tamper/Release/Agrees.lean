import Graupel.Proof.Release.Agrees
import Graupel.Proof.Tamper.Agrees
import Graupel.Proof.Tamper.Release.Avoids
import Graupel.Proof.Tamper.Release.Waits
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel after a tampered key generation: an attempt that the layer guard lists was closed by all honest signers -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Ground (Dead empty early left₀ left_fin)
open Graupel.Proof.Up.Held (added val_le_dead)
open Graupel.Proof.Two.Up.Held (Rosters Disks Ask)
open Graupel.Release (closings against)
open Graupel.Release.Above (Ties leftTop rightTop step_left step_right fin_left last_le first_right HG PG watching)
namespace Agrees
variable {D β : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}
/-- Calls of oracles leave the state of the layer guard as it is. -/
theorem only_val (G : Ground C S) (p : Whole.Wide.Lower C S β) (h : Only Ask.isOra p) (γ F) :
    ∀ u, Hop.val (PG G) F p (γ, u) = Hop.val G.PR (fun a t => F a (γ, t)) p u := by
  induction p with
  | ret a => exact fun u => (val_ret ..).trans (val_ret G.PR (fun a t => F a (γ, t)) a u).symm
  | draw q k ih => exact fun u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b (h b) u)).trans (val_draw ..).symm)
  | ask y k ih =>
    intro u
    rw [val_ask, val_ask]
    rcases y with x | z
    · obtain ⟨o, h⟩ := h
      rcases x with _ | ⟨z | _ | _ | _ | _, r, n⟩ | _ | _ <;> try cases o
      exact (Hyb.avg_map ..).trans (congrArg _ (funext fun r => ih r.1 (h _) r.2))
    · exact (avg_pure ..).trans ((ih _ (h _) u).trans 
        (avg_pure (G.own z, u) fun r => Hop.val G.PR (fun a t => F a (γ, t)) (k r.1) r.2).symm)
theorem ora_val (G : Ground C S) (z T l γ u F) : Hop.val (HG G) F (op (.ora z)) ((T, l), γ, u) =
    Hop.val G.HR (fun a t => F a (t.1, γ, t.2)) (op (.ora z)) ((T, l), u) := by
  refine (val_call (HG G) (Sum.inl (.ora z)) ..).trans ((Hyb.avg_map ..).trans (Eq.trans ?_ (G.right_any ..).symm))
  refine only_val G (imitating G.R G.N T (.ora z) l) ?_ γ (fun q s => F q.1 ((T, q.2), s)) u
  rcases z with z | y
  · exact ⟨rfl, fun _ => trivial⟩
  · refine Only.map _ ?_
    unfold Commit.State.read; cases l.lots.place y.1 y.2
    exacts [trivial, fun _ _ => trivial]
variable (R : Rosters S) (N : Links S) (H : ℕ)
section
variable (g : (z : Cells C E) → z.Ans S)
theorem rest (κ : Up.Keys E) {d} (h : Begun R d) (p) :
    val (leftTop R N g H).host (leftTop R N g H).fin p (((κ.table, empty none), []), left₀ κ d) ≤
      val (rightTop R N g H).host (rightTop R N g H).fin p
        ((κ.table, empty none), (κ.table, early 0), (κ, ⟨0, [], fun _ => none, []⟩), (κ, .start, d), []) := by
  refine val_le_dead (σ := (leftTop R N g H).σ) (τ := (rightTop R N g H).σ) (fun X Y => ∃ γ : Up.Keys E × Graupel.Release.Seen S,
    (X = (((κ.table, empty none), []), left₀ κ d) ∧ Y = ((κ.table, empty none), (κ.table, early 0), γ, (κ, .start, d), []) ∧
      Ties ⟨R, N, g, κ, 0⟩ [] (early 0) (γ, (κ, .start, d), [])) ∨
    ∃ e s w L, let G : Ground C S := ⟨R, N, g, κ, e⟩; X = (((κ.table, s), L), G.left w) ∧
      Y = ((κ.table, s), (κ.table, w.toLate), γ, (G.right w).2) ∧ G.Inv s w ∧ Ties G L w.toLate (γ, (G.right w).2))
    (fun X => Dead R N X.2 ∨ C.tries < (Whole.Wide.opened N X.1.1.2.log).ncard) ?_ ?_ ?_ ?_ p _ _
    ⟨_, .inl ⟨rfl, rfl, ⟨rfl, rfl, .start⟩, nofun, nofun, List.nil_subset _⟩⟩
  · intro x s d r m
    obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    let G : Ground C S := ⟨R, N, g, s.2.1.1, 0⟩
    have := kept_law (H := G.HL) (P := fun t => Dead R N s.2 → Dead R N t) (P' := fun r => s.1.1.2.log ⊆ r.2.1.2.log)
      (fun y t e r m d => G.stay y t (e d) r m) (Commit.leaves_then (P := fun r => s.1.1.2.log ⊆ r.2.2.log)
        (Commit.leaves_then (Ground.answer_log R N _ x s.1.1.2) fun _ k => k) fun _ k => k) s.2 id u mu
    exact d.imp this.1 fun l => l.trans_le (Set.ncard_le_ncard (fun _ ⟨e, m, v⟩ => ⟨e, this.2 m, v⟩) (Set.toFinite _))
  · exact fun o ⟨⟨s, L⟩, t⟩ d => (fin_left ..).trans ((left_fin ..).trans (if_neg fun c => d.elim c.2 c.1.2.2.not_gt))
  · rintro x _ _ F F' ⟨γ, ⟨rfl, rfl, tie⟩ | ⟨e, s, w, L, rfl, rfl, z, tie⟩⟩ le zero
    · let G : Ground C S := ⟨R, N, g, κ, 0⟩
      have none : closings (C := C) (empty none : Memory S) x = [] := by cases x <;> rfl
      refine (step_left G H ..).trans_le (le_of_le_of_eq ?_ (step_right G H ..).symm)
      rw [none]
      refine le_trans (Ground.before G _ x (F' := fun r t => ⨅ γ', ⨅ _ : Ties G [] t.1.2 (γ', t.2),
        F' (r.1, (κ.table, r.2), t.1, γ', t.2)) (fun r => le_iInf₂ fun γ' u => le _ _ _ ⟨γ', .inl ⟨rfl, rfl, u⟩⟩)
        (fun r e => le_iInf₂ fun γ' u => le _ _ _ ⟨γ', .inr ⟨e, _, _, _, rfl, rfl, inv_begun ⟨R, N, g, κ, e⟩ h, u.errors⟩⟩) _) ?_
      exact Ties.calm (t := ((κ.table, early 0), γ, (κ, .start, _), [])) (T := added κ.table 0) (s := empty .none) tie rfl x
        (fun _ _ _ _ _ _ e => nomatch e) (fun _ _ _ _ _ _ _ _ _ e => nomatch e) _ _ fun r t u =>
        iInf₂_le t.2.1 (by rw [none] at u; exact u.2)
    let G : Ground C S := ⟨R, N, g, κ, e⟩
    refine (step_left G H ..).trans_le (le_of_le_of_eq ?_ (step_right G H ..).symm)
    rw [z.ran.errors]
    refine le_trans (Ground.kept names z x _ (fun r t => ⨅ γ', ⨅ _ : Ties G (closings s x ++ L) t.1.2 (γ', t.2),
      F' (r.1, (κ.table, r.2), t.1, γ', t.2)) (fun r w' p => ?_) fun r t d => zero _ _ (.inl d))
      (tie.step z x _ _ fun r t u => iInf₂_le t.2.1 u.2)
    by_cases a : G.Alive r.2 w'
    · exact le_iInf₂ fun γ' u => le _ _ _ ⟨γ', .inr ⟨e, r.2, w', _, rfl, rfl, p a, u⟩⟩
    · refine (zero _ _ ?_).trans_le zero_le
      by_contra n
      simp only [Dead, not_or, not_not, not_lt] at n
      exact a ⟨n.1.2, n.1.1, n.2⟩
  · rintro o _ _ ⟨γ, ⟨rfl, rfl, tie⟩ | ⟨e, s, w, L, rfl, rfl, z, tie⟩⟩
    exacts [last_le H R N g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie.freed .nil,
      last_le H R N g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie.freed z.drawn.once]
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E)
section
variable (g : (z : Cells C E) → z.Ans S)
abbrev leftMove (d : D) (s : (leftTop R N g H).σ) : Bool × (leftTop R N g H).σ :=
  (pass d s.2.1.1, ((tab d s.1.1.1, s.1.1.2), s.1.2),
    (low d s.2.1.1, (s.2.1.2.1.1, disks d s.2.1.1 s.2.1.2.1.2), s.2.1.2.2), s.2.2)
abbrev rightMove (d : D) (s : (rightTop R N g H).σ) : Bool × (rightTop R N g H).σ :=
  (pass d s.2.2.2.1.1, (tab d s.1.1, s.1.2), (tab d s.2.1.1, s.2.1.2), (low d s.2.2.1.1, s.2.2.1.2),
    (low d s.2.2.2.1.1, s.2.2.2.1.2.1, disks d s.2.2.2.1.1 s.2.2.2.1.2.2), s.2.2.2.2)
theorem worth (table : ∀ d κ, (low d κ).table = tab d κ.table) (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x))
    (B : Up.Given S → Prog (Whole.Wide.Call C S ⊕ D) (Named Whole.Wide.Call.Reply D) Sign.Output) :
    (avg (leftTop R N g H).first fun y => since _ Whole.Wide.Call.isOra any (leftMove R N H pass low disks tab g) (B y.1) y.2) ≤
      avg (rightTop R N g H).first fun y => since _ Whole.Wide.Call.isOra any (rightMove R N H pass low disks tab g) (B y.1) y.2 := by
  refine ((first_under ..).trans ((congrArg _ (funext fun _ => val_map ..)).trans ((first_under ..).symm.trans
    (Ground.left_first R N g H given (against []) fun y => since (leftTop R N g H) Whole.Wide.Call.isOra any
      (leftMove R N H pass low disks tab g) (B y.1) ((y.2.1, []), y.2.2))))).trans_le (le_of_le_of_eq ?_ (first_right ..).symm)
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
  simp only [Ground.start_table g m]
  refine early_all (M := leftTop R N g H) (M' := rightTop R N g H) (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _
  · refine (step_left ⟨R, N, g, κ, 0⟩ H ..).trans_le (le_of_le_of_eq ?_ (step_right ⟨R, N, g, κ, 0⟩ H ..).symm)
    cases x <;> try cases hx
    rw [Whole.Wide.answer]
    refine (val_map ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (ora_val ..)).symm)
    exact Ground.ora_le _ _ _ rfl le
  · have := rest R N H g (low d κ) (keep d κ _ (begun_shared R (S.whole κ) a)) q
    rw [table] at this
    exact this
end
theorem agrees_le (table : ∀ d κ, (low d κ).table = tab d κ.table) (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x)) (B) :
    (Up.Pad.ideal (pads R N)).chance ((late (Graupel.Release.middle R N C H) Op.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, (s.2.1.1, disks d s.1 s.2.1.2), s.2.2)).run ((Waits.lists R N tab C).run B)) ≤
    (once Up.Draws.dist false).chance ((late (Graupel.Release.holders R C H Graupel.Release.given) Ask.isOra any false fun d s =>
      pure (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)).run ((passing (Graupel.Release.guard R) Ask.isOra any (none, []) id
        fun (d : D) s => pure (low d s.1, s.2)).run ((passing (Reductions.toHanded R N C Sign.Output) Op.isOra any none id
        fun (d : D) s => pure (tab d s.1, s.2)).run ((controlling R N tab C none).run B)))) := by
  have := @Ground.cells_countable E S C
  have : IsEmpty (Reductions.control R N C Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Graupel.Release.control R N C).Z := inferInstanceAs (IsEmpty Empty)
  refine (chance_box _ (Up.Pad.ideal (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s.1)) (fun _ _ => rfl)
    (fun _ => rfl) _ _).trans_le (le_of_le_of_eq ?_
    (chance_box _ (once Up.Draws.dist false) (fun b s => b && decide s.Nodup) (fun _ _ => rfl) (fun _ => rfl) _ _).symm)
  refine le_of_le_of_eq ?_ (chance_passing _ _ (Avoids.profile_guard R) (fun _ => trivial) _ _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_passing _ _ (counts_toHanded R N C Sign.Output).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine (chance_passing _ _ (Graupel.Release.counts_control R N C).profile (fun _ => trivial) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_passing _ _ (counts_control R N C Sign.Output).profile (fun _ => trivial) _ _ _ _ _).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := Ground.leftPart C R N H given (against [])
  let p' := Ground.notedPart C H R N
  refine late_compare' (Part.bare (Γ := (Graupel.Release.middle R N C H).comp (Up.Pad.ideal (pads R N))) ⟨p.e, p.m, p.inj, p.law⟩ _)
    (Part.bare (Γ := (Reductions.toHanded R N C Sign.Output).comp ((Graupel.Release.guard R).comp
      ((Graupel.Release.holders R C H Graupel.Release.given).comp (once Up.Draws.dist false)))) ⟨p'.e, p'.m, p'.inj, p'.law⟩ _) B
    (leftTop R N · H) (rightTop R N · H) (fun g => ?_) (fun g => ?_) (leftMove R N H pass low disks tab)
    (rightMove R N H pass low disks tab) (fun _ => .rfl) (fun _ => .rfl) fun g => worth R N H pass low disks tab g table keep B
  · exact (fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Fix.under · _ _)
      ((fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) (fix_comp ..) (none _))))) (none _))
end Agrees
theorem agrees : Agrees := fun E _ T N C _ B => Agrees.agrees_le _ _ _ _ _ (Change.records E T N C) _ (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩) B
end Graupel.Tamper.Release
