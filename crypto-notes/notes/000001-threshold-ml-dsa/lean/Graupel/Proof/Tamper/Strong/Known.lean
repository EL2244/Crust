import Graupel.Proof.Strong.Release.Known
import Graupel.Proof.Tamper.Release.Known
import Graupel.Proof.Tamper.Strong.Guard
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel after a tampered key generation: a lock that opens belongs to an attempt that the layer guard lists, with its point -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Sign.Low (Gives Sound trueAsk)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.LastMessage (Does)
open Graupel.Release (val_mapped val_start first_passing)
open Graupel.Release.Marks (Linked Points Done left_lost left_stays left_fin right_fin left_host left_true guarded_step sums_reads
  signer_reads signer_first leftPart rightPart left_eq right_eq fixed_against yields_beaten)
namespace Known
section
variable {I Q α D : Type} {R : Q → Type}
/-- The game M, in which an output that fails P is worth nothing. -/
abbrev tested (M : Up.Fix I R α) (P : α → Prop) : Up.Fix I R α := ⟨M.σ, M.first, M.host, fun a s => if P a then M.fin a s else 0⟩
variable {M : Up.Fix I R α} {o : Q → Bool} {no : (x : Q) → R x} {ok : (x : Q) → R x → Prop} {P : α → Prop}
theorem late_true (good : ∀ x s, ∀ r ∈ (M.host x s).support, ok x r.1) (rest : ∀ x, ¬ o x → ok x (no x))
    (mv : D → M.σ → PMF (Bool × M.σ)) (x s) : ∀ r ∈ ((M.late o no mv).host x s).support, okBelow ok x r.1 := by
  rcases x with x | d
  swap; · exact fun _ _ => trivial
  intro r m
  by_cases h : s.1.isSome ∨ o x
  · obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (if_pos h)).mp m)
    exact good x _ u mu
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (r ∈ PMF.support ·) (if_neg h)).mp m)
    exact rest x fun u => h (.inr u)
/-- The test costs nothing if all replies meet ok and the program gives P under such replies. -/
theorem since_tested (good : ∀ x s, ∀ r ∈ (M.host x s).support, ok x r.1) (rest : ∀ x, ¬ o x → ok x (no x))
    (mv : D → M.σ → Bool × M.σ) {p} (h : Gives (okBelow ok) P p) (s) : since M o no mv p s ≤ since (tested M P) o no mv p s := by
  refine le_of_le_of_eq (avg_le_avg fun r m => ?_) (congrArg (val · ((tested M P).late o no fun d s => .pure (mv d s)).fin p (none, s))
    (funext fun x => by cases x <;> rfl : (M.late o no fun d s => .pure (mv d s)).host = _))
  exact le_of_eq (if_congr .rfl (if_pos (Does.support (late_true good rest _) h _ r m)).symm rfl)
end
variable {D D' : Type} {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ)
section
variable (g : (z : Sign.Top) → z.Ans E) (h : Offsets.Cell 128 → S.Share × Values)
variable (C) in
abbrev above := Graupel.Release.Marks.left C R H g h
variable (C) in
abbrev beneath := Graupel.Release.Marks.right C R H g h
theorem true_any (v rho A) (x : Ask S) (hx : ¬ x.isOra) : trueAsk v rho A x (any x) := by
  rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> first | exact (hx rfl).elim | exact True.intro
/-- The run after the keys are fixed, for outputs that hold valid signatures with distinct commitments. -/
theorem rest (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (κ : Up.Keys E) (pk : κ.k.pk = κ.table.pk) (d : Bare S) (p) :
    val (above C R H g h).host (tested (above C R H g h) (Sound (hashOf g) κ.table.pk)).fin p
        ((κ, ⟨0, [], fun _ => none, fun _ => none, []⟩), d, (κ, State.start), (0 : SmudgeStep → ℕ)) ≤
      val (beneath C R H g h).host (beneath C R H g h).fin p
        (d, (κ.table, State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start) := by
  have lost (o s) (u : ¬ R.Exact s.2.2.1.1 ∨ Long R s.2.2.1.1 s.2.2.1.2) :
      (tested (above C R H g h) (Sound (hashOf g) κ.table.pk)).fin o s = 0 := (if_congr .rfl (left_lost C R H g h o s u) rfl).trans (ite_self _)
  by_cases ex : R.Exact κ
  swap
  · exact (Graupel.Release.Stays.zero (M := tested (above C R H g h) _) (left_stays C R H g h) lost _ _ (.inl ex)).trans_le zero_le
  refine Up.Held.val_le_lost (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Linked C R H g κ γ a b) _ lost
    (left_stays C R H g h) ?_ ?_ _ _ _ ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, .start, rfl, rfl, .start, .start,
      ⟨fun _ _ e => by simp [Held.State.start, Up.Tries.start] at e, nofun⟩, .start, nofun, nofun⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, n, rfl, rfl, -, -, -, -, -, sub⟩
    by_cases ok : Sound (hashOf g) κ.table.pk o
    swap; · exact (if_neg ok).trans_le zero_le
    have hash (y) : Sign.Yields (fixed g : Prog _ _ Bool → _) (hashing call y) (hashOf g y) := fun _ => rfl
    refine ((if_pos ok).trans (left_fin ..)).trans_le (le_of_le_of_eq ?_ (right_fin ..).symm)
    rw [fixed_against, avg_pure, (yields_beaten n _ hash o).fixed, pk]
    refine Hops.Core.pure_le fun u => decide_eq_true ?_
    obtain ⟨f, rfl, out⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 u).1
    exact sub.beaten ok out
  · rintro x _ _ F F' ⟨γ, d, a, b, rfl, rfl, l⟩ next zero
    exact (left_host ..).trans_le (guarded_step H h fits cap ex pk l x d _ F' (fun _ _ _ _ l => next _ _ _ ⟨_, _, _, _, rfl, rfl, l⟩)
      fun _ _ _ d => zero _ _ (.inr d))
/-- Both games answer a call to an oracle from the table. -/
theorem ora_le (x : Ask S) (hx : x.isOra) (s t F F') (le : ∀ r, F (r, s) ≤ F' (r, t)) :
    avg ((above C R H g h).host x s) F ≤ avg ((beneath C R H g h).host x t) F' := by
  obtain ⟨⟨κ, γ⟩, d, a⟩ := s
  obtain ⟨d', b⟩ := t
  rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
  refine (left_host ..).trans_le ((Graupel.Release.held_host ..).trans_le (le_of_le_of_eq ?_ (Graupel.Release.held_host ..).symm))
  refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
  refine (sums_reads ..).trans_le (le_of_le_of_eq ?_ (signer_reads ..).symm)
  exact le _
end
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E) (down : D → D') (shift : D' → Holder × GeneratorSeed → Holder × GeneratorSeed)
section
variable (g : (z : Sign.Top) → z.Ans E) (h : Offsets.Cell 128 → S.Share × Values)
abbrev aboveMove (d : D) (s : (above C R H g h).σ) : Bool × (above C R H g h).σ :=
  (pass d s.2.2.1.1, (low d s.1.1, s.1.2), ⟨tab d s.2.1.T, disks d s.2.1.d, s.2.1.y⟩, (low d s.2.2.1.1, s.2.2.1.2), s.2.2.2)
abbrev beneathMove (d : D) (s : (beneath C R H g h).σ) : Bool × (beneath C R H g h).σ :=
  (true, ⟨tab d s.1.T, disks d s.1.d, s.1.y⟩, (tab d s.2.1.1, s.2.1.2), (shift (down d) s.2.2.1.1, s.2.2.1.2), s.2.2.2)
/-- The run from keys that the change is still to move. -/
theorem early (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, (low d κ).k.pk = κ.k.pk ∧ (low d κ).table.pk = κ.table.pk) (κ : Up.Keys E) (pk₀ : κ.k.pk = κ.table.pk) (x : Disks S) (p) :
    since (tested (above C R H g h) (Sound (hashOf g) κ.table.pk)) Ask.isOra any (aboveMove R H pass low disks tab g h) p
        ((κ, ⟨0, [], fun _ => none, fun _ => none, []⟩), ⟨κ.table, x, fun _ => none⟩, (κ, State.start), (0 : SmudgeStep → ℕ)) ≤
      since (beneath C R H g h) Ask.isOra any (beneathMove R H disks tab down shift g h) p
        (⟨κ.table, x, fun _ => none⟩, (κ.table, State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start) := by
  refine early_all (M := tested (above C R H g h) _) (M' := beneath C R H g h) (fun x F F' hx le => ora_le R H g h x hx _ _ F F' le)
    (fun d q _ => ⟨rfl, ?_⟩) _
  have := rest R H g h fits cap (low d κ) ((pk d κ).1.trans (pk₀.trans (pk d κ).2.symm)) ⟨tab d κ.table, disks d x, fun _ => none⟩ q
  rw [(pk d κ).2, table, ← keys] at this
  exact this
theorem worth (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, (low d κ).k.pk = κ.k.pk ∧ (low d κ).table.pk = κ.table.pk)
    (B : Up.Given S → Prog (Ask S ⊕ D) (Named Ask.Reply D) Sign.Output)
    (sound : ∀ v A i, Gives (okBelow (trueAsk v i.1.rho A)) (Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i)) :
    (avg (above C R H g h).first fun y => since _ Ask.isOra any (aboveMove R H pass low disks tab g h) (B y.1) y.2) ≤
      avg (beneath C R H g h).first fun y => since _ Ask.isOra any (beneathMove R H disks tab down shift g h) (B y.1) y.2 := by
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) ((first_under ..).trans (signer_first ..)).symm)
  obtain ⟨same, pk₀⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_)
    (val_start R g h _ (signer_reads R H g · 0 0) ..).symm)
  refine (val_pure ..).trans_le ?_
  have key : κ.table.pk = ⟨κ.table.rho, g (.inr (.a κ.table.rho)), high κ.table.T⟩ := congrArg Up.Table.pk same.symm
  rw [same]
  exact (since_tested (M := above C R H g h) (left_true H g h κ.table.rho) (true_any _ _ _) _
    (key ▸ sound _ _ (κ.table.toPublic, _)) _).trans (early R H pass low disks tab down shift g h fits cap table keys pk κ pk₀ _ _)
end
theorem known_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, (low d κ).k.pk = κ.k.pk ∧ (low d κ).table.pk = κ.table.pk) (B)
    (sound : ∀ v A i, Gives (okBelow (trueAsk v i.1.rho A)) (Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i)) :
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((Release.Five.sums R C H Graupel.Release.Marks.given pass low).run
      ((passing (Graupel.Release.passing (Reductions.toHeld R (Sign.Output × List Done)) (Up.Keys E)) Ask.isOra any (none, []) id
        fun d s => pure ⟨tab d s.T, disks d s.d, s.y⟩).run ((passing (Graupel.Release.Marks.guard R) Ask.isOra any (none, []) id
          fun (d : D) s => pure (low d s.1, s.2)).run B))) ≤
      (game (Graupel.Release.Marks.sign C E) Sign.Call.isOra fun d s => (true, (shift d s.1.1, s.1.2), s.2)).chance
        ((passing (Graupel.Release.toSign R C H Sign.Output) Up.Held.Call.isOra any none down fun d s => pure (tab d s.1, s.2)).run
          ((passing (Reductions.toHeld R Sign.Output) Ask.isOra any none id fun d s => pure ⟨tab d s.T, disks d s.d, s.y⟩).run B)) := by
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  refine (Release.Five.chance_sums ..).trans_le ((chance_passing _ _ (Release.Relayed.profile_moved R) (Release.Relayed.only_moved R)
    _ _ _ _ _).trans_le ((chance_passing _ _ (profile_guard R) (fun _ => trivial) _ _ _ _ _).trans_le ?_))
  refine le_of_le_of_eq ?_ (chance_passing _ _ (Graupel.Release.counts_toSign R C H Sign.Output).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_passing _ _ (counts_held (R := R) (look := fun (a : Sign.Output) _ _ => a)).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine late_compare' (leftPart C R H) (rightPart C R H) B (fun t => above C R H (fun z => t (.inl z)) fun z => t (.inr z))
    (fun t => beneath C R H (fun z => t (.inl z)) fun z => t (.inr z)) (left_eq C R H) (right_eq C R H)
    (fun _ => aboveMove R H pass low disks tab _ _) (fun _ => beneathMove R H disks tab down shift _ _) (fun _ => .rfl)
    (fun _ => .rfl) fun t => ?_
  exact worth R H pass low disks tab down shift _ _ fits cap table keys pk B sound
end Known
theorem known : Known := fun E _ T N C fits B sound => Known.known_le (rosters E T N C) 0 Change.passes Change.low (·.disks E T N C 0)
  Change.below Change.shift shifted fits le_rfl (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (seedOf_add κ.x d.seed).symm) (fun _ _ => ⟨rfl, rfl⟩) B sound
end Graupel.Tamper.Strong
