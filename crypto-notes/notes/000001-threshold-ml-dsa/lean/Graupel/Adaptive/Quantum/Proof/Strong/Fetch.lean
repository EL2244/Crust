import Graupel.Adaptive.Quantum.Proof.Strong.SmudgeTrack
/-! # Unlock strings may be fetched at the corruption, below the signer that notes picked points -/
noncomputable section
namespace Graupel.Falls.Sums.Marked
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Sums.Steady (Both reshown host_both fetch)
open Graupel.Proof.Hops.Tool.Hyb (val_map)
open Graupel.Proof.Whole (costs_map costs_add costs_call costs_elim)
open Graupel.Release.Marks (Points)
open scoped ENNReal
set_option exponentiation.threshold 500
variable {σ σ' : Type} {g : (z : Top) → z.Ans engine} (X : Sides g σ σ') (E : Evaluator) (n : ℕ)

theorem quiet_fetch (i : Party) : ∀ (l : List Place) (h : Held), Whole.Costs (Whole.sided loud 0) (l.foldlM (fetch i) h) 0
  | [], _ => trivial
  | z :: l, h => by
    rw [List.foldlM_cons]
    refine costs_add (n := 0) (m := 0) ?_ fun _ => quiet_fetch i l _
    unfold fetch
    split
    · split_ifs
      exacts [costs_map (costs_call _ le_rfl), trivial]
    · trivial
variable (x : Call) (a : Table × Tries Own × Held) (named : ∀ τ h, a.2.1.kept τ = some h → h.x.τ = τ) (s : σ) (p : Points)
include named
theorem track_late (F) : val X.K' F ((Sums.toSign E n).host x a) (X.e s p) =
    val X.K (fun r w => F r (X.e w (tracked g x r.1 (X.view s) (X.view w) p))) ((Sums.toSign E n).host x a) s :=
  ((val_map ..).trans (X.track E a.1 n x named a.2.2 s p _)).trans (Eq.symm (val_map X.K _ ((calling E a.1).serve E a.1 n x a.2) (fun r => (r.1, a.1, r.2)) s))
theorem track_early (F) : val X.K' F ((Steady.toSign E n).host x a) (X.e s p) =
    val X.K (fun r w => F r (X.e w (tracked g x r.1 (X.view s) (X.view w) p))) ((Steady.toSign E n).host x a) s := by
  cases x
  case look z =>
    refine X.quiet (costs_map ?_) F s p
    split_ifs
    exacts [costs_map (costs_elim (costs_call _ le_rfl) fun _ => trivial), trivial]
  case fall i =>
    refine X.quiet (costs_add (n := 0) (m := 0) (costs_map (quiet_serve E a.1 n (.fall i) nofun nofun _)) fun r => ?_) F s p
    split_ifs
    exacts [costs_map (quiet_fetch ..), trivial]
  all_goals exact track_late X E n _ a named s p F
omit named
theorem tracked_reshown (r) (s w : Inside) (u u') : tracked g x r (reshown u s) (reshown u' w) p = tracked g x r s w p := by
  cases x <;> first | rfl | cases r <;> rfl
variable (g) (g₀ : (z : Place) → z.Ans)
theorem fetch_worth (one : 1 ≤ n) (B) : ((Strong.sign.fix g).under (Sums.toSign E n) g₀).worth B ≤
    ((Strong.sign.fix g).under (Steady.toSign E n) g₀).worth B := by
  let M := Strong.sign.fix g; let X := fixedly g g₀
  let L := Sums.toSign E n; let L' := Steady.toSign E n
  have plain : signer g true = fun x s => fixed g (Signer.hosting caps (Sign.signing caps engine)
    (fun k => Signer.real caps engine (fun z => call (Sum.inl (Sum.inl z))) k.1.D) (·.1.pk) x s) := funext₂ fun _ _ => Up.host_on ..
  refine (Up.first_under M L g₀ _).trans_le (le_of_le_of_eq (avg_le_avg fun y m => ?_) (Up.first_under M L' g₀ _).symm)
  have start : y.2.1.2 = ((.start, ()), .start) := by
    have e : M.first = _ := (congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans ((fixed_map ..).trans (congrArg _ (fixed_map ..)))
    rw [e] at m
    obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
    rfl
  have first (F) : val (Up.beside g₀ M.host) F (L.first y.1) y.2 = F (y.1, .above (Up.Sums.tableOf g y.1), .start, .start) y.2 :=
    have r {δ} (f : δ → _ → ℝ≥0∞) := X.reads.2.yields f
    (r _ _ _ _).trans ((r _ _ _ _).trans ((r _ _ _ _).trans (val_ret ..)))
  refine (first _).trans_le (le_of_le_of_eq ?_ (first _).symm)
  refine val_le_rel (h := (M.under L g₀).host) (fin := (M.under L g₀).fin) (h' := (M.under L' g₀).host) (fin' := (M.under L' g₀).fin)
    (fun a b => Both n a.1 b.1 (a.2.1, b.2.1) ∧ a.2.2 = b.2.2) ?_ ?_ _ _ _ ⟨⟨_, fun _ => none, fun _ => ∅, fun _ => ∅, rfl, ?_, one,
      fun _ => Subset.rfl, fun _ => Subset.rfl, nofun, nofun, nofun, fun _ _ => rfl, fun _ _ _ => ⟨rfl, (ite_self _).symm⟩⟩, rfl⟩
  · rintro o ⟨a, s, p⟩ ⟨b, s', _⟩ ⟨⟨_, _, _, u', _, r, _⟩, rfl⟩
    obtain rfl : s' = reshown u' s := r.1
    exact (val_ret ..).trans_le (le_of_le_of_eq (b := M.fin o (reshown u' s, p)) le_rfl (val_ret ..).symm)
  · rintro x ⟨a, s, p⟩ ⟨b, s', _⟩ G G' ⟨r, rfl⟩ l
    have ⟨W, _, _, u', e, t, k⟩ := r
    obtain rfl : s' = reshown u' s := t.1
    obtain rfl : b = _ := e
    refine ((Up.avg_under M L g₀ ..).trans (track_late X E n x a (fun τ h c => (k.kept τ h c).1) s p _)).trans_le (le_of_le_of_eq ?_
      ((Up.avg_under M L' g₀ ..).trans (track_early X E n x (a.1, a.2.1, { a.2.2 with written := W }) (fun τ h c => (k.kept τ h c).1) (reshown u' s) p _)).symm)
    simp only [X, fixedly, plain]
    refine host_both E x a _ r _ _ ?_
    rintro ⟨⟨y, a'⟩, w⟩ ⟨⟨_, b'⟩, w'⟩ ⟨rfl, r'⟩
    have ⟨_, _, _, u₂, _, t', _⟩ := r'
    obtain rfl : w' = reshown u₂ w := t'.1
    exact l _ _ _ ⟨r', (tracked_reshown ..).symm⟩
  · obtain ⟨i, ⟨k, _⟩, p⟩ := y
    obtain rfl := start
    exact ⟨rfl, rfl, rfl⟩
end Graupel.Falls.Sums.Marked
namespace Graupel.Adaptive.Strong
open Function Common Common.Hop Graupel.Falls Graupel.Proof
theorem fetches : Fetches := fun E n B one _ => by
  have : ∀ z : Sums.Place ⊕ Sign.Top, Countable (Two Sums.Place.Ans (Sign.Top.Ans engine) z) := fun
    | .inl z => Wide.prf_countable (.coins z.j z.string z.u z.x)
    | .inr z => Up.Sums.top_countable z
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (ν := laws Sums.Place.law (Sign.Top.dist engine)) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g => ?_
  exact (congrArg (·.worth B) (Up.fix_comp ..)).trans_le (le_of_le_of_eq (Sums.Marked.fetch_worth _ E n _ one B)
    (congrArg (·.worth B) (Up.fix_comp ..)).symm)
end Graupel.Adaptive.Strong
