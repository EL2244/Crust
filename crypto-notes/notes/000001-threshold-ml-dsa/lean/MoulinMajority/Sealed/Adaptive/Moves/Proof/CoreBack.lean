import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreBase
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {W : Gear G} {g : Fix G}

/-! # The logs of the service only grow -/
/-- The later state s' holds the logs of s. -/
structure Holds (s s' : Mid G) : Prop where
  (seen : s.seen ⊆ s'.seen) (made : s.ring.made <+: s'.ring.made) (tried : s.ring.tried ⊆ s'.ring.tried) (rks : s.rks ⊆ s'.rks)
  clashed : s'.clashed = false → s.clashed = false
theorem Holds.refl (s : Mid G) : Holds s s := ⟨List.Subset.refl _, List.prefix_rfl, List.Subset.refl _, List.Subset.refl _, id⟩
theorem Holds.sound {s s' : Mid G} (h : Holds s s') (a : s'.Sound) : s.Sound :=
  ⟨a.1.sublist (h.made.sublist.map _), fun c m u => a.2.1 c (h.made.subset m) (h.tried u), h.clashed a.2.2⟩
theorem Holds.apart {s s' : Mid G} (h : Holds s s') (a : s'.Good) : s.Good := ⟨Seen.Apart.mono a.1 h.seen, h.sound a.2⟩
theorem Holds.clean {s s' : Mid G} (h : Holds s s') (a : s'.Clean) : s.Clean := fun x m y m' => a x (h.rks m) y (h.rks m')
theorem holds_does (i : Party G) (x : Wish G) (s : Mid G) : Holds s (does W g true true true i x s).2 := by
  have r := Holds.refl s
  cases x with
  | old κ x => cases x with
    | hash | nonce => exact { r with seen := List.subset_cons_self .. }
    | ora => exact r
    | pub => rw [does_pub]; exact r
    | tag => rw [does_tag]; exact { r with }
    | check => rw [does_check]; exact r
    | due => rw [does_due]; exact r
    | expects => rw [does_expects]; exact r
    | seeds => rw [does_seeds]; split; exacts [r, { r with }]
    | runKey =>
      rw [does_runKey]; split; · exact r
      unfold Mid.listed; split <;> exact { r with rks := List.subset_cons_self .. }
    | close =>
      rw [does_close]; split; · exact r
      unfold Mid.closed; split; exacts [r, { r with }]
  | cts c => exact { r with seen := List.subset_cons_self .. }
  | context => exact r
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _
    exacts [{ r with made := List.prefix_append .. }, r]
  | flow j h rid out R =>
    obtain ⟨n, t, e⟩ := s.toChest.enter_eq W i j h
    obtain ⟨a, b, e'⟩ := (s.entered W i j h rid R).toChest.judge_eq i j h rid
    rw [does_flow]; dsimp only; rw [e']; unfold Mid.entered; rw [e]
    split_ifs <;> first | exact { r with tried := List.subset_append_left .. } | exact { r with tried := List.subset_append_left .., rks := List.subset_cons_self .. }
  | wide u th => rw [does_wide]; split; exacts [r, { r with }]
theorem holds_runs (i : Party G) (p : Acts G α) (s : Mid G) : Holds s (lefts W g i p s).2 := by
  induction p generalizing s with
  | ret a => exact .refl s
  | draw q k ih => exact ih _ s
  | ask x k ih =>
    rw [lefts, runs_ask]
    have a := holds_does (W := W) (g := g) i x s; have b := ih (does W g true true true i x s).1 (does W g true true true i x s).2
    exact ⟨List.Subset.trans a.1 b.1, a.2.trans b.2, List.Subset.trans a.3 b.3, List.Subset.trans a.4 b.4, a.5 ∘ b.5⟩
theorem apart_runs (i : Party G) (p : Acts G α) (s : Mid G) (h : (lefts W g i p s).2.Good) : s.Good := (holds_runs i p s).apart h
theorem clean_runs (i : Party G) (p : Acts G α) (s : Mid G) (h : (lefts W g i p s).2.Clean) : s.Clean := (holds_runs i p s).clean h
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
