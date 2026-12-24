import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallAmong
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallRerun
/-! # A fall: the shut strings of the party -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (corrupt_at lookup_of_mem lookup_mem coinsAt calm dithers)
variable {w : Both W} {m : ℕ} {j : Party G} {g : Fix G} {K : Lens G} {u : Shelf G} {F : List (Party G)} {σ : Under G} {o : Origin G}
namespace Both
theorem Falls.telling (h : w.Falls m j) {u : Shelf G} (_ : u.sown = w.u.sown) (_ : u.listed = w.u.listed) (st : Stocked (narrow w.g) w.s.names (w.F ++ [j]) u) :
    ∃ new : List ((Label × Mark × Dig × Party G) × Stream), (∀ (c : Bad) z left pads, @acts c G _ W w.g (telling w.F (w.stocked j) j (w.held j))
      { w.stocked j with left := left, pads := pads } (w.d, z, u, w.used) = .pure ((⟨⟩, { w.stocked j with left := left, pads := new ++ pads }), w.d, z, u, w.used)) ∧
    ∀ l y v i P, new.lookup (l, y, v, i) = some P ↔ i = j ∧ (∃ f, ((l, v, j), f) ∈ shutIn w.F (w.stocked j)) ∧ w.s.held.lookup (l, v, j) = some (y, P) := by
  letI := OnBytes.Core.at' w.F
  have hj : j ∉ G.corrupt := mt corrupt_at.1 h.new
  let L := (shutIn w.F (w.stocked j)).filter (·.1.2.2 = j)
  have inL {r} : r ∈ L ↔ r ∈ shutIn w.F (w.stocked j) ∧ r.1.2.2 = j := by simp only [L, List.mem_filter, decide_eq_true_eq]
  have all (r) : ∃ y, r ∈ L → w.s.held.lookup r.1 = some (sum w.g w.K j r.2.seat.ring r.1.1 r.1.2.1 (among r.2 r.1.1),
      shifted (cellAt w.g (.cover r.1.1 r.1.2.1 j)) (List.replicate 48 0 ++ y)) ∧ (∀ k, Entered (w.stocked j).chest j k (r.2.seat.ring k)) ∧
      ∀ (c : Bad) z, @rights c G _ w.g (truth (w.stocked j) j (w.held j) r.2 r.1.1) (w.d, z, u, w.used) = .pure (y, w.d, z, u, w.used) := by
    by_cases mr : r ∈ L
    swap; · exact ⟨[], fun c => (mr c).elim⟩
    obtain ⟨⟨l, v, k⟩, f⟩ := r
    obtain ⟨mf, rfl⟩ : _ ∧ k = j := inL.1 mr
    obtain ⟨e, n⟩ := h.mem_shut.1 mf
    obtain ⟨y, hd, r⟩ := h.record st e
    exact ⟨y, fun _ => ⟨hd.2.resolve_right fun c => (by have := h.inv.shut_held h.apart.seen hj e n; rw [c.1] at this; cases this), r⟩⟩
  choose y hy using all
  refine ⟨_, fun c z left pads => (@acts_then c _ _ _ _ _ _ _ _ _ _ _ _ (@acts_tell G W j w.g w.K _ c { w.stocked j with left := left } _ _
    (fun _ => @Fits.lit G W _ _ _ c h.fits _ rfl) y L (fun r mr => ⟨(hy r mr).2.2 c z, (hy r mr).2.1⟩) pads)).trans (@acts_pure c ..), ?_⟩
  have out {l y' v i P} (e : ((L.map fun r => ((r.1.1, sum w.g w.K j r.2.seat.ring r.1.1 r.1.2.1 (among r.2 r.1.1), r.1.2.1, j),
      shifted (cellAt w.g (.cover r.1.1 r.1.2.1 j)) (List.replicate 48 0 ++ y r))).reverse).lookup (l, y', v, i) = some P) :
      i = j ∧ (∃ f, ((l, v, j), f) ∈ shutIn w.F (w.stocked j)) ∧ w.s.held.lookup (l, v, j) = some (y', P) := by
    obtain ⟨⟨⟨l', v', k⟩, f⟩, mr, e⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem e))
    obtain ⟨n, rfl⟩ : _ ∧ k = j := inL.1 mr
    cases e
    exact ⟨rfl, ⟨f, n⟩, (hy _ mr).1⟩
  refine fun l y' v i P => ⟨out, ?_⟩
  rintro ⟨rfl, ⟨f, mf⟩, e₂⟩
  have mr : ((l, v, i), f) ∈ L := inL.2 ⟨mf, rfl⟩
  cases e₂.symm.trans (hy _ mr).1
  rcases c : List.lookup _ _ with _ | P'
  · exact absurd (List.lookup_eq_none_iff.1 c _ (List.mem_reverse.2 (List.mem_map_of_mem mr))) (by simp)
  · cases e₂.symm.trans (out c).2.2; rfl
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
