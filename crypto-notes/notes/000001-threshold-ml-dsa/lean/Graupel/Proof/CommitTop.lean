import Graupel.Proof.CommitLate
import Graupel.Proof.CommitPart
import Graupel.Proof.CommitStray
import Graupel.Proof.Layer.All
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (Game Layer Gains onBelow onSide)
open Common.Hop (Caller)
open Graupel.Proof.Hops (tools)
open scoped ENNReal
variable {S : Setup} (B : Caller (Call.Reply S)) {n : ℕ} (u : Law.Calls Call.tests (B ()) n) {v : Gains}
  (hv : v.Bounds Call.isOra B)

theorem eSeal_nonneg (S : Setup) : 0 ≤ eSeal S := by unfold eSeal; positivity
def isAsk : KCall S → Bool | .ask .. => true | _ => false
include u hv
theorem late_near : Near ((real S).chance B) ((late S).chance B) (v.hideX 1 n (eSeed S)) (v.hideE 1 n (eSeed S) + twoSeeds S) := by
  have pro : (toKeyed S).Profile Call.isOra isAsk fun k => max k 1 := fun x s k => by
    rcases x with (z | z) | _ | _ | _ <;> try cases k
    · exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    · exact ⟨call (Sum.inl (Keyed.Call.ask z.2 z.1)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  have own : (toKeyed S).Own Call.isOra (onBelow isAsk) B n := by
    refine own_of_calls (toKeyed S) _ _ Call.tests (fun _ => trivial) (fun x s k => ?_) (fun _ _ => trivial) u
    rcases x with z | ⟨h, st, y⟩ | h | _
    · exact (k rfl).elim
    · simp only [toKeyed]; split
      · split_ifs
        exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      · trivial
    · simp only [toKeyed]; split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · exact ⟨le_rfl, fun _ => trivial⟩
  have pass := (tools.passes _ _ _ _ _ _ _ _ (toKeyed S) _ _ _ pro).1 ⟨fun _ => .new⟩ B v n own hv
  have := tools.keyed Seed (Handle S) S.Stem (Values S) (may S) (fun _ => unif (Value S)) S.runs ((toKeyed S).run B) _
    (fun st => le_trans (Finset.card_le_card_of_injOn (t := Finset.univ) Prod.snd (fun _ _ => Finset.mem_univ _)
      fun a ha b hb e => Prod.ext ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2) e) (by simp))
    (by convert pass using 2 with x; cases x <;> rfl)
  simp only [Gains.under, max_self, one_mul, zero_add, card_seed, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ'] at this
  exact (Real.sqrt_le_sqrt (real_le B)).trans (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add (late_le B) le_rfl) le_rfl this)
theorem strayed_le : (strayed S).chance B ≤ max 0 (v.search 1 n (eSeal S)) := by
  have one (σ : Handle S → Dig) : wins (Mid.dist S) (logHost σ) (fun _ s => decide (Found σ s.2)) (B ())
      ((.start S, fun _ => none), []) (fun _ => none) ≤ .ofReal (max 0 (v.search 1 n (eSeal S))) := by
    have pro : (planted σ).Profile Call.isOra (fun _ => false) fun _ => 1 := fun x s hx => by
      rw [show (planted σ).host x s = _ from late_via _ _ _ _ _ x s]
      refine late_profile (fun _ _ => ?_) (fun _ _ => ?_) _ _ x s hx <;> exact ⟨le_rfl, fun _ => trivial⟩
    have own : (planted σ).Own Call.isOra (onSide watch) B n := by
      refine own_of_calls (planted σ) _ _ Call.tests (fun _ => trivial) (fun x s hx => ?_) (fun _ _ => trivial) u
      rw [show (planted σ).host x s = _ from late_via _ _ _ _ _ x s, ← mul_one x.tests.toNat]
      exact late_calls _ (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _ x s hx
    have := ((tools.collides _ _ _ _ (planted σ) Call.isOra watch B).2 v 1 n pro hv).2 (rare σ) (eSeal S) (eSeal_nonneg S)
      (by rintro (z | k) w; exacts [absurd w (by simp [watch]), rare_le σ k]) own
    rw [← ENNReal.ofReal_toReal (wins_ne_top _ _ _), ← chance_wins]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) this)
    simp only [Game.logged, planted, Game.on, raise_lower]
    rfl
  rw [strayed, boxed, chance_wins]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_left ..) ((plant_le _ _ _).trans
    ((avg_mono _ fun σ => (log_le σ _).trans (one σ)).trans (avg_const ..).le))
omit B u hv
theorem steps : Steps := fun _ B _ u =>
  ⟨fun _ hv => ⟨late_near B u hv, strayed_le B u hv⟩, clashed_le B u, guard_le B, fun _ _ => part_near B u⟩
theorem twoSeeds_nonneg (S : Setup) : 0 ≤ twoSeeds S := by unfold twoSeeds; positivity
theorem twoSeals_nonneg (S : Setup) (n : ℕ) : 0 ≤ twoSeals S n := by unfold twoSeals; positivity
theorem bound : Bound := fun S B n v x e u hv hx h1 h2 h3 => by
  obtain ⟨a, b, c, d⟩ := steps S B n u
  have t := add_nonneg (le_max_left 0 (v.search 1 n (eSeal S))) (twoSeals_nonneg S n)
  have m := chains.1 _ _ _ (c.trans (add_le_add le_rfl (add_le_add (a v hv).2 b)))
  have s := add_nonneg h1 (twoSeeds_nonneg S)
  simpa only [add_zero] using chains.2.1 _ _ _ _ _ _ _ (chance_nonneg ..) (add_nonneg (chance_nonneg ..) h3) (add_nonneg s t) h2
    (chains.2.1 _ _ _ _ _ _ _ (chance_nonneg ..) (add_nonneg (chance_nonneg ..) t) s le_rfl (a v hv).1 m) (d x e hx)
theorem knows : Knows := fun S g s => by
  refine ⟨fun st c n r m => ?_, fun h st b r m y e w => ?_, fun f h st v v' => ?_⟩
  · unfold State.test at m
    split_ifs at m with b
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
      exact ⟨fun _ => rfl, nofun⟩
    · have b' : ¬ s.Bars st c n := fun u => b ⟨rfl, u⟩
      refine ⟨fun w => absurd (.inl w) b', fun x e => ?_⟩
      unfold State.read at m
      cases p : s.place st n with
      | inl y =>
        rw [p] at m
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
        simp only [passes, Option.ite_none_right_eq_some, Option.some.injEq] at e
        obtain ⟨h, a, o⟩ := place_inl p
        exact .inl ⟨h, a, e.1 ▸ e.2 ▸ o⟩
      | inr k =>
        rw [p] at m
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
        simp only [passes, Option.ite_none_right_eq_some, Option.some.injEq] at e
        exact .inr ⟨by rw [← e.2, ← e.1, ← place_stem p], fun w => b' (.inl w), fun h y o => b' (.inr ⟨⟨h, y, o⟩, by simp [p]⟩)⟩
  · by_cases ok : s.stage h = .new ∧ S.kind st = h.1
    · rw [lot_new ok.1 ok.2] at m
      obtain ⟨c, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
      obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
      cases e
      simp [State.sealAt, w]
    · rw [lot_no ok] at m
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
      cases e
  · simp only [lastHost, lateHost, Functor.map_map]; rfl
end Graupel.Proof.Commit
