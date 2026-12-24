import Refine.MoulinSealedBound.Witness.Met
import Refine.MoulinSealedBound.Witness.Idle
/-! # A share can be guessed, and wide caps can be met -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}

open Common.Hop MoulinMajority.Witness MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (mine drive drive_calls isStart startsBatch share)
set_option exponentiation.threshold 2100
theorem falls : Falls := fun wide => by
  obtain ⟨g, key, xs, z, home, len, no, st, m, all⟩ := Short.keys
  let N : Setting quad Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 3, 0,
    Refine.Moulin.Witness.committeeBytes 4 0, fun _ => List.ofFn (0 : Dig)⟩
  have suits : Suits N := ⟨quad_laid, by
    rw [show N.home = 0 from rfl, quad_on0, card_univ, Fintype.card_fin]; exact Refine.Moulin.Witness.committee_formed (n := 4) 0 (by norm_num),
    fun _ => List.length_ofFn, wide⟩
  let kept := z.2.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  let j : Party quad := ⟨1, by decide⟩
  obtain ⟨v, u⟩ := all j (by rw [quad_on0]; decide)
  have mk : (j, key, v) ∈ kept := List.mem_filter.2 ⟨u, by simp [home]⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 mk
  let d : Refine.Moulin.Drawn := fun | .inl z => g z | .inr f => ofBytes f 0
  refine ⟨quad, N, Refine.Moulin.Witness.scheme, .modQ n fun k => (v k).2, suits, Refine.Moulin.Witness.sized, ⟨_, mem_singleton_self _⟩, fun r => chance_pos _ r _ _ d ?_⟩
  let o := table (G := quad) (tablesOf Refine.Moulin.Witness.scheme r d)
  have drawn : ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()) ∈ (fixed o (onBytes N).setup).support := by
    show _ ∈ (fixed o (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, fixed_via _ g o fun _ => rfl]
    rw [show N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive xs from Functor.map_map (f := Prog _ _) .., Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  rw [idle]; erw [fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, drawn, ?_⟩
  refine (PMF.mem_support_pure_iff ..).2 (eq_true ⟨⟨j, ?_, (j, key, v), ?_, rfl, fun _ => rfl⟩, fun _ _ _ _ _ _ _ _ m => by simp at m⟩).symm
  · intro h; obtain ⟨i, hi, e⟩ := List.mem_map.1 h; cases e; exact absurd (mem_toList.1 hi) (by decide)
  · simp [mine, List.getElem?_map, hn]
def big : Setup := ⟨4, 2 ^ 62, 1, 2 ^ 59, 1, 2 ^ 64, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
/-- The same committee with wide caps: each set-up of at most 108 moves fits beside 2^128 calls and 2^59 steps. -/
theorem big_fits (wide : System.Platform.numBits = 64) (N : Setting big Unit) (h0 : N.home = 0) (hc : N.committee = Refine.Moulin.Witness.committeeBytes 4 0)
    (hn : ∀ k, (N.name k).length = 64) (a : Law.Calls startsBatch N.form.driver 0) (b : ∀ c, Law.Calls c N.form.driver 108) :
    Suits N ∧ Fits N.form 108 108 108 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) := by
  refine ⟨⟨⟨quad_ok, quad_laid.dense⟩, ?_, hn, wide⟩, quad_ok, ⟨a, b _, b _, b _, by norm_num [big], by norm_num [big], by norm_num [big]⟩,
    ⟨by norm_num [big], by norm_num [big], by norm_num [big], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, big]⟩
  rw [h0, hc, show #(big.members 0) = 4 from (congrArg card quad_on0).trans (by rw [card_univ, Fintype.card_fin]; rfl)]
  exact Refine.Moulin.Witness.committee_formed (n := 4) 0 (by norm_num)
theorem roomy : Roomy := fun wide =>
  let N : Setting big Unit := ⟨.ret ((), fun _ => false), fun _ _ => 3, 0, Refine.Moulin.Witness.committeeBytes 4 0, fun _ => List.ofFn (0 : Dig)⟩
  have h := big_fits wide N rfl rfl (fun _ => List.length_ofFn) trivial fun _ => trivial
  ⟨big, N, 108, 108, 108, h.1, ⟨_, mem_singleton_self _⟩, h.2⟩
end Refine.MoulinSealedBound
