import MoulinMajority.Sealed.OnBytes.Witness.FallsStatement
import MoulinMajority.Sealed.OnBytes.Witness.Wins
/-! # Each guess can be right -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

/-- A guess that is right after the set-up at one table is right with a chance above 0. -/
theorem exposed {G : Setup} {V : Type} {N : Setting G V} {o y} (m : y ∈ (fixed o (onBytes N).setup).support) (a : Guess)
    (h : fixed o ((found a (asRead ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩)).via N.oracle) = .pure True) :
    0 < exposureOnBytes N fun _ => pure a := by
  rw [exposureOnBytes, reach, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (octet_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind, Model.play, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩),
    (PMF.mem_support_bind_iff ..).2 ⟨y, m, (PMF.mem_support_pure_iff ..).2 rfl⟩, ?_⟩, by simp⟩
  dsimp only
  rw [fixed_bind]
  erw [h]
  rw [PMF.pure_bind]
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, fun _ _ _ _ _ _ _ _ u => by simp [asRead] at u⟩).symm
theorem key_falls : ∃ (G : Setup) (N : Setting G Unit) (no : ℕ), G.Ok ∧ N.Apart ∧ G.n = 3 ∧ G.corrupt = ∅ ∧
    Law.Calls Sessions.startsBatch N.form.driver 0 ∧ 0 < exposureOnBytes N fun _ => pure (.key no 0) := by
  obtain ⟨key, xs, l, w, s, cy, home, t0, -, hfit, no, m, -⟩ := Seen.keyed fineTable fun _ _ _ _ => rfl
  obtain ⟨numbered, apart⟩ := apart_bytes
  let N : Setting (trio 1) Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive l : Sessions.Moves _ _), fun _ _ => 3, 0, numbered, fun _ => []⟩
  let o : (z : Octet (trio 1)) → Octet.Ans (trio 1) z := fun | .inl z => fineTable z | .inr (.inl f) => ofBytes f 0 | .inr (.inr x) => x.law.support_nonempty.some
  let kept := s.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  have e : N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive l := Functor.map_map (f := Prog _ _) ..
  have mk : key ∈ kept.map (·.2.1) := by
    obtain ⟨v, hv⟩ := hfit.2.2.1 ⟨0, by decide⟩ (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp [home]⟩, rfl⟩
  obtain ⟨n, en⟩ := List.getElem?_of_mem mk
  refine ⟨trio 1, N, n, trio_ok 1, apart _ _ (trio_ok 1) rfl, rfl, rfl, e ▸ Law.calls_map.2 (no ▸ drive_calls startsBatch l),
    exposed (o := o) (y := ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ())) ?_ _ ?_⟩
  · show _ ∈ (fixed o (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, fixed_via _ fineTable o fun _ => rfl, e, Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · show fixed o (Prog.via _ ((kept.map (·.2.1))[n]?.elim _ _)) = _
    rw [en]
    refine congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, ?_⟩)
    · simp [Common.size]
    · simp [Common.size]
    · rw [t0, show o (.inl (Ora.a key.rho)) = (0 : Mat) from rfl]; funext k; simp [Common.image, Mat.app, modq, ringMul]
theorem secretFalls : SecretFalls := by
  refine ⟨?_, key_falls⟩
  obtain ⟨G, N, n₀, M₀, S₀, o, f, ap, y, my, key, -, -, f0, full, all, -⟩ := met
  obtain ⟨j, mj⟩ : (G.members N.home \ G.corrupt).Nonempty := by
    have ok := f.1.2 N.home
    have := card_sdiff_add_card_inter (G.members N.home) G.corrupt
    rcases ok.2.2 with e | e
    · rw [e, empty_inter, card_empty] at full; omega
    · refine card_pos.1 ?_
      unfold Setup.f at *; omega
  obtain ⟨-, -, m, sh⟩ := all j mj
  simp only [Sessions.share, State.share, if_pos m, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at sh
  obtain ⟨z, mz, ez, -⟩ := sh
  obtain ⟨no, e⟩ := List.getElem?_of_mem mz
  have hj : ¬ (asRead (N := N) ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩).log.Corrupt j := fun c =>
    (mem_sdiff.1 mj).2 (by simpa [Log.Corrupt, asRead] using c)
  exact ⟨G, N, n₀, M₀, S₀, no, both fun k => (z.2.2 k).1, fun k => (z.2.2 k).2, f, ap, f0, full,
    exposed my _ (congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, rfl⟩)), exposed my _ (congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, fun _ => rfl⟩))⟩
end MoulinMajority.Sealed.OnBytes
