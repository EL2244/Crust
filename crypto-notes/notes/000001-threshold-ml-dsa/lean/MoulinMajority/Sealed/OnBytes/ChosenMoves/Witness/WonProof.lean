import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.WonStatement
import MoulinMajority.Sealed.OnBytes.Witness.Wins
/-! # From the run that signs to a chance above 0 -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
theorem octet_support {G : Setup} (o : (z : Octet G) → Octet.Ans G z) (z) : o z ∈ (Octet.law G z).support := by
  rcases z with z | f | x | x
  · exact OnBytes.octet_support (G := G) (fun | .inl z => o (.inl z) | .inr (.inl f) => o (.inr (.inl f)) | .inr (.inr x) => x.cut 0) (.inl z)
  · cases f <;> exact PMF.mem_support_uniformOfFintype _
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact PMF.mem_support_uniformOfFintype _
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
theorem won_of (h : Signs) : Won := by
  obtain ⟨G, T, K, g, f, s, l, key, ρ, no, msg, rid, σ, a, a', ok, sz, ev, co, fl, ne, -, -, -, h⟩ := h
  obtain ⟨y, mV, mS, ⟨r', -, rn⟩, -, -, -, -, -, -, -, -, -, -, -, msg', all⟩ := h 0
  refine ⟨G, T, K, fun _ => (fun _ => (key, msg', σ)) <$> telling K l, ok, sz, ev, co, fl, fun ⟨R, win⟩ m => ?_⟩
  obtain ⟨my, w⟩ : y ∈ (fixed (tableWith g f s 0) (R.play G.corrupt fun _ => telling K l)).support ∧
      fixed (tableWith g f s 0) ((win (key, msg', σ) (RealKem.plain (asRead y.2))).via (oracle (fun _ => []) fun _ => [])) = .pure True := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨mS, all _ (by simp)⟩, ⟨mS, all _ (by simp)⟩, ⟨mV, all _ (by simp)⟩, ⟨mV, all _ (by simp)⟩]
  dsimp only
  rw [Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (octet_support (tableWith g f s 0))
    (MoulinMajority.Witness.walk_of_mem_fixed (tableWith g f s 0) _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [Hop.fixed_map, Model.game, Hop.fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨((key, msg', σ), y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, Hop.fixed_bind] at my ⊢
    obtain ⟨z, ms, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨z, ms, ?_⟩
    dsimp only at my ⊢
    rw [MoulinMajority.Threshold.serve_map', Hop.fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · dsimp only
    rw [Hop.fixed_map, w]
    exact (PMF.mem_support_map_iff ..).2 ⟨True, by simp, eq_true ⟨trivial, _, _, ne, rn⟩⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
