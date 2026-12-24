import MoulinHelped.Sealed.Secret
import MoulinHelped.Sealed.Witness.Idle
/-! # The game on secrets can be won -/
noncomputable section
namespace MoulinHelped.Sealed
open MoulinMajority
open Classical Finset Common Common.Threshold Moulin.Proof

theorem place_pub {G : Setup} {V : Type} {D : Form G V} {o y} (m : y ∈ (fixed o (layered D).setup).support) {j} {no : ℕ} {z : Party G × KeyInfo × Vals} (e : (y.2.1 j).1.1[no]? = some z) :
    y.1.1[no]? = some z.2.1 := by
  have m : y ∈ (fixed o (_ >>= _)).support := m
  rw [Hop.fixed_bind] at m
  obtain ⟨⟨⟨v, keep⟩, w⟩, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨K, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨h, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  cases (PMF.mem_support_pure_iff ..).1 m
  simp only [Sessions.mine, List.getElem?_map, Option.map_eq_some_iff] at e ⊢
  obtain ⟨x, hx, rfl⟩ := e
  exact ⟨x, hx, by split_ifs <;> rfl⟩
open MoulinHelped.Fast.Witness (duoC duoC_on0) in
theorem canFall : SecretCanFall := by
  obtain ⟨D, o, f, ho, y, my, key, -, t0, home, -, -, -, all⟩ := met_zero
  obtain ⟨j, mj⟩ : (duoC.members key.committee \ duoC.corrupt).Nonempty := ⟨⟨1, by decide⟩, by rw [home, duoC_on0]; decide⟩
  obtain ⟨-, -, m, sh⟩ := all j mj
  simp only [Sessions.share, State.share, if_pos m, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at sh
  obtain ⟨z, mz, ez, ek⟩ := sh
  obtain ⟨no, e⟩ := List.getElem?_of_mem mz
  have hj : ¬ Log.Corrupt (S := layered D) ⟨y.1, duoC.corrupt.toList.map .corrupt⟩ j := fun c => (mem_sdiff.1 mj).2 (by simpa [Log.Corrupt] using c)
  have pub : y.1.1[no]? = some key := ek ▸ place_pub my e
  have right (a) (u : a ∈ [Guess.key no 0, .modP no (both fun k => (z.2.2 k).1), .modQ no fun k => (z.2.2 k).2]) :
      fixed o (found (D := D) a ⟨⟨y.1, duoC.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩) = .pure True := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl
    · show fixed _ (y.1.1[no]?.elim _ _) = _
      rw [pub]
      refine congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, ?_⟩)
      · simp [size]
      · simp [size]
      · rw [t0, show o (.inl (Box.Ora.a key.rho)) = (0 : Mat) from ho _]; funext k; simp [Common.image, Mat.app, modq, ringMul]
    exacts [congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, rfl⟩), congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, fun _ => rfl⟩)]
  refine ⟨duoC, D, _, _, _, o, key, no, _, _, f, by rw [home]; decide, by rw [home, duoC_on0, univ_inter]; rfl,
    ⟨((), ⟨⟨y.1, duoC.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩), ?_, pub, fun _ _ _ _ _ _ _ _ u => by simp at u, right⟩,
    fun a u => at_once o found a my (right a u)⟩
  rw [Model.play, Hop.fixed_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨y, my, (PMF.mem_support_pure_iff ..).2 rfl⟩
end MoulinHelped.Sealed
