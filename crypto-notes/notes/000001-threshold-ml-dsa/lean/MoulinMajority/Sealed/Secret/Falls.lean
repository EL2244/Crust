import MoulinMajority.Sealed.Secret
import MoulinMajority.Sealed.Witness.Met
import MoulinMajority.Sealed.Witness.Forks
/-! # The game on secrets can be won -/
noncomputable section
namespace MoulinMajority.Sealed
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
open MoulinMajority.Witness MoulinMajority.Witness.More Seen in
theorem key_falls : ∃ (G : Setup) (D : Form G Unit) (o : _) (key : KeyInfo) (no : ℕ), G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧
    Right (D := D) o key no [.key no 0] := by
  obtain ⟨key, -, l, w, s, c, home, t0, -, -, no, m, -, sh⟩ := keyed fineTable fun _ _ _ _ => rfl
  have mk : key ∈ (pubOf s key).1 := by
    have := sh ⟨0, by decide⟩
    simp only [State.share, Task.parties, mem_univ, if_true, Option.map_eq_some_iff] at this
    obtain ⟨x, hx, -⟩ := this
    have e := List.find?_some hx
    replace e := of_decide_eq_true e
    exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hx, decide_eq_true e.2⟩, e.2⟩
  obtain ⟨n, e⟩ := List.getElem?_of_mem mk
  refine ⟨trio 1, form l key (mute _), table fineTable 0, key, n, trio_ok 1, rfl, rfl, Law.calls_map.2 (no ▸ Sessions.drive_calls Sessions.startsBatch l),
    _, play_mem _ rfl (z := (w, s)) m (pure ()), e, (fun _ _ _ _ _ _ _ _ u => by cases u), fun a u => ?_⟩
  cases List.mem_singleton.1 u
  show fixed _ ((pubOf s key).1[n]?.elim _ _) = _
  rw [e]
  refine congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, ?_⟩)
  · simp [size]
  · simp [size]
  · rw [t0, show table fineTable 0 (.inl (Box.Ora.a key.rho)) = (0 : Mat) from rfl]; funext k; simp [Common.image, Mat.app, modq, ringMul]
theorem canFall : SecretCanFall := by
  refine ⟨?_, key_falls⟩
  obtain ⟨G, D, n₀, M₀, S₀, o, f, y, my, key, -, -, f0, full, all⟩ := met
  obtain ⟨j, mj⟩ : (G.members key.committee \ G.corrupt).Nonempty := by
    have ok := f.1.2 key.committee
    have := card_sdiff_add_card_inter (G.members key.committee) G.corrupt
    rcases ok.2.2 with e | e
    · rw [e, empty_inter, card_empty] at full; omega
    · refine card_pos.1 ?_
      unfold Setup.f at *; omega
  obtain ⟨-, -, m, sh⟩ := all j mj
  simp only [Sessions.share, State.share, if_pos m, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at sh
  obtain ⟨z, mz, ez, ek⟩ := sh
  obtain ⟨no, e⟩ := List.getElem?_of_mem mz
  have hj : ¬ Log.Corrupt (S := layered D) ⟨y.1, G.corrupt.toList.map .corrupt⟩ j := fun c => (mem_sdiff.1 mj).2 (by simpa [Log.Corrupt] using c)
  refine ⟨G, D, n₀, M₀, S₀, o, key, no, both fun k => (z.2.2 k).1, fun k => (z.2.2 k).2, f, f0, full,
    ((), ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩), ?_, ek ▸ place_pub my e, fun _ _ _ _ _ _ _ _ u => by simp at u, ?_⟩
  · rw [Model.play, Hop.fixed_bind]
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, my, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    exacts [congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, rfl⟩), congrArg PMF.pure (eq_true ⟨j, hj, z, e, ez, fun _ => rfl⟩)]
end MoulinMajority.Sealed
