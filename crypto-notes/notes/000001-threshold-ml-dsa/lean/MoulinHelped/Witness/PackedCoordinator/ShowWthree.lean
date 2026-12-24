import MoulinHelped.Witness.PackedCoordinator.ShowWone
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G} {Δ : MoulinMajority.Vals}

variable (t rH T δ i Δ) in
structure StageW (n : ℕ) (h : RoundLog G) (v : View G) : Prop where
  len : h.rounds.length = n
  get : ∀ m < n, ∃ y : View G, h.rounds[m]? = some (sW t rH T δ i Δ (m + 1), y) ∧ y.broadcast = γW t rH T δ i Δ (m + 1) ∧
    y.priv = (hvW t rH T δ i Δ m).priv
  view : v.broadcast = (hvW t rH T δ i Δ (n - 1)).broadcast ∧ v.priv = (hvW t rH T δ i Δ (n - 1)).priv
  last : h.rounds.getLast?.elim {} (·.2) = v

theorem StageW.of_flights {n : ℕ} {h h' : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ n h v) (e : h'.rounds = h.rounds) :
    StageW t rH T δ i Δ n h' v := ⟨e ▸ hs.len, fun m hm => e ▸ hs.get m hm, hs.view, e ▸ hs.last⟩

theorem StageW.snoc {n : ℕ} {h : RoundLog G} (hlen : h.rounds.length = n)
    (hget : ∀ m < n, ∃ y : View G, h.rounds[m]? = some (sW t rH T δ i Δ (m + 1), y) ∧ y.broadcast = γW t rH T δ i Δ (m + 1) ∧
      y.priv = (hvW t rH T δ i Δ m).priv)
    {v' : View G} (hvr : v'.broadcast = (hvW t rH T δ i Δ n).broadcast) (hvp : v'.priv = (hvW t rH T δ i Δ n).priv) {h' : RoundLog G}
    (hh' : h'.rounds = h.rounds ++ [(sW t rH T δ i Δ (n + 1), v')]) : StageW t rH T δ i Δ (n + 1) h' v' := by
  refine ⟨by rw [hh', List.length_append, hlen]; rfl, fun m hm => ?_, ⟨hvr, hvp⟩, by rw [hh']; simp⟩
  rcases (show m < n ∨ m = n by omega) with hm' | rfl
  · obtain ⟨y, hy, hyr, hyp⟩ := hget m hm'
    exact ⟨y, by rw [hh', List.getElem?_append_left (by omega)]; exact hy, hyr, hyp⟩
  · exact ⟨v', by rw [hh', List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl, hvr, hvp⟩

theorem StageW.alike {n : ℕ} {h : RoundLog G} {v : View G} (hs : StageW t rH T δ i Δ n h v) (hn : 1 ≤ n) (b : Party G → Message G) :
    (3 ≤ n + 1 → h.read t (n + 1) b = (pastW t rH T δ i Δ n).read t (n + 1) b) ∧
      h.gives t (n + 1) b = (pastW t rH T δ i Δ n).gives t (n + 1) b := by
  refine readsAlike G t h (pastW t rH T δ i Δ n) (n + 1) b b (by omega) (fun h3 k _ => ?_) (fun h4 => ?_) fun _ _ => ⟨rfl, rfl⟩
  · obtain ⟨y, hy, -, -⟩ := hs.get 1 (by omega)
    rw [hy, pastW_get t rH T δ i Δ (show 1 < n by omega)]; rfl
  · obtain ⟨y, hy, hyr, -⟩ := hs.get 2 (by omega)
    rw [hy, pastW_get t rH T δ i Δ (show 2 < n by omega)]
    exact hyr

theorem pastW_alike {n : ℕ} (hn : 2 ≤ n) (b : Party G → Message G) :
    (3 ≤ n + 1 → (pastW t rH T δ i Δ n).read t (n + 1) b =
      (pastM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ).read t (n + 1) b) ∧
    (pastW t rH T δ i Δ n).gives t (n + 1) b = (pastM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ).gives t (n + 1) b := by
  refine readsAlike G t _ _ (n + 1) b b (by omega) (fun h3 k _ => ?_) (fun h4 => ?_) fun _ _ => ⟨rfl, rfl⟩
  · rw [pastW_get t rH T δ i Δ (show 1 < n by omega)]; rfl
  · rw [pastW_get t rH T δ i Δ (show 2 < n by omega)]; rfl
end MoulinHelped.Packed.CoordinatorWitness.Show
