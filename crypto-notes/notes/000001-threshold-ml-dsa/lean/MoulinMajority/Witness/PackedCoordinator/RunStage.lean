import MoulinMajority.Witness.PackedCoordinator.RunViews
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}

variable (t rH T δ) in
structure Stage (n : ℕ) (h : RoundLog G) (v : View G) : Prop where
  len : h.rounds.length = n
  get : ∀ m < n, ∃ y : View G, h.rounds[m]? = some (sd t rH T δ (m + 1), y) ∧ y.broadcast = γH t rH T δ (m + 1)
  view : v.broadcast = (hv t rH T δ (n - 1)).broadcast ∧ v.priv = (hv t rH T δ (n - 1)).priv
  last : h.rounds.getLast?.elim {} (·.2) = v

theorem alike_of {h h' : RoundLog G} {n : ℕ} (hn : 2 ≤ n)
    (h1 : 3 ≤ n → ∃ y y', h.rounds[1]? = some (sd t rH T δ 2, y) ∧ h'.rounds[1]? = some (sd t rH T δ 2, y'))
    (h2 : 4 ≤ n → ∃ b b' : Party G → Message G, ∃ y y' : View G, h.rounds[2]? = some (b, y) ∧ h'.rounds[2]? = some (b', y') ∧ y.broadcast = y'.broadcast)
    (b : Party G → Message G) : (3 ≤ n → h.read t n b = h'.read t n b) ∧ h.gives t n b = h'.gives t n b := by
  refine readsAlike G t h h' n b b hn (fun h3 i _ => ?_) (fun h4 => ?_) fun _ _ => ⟨rfl, rfl⟩
  · obtain ⟨y, y', e, e'⟩ := h1 h3; rw [e, e']; rfl
  · obtain ⟨b, b', y, y', e, e', hy⟩ := h2 h4; rw [e, e']; exact hy

theorem Stage.alike {n : ℕ} {h : RoundLog G} {v : View G} (hs : Stage t rH T δ n h v) (hn : 1 ≤ n) (b : Party G → Message G) :
    (3 ≤ n + 1 → h.read t (n + 1) b = (pastAt t rH T δ n).read t (n + 1) b) ∧
      h.gives t (n + 1) b = (pastAt t rH T δ n).gives t (n + 1) b := by
  refine alike_of (rH := rH) (T := T) (δ := δ) (by omega) (fun h3 => ?_) (fun h4 => ?_) b
  · obtain ⟨y, hy, -⟩ := hs.get 1 (by omega)
    exact ⟨y, _, hy, pastAt_get t rH T δ (by omega)⟩
  · obtain ⟨y, hy, hyr⟩ := hs.get 2 (by omega)
    exact ⟨_, _, y, _, hy, pastAt_get t rH T δ (by omega), hyr⟩

theorem pastAt_alike {n : ℕ} (hn : 2 ≤ n) (b : Party G → Message G) :
    (3 ≤ n + 1 → (pastAt t rH T δ n).read t (n + 1) b = (past t (γH t rH T δ) (oH t rH T δ)).read t (n + 1) b) ∧
      (pastAt t rH T δ n).gives t (n + 1) b = (past t (γH t rH T δ) (oH t rH T δ)).gives t (n + 1) b := by
  refine alike_of (rH := rH) (T := T) (δ := δ) (by omega)
    (fun h3 => ⟨_, ({ broadcast := γH t rH T δ 2 } : View G), pastAt_get t rH T δ (by omega), rfl⟩)
    (fun h4 => ⟨_, sd t rH T δ 3, _, ({ broadcast := γH t rH T δ 3 } : View G), pastAt_get t rH T δ (by omega), rfl, rfl⟩) b
end MoulinMajority.Packed.CoordinatorWitness.Run
