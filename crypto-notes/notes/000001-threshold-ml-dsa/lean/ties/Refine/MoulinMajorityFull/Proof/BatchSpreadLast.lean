import Refine.MoulinMajorityFull.Proof.LocalFlowNs
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

theorem takeHead_last (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) :
    H'.l.last = S.l.last ∧ H'.spread = S.spread ∧ H'.l.live = S.l.live ∧ H'.l.taken = S.l.taken := by
  unfold Here.takeHead at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok X _ _ S l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq X S H₁ a l l₁ hg
  try dsimp only at h2
  clear h
  split at h2
  · split at h2
    · iterate 7 (obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2; try dsimp only at h2)
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₃, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl, rfl, rfl⟩
    · iterate 5 (obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2; try dsimp only at h2)
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₃, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd h2 (exec_lift_halt X _ _ _ _ _)

theorem sendHead_last (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    H'.l.last = b ∧ H'.spread = spread ∧ H'.l.live = (H.staged step).l.live ∧ H'.l.taken = (H.staged step).l.taken := by
  unfold Here.sendHead at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok X _ _ H l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq X H H₁ a l l₁ hg
  clear h
  try dsimp only at h2
  obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
  try dsimp only at h2
  obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
  try dsimp only at h2
  split at h2
  · obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
    cases hv
  · obtain ⟨got, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
    try dsimp only at h2
    split at h2
    · exact absurd h2 (ended_exec X _ _ _ _ _)
    · rw [map_eq_pure_bind] at h2
      obtain ⟨y', H₃, l₃, ht, h3⟩ := exec_bind_ok X _ _ _ _ _ _ h2
      obtain ⟨hv, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h3
      exact takeHead_last X _ _ _ _ _ _ _ ht

end Refine.MoulinMajorityFull
