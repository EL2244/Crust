import Refine.MoulinMajorityFull.Proof.LocalFlowNs
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

theorem takeHead_keeps (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) :
    H'.streams = S.streams ∧ H'.received = S.received ∧ H'.dither = S.dither ∧ H'.past = S.past := by
  unfold Here.takeHead at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok X _ _ S l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq X S H₁ a l l₁ hg
  try dsimp only at h2
  clear h
  split at h2
  · split at h2
    · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd h2 (exec_lift_halt X _ _ _ _ _)

theorem sendHead_keeps (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    H'.streams = H.streams ∧ H'.received = H.received ∧ H'.dither = H.dither ∧ H'.past = H.past := by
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
      obtain ⟨k1, k2, k3, k4⟩ := takeHead_keeps X _ _ _ _ _ _ _ ht
      exact ⟨by rw [k1]; rfl, by rw [k2]; rfl, by rw [k3]; rfl, by rw [k4]; rfl⟩
theorem sendHead_own (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    H'.own = H.own := by
  obtain ⟨a, b', c, -⟩ := sendHead_keeps X b echo lists spread step H H' y l l' h
  simp only [Here.own, a, b', c]
theorem takeHead_keeps_nu (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line) (h1 : S.l.n ≠ 1)
    (h : exec X (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) : H'.l.ditherSalt = S.l.ditherSalt := by
  unfold Here.takeHead at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok X _ _ S l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq X S H₁ a l l₁ hg
  try dsimp only at h2
  clear h
  split at h2
  · split at h2
    · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact if_neg h1
    · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact if_neg h1
  · exact absurd h2 (exec_lift_halt X _ _ _ _ _)

theorem sendHead_keeps_nu (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line) (h1 : H.l.n ≠ 1)
    (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    H'.l.ditherSalt = H.l.ditherSalt := by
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
      have hn1 : ∀ S : Here G, (S.staged step).l.n = S.l.n := fun S => by simp only [Here.staged]
      have e := takeHead_keeps_nu X _ _ _ _ _ _ _ (by simp only [hn1]; exact h1) ht
      rw [e]; simp only [Here.staged]

theorem takeHead_keeps_aud (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) :
    (S.l.n = 2 → H'.l.audited = y.r.audited) ∧ (S.l.n ≠ 2 → H'.l.audited = S.l.audited) := by
  unfold Here.takeHead at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok X _ _ S l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq X S H₁ a l l₁ hg
  try dsimp only at h2
  clear h
  split at h2
  · split at h2
    · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨hv, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        cases hv
        exact ⟨fun h => if_pos h, fun h => if_neg h⟩
    · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt X _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨hv, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        cases hv
        exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  · exact absurd h2 (exec_lift_halt X _ _ _ _ _)

theorem sendHead_keeps_aud (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    (H.l.n = 2 → H'.l.audited = y.r.audited) ∧ (H.l.n ≠ 2 → H'.l.audited = H.l.audited) := by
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
      have hn1 : ∀ S : Here G, (S.staged step).l.n = S.l.n := fun S => by simp only [Here.staged]
      obtain ⟨e1, e2⟩ := takeHead_keeps_aud X _ _ _ _ _ _ _ ht
      simp only [Here.staged] at e1 e2
      cases hv
      exact ⟨e1, e2⟩
end Refine.MoulinMajorityFull
