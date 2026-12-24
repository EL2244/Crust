import Refine.MoulinMajorityFull.Proof.LocalRulesRun
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} (X : Tables)

theorem exec_bind_ok (x : Run G α) (f : α → Run G β) (H : Here G) (l l' : Line) (v : β × Here G)
    (h : exec X (Run.prog (x >>= f) H) l = (.ok (.ok v), l')) :
    ∃ a H₁ l₁, exec X (Run.prog x H) l = (.ok (.ok (a, H₁)), l₁) ∧ exec X (Run.prog (f a) H₁) l₁ = (.ok (.ok v), l') := by
  rw [exec_run_bind] at h
  rcases hx : exec X (Run.prog x H) l with ⟨(e | ⟨a, H₁⟩) | _ | _, l₁⟩ <;> rw [hx] at h <;> simp at h
  exact ⟨a, H₁, l₁, rfl, h⟩
theorem exec_lift_state (p : Prg α) (H H₁ : Here G) (a : α) (l l₁ : Line)
    (h : exec X (Run.prog (lift p : Run G α) H) l = (.ok (.ok (a, H₁)), l₁)) : H₁ = H := by
  rw [run_lift] at h
  simp only [ExceptT.run_map] at h
  rw [exec_map] at h
  rcases hp : exec X p.run l with ⟨(e | b) | _ | _, l₂⟩ <;> rw [hp] at h <;> simp [Except.map] at h
  obtain ⟨_, h2, _⟩ := h
  exact h2.symm
theorem exec_get_eq (H H₁ : Here G) (a : Here G) (l l₁ : Line)
    (h : exec X (Run.prog (get : Run G (Here G)) H) l = (.ok (.ok (a, H₁)), l₁)) : a = H ∧ H₁ = H ∧ l₁ = l := by
  rw [run_get] at h
  simp [exec_pure] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm⟩
theorem exec_lift_bind (p : Prg α) (f : α → Run G β) (H : Here G) (l l' : Line) (v : β × Here G)
    (h : exec X (Run.prog (lift p >>= f) H) l = (.ok (.ok v), l')) :
    ∃ a l₁, exec X (Run.prog (f a) H) l₁ = (.ok (.ok v), l') := by
  obtain ⟨a, H₁, l₁, h1, h2⟩ := exec_bind_ok X _ _ H l l' v h
  rw [exec_lift_state X p H H₁ a l l₁ h1] at h2
  exact ⟨a, l₁, h2⟩
theorem exec_lift_halt (e : Halt) (H : Here G) (l l' : Line) (v : α × Here G) :
    exec X (Run.prog (lift (halt e) : Run G α) H) l ≠ (.ok (.ok v), l') := by
  rw [run_lift]
  simp only [ExceptT.run_map]
  rw [exec_map]
  simp [halt, exec_pure, Except.map]
theorem exec_set_eq (H H' H₁ : Here G) (l l₁ : Line) (a : PUnit)
    (h : exec X (Run.prog (set H' : Run G PUnit) H) l = (.ok (.ok (a, H₁)), l₁)) : H₁ = H' ∧ l₁ = l := by
  rw [run_set] at h
  simp [exec_pure] at h
  exact ⟨h.1.symm, h.2.symm⟩
theorem exec_pure_eq (a b : α) (H H₁ : Here G) (l l₁ : Line)
    (h : exec X (Run.prog (pure a : Run G α) H) l = (.ok (.ok (b, H₁)), l₁)) : b = a ∧ H₁ = H ∧ l₁ = l := by
  simp [Run.prog, exec_pure] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm⟩

theorem takeHead_n (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line)
    (h : exec X (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) :
    y.n = S.l.n ∧ H'.l.n = S.l.n + 1 := by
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
        obtain ⟨rfl, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl⟩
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
        obtain ⟨rfl, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl⟩
  · exact absurd h2 (exec_lift_halt X _ _ _ _ _)
theorem ended_exec (lock : Bool) (S : Here G) (l l' : Line) (v : α × Here G) :
    exec X (Run.prog (Here.ended lock : Run G α) S) l ≠ (.ok (.ok v), l') := by
  intro h
  unfold Here.ended at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok X _ _ S l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq X S H₁ a l l₁ hg
  clear h
  try dsimp only at h2
  split at h2
  · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
    exact exec_lift_halt X _ _ _ _ _ h2
  · exact exec_lift_halt X _ _ _ _ _ h2

theorem sendHead_n (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G) (y : Landing G)
    (l l' : Line) (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    y.n = H.l.n ∧ H'.l.n = H.l.n + 1 := by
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
      cases hv
      obtain ⟨h1, h3⟩ := takeHead_n X _ _ _ _ _ _ _ ht
      have hn : ∀ S : Here G, (Here.staged S step).l.n = S.l.n := fun S => by simp only [Here.staged]
      simp only at h1 h3
      rw [hn] at h1 h3
      exact ⟨h1, h3⟩
end Refine.MoulinMajorityFull
