import Refine.MoulinMajorityFull.Proof.BatchSpreadFrame
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

theorem takeHead_live (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line) (hn0 : S.l.n ≠ 0)
    (h : exec X (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) :
    H'.l.live = S.l.live ∧ (S.spread = false → y.lst = y.r.list) := by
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
      obtain ⟨rid, l₂, hr, h2⟩ := exec_lift_bind_val X _ _ _ _ _ _ h2
      rw [if_neg hn0] at hr
      simp [exec_pure] at hr
      obtain ⟨rfl, -⟩ := hr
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
      · obtain ⟨_, H₂, l₃, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨hv, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        subst hv
        exact ⟨rfl, fun hsp => by simp [hsp]⟩
    · obtain ⟨_, _, h2⟩ := exec_lift_bind X _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨rid, l₂, hr, h2⟩ := exec_lift_bind_val X _ _ _ _ _ _ h2
      rw [if_neg hn0] at hr
      simp [exec_pure] at hr
      obtain ⟨rfl, -⟩ := hr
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
      · obtain ⟨_, H₂, l₃, hs, h2⟩ := exec_bind_ok X _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
        obtain ⟨hv, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        subst hv
        exact ⟨rfl, fun hsp => by simp [hsp]⟩
  · exact absurd h2 (exec_lift_halt X _ _ _ _ _)

theorem sendHead_live (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line) (hn0 : H.l.n ≠ 0)
    (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    H'.l.live = (H.staged step).l.live ∧ (spread = false → y.lst = y.r.list) := by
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
      have hk := takeHead_live X _ _ _ _ _ _ _ (by simpa only [Here.staged] using hn0) ht
      exact ⟨hk.1, fun hsp => hk.2 hsp⟩

section
variable (K : Kem) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans)

theorem send_taken (b : Message G) (echo : Finset (Party G)) (lists : Bool) (step : Step) (H H' : Here G)
    (r : Broadcast G × (Party G → Vals)) (l l' : Line) (h2 : 2 ≤ H.l.n) (hmk : ¬ (H.l.n = 22 ∧ H.l.task matches .keygen _))
    (h : exec X (Run.prog ((partyRole K).oneRound b echo lists false step) H) l = (.ok (.ok (.done r, H')), l')) :
    H'.l.live = (H.staged step).l.live ∧ r.2 = r.1.list ∧
      H'.l.taken = (fit G.point H.l.task.parties H.l.task.f r.1.list).elim 0 fun z =>
        (List.range (H.staged step).l.live).countP fun n => (z 0 n).1 = 1 := by
  unfold Role.oneRound at h
  obtain ⟨v, H₁, l₁, hh, h3⟩ := exec_bind_ok X _ _ H l l' _ h
  rcases v with y | m
  · obtain ⟨hk, hn, hy⟩ := sendHead_kept X b echo lists false step H H₁ y l l₁ (by omega) hh
    obtain ⟨hlv, hlst⟩ := sendHead_live X b echo lists false step H H₁ y l l₁ (by omega) hh
    have hq := party_quiet K y H₁ (by omega) (by rw [hy, hk.t]; exact hmk)
    dsimp only at h3
    rw [map_eq_pure_bind] at h3
    obtain ⟨a, H₂, l₂, ht, h4⟩ := exec_bind_ok X _ _ _ _ _ _ h3
    obtain ⟨hva, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h4
    change exec X (ExceptT.run ((Here.takeTail K y).run H₁)) l₁ = _ at ht
    rw [hq] at ht
    simp only [exec_pure] at ht
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj (Exit.ok.inj (Prod.mk.inj ht).1))
    subst e2
    have har : a = r := by cases hva; rfl
    subst har
    subst e1
    refine ⟨hlv, hlst rfl, ?_⟩
    simp only
    rw [hk.t, hlv]
  · obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h3
    cases hv

theorem opened_taken (t : MoulinMajority.Task G) (i : Party G) (xv : OutputShares → Vals) (step : Step) (H H' : Here G) (yv : Vals)
    (l l' : Line) (h2 : 2 ≤ H.l.n) (hmk : ¬ (H.l.task matches .keygen _)) (ht : H.l.task = t)
    (h : exec X (Run.prog (lateP (partyRole K) keep serve (openChecked t i xv step)) H) l = (.ok (.ok (.done yv, H')), l')) :
    Kept H H' ∧ H'.l.n = H.l.n + 1 ∧ H'.l.live = (H.staged step).l.live ∧
      H'.l.taken = (List.range (H.staged step).l.live).countP fun n => (yv n).1 = 1 := by
  unfold openChecked at h
  obtain ⟨lv, H₁, l₁, h1, h'⟩ := lateP_bind_ok X K keep serve _ _ _ _ _ _ _ h
  obtain ⟨c, H₂, l₂, h3, h''⟩ := lateP_bind_ok X K keep serve _ _ _ _ _ _ _ h'
  have e2 := lateP_fitted_ok X K keep serve _ _ _ _ _ _ _ _ h3
  subst e2
  try simp only [lateP] at h''
  obtain ⟨hyv, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h''
  unfold listing at h1
  obtain ⟨a', l₃, h1'⟩ := lateP_map_ok X K keep serve _ _ _ _ _ _ _ h1
  obtain ⟨hk, hn⟩ := lateP_round_ok X K keep serve _ _ _ _ _ _ h2 (fun c => hmk c.2) h1'
  have h1c := h1'
  simp only [exchange, lateP] at h1'
  obtain ⟨v, H₃, l₄, hf, h5⟩ := exec_bind_ok X _ _ H l l₃ _ h1'
  rcases v with r | m
  · obtain ⟨hlv, hr2, htk⟩ := send_taken X K _ _ _ _ H H₃ r l l₄ h2 (fun c => hmk c.2) hf
    dsimp only at h5
    obtain ⟨_, H₄, l₅, hs, h6⟩ := exec_bind_ok X _ _ _ _ _ _ h5
    obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ hs
    obtain ⟨ha, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h6
    have hlv' : lv = a'.2 := by
      rw [lateP_map] at h1
      obtain ⟨v, H₅, l₆, hx, hy⟩ := exec_bind_ok X _ _ H l l₁ _ h1
      rw [h1c] at hx
      obtain ⟨e1, -⟩ := Prod.mk.inj hx
      have ev := Prod.mk.inj (Except.ok.inj (Exit.ok.inj e1))
      obtain ⟨rfl, rfl⟩ := ev
      obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ hy
      cases hv; rfl
    have har : a' = (r.1, r.2) := by cases ha; rfl
    have hfit : fit G.point t.parties t.f lv = some c := by
      unfold fitted at h3
      cases e : fit G.point t.parties t.f lv with
      | none =>
        rw [e] at h3
        simp only [Option.elim, lateP] at h3
        exact absurd h3 (exec_lift_halt X _ _ _ _ _)
      | some c' =>
        rw [e] at h3
        simp only [Option.elim, lateP] at h3
        obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h3
        cases hv; rfl
    have hyc : yv = c 0 := by cases hyv; rfl
    refine ⟨hk, hn, hlv, ?_⟩
    rw [htk, ← hr2, ht, ← show lv = r.2 by rw [hlv', har], hfit, hyc]
    rfl
  · obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h5
    cases hv
end
end Refine.MoulinMajorityFull
