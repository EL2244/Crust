import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.LocalFlowNs
import Refine.MoulinMajorityFull.Proof.StartSeam
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} (X : Tables)

structure Kept (H H' : Here G) : Prop where
  (t : H'.l.task = H.l.task)
  (party : H'.l.party = H.l.party)
  (attempts : H'.l.attempts = H.l.attempts)
  (start : H'.l.start = H.l.start)
  (sid : H'.l.sid = H.l.sid)
  (bare : H'.bare = H.bare)
  (keys : H'.keys = H.keys)
  (runs : H'.runs = H.runs)
  (seeds : H'.seeds = H.seeds)
  (at' : H'.l.runBelow = H.l.runBelow)

theorem Kept.refl (H : Here G) : Kept H H := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Kept.trans {H₁ H₂ H₃ : Here G} (a : Kept H₁ H₂) (b : Kept H₂ H₃) : Kept H₁ H₃ :=
  ⟨b.t.trans a.t, b.party.trans a.party, b.attempts.trans a.attempts, b.start.trans a.start, b.sid.trans a.sid,
    b.bare.trans a.bare, b.keys.trans a.keys, b.runs.trans a.runs, b.seeds.trans a.seeds, b.at'.trans a.at'⟩

theorem exec_lift_bind_val (p : Prg α) (f : α → Run G β) (H : Here G) (l l' : Line) (v : β × Here G)
    (h : exec X (Run.prog (lift p >>= f) H) l = (.ok (.ok v), l')) :
    ∃ a l₁, exec X p.run l = (.ok (.ok a), l₁) ∧ exec X (Run.prog (f a) H) l₁ = (.ok (.ok v), l') := by
  obtain ⟨a, H₁, l₁, h1, h2⟩ := exec_bind_ok X _ _ H l l' v h
  have hs := exec_lift_state X p H H₁ a l l₁ h1
  subst hs
  refine ⟨a, l₁, ?_, h2⟩
  rw [run_lift] at h1
  simp only [ExceptT.run_map] at h1
  rw [exec_map] at h1
  rcases hp : exec X p.run l with ⟨(e | b) | _ | _, l₂⟩ <;> rw [hp] at h1 <;> simp [Except.map] at h1
  obtain ⟨rfl, -, rfl⟩ := h1
  rfl

theorem takeHead_kept (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line) (hn0 : S.l.n ≠ 0)
    (h : exec X (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) :
    Kept S H' := by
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
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
        obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd h2 (exec_lift_halt X _ _ _ _ _)

theorem sendHead_kept (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line) (hn0 : H.l.n ≠ 0)
    (h : exec X (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    Kept H H' ∧ H'.l.n = H.l.n + 1 ∧ y.n = H.l.n := by
  have hn := sendHead_n X b echo lists spread step H H' y l l' h
  refine ⟨?_, hn.2, hn.1⟩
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
      have hk := takeHead_kept X _ _ _ _ _ _ _ (by simpa only [Here.staged] using hn0) ht
      exact ⟨hk.t, hk.party, hk.attempts, hk.start, hk.sid, hk.bare, hk.keys, hk.runs, hk.seeds, hk.at'⟩

theorem send_kept (K : Kem) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (r : Broadcast G × (Party G → Vals)) (l l' : Line) (h2 : 2 ≤ H.l.n) (hmk : ¬ (H.l.n = 22 ∧ H.l.task matches .keygen _))
    (h : exec X (Run.prog ((partyRole K).oneRound b echo lists spread step) H) l = (.ok (.ok (.done r, H')), l')) :
    Kept H H' ∧ H'.l.n = H.l.n + 1 := by
  unfold Role.oneRound at h
  obtain ⟨v, H₁, l₁, hh, h3⟩ := exec_bind_ok X _ _ H l l' _ h
  rcases v with y | m
  · obtain ⟨hk, hn, hy⟩ := sendHead_kept X b echo lists spread step H H₁ y l l₁ (by omega) hh
    have hq := party_quiet K y H₁ (by omega) (by rw [hy, hk.t]; exact hmk)
    dsimp only at h3
    rw [map_eq_pure_bind] at h3
    obtain ⟨a, H₂, l₂, ht, h4⟩ := exec_bind_ok X _ _ _ _ _ _ h3
    obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h4
    change exec X (ExceptT.run ((Here.takeTail K y).run H₁)) l₁ = _ at ht
    rw [hq] at ht
    simp only [exec_pure] at ht
    have e := (Prod.mk.inj (Except.ok.inj (Exit.ok.inj (Prod.mk.inj ht).1))).2
    subst e
    exact ⟨⟨hk.t, hk.party, hk.attempts, hk.start, hk.sid, hk.bare, hk.keys, hk.runs, hk.seeds, hk.at'⟩, hn⟩
  · obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h3
    cases hv

section
variable (K : Kem) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans)

theorem lateP_bind_ok (x : PostCommit G α) (f : α → PostCommit G β) (H H' : Here G) (b : β) (l l' : Line)
    (h : exec X (Run.prog (lateP (partyRole K) keep serve (x >>= f)) H) l = (.ok (.ok (.done b, H')), l')) :
    ∃ a H₁ l₁, exec X (Run.prog (lateP (partyRole K) keep serve x) H) l = (.ok (.ok (.done a, H₁)), l₁) ∧
      exec X (Run.prog (lateP (partyRole K) keep serve (f a)) H₁) l₁ = (.ok (.ok (.done b, H')), l') := by
  rw [lateP_bind] at h
  obtain ⟨v, H₁, l₁, h1, h2⟩ := exec_bind_ok X _ _ H l l' _ h
  rcases v with a | m
  · exact ⟨a, H₁, l₁, h1, h2⟩
  · obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
    cases hv

theorem lateP_map_ok (x : PostCommit G α) (g : α → β) (H H' : Here G) (b : β) (l l' : Line)
    (h : exec X (Run.prog (lateP (partyRole K) keep serve (g <$> x)) H) l = (.ok (.ok (.done b, H')), l')) :
    ∃ a l₁, exec X (Run.prog (lateP (partyRole K) keep serve x) H) l = (.ok (.ok (.done a, H')), l₁) := by
  rw [lateP_map] at h
  obtain ⟨v, H₁, l₁, h1, h2⟩ := exec_bind_ok X _ _ H l l' _ h
  rcases v with a | m
  · obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
    exact ⟨a, l₁, h1⟩
  · obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h2
    cases hv

theorem lateP_fitted_ok (s : Finset (Party G)) (f : ℕ) (lv : Party G → Vals) (H H' : Here G) (c : ℕ → Vals) (l l' : Line)
    (h : exec X (Run.prog (lateP (partyRole K) keep serve (fitted s f lv)) H) l = (.ok (.ok (.done c, H')), l')) :
    H' = H := by
  unfold fitted at h
  cases e : fit G.point s f lv with
  | none =>
    rw [e] at h
    simp only [Option.elim, lateP] at h
    exact absurd h (exec_lift_halt X _ _ _ _ _)
  | some c' =>
    rw [e] at h
    simp only [Option.elim, lateP] at h
    exact (exec_pure_eq X _ _ _ _ _ _ h).2.1

theorem lateP_round_ok (s : Outgoing G OutputShares) (H H' : Here G) (a : Broadcast G × (Party G → Vals)) (l l' : Line)
    (h2 : 2 ≤ H.l.n) (hmk : ¬ (H.l.n = 22 ∧ H.l.task matches .keygen _))
    (h : exec X (Run.prog (lateP (partyRole K) keep serve (exchange s)) H) l = (.ok (.ok (.done a, H')), l')) :
    Kept H H' ∧ H'.l.n = H.l.n + 1 := by
  simp only [exchange, lateP] at h
  obtain ⟨v, H₁, l₁, h1, h3⟩ := exec_bind_ok X _ _ H l l' _ h
  rcases v with r | m
  · have hk := send_kept X K _ _ _ _ _ H H₁ r l l₁ h2 hmk h1
    dsimp only at h3
    obtain ⟨_, H₂, l₂, hs, h4⟩ := exec_bind_ok X _ _ _ _ _ _ h3
    obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ hs
    obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h4
    exact hk
  · obtain ⟨hv, -, -⟩ := exec_pure_eq X _ _ _ _ _ _ h3
    cases hv
end

theorem spread_kept (K : Kem) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans) (t : MoulinMajority.Task G) (i : Party G)
    (n : ℕ × ℕ) (xv more : OutputShares → Vals) (step : Step) (H H' : Here G) (y : Vals × Vals) (l l' : Line)
    (h2 : 2 ≤ H.l.n) (hmk : ¬ (H.l.task matches .keygen _))
    (h : exec X (Run.prog (lateP (partyRole K) keep serve (openBatched t i n xv more step)) H) l = (.ok (.ok (.done y, H')), l')) :
    Kept H H' ∧ H'.l.n = H.l.n + 2 := by
  unfold openBatched at h
  obtain ⟨a, H₁, l₁, h1, h'⟩ := lateP_bind_ok X K keep serve _ _ _ _ _ _ _ h
  obtain ⟨k1, n1⟩ := lateP_round_ok X K keep serve _ _ _ _ _ _ h2 (fun c => hmk c.2) h1
  obtain ⟨own, H₂, l₂, h3, h''⟩ := lateP_bind_ok X K keep serve _ _ _ _ _ _ _ h'
  have e2 := lateP_fitted_ok X K keep serve _ _ _ _ _ _ _ _ h3
  subst e2
  obtain ⟨lv, H₃, l₃, h4, h5⟩ := lateP_bind_ok X K keep serve _ _ _ _ _ _ _ h''
  obtain ⟨a', l₄, h4'⟩ := lateP_map_ok X K keep serve _ _ _ _ _ _ _ h4
  obtain ⟨k2, n2⟩ := lateP_round_ok X K keep serve _ _ _ _ _ _ (by omega) (fun c => hmk (k1.t ▸ c.2)) h4'
  obtain ⟨c, H₄, l₅, h6, h7⟩ := lateP_bind_ok X K keep serve _ _ _ _ _ _ _ h5
  have e4 := lateP_fitted_ok X K keep serve _ _ _ _ _ _ _ _ h6
  subst e4
  obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h7
  exact ⟨k1.trans k2, by omega⟩

end Refine.MoulinMajorityFull
