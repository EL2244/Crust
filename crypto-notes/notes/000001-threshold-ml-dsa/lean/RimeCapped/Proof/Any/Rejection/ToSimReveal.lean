import RimeCapped.Proof.Any.Rejection.ToSimAct
/-! # The simulator follows the early game: reveals -/
noncomputable section
namespace RimeCapped.Any.Teams.Follow
open Classical Finset Function Common Row
open Any.Core (Record Attempt Team Stage)
open Reject (chal)
open Reject.Follow (merged afterRead merged_read merged_write)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {s : Log G} {a : Name G → Held G.ρ} {b : Name G → Cell G}
  {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair} {m : Name G} {C : Crew G}

/-- The records once the team m is aimed. -/
def aimedLog (s : Log G) (m : Name G) (C : Crew G) (mu : Bytes) (x : Places G.ρ.m × Bytes) (c : Challenge) : Log G :=
  { s with teams := update s.teams m (some { C with aim := some x, val := c }), aimed := mu :: s.aimed }
theorem Link.aim (L : Link g key s a b τ rs) (hC : s.teams m = some C) (lead : ∀ u, s.attempts m = some u → u.stage ≠ .answered) (mu x c) :
    Link g key (aimedLog s m C mu x c) a (update b m ((b m).1, none, (b m).2.2)) (update τ m { τ m with c := c }) rs := by
  have e1 (k) : (update b m ((b m).1, none, (b m).2.2) k).1 = (b k).1 := by by_cases d : k = m <;> simp [d]
  have e2 (k) : (update b m ((b m).1, none, (b m).2.2) k).2.2 = (b k).2.2 := by by_cases d : k = m <;> simp [d]
  have e3 (k) : (update τ m { τ m with c := c } k).coins = (τ k).coins := by by_cases d : k = m <;> simp [d]
  have e4 (k) : (update τ m { τ m with c := c } k).o = (τ k).o := by by_cases d : k = m <;> simp [d]
  have team {k T} (h : (aimedLog s m C mu x c).teams k = some T) : k = m ∧ T = { C with aim := some x, val := c } ∨ k ≠ m ∧ s.teams k = some T := by
    by_cases d : k = m
    · subst d; exact .inl ⟨rfl, by simpa [aimedLog, eq_comm] using h⟩
    · exact .inr ⟨d, by simpa [aimedLog, d] using h⟩
  refine ⟨L.point, fun k T h => ?_, fun k T h z => ?_, fun k T h z => ?_, by simp only [e3]; exact L.set, by simp only [e1, e3]; exact L.coin,
    by simp only [e2]; exact L.waits, fun k u T hu st h => ?_⟩
  · rw [e3, e4]
    rcases team h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    exacts [L.all k C hC, L.all k T h]
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · cases z
    · rw [update_of_ne d, update_of_ne d]; exact L.before k T h z
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · rw [update_self]
    · rw [update_of_ne d]; exact L.after k T h z
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · exact absurd st (lead u hu)
    · rw [e2]; exact L.drew k u T hu st h
theorem recast_aimed (mu x c) : recast (aimedLog s m C mu x c) a (update τ m { τ m with c := c }) = { recast s a τ with
    teams := update (recast s a τ).teams m (some { simTeam (τ m) C with aim := some x, val := { τ m with c := c } }), aimed := mu :: s.aimed } := by
  simp only [recast, aimedLog, Record.mk.injEq, true_and, and_true]
  funext k
  by_cases d : k = m
  · subst d; simp only [update_self]; rfl
  · simp only [update_of_ne d]
theorem desk_aimed (hC : s.teams m = some C) {c} (h : (τ m).o.isSome → (τ m).c = c) (mu x) :
    (fun k => (s.attempts k).map (entry (update τ m { τ m with c := c }) (a k))) = (fun k => (s.attempts k).map (entry τ (a k))) ∧
    armedOf A key (aimedLog s m C mu x c) (update τ m { τ m with c := c }) rs = armedOf A key s τ rs := by
  by_cases o : (τ m).o.isSome
  · rw [← h o, update_eq_self]
    refine ⟨rfl, funext fun k => ?_⟩
    by_cases d : k = m
    · subst d; simp only [armedOf, aimedLog, update_self, hC, Option.filter]; split_ifs <;> rfl
    · simp only [armedOf, aimedLog, update_of_ne d]
  · have e (k) : Armed (update τ m { τ m with c := c } k) ↔ Armed (τ k) := by by_cases d : k = m <;> simp [d, Armed, o]
    refine ⟨by unfold entry; simp only [e], funext fun k => ?_⟩
    by_cases d : k = m
    · subst d; simp [armedOf, Armed, o]
    · simp only [armedOf, aimedLog, update_of_ne d]
theorem follows_reveal (n aim) : Follows A g key κ (.reveal n aim : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K w L L' Z H
  have stay := H none ((t, a), b) τ rs W T L L'
  rw [mean_host]
  simp only [plan, Sim.answer]
  rw [show (simOf A key (t, a) τ W).log = recast t.log a τ from rfl, recast_filter _ _ _ _ (· ∈ [.drawn, .dropped, .kept])]
  rcases hu : (t.log.attempts n).filter _ with _ | u
  · simpa only [Option.elim_none, Option.map_none, earlyAct, mean_pure, pure_bind] using stay
  obtain ⟨hu, st⟩ := Option.filter_eq_some_iff.1 hu
  replace st : u.stage ∈ [.drawn, .dropped, .kept] := of_decide_eq_true st
  have old : u.stage ≠ .answered := fun e => by simp [e] at st
  have early : u.stage ∉ [.flagged, .answered, .done] := by revert st; cases u.stage <;> simp
  simp only [Option.elim_some, Option.map_some, recast_aims]
  rw [show (simTry (a n) u).kept = u.kept.map ({ · with r := (a n).2 }) from rfl]
  rcases hv : u.kept with _ | v
  · simp only [Option.elim_none, Option.map_none, earlyAct, mean_pure, pure_bind]
    refine (H _ ((t.ended n u, a), b) τ rs W T ⟨L.1, L.2, L.3⟩
      (L'.put' hu old (by simp) rfl (fun _ _ => rfl) (by simp [hv]) (by simp) (by simp))).trans_eq ?_
    unfold worthAt
    congr 2
    · simp only [simOf, Shared.ended, ← recast_put', simTry, hv, Option.map_none]
    · simp only [deskOf, Shared.ended]
      rw [entries_same hu (by simp [entry, old])]; rfl
  have P : Link g key (t.shown n u (a n).1 (a n).2).log a b τ rs :=
    L'.put' hu old (by simp) rfl (fun _ _ => rfl) (fun _ _ => rfl) (by simp) fun _ => early
  have sim : recast (t.shown n u (a n).1 (a n).2).log a τ = (recast t.log a τ).put n { simTry (a n) u with stage := .shown } :=
    (recast_put' ..).symm
  have desk : (fun k => ((t.shown n u (a n).1 (a n).2).log.attempts k).map (entry τ (a k))) = fun k => (t.log.attempts k).map (entry τ (a k)) :=
    entries_same hu (by simp [entry, old, hv])
  simp only [Option.elim_some, Option.map_some, earlyAct, Shared.revealed]
  rcases hz : t.log.aims n u aim with _ | ⟨m, C, x, e⟩
  · simp only [Option.filter_none, Option.elim_none, Option.map_none, mean_pure, pure_bind]
    refine (H _ ((t.shown n u (a n).1 (a n).2, a), b) τ rs W T ⟨L.1, L.2, L.3⟩ P).trans_eq ?_
    unfold worthAt
    congr 2
    · simp only [simOf, sim, simTry, hv, Option.map_some]; rfl
    · simp only [deskOf, desk]; rfl
  obtain ⟨hm, hC, -, -, len, free⟩ := aims_eq.1 hz
  dsimp only at hm hC len free
  simp only [Option.elim_some, Option.map_some, bind_assoc, pure_bind]
  rw [show x.mu ++ w1Encode (highs A e v.I ((simTry (a n) u).val + x.up) (steps v.I (a n).2 + x.fine)) = input A x e v.I (a n).1 (a n).2 from rfl]
  have len' : (input A x e v.I (a n).1 (a n).2).length ≠ 48 := by rw [input, List.length_append, length_w1Encode]; omega
  obtain ⟨y, hy⟩ : ∃ y, input A x e v.I (a n).1 (a n).2 = y := ⟨_, rfl⟩
  simp only [Option.filter, hy] at len' ⊢
  by_cases met : y ∈ t.met
  · simp only [met, not_true, decide_false, Bool.false_eq_true, if_false, if_true, Option.elim_none, mean_pure]
    exact (Z _ _ (Or.inl trivial)).le.trans zero_le
  have new := L.fresh y met len'
  have lead (k) (hk : (t.shown n u (a n).1 (a n).2).log.attempts m = some k) : k.stage ≠ .answered := by
    rcases put_cases hk with ⟨-, rfl⟩ | ⟨-, hk⟩
    · simp
    · intro z
      obtain ⟨C', _, _, ⟨-, -, ⟨m', p, q⟩, r, -⟩, -⟩ := w.flagged m k hk (by simp [z])
      obtain ⟨k', p', q'⟩ := w.leader hC
      obtain rfl : k = k' := Option.some.inj (hk.symm.trans p')
      obtain rfl : m = m' := Option.some.inj (q'.symm.trans p)
      obtain rfl : C = C' := Option.some.inj (hC.symm.trans q)
      rw [free] at r; cases r
  have last (o W' T') (tab : update t.table y (some o) = merged W' T') (same : ∀ z, z ≠ y → T' z = T z ∧ W' z = W z)
      (hc : (τ m).o.isSome → (τ m).c = chal g o) :
      F (some ((a n).1, some (steps v.I (a n).2)), ((t.shown n u (a n).1 (a n).2).aimed g m C x.mu v.I y o, a),
        update b m ((b m).1, none, (b m).2.2)) ≤ worthAt A key (K (some ((a n).1, some (steps v.I (a n).2)),
        ⟨t.key.map (img A key, ·), recast (aimedLog (t.shown n u (a n).1 (a n).2).log m C x.mu (v.I, y) (chal g o)) a
          (update τ m { τ m with c := chal g o }), W', y :: t.met, false⟩)) T' (t, a) τ rs := by
    refine (H _ (((t.shown n u (a n).1 (a n).2).aimed g m C x.mu v.I y o, a), _) _ rs W' T'
      ⟨tab, fun z hz => (same z fun e => len' (e ▸ hz)).1.trans (L.seeds z hz), fun z hz hz' => ?_⟩ (P.aim hC lead x.mu (v.I, y) _)).trans_eq ?_
    · replace hz : z ≠ y ∧ z ∉ t.met := by simpa [Shared.aimed, Shared.shown] using hz
      exact ⟨(same z hz.1).1.trans (L.fresh z hz.2 hz').1, (same z hz.1).2.trans (L.fresh z hz.2 hz').2⟩
    · obtain ⟨d1, d2⟩ := desk_aimed (A := A) (key := key) (a := a) (rs := rs) (s := (t.shown n u (a n).1 (a n).2).log) hC hc x.mu (v.I, y)
      unfold worthAt
      exact congrArg (worth _ _ _ <| Desk.on · _ _) (congrArg₂ (Desk.mk t.books) (d1.trans desk) d2)
  simp only [recast_aimed, sim] at last
  obtain ⟨cell, hc⟩ := L'.before m C hC free
  simp only [met, not_false_eq_true, decide_true, if_true, if_false, Option.elim_some, mean_map]
  rw [show (b m).2.1 = (τ m).o from cell, show (simTeam (τ m) C).val = τ m from rfl]
  rcases ho : (τ m).o with _ | o
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.elim_none, bind_assoc, pure_bind, worthAt]
    have e : merged W T y = none := by simp [merged, new.1, new.2]
    rw [worth_read, show (simOf A key (t, a) τ W).written = W from rfl, e]
    refine mean_mono _ fun o _ => ?_
    have T' : afterRead W T y o = update T y (some o) := by rw [afterRead, new.2]; rfl
    rw [T', hash_seed (g := g) fun z hz => (update_of_ne (fun e : z = y => len' (e ▸ hz)) ..).trans (L.seeds z hz)]
    refine (last o W (update T y (some o)) (by rw [merged_read new.2, ← L.table]) (fun z hz => ⟨update_of_ne hz .., rfl⟩) (by simp [ho])).trans_eq ?_
    simp only [worthAt, simOf, met, ho, simTry, hv, decide_false, Bool.or_false, Option.map_some]; rfl
  · simp only [Option.isSome_some, if_true, Option.elim_some, pure_bind, mean_pure]
    refine (last o (update W y (some o)) T (by rw [merged_write, ← L.table]) (fun z hz => ⟨rfl, update_of_ne hz ..⟩) fun _ => hc o ho).trans_eq ?_
    simp only [simOf, met, ho, simTry, hv, decide_false, Bool.or_false, Option.map_some, ← hc o ho]; rfl
end RimeCapped.Any.Teams.Follow
