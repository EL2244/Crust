import MoulinMajority.Sealed.Adaptive.Late.Proof.CheckAlike
import MoulinMajority.Adaptive.Proof.Check
/-! # The view of one session under late names -/
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Chk
variable {G : Setup} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D : Table G} {v c : ℕ} {a b : PrepRun G}

theorem live_late : Live S (z.late x) ↔ Live S z := by simp only [Live, late_fallen, late_w_committed]
theorem bump_late : (bump z I D).late x = bump (z.late x) I D := by
  cases x with
  | move x => cases x <;> rfl
  | fall j => rfl
theorem owned_late : owned (z.late x) a = owned z a := by
  simp only [owned, World.own, corrupt_of, late_fallen, late_w_tables]
theorem late_run (c : ℕ) : (z.late x).w.runs[c]? = (z.w.runs[c]?).map (@lateRun (Bad.of z.fallen) G Task.plan (naming x) c) := by
  let _ := Bad.of z.fallen
  rw [late_w, late_get]
/-- A rename at the fallen parties is a rename in the view. -/
theorem seen_renames (hl : Live S z) (r : @Renames (Bad.of z.fallen) G a b) :
    @Renames (Bad.of S.C) G (seen S z c a) (seen S (z.late x) c b) := by
  have p := @Renames.party (Bad.of z.fallen) G a b r
  have t := @Renames.transcript (Bad.of z.fallen) G a b r
  have wt := @Renames.wait (Bad.of z.fallen) G a b r
  have hon := @Renames.honest (Bad.of z.fallen) G a b r
  have same := @Renames.same (Bad.of z.fallen) G a b r
  have st := @Renames.steps (Bad.of z.fallen) G a b r
  have en := @Renames.entries (Bad.of z.fallen) G a b r
  have re := @Renames.received (Bad.of z.fallen) G a b r
  have di := @Renames.dither (Bad.of z.fallen) G a b r
  have rs := @Renames.result (Bad.of z.fallen) G a b r
  let _ := Bad.of S.C
  have seat : S.Seat c b ↔ S.Seat c a := by rw [Spot.Seat, p, t]; rfl
  unfold seen
  by_cases hs : S.Seat c a
  swap
  · rw [if_neg hs, if_neg (mt seat.1 hs), p]; exact .refl _
  rw [if_pos hs, if_pos (seat.2 hs), t]
  split_ifs with h1 h2
  · refine ⟨p, t, wt, rs, st, en, re, di, fun j hj => ?_, same.imp_left fun e => ?_⟩
    · rw [corrupt_of] at hj
      simp only [mask, if_neg hj]
      refine if_ctx_congr Iff.rfl (fun hp => hon j ?_) fun _ => rfl
      rw [corrupt_of]
      exact fun m => disjoint_left.1 hl.1 m (mem_sdiff.2 ⟨hp, hj⟩)
    · simp only [e, mask, owned_late]
  · rw [p, wt]; exact .refl _
  · rw [p]; exact .refl _
theorem view_alike (hz : z.Sane) (hl : Live S z) : @Alike (Bad.of S.C) G (view S z) (view S (z.late x)) := by
  have ren (c a) := @lateRun_renames (Bad.of z.fallen) G Task.plan (naming x) a c
  have ht := tame_of hz
  have ht' := tame_of (late_sane' (x := x) hz)
  have some' : (∃ a ∈ (z.late x).w.runs, a.party ∈ S.crew ∧ a.transcript.sid = some S.I) ↔ ∃ a ∈ z.w.runs, a.party ∈ S.crew ∧ a.transcript.sid = some S.I := by
    let _ := Bad.of z.fallen
    rw [late_w]
    exact ⟨fun ⟨b, m, q⟩ => let ⟨a, m', r⟩ := late_mem_back m; ⟨a, m', by rwa [r.party, r.transcript] at q⟩,
      fun ⟨a, m, q⟩ => let ⟨b, m', r⟩ := late_mem m; ⟨b, m', by rwa [r.party, r.transcript]⟩⟩
  let _ := Bad.of S.C
  refine ⟨List.forall₂_iff_get.2 ⟨by simp [view], fun n h h' => ?_⟩, by simp only [view, late_w_tags], ?_, rfl, fun m hm ne k => ?_⟩
  · obtain ⟨a, ha, e⟩ := Reply.view_get.1 (List.getElem?_eq_getElem h)
    obtain ⟨b, hb, e'⟩ := Reply.view_get.1 (List.getElem?_eq_getElem h')
    rw [late_run, ha] at hb
    obtain rfl := Option.some.inj hb
    simp only [List.get_eq_getElem, e, e']
    exact seen_renames hl (ren n a)
  · simp only [view]
    by_cases q : ∃ a ∈ z.w.runs, a.party ∈ S.crew ∧ a.transcript.sid = some S.I
    · rw [if_pos q, if_pos (some'.2 q)]; rfl
    · rw [if_neg q, if_neg (mt some'.1 q)]
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨a, -, sa, rfl⟩ := Top.view_mem hm (Transcript.rid_isSome.2 ne)
    obtain ⟨a', ha', seat, sid, e⟩ := Reply.view_in hn sa
    have eq : @lateRun (Bad.of z.fallen) G Task.plan (naming x) n a' = a' :=
      @Renames.eq_of (Bad.of z.fallen) G _ _ (ren n a') (by
        have t : (mask S z a).transcript = a'.transcript := by rw [e]; rfl
        rw [t] at k; exact k.imp_right .inr)
    have mem : a' ∈ (z.late x).w.runs := List.mem_of_getElem? (i := n) (by rw [late_run, ha', Option.map_some, eq])
    rw [e, Top.view_owns ht hl (List.mem_of_getElem? ha') seat.1 sid, ← owned_late (x := x),
      ← Top.view_owns ht' (live_late.2 hl) mem seat.1 sid]
    simp only [mask, owned_late]
/-- The messages in the view are those of the game. -/
theorem view_seen (hz : z.Sane) (hl : Live S z) : @World.Seen (Bad.of S.C) G (view S z) := by
  intro b hb y hy
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨a, ha, rfl⟩ := Reply.view_get.1 hn
  unfold seen at hy ⊢
  split_ifs at hy ⊢ with h1 h2
  · rw [Top.view_owns (tame_of hz) hl (List.mem_of_getElem? ha) h1.1 h2]
    exact hz.seen a (List.mem_of_getElem? ha) y hy
  all_goals cases List.mem_singleton.1 hy; rfl
theorem good_late (h : Good z) : Good (z.late x) := ⟨late_sane' h.1, fun S hS hl => by
  have l := live_late.1 hl
  let _ := Bad.of S.C
  exact ⟨(view_alike h.1 l).tidy (h.2 S hS l).toTidy, view_seen (late_sane' h.1) hl⟩⟩
theorem safe_late (h : Good z) (hS : S.Ok) (hl : Live S z) (k : S.Safe v (view S z)) : S.Safe v (view S (z.late x)) :=
  letI := Bad.of S.C; (view_alike h.1 hl).safe hS.ok hS.fitting (h.2 S hS hl) k
theorem blind_late (hz : z.Sane) (hl : Live S z) (k : S.Blind v (view S z)) : S.Blind v (view S (z.late x)) :=
  letI := Bad.of S.C; fun _ l => let ⟨a, l'⟩ := (view_alike hz hl).lister l; k a l'
theorem ev_back (h : Good z) (e : Ev S (z.late x) v) : Ev S z v := by
  obtain ⟨hS, hl, ⟨b, l⟩, no⟩ := e
  have l' := live_late.1 hl
  let _ := Bad.of S.C
  exact ⟨hS, l', (view_alike h.1 l').lister l, fun k => no (safe_late h hS l' k)⟩
end MoulinMajority.Adaptive.Late
