import RimeCapped.Levers.Proof.Any.Rejection.ToSimAct
/-! # The simulator follows the early game: flags -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.Follow
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {p : PMF (Option Out)} {s : Log G} {a : Name G → Held G.ρ} {b : Name G → Cell G}
  {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair}

/-- A coin that was read may change. -/
theorem Link.retoss (L : Link g key s a b τ rs) {m : Name G} {l : Party G} (x : Bool)
    (h : ∀ n v, s.attempts n = some v → v.team = some m → n.1 = l → v.stage ∈ [.flagged, .answered, .done]) :
    Link g key s a (update b m (update (b m).1 l x, (b m).2)) τ rs := by
  have e (k) : (update b m (update (b m).1 l x, (b m).2) k).2 = (b k).2 := by
    by_cases c : k = m
    · subst c; rw [update_self]
    · rw [update_of_ne c]
  refine ⟨L.point, L.all, by simpa only [e] using L.before, L.after, L.set, fun n u k T hu hk hT am st => ?_, by simpa only [e] using L.waits,
    by simpa only [e] using L.drew⟩
  by_cases c : k = m
  · subst c; rw [update_self]
    exact (update_of_ne (fun e => st (h n u hu hk e)) ..).trans (L.coin n u k T hu hk hT am st)
  · rw [update_of_ne c]; exact L.coin n u k T hu hk hT am st
theorem recast_flag (n : Name G) (u : Try G) (v : Seen G.ρ) (x : Sim.Toss G) (T : Crew G) (y : Bytes) (c : Bool) :
    (recast s a τ).flag n (simTry (a n) u) (simTeam x T) y c = recast (s.flag n { u with val := v } T y c) a τ := by
  have := recast_put' s a τ n { u with val := v, stage := if c then .flagged else .done }
  simp only [Record.flag, simTeam, recast_others s a τ (P := (·.stage ∈ [Stage.flagged, .answered])) (P' := (·.stage ∈ [Stage.flagged, .answered]))
    fun _ _ => Iff.rfl]
  exact congrArg (fun r : Record G G.ρ.Index (Sim.Toss G) => { r with
    flagged := if c ∧ s.Others T.S T.num n.1 (·.stage ∈ [Stage.flagged, .answered]) then y :: s.flagged else s.flagged }) this
theorem follows_flag (n) : Follows A g key κ p (.flag n : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K w L L' Z H
  have stay := H false ((t, a), b) τ rs W T L L'
  rw [mean_host]
  simp only [plan, Sim.answer, pure_bind]
  rw [show (simOf A key (t, a) τ W).log = recast t.log a τ from rfl, recast_member]
  rcases hx : t.log.member n .shown with _ | ⟨u, C, ⟨I, y⟩, v⟩
  · simpa only [Option.elim_none, Option.map_none, earlyAct, mean_pure] using stay
  obtain ⟨hu, st, ⟨m, hm, hC⟩, aim, kept⟩ := member_eq.1 hx
  dsimp only at hu st hm hC aim kept
  have c : (τ m).c = C.val := L'.after m C hC (by simp [aim])
  have point := L'.point n u hu (by simp [kept]) (by simp [st])
  simp only [Option.elim_some, Option.map_some, hm, Option.getD_some]
  rw [show (simTeam (τ m) C).val = τ m from rfl, c]
  split_ifs with ok
  · have coin : (b m).1 n.1 = (τ m).coins n.1 := L'.coin n u m C hu hm hC (by simp [aim]) (by simp [st])
    simp only [earlyAct, mean_map, hm, Option.getD_some, coin, ok.1, true_and, Bool.decide_eq_true]
    refine mean_le _ fun x _ => (H _ ((t.flagged κ key n u C I y ((τ m).coins n.1), a), _) τ rs W T ⟨L.1, L.2, L.3⟩ ?_).trans_eq ?_
    · have P : Link g key (t.log.put n { u with
          val := { u.val with c := C.val, x := key.rest n.1 C.S }, stage := if (τ m).coins n.1 then .flagged else .done }) a b τ rs :=
        L'.put' hu (by simp [st]) (by split_ifs <;> simp) rfl (fun _ _ => rfl) (fun _ _ => point)
          (fun k hk h => by obtain rfl : m = k := Option.some.inj (hm.symm.trans hk); by_contra d; simp [d] at h) (by simp [st])
      have P' := P.retoss (m := m) (l := n.1) x fun k v hv hk e => by
        rcases put_cases hv with ⟨rfl, rfl⟩ | ⟨ne, hv⟩
        · dsimp only; split_ifs <;> simp
        · obtain ⟨C₁, p₁, -, q₁⟩ := w.team k v m hv hk
          obtain ⟨C₂, p₂, -, q₂⟩ := w.team n u m hu hm
          obtain rfl : C₁ = C₂ := Option.some.inj (p₁.symm.trans p₂)
          exact absurd (Prod.ext e (by rw [← q₁, ← q₂, e])) ne
      exact ⟨P'.1, P'.2, P'.3, P'.4, P'.5, P'.6, P'.7, P'.8⟩
    unfold worthAt
    congr 2
    · simp only [simOf, Shared.flagged, ← recast_flag (x := τ m)]
    · simp only [deskOf, Shared.flagged, Record.flag]
      rw [show armedOf A key _ τ rs = armedOf A key t.log τ rs from rfl]
      exact congrArg (Desk.mk _ · _) (entries_same hu (by cases (τ m).coins n.1 <;> simp [entry, st]))
  simp only [earlyAct, mean_pure]
  by_cases ad : G.ρ.admits I C.val
  · exact (Z _ ((t.refused n u _, a), _) (Or.inr (Or.inr ad))).le.trans zero_le
  simp only [ad, false_and, decide_false]
  refine (H _ ((t.refused n u False, a), b) τ rs W T ⟨L.1, L.2, L.3⟩
    (L'.put' hu (by simp [st]) (by simp) rfl (fun _ _ => rfl) (fun _ _ => point) (by simp) (by simp))).trans_eq ?_
  unfold worthAt
  congr 2
  · rw [recast_flag n u u.val]; rfl
  · simp only [deskOf, Shared.refused, Shared.ended]
    rw [entries_same hu (by simp [entry, st])]; rfl
end RimeCapped.Levers.Any.Teams.Follow
