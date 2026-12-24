import Refine.MoulinMajorityFull.Proof.JoinPointsLocalLate
import Refine.MoulinMajorityFull.Proof.JoinPointsWireLate
import Refine.MoulinMajorityFull.Proof.JoinSettleLocal
import Refine.MoulinMajorityFull.Proof.JoinTakeOrder
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables)

theorem exec_lift_ok (p : Prg α) (H H₁ : Here G) (a : α) (l l₁ : Line)
    (h : exec X (Run.prog (lift p : Run G α) H) l = (.ok (.ok (a, H₁)), l₁)) : H₁ = H ∧ exec X p.run l = (.ok (.ok a), l₁) := by
  refine ⟨exec_lift_state X p H H₁ a l l₁ h, ?_⟩
  rw [run_lift] at h
  simp only [ExceptT.run_map] at h
  rw [exec_map] at h
  rcases hp : exec X p.run l with ⟨(e | b) | _ | _, l₂⟩ <;> rw [hp] at h <;> simp [Except.map] at h
  obtain ⟨h1, -, h3⟩ := h
  rw [h1, h3]

theorem past_of_exec {p : Prog Query Query.Ans α} {l l' : Line} {r : Exit α} (he : exec X p l = (r, l'))
    (hl : l.past = []) : l'.past = [] := by
  have := exec_past_nil X p l hl; rw [he] at this; exact this

theorem need_of_exec {p : Prop} [Decidable p] {h : Halt} {u : Unit} {l l' : Line}
    (he : exec X (need p h).run l = (.ok (.ok u), l')) : p := by
  unfold need at he
  split_ifs at he with hp
  · exact hp
  · simp [exec_pure] at he

theorem mem_points_lift_bind (p : Prg α) (f : α → Run G β) (H : Here G) (l : Line) (hp : AllQ (Within []) p.run)
    {z : Point} (hz : z ∈ pointsAsked X (Run.prog (lift p >>= f) H) l) (hr : Risky z) :
    ∃ a l₁, exec X p.run l = (.ok (.ok a), l₁) ∧ z ∈ pointsAsked X (Run.prog (f a) H) l₁ := by
  rw [pointsAsked_run_bind] at hz
  have hno : ∀ l', z ∉ pointsAsked X (Run.prog (lift p : Run G α) H) l' := fun l' h =>
    absurd (allQ_points X (allR_lift p H hp) l' z h hr) List.not_mem_nil
  rcases he : exec X (Run.prog (lift p : Run G α) H) l with ⟨(e | ⟨a, H₁⟩) | _ | _, l₁⟩ <;> rw [he] at hz <;>
    simp only [List.append_nil] at hz
  · exact absurd hz (hno l)
  · obtain ⟨h1, h2⟩ := exec_lift_ok X p H H₁ a l l₁ he
    subst h1
    rcases List.mem_append.1 hz with hz | hz
    · exact absurd hz (hno l)
    · exact ⟨a, l₁, h2, hz⟩
  · exact absurd hz (hno l)
  · exact absurd hz (hno l)

theorem lTests_points (common private' : Bytes) (κ' : Here G → Cut G → Finset (Party G) → Run G γ) (H : Here G) (L : Line)
    (hLp : L.past = []) {z : Point} (hz : z ∈ pointsAsked X (Run.prog (lTests common private' κ') H) L) (hr : Risky z) :
    ∃ x, cutAt H.bare H.l common private' = some x ∧
      (∀ y, x.listed H.l.party = some y → ∃ L₁, exec X (H.entry H.l.last y.1).run L = (.ok (.ok y.2), L₁)) ∧
      ∃ L₁ bad L₂, (L₁ = L ∨ ∃ y, x.listed H.l.party = some y ∧ exec X (H.entry H.l.last y.1).run L = (.ok (.ok y.2), L₁)) ∧
        exec X (if H.bare = true then pure ∅ else H.spoiled x : Prg (Finset (Party G))).run L₁ = (.ok (.ok bad), L₂) ∧
        L₂.past = [] ∧ z ∈ pointsAsked X (Run.prog (κ' H x bad) H) L₂ := by
  unfold lTests at hz
  rw [pointsAsked_run_bind, run_get, pointsAsked_pure, exec_pure, List.nil_append] at hz
  dsimp only at hz
  rcases hc : cutAt H.bare H.l common private' with _ | x
  · simp only [hc] at hz
    rw [run_lift] at hz
    exact absurd hz List.not_mem_nil
  · simp only [hc] at hz
    refine ⟨x, rfl, ?_⟩
    have hsp : AllQ (Within []) (if H.bare = true then pure ∅ else H.spoiled x : Prg (Finset (Party G))).run :=
      allQ_prg_ite (fun _ => allQ_prg_pure _) (fun _ => allQ_spoiled H [] x)
    rcases hl : x.listed H.l.party with _ | y
    · simp only [hl] at hz
      obtain ⟨bad, L₂, hb, hz2⟩ := mem_points_lift_bind X _ _ H L hsp hz hr
      have hp2 := past_of_exec X hb hLp
      exact ⟨fun y hy => by simp at hy, L, bad, L₂, Or.inl rfl, hb, hp2, hz2⟩
    · simp only [hl] at hz
      obtain ⟨e, L₁, he, hz1⟩ := mem_points_lift_bind X _ _ H L (allQ_entry H [] _ _) hz hr
      obtain ⟨u, L₂, hn, hz2⟩ := mem_points_lift_bind X _ _ H L₁ (allQ_need _ _) hz1 hr
      have hye : y.2 = e := need_of_exec X hn
      obtain ⟨bad, L₃, hb, hz3⟩ := mem_points_lift_bind X _ _ H L₂ hsp hz2 hr
      have hp3 := past_of_exec X hb (past_of_exec X hn (past_of_exec X he hLp))
      have hL12 : L₂ = L₁ := by
        unfold need at hn; split_ifs at hn <;> simp [exec_pure] at hn
        exact hn.symm
      refine ⟨fun y' hy' => ?_, L₂, bad, L₃, Or.inr ⟨y, rfl, by rw [hL12, hye]; exact he⟩, hb, hp3, hz3⟩
      cases hy'
      exact ⟨L₁, by rw [hye]; exact he⟩
theorem allQ_headRest (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) :
    AllQ (Within (if H.l.n = 2 ∧ H.l.task.attempts ≠ 0 then auditPts H.l.sid x.word else []))
      (Run.prog (headRest common H x bad) H) := by
  unfold headRest
  by_cases hn0 : H.l.n = 0
  · simp only [hn0, if_true, show ¬ ((0 : ℕ) = 2) from by decide, false_and, if_false]
    refine allR_lift_bind _ _ _ (allQ_hashAt _ _ _) fun rid => ?_
    refine allR_lift_bind _ _ _ (allQ_hashAt _ _ _) fun dg => ?_
    refine allR_lift_pure_bind _ _ _ ?_
    refine allR_lift_bind _ _ _ (allQ_need _ _) fun _ => ?_
    split
    · split_ifs
      · exact allR_lift _ _ (allQ_halt _)
      · exact allR_lift_bind _ _ _ (allQ_leave _ _) fun _ => allR_lift _ _ (allQ_halt _)
    · exact allR_set_bind _ _ _ (allR_pure _ _)
  · simp only [hn0, if_false]
    refine allR_lift_pure_bind _ _ _ ?_
    refine allR_lift_bind _ _ _ (allQ_hashAt _ _ _) fun dg => ?_
    by_cases h2 : H.l.n = 2 ∧ H.l.task.attempts ≠ 0
    · simp only [h2, if_true, and_self, ne_eq, not_false_eq_true]
      refine allR_lift_bind _ _ _ (allQ_gAt_in _ _ _ (by simp [auditPts])) fun a => ?_
      refine allR_lift_bind _ _ _ (allQ_need _ _) fun _ => ?_
      split
      · split_ifs
        · exact allR_lift _ _ (allQ_halt _)
        · exact allR_lift_bind _ _ _ (allQ_leave _ _) fun _ => allR_lift _ _ (allQ_halt _)
      · exact allR_set_bind _ _ _ (allR_pure _ _)
    · simp only [h2, if_false]
      refine allR_lift_pure_bind _ _ _ ?_
      refine allR_lift_bind _ _ _ (allQ_need _ _) fun _ => ?_
      split
      · split_ifs
        · exact allR_lift _ _ (allQ_halt _)
        · exact allR_lift_bind _ _ _ (allQ_leave _ _) fun _ => allR_lift _ _ (allQ_halt _)
      · exact allR_set_bind _ _ _ (allR_pure _ _)

theorem headRest_points (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (k : Landing G → Run G β)
    (L : Line) {z : Point} (hz : z ∈ pointsAsked X (Run.prog (headRest common H x bad >>= k) H) L) (hr : Risky z) :
    (H.l.n = 2 ∧ H.l.task.attempts ≠ 0 ∧ z = .inr (.g (label "audit") (encode [H.l.sid, x.word]))) ∨
    ∃ y H' L', exec X (Run.prog (headRest common H x bad) H) L = (.ok (.ok (y, H')), L') ∧
      z ∈ pointsAsked X (Run.prog (k y) H') L' := by
  rw [pointsAsked_run_bind] at hz
  rcases List.mem_append.1 hz with hz | hz
  · left
    have h := allQ_points X (allQ_headRest common H x bad) L z hz hr
    split_ifs at h with h2
    · simp only [auditPts, List.mem_singleton] at h
      exact ⟨h2.1, h2.2, h⟩
    · exact absurd h List.not_mem_nil
  · right
    rcases he : exec X (Run.prog (headRest common H x bad) H) L with ⟨(e | ⟨y, H'⟩) | _ | _, L'⟩ <;> rw [he] at hz
    · exact absurd hz List.not_mem_nil
    · exact ⟨y, H', L', rfl, hz⟩
    · exact absurd hz List.not_mem_nil
    · exact absurd hz List.not_mem_nil
theorem late_pts_sub (d : Duty G) (keep : OutputShares) (a : OnlineRun G) :
    ∀ (F : PostCommit G γ) (s : State G) (H : Here G) (l : Line) (z : Point), z ∈ latePts X d keep F H l → Risky z →
      z ∈ lateHeadPts X a F s := by
  intro F
  induction F with
  | ask x k ih =>
    intro s H l z hz hr
    simp only [latePts, List.mem_append] at hz
    simp only [lateHeadPts, List.mem_append]
    rcases hz with hz | hz
    · left
      cases x with
      | offsets r A mu wt =>
        simp only [servePts] at hz
        rw [serve_picks_pts X d keep r A mu wt H l s a] at hz
        exact hz
      | _ => simp [servePts] at hz
    · right
      by_cases hst : ∃ key sh, x = .store key sh
      · obtain ⟨key, sh, rfl⟩ := hst
        rcases he : exec X (Run.prog (serve d keep (.store key sh)) H) l with ⟨(e | ⟨y, H'⟩) | _ | _, l'⟩ <;> rw [he] at hz
        · exact absurd hz List.not_mem_nil
        · exact ih y _ H' l' z hz hr
        · exact absurd hz List.not_mem_nil
        · exact absurd hz List.not_mem_nil
      · push Not at hst
        have he := (serve_ends X d keep s a x (fun key sh h => hst key sh h) H l).1
        rw [he] at hz
        exact ih _ _ H l z hz hr
  | _ => intro s H l z hz; simp [latePts] at hz
theorem lateHeadPts_bind_sub (a : OnlineRun G) {δ : Type} (F : PostCommit G γ) (g : γ → PostCommit G δ) :
    ∀ (s : State G) (z : Point), z ∈ lateHeadPts X a F s → z ∈ lateHeadPts X a (F >>= g) s := by
  induction F with
  | ask x k ih =>
    intro s z hz
    show z ∈ lateHeadPts X a (PartySteps.ask x fun y => k y >>= g) s
    simp only [lateHeadPts, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (ih _ _ _ hz)
  | _ => intro s z hz; simp [lateHeadPts] at hz
end Refine.MoulinMajorityFull
