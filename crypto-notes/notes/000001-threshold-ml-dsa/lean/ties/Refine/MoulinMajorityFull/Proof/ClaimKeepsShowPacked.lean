import Refine.MoulinMajorityFull.Proof.ClaimKeepsShowLive
import Refine.MoulinMajorityFull.Proof.JoinHelper
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem end_of_mirror_helper (k : Kit G) {X : Tables} (hX : Fits k X) {run : RunQ (DutyQ B W) B} {γ : Type}
    {P : Prg (γ × Here G)} {kind : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Halt → Prop}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hshown : ∀ y, kind (.Err y) .disclosed → y = .shown) (hsrc : ∀ y e, kind (.Err y) e → y = .source → e = .source)
    {ch : Chain (DutyQ B W)}
    (hrun : ∀ past h, ShortPast (Line.start past (some h)) → Meets X id kind (run ch.duty (Line.start past (some h))) P
      (Line.start past (some h)) R) (hsp : ShortPast (Line.start ch.tape none))
    {p : Paused G γ} (hc : ChainAt X P ch p) (hns : NoSpent P.run) (hsw : ShortWords P.run)
    (hold : ∀ z ∈ pointsAsked X P.run (Line.start ch.tape none), Risky z → ¬ Bad X z) {os : OnState G} {cL : ℕ}
    (hmir : ∃ rest, MirrorEH k.K os cL p rest)
    (pick : Pick) (f : Feed) (hq : Host) :
    ∃ yq c' h', ch.step run hq (some none) = .ok (.ended yq, c', h') ∧
      PartyQ.Fits (Stood.ended yq : Stood (DoneQ B) EndQ) c' ∧ yq ≠ .source ∧ h' = hq ∧
      (∀ w, PartyQ.leftOf c' = some w → yq = .shown) ∧
      (wireAt k X pick (.abort cL) os.1.1 (os.1.2.2, os.2) f).1 = PartyQ.leftOf c' := by
  have hout : ∃ (e : Halt) (l' : Line), next X (p.prog none) (Line.start [] (some hq)) = .done (.error e) l' ∧
      l'.host = some hq ∧ l'.made = [] ∧ (e = .disclosed ∨ e = .fail) ∧ (e = .fail → l'.left = none) ∧
      (wireAt k X pick (.abort cL) os.1.1 (os.1.2.2, os.2) f).1 = (match l'.left with | some (some m) => some m | _ => none) ∧
      (∀ z ∈ pointsAsked X (p.prog none) (Line.start [] (some hq)), ¬ Risky z) := by
    obtain ⟨rest, hM⟩ := hmir
    · obtain ⟨l, e0, a, kf, lock, hl, -, -, -, -, -, -, hP, -⟩ := id hM
      have hs := stop_early_helper k X pick hX hM hq none f
      have hn := stop_next k X hP (Line.start [] (some hq)) rfl
      have hnew : ∀ z ∈ pointsAsked X (p.prog none) (Line.start [] (some hq)), ¬ Risky z := fun z hz hr =>
        List.not_mem_nil (stop_points (X := X) k.K hP (Line.start [] (some hq)) [] z hz hr)
      by_cases hsh : p.H.ShowsAt lock
      · rw [if_pos hsh] at hn
        refine ⟨.disclosed, _, hn, rfl, rfl, Or.inl rfl, (fun e => by cases e), ?_, hnew⟩
        rw [show (⟨[], some hq, [], none, none, false⟩ : Line) = Line.start [] (some hq) from rfl, hn] at hs
        obtain ⟨m, hm1, hm2⟩ := hs
        rw [hm2]; simp only [Option.some.injEq] at hm1 ⊢; exact hm1.symm
      · rw [if_neg hsh] at hn
        refine ⟨.fail, _, hn, rfl, rfl, Or.inr rfl, fun _ => rfl, ?_, hnew⟩
        rw [show (⟨[], some hq, [], none, none, false⟩ : Line) = Line.start [] (some hq) from rfl, hn] at hs
        exact hs
  obtain ⟨e, l', hE, hhost, hmade, he, hfail, hwire, hnew⟩ := hout
  have hsp' : ShortPast (Line.start (ch.tape ++ [.got none]) (some hq)) := by
    intro c0 p0 n0 hmem
    rcases List.mem_append.1 hmem with hmem | hmem
    · exact hsp c0 p0 n0 hmem
    · simp at hmem
  have hm0 := hrun (ch.tape ++ [.got none]) hq hsp'
  obtain ⟨yq, hstep, hk⟩ := end_step X run kind P R hkind hR ch p hc hq hm0 hold hnew hE
  have hgood : ∀ z ∈ pointsAsked X P.run (Line.start (ch.tape ++ [.got none]) (some hq)), Risky z → ¬ Bad X z := by
    obtain ⟨m, l₀, hw⟩ := hc
    have hl0 : l₀.left = none := by
      have := upto_waits_left X P.run (Line.start ch.tape none); rw [hw] at this; exact this
    rw [chain_points X P.run ch.tape m p.prog l₀ hw none hq, hl0]
    intro z hz hr
    rcases List.mem_append.1 hz with hz | hz
    · exact hold z hz hr
    · exact absurd hr (hnew z hz)
  have hfit := reply_fits hsw hns hc hm0 hgood hstep
  refine ⟨yq, _, _, hstep, hfit, fun hy => ?_, by rw [hhost]; rfl, fun w hw => ?_, ?_⟩
  · have := hsrc yq e hk hy
    rcases he with rfl | rfl <;> cases this
  · rcases he with rfl | rfl
    · exact hshown yq hk
    · simp only [PartyQ.leftOf, hfail rfl] at hw; cases hw
  · rw [hwire]; simp only [PartyQ.leftOf]; rcases l'.left with _ | _ | m <;> rfl

end Refine.MoulinMajorityFull
