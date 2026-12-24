import Refine.MoulinMajorityFull.Proof.JoinHelperFine
import Refine.MoulinMajorityFull.Proof.JoinPlanAll
import Refine.MoulinMajorityFull.Proof.JoinPlanHelperEarly
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull

namespace Wired
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg
variable {G : Setup} {k : Kit G} {X : Tables} {ch : Pick}
theorem still_put_last {c} (l : Link G) (said : Response G) :
    Wired.Still k X ch (LinkAt c fun l' => l'.isOpen = true → lastW l' = false) (l.put c said) := by
  cases said
  case sent b =>
    refine still_bind (still_modify fun _ _ => linkAt_set ?_) fun _ => still_message _ _
    intro ho
    change lastW l = false
    change (!lastW l) = true at ho
    simpa using ho
  all_goals exact still_bind (still_modify fun _ _ => linkAt_set nofun) fun _ => hold_pure trivial

theorem reply_open_last (l : Link G) (c common private' w b f) (hl : w.links[c]? = some l) :
    LinkAt c (fun l' => l'.isOpen = true → lastW l' = false) (runW k X ch (l.reply k c common private') w b f).1.2 := by
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  rw [runW_bind, runW_get]; dsimp only
  rw [runW_bind, runW_need]
  by_cases ho : l.isOpen = true
  swap
  · rw [if_neg ho]; intro l' e o; rw [hl] at e; cases e; exact absurd o ho
  rw [if_pos ho]; dsimp only
  rw [runW_bind, runW_modify]; dsimp only
  refine (?_ : Wired.Still k X ch _ _) _ b f (linkAt_set nofun) |>.1
  have post (l₁ : Link G) (r x bad) : Wired.Still k X ch (LinkAt c fun l' => l'.isOpen = true → lastW l' = false)
      (replyPost c l.task l₁ x r bad) := by
    unfold replyPost
    refine still_bind (still_down _) fun _ => still_bind (still_down _) fun _ => still_bind (still_down _) fun _ => ?_
    dsimp only
    split
    exacts [still_bind (still_modify fun _ h => h) fun _ => still_put_last _ _,
      still_bind (hold_pure trivial) fun _ => still_put_last _ _]
  have rest (x bad) : Wired.Still k X ch (LinkAt c fun l' => l'.isOpen = true → lastW l' = false)
      (wRest k l common (replyPost c) w x bad) := by
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible exact post _ _ _ _)
      | rw [pure_bind] | with_reducible refine hold_bind (hold_keyed _ _ _) fun _ _ => ?_
      | with_reducible refine still_bind (still_down _) fun _ => ?_
      | with_reducible refine still_bind (still_hash _ _) fun _ => ?_ | split
  split
  · split
    · exact still_bind (still_entry _ _ _) fun _ => still_bind (still_need _) fun _ => still_bind (still_spoiled _ _) fun _ => rest _ _
    · exact still_bind (still_spoiled _ _) fun _ => rest _ _
  · exact hold_fail
end Wired

open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {X : Tables}

theorem JoinedH.stay_of {out : β → Option Bytes} {tries h h' D} {c : ℕ} {p : Paused G β} {common private' φ}
    {g : Moved G} {m q l'} (hA : Agree k out tries h (fun s' p' => JoinedH k.K out s' c p') D g (.wait m q l'))
    (hF : FineAll X c p common private' φ h' g) :
    ∀ l, g.2.1.1.links[c]? = some l → l.isOpen = true → l.task = p.H.l.task := by
  intro l hl ho
  obtain ⟨-, p', -, ⟨_, ⟨l0, e, _, _, _, hl0, -, -, hat, -⟩, -⟩, -⟩ := hA
  rcases (hF.2 l hl ho).2.2 with ⟨et, -⟩ | ⟨-, -, -, hr⟩
  · exact et
  · obtain rfl : l0 = l := Option.some.inj (hl0.symm.trans hl)
    rw [hat] at hr
    exact Bool.noConfusion hr

theorem JoinedH.waits_below (ch : Pick) (hX : Fits k X) {out : β → Option Bytes} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : JoinedH k.K out s c p) (hh : Linking.Helper p.H.l.task p.H.l.party) (h0 : CoreBare s) (common private' : Bytes) (n : ℕ)
    (h : Host) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) {m q l'} (he : next X (p.prog (some (common, private', n))) (stepLine h) = .wait m q l') :
    LastAt p.H.l.task p.H.l.party (p.H.l.n + 1) = false := by
  have hA := hJ.reply k X ch hX hh h0 common private' n h none f hH hfeed hcalls
  have hF := hJ.fineAll k X ch hX h0 common private' n h f hH hfeed hcalls
  rw [he] at hA
  obtain ⟨-, p', -, ⟨_, ⟨l1, e1, _, _, _, hl1, -, -, hat1, -, -, -, -, -, -, -, -, hop1, htr1, -⟩, -⟩, -⟩ := hA
  obtain ⟨l0, hl0, -, -⟩ := JoinedH.link hJ
  have hl1' : (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1.1.links[c]? = some l1 := hl1
  have hlast : lastW l1 = false := by
    have hw := hl1'
    rw [wire_reply k X ch c common private' s.1.1 _ f l0 hl0] at hw
    exact Wired.reply_open_last (k := k) (X := X) (ch := ch) l0 c common private' s.1.1 (s.1.2.2, s.2) f hl0 l1 hw hop1
  obtain ⟨hseat, -, hb⟩ := hF.2 l1 hl1' hop1
  rcases hb with ⟨et, en⟩ | ⟨-, -, -, hr⟩
  · rw [fields_last l1 htr1, et, hseat, en] at hlast
    exact hlast
  · rw [hat1] at hr
    exact Bool.noConfusion hr

theorem JoinedH.no_wait_end (ch : Pick) (hX : Fits k X) {out : β → Option Bytes} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : JoinedH k.K out s c p) (hh : Linking.Helper p.H.l.task p.H.l.party) (h0 : CoreBare s) (common private' : Bytes) (n : ℕ)
    (h : Host) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) {r : RunOf G} {t : MoulinMajority.Task G} (hAt : r.At t p.H) (hk5 : r.kind ≠ 5)
    (hfl : r.round + 1 = packedPassAt) :
    ∀ m q l', next X (p.prog (some (common, private', n))) (stepLine h) ≠ .wait m q l' := by
  intro m q l' he
  have hl := JoinedH.waits_below ch hX hJ hh h0 common private' n h f hH hfeed hcalls he
  have hn : p.H.l.n + 1 = 17 := by have := (hAt.2.2 hk5).2; simp only [packedPassAt] at hfl; omega
  rw [hn] at hl
  have hk := Linking.Helper.packed hh
  have hkeep : p.H.l.party ∉ p.H.l.task.signers := (Finset.mem_sdiff.1 hh).2
  generalize p.H.l.task = t0 at hl hk hkeep
  rcases t0 with ρ | ⟨S, key, sz⟩ | ⟨S, key, ρ⟩
  · exact hk rfl
  · rw [Send.lastAt_helper_17 S key sz hk _ hkeep] at hl; exact Bool.noConfusion hl
  · exact hk rfl

end Refine.MoulinMajorityFull
