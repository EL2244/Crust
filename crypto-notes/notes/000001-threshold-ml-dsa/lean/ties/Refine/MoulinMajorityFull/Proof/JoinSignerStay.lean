import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
import Refine.MoulinMajorityFull.Proof.JoinPlanWireLate
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyHelp
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Wired
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

namespace Wired
variable {k X ch}
theorem tail_stay {c : ℕ} {t : MoulinMajority.Task G} (l : Link G) (r : Broadcast G) (said : Response G) {w : Wires G}
    (hw : LinkAt c (·.isOpen = false) w) (W : MoulinMajority.World G) (st : State G) (S : Safe G) (R : KemState G) (f : Feed) :
    LinkAt c (fun l' => l'.isOpen = true → l'.task = l.task)
      (runW k X ch (replyTail c t l r (st.runs.map (·.log.head?.elim .other (·.1.step)), st.stored.map fun y => (y.1, y.2.1))
        said) w ((W, st), S, R) f).1.2 := by
  unfold replyTail
  simp only [Msg.runW_bind]
  rw [runW_down_take, vaultAt_look]
  simp only [lt_self_iff_false, ↓reduceIte, false_and]
  have hw' : LinkAt c (fun l' => l'.isOpen = true → l'.task = l.task) w := fun l' e o => by rw [hw l' e] at o; cases o
  refine (?_ : Wired.Still k X ch _ _) _ _ _ hw' |>.1
  exact still_put _ _ fun _ _ _ => rfl
end Wired

theorem reply_early_stay (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) (common private' : Bytes) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hk0 : p.H.l.task.slots ≠ 0)
    (hno : ∀ κ : PrepResult G, ¬ PassAt p.H.l.task p.H.l.party (p.H.l.n + 1) (.done κ : PreCommit G (PrepResult G))) :
    ∀ l', (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1.1.links[c]? = some l' → l'.isOpen = true →
      l'.task = p.H.l.task := by
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, -, hblind, hNP, hOk, hopen, htries, hbare,
    hseedlen, hseatIn, hkemT⟩ := hM
  have hnd := olds_news_nodup l.task hOk
  have hk := fun x hx => cut_keys_early l p.H s.2.1 hSec (ok_disjoint l.task hOk) htries common private' x hx
  have hent := entries_alike (k := k) (X := X) (ch := ch) (b := (s.1.2.2, s.2)) hS hSec
    (w := { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }) (f := f) (L := stepLine h)
  have closed : LinkAt c (·.isOpen = false) { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } := linkAt_set rfl
  obtain ⟨y0, hy0, -⟩ := hEI.sent
  have hwd : ¬ (l.n = 22 ∧ isMake p.H.l.task = true) := by
    rintro ⟨-, hmk⟩
    revert hmk hk0
    rcases p.H.l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> simp [isMake, Task.slots]
  have hsec : ∀ x, l.cut common private' = some x → ¬ (l.n = 0 ∧ ¬ ∀ z ∈ x.ps, k.K.ct z.2) →
      Secrets (safeW k X l x common (s.1.2.2, s.2).2.1 (s.1.2.2, s.2).2.2) (linkW X l x common s.1.1 (s.1.2.2, s.2).2.1)
        (hereL X p.H x common h) := by
    intro x hx hc
    refine secrets_after k X hS hSec hX.K h (by rw [hS.party]; exact hH.seed) x common s.1.1 (cover_first hx · htries hseatIn)
      (fun h0 z hz => ?_) (partners_other l.task l.party hnd) (fun _ => hseedlen)
    obtain ⟨hfd, hsrc⟩ := cut_ps_src hx z hz
    rw [first_fields_keygen l h0 htries] at hfd
    have hmem := sources_targets_first l.task hnd l.party z.1.2 z.1.1 hfd hsrc
    rw [← first_fields_keygen l h0 htries] at hmem
    exact hkemT h0 z.1.2 hmem
  suffices a : LinkAt c (fun l' => l'.isOpen = true → l'.task = l.task)
      (runW k X ch (l.reply k c common private') s.1.1 (s.1.2.2, s.2) f).1.2 by
    intro l' hl' ho
    rw [wire_reply k X ch c common private' s.1.1 _ f l hl] at hl'
    exact (a l' hl' ho).trans hS.t
  rcases take_join_plain' (X := X) k ch l p.H c e common private' s.1.1 (s.1.2.2, s.2) f h (stepLine h)
    ⟨rfl, rfl, rfl⟩ hopen hS hbare hent hk hat (Or.inl htries) hnd hwd hsec (fun y => early k.K (kf y.1 y.2) >>= rest) with
    ⟨more, ee, L', hw1, -⟩ | ⟨x, named, dd, hx, -, hw1, -⟩ <;> rw [hw1]
  · exact fun l' e o => by rw [closed l' e] at o; cases o
  simp only [vaultAt_look]
  have hLt : (linkW X l x common s.1.1 s.2.1).task = l.task := (linkW_n X l x common s.1.1 s.2.1).2.2
  have hhear := heard_eq ar (commonW X l x common s.1.1 s.2.1)
    (privOf (linkW X l x common s.1.1 s.2.1) x (badOf X l p.H x) named) hwait (s := y0.1) (b := y0.2) hy0
  have hP := fun lst => (hNP (commonW X l x common s.1.1 s.2.1) lst).2
  have stay (said W) := Wired.tail_stay (k := k) (X := X) (ch := ch) (t := l.task) (linkW X l x common s.1.1 s.2.1)
    (commonW X l x common s.1.1 s.2.1) said closed W s.1.2.2.2 (safeW k X l x common s.2.1 s.2.2) s.2.2 f
  simp only [hLt] at stay
  generalize (if y0.1.spread = true then (privOf (linkW X l x common s.1.1 s.2.1) x (badOf X l p.H x) named).received false
    else (commonW X l x common s.1.1 s.2.1).list) = lst at hhear
  split_ifs at hhear
  · rw [coreAt_reply_inl X ch e _ _ _ _ _ f ar _ ha hhear]; exact stay _ _
  generalize Finset.min (α := Party G) _ = o at hhear
  rcases o with _ | j
  swap
  · rw [coreAt_reply_inl X ch e _ _ _ _ _ f ar _ ha hhear]; exact stay _ _
  simp only [Option.elim] at hhear
  have hP1 := hP lst
  generalize kf (commonW X l x common s.1.1 s.2.1) lst = F at hhear hP1
  cases F with
  | ask q _ => exact q.elim
  | fail => rw [coreAt_reply_fail X ch e _ _ _ _ _ f ar ha hhear]; exact stay _ _
  | send m kk => rw [coreAt_reply_send X ch e _ _ _ _ _ f ar m kk ha hhear]; exact stay _ _
  | done κ => exact absurd (by rw [← hS.t, ← hS.party, ← hS.n]; exact hP1) (hno κ)

theorem Joined.stay (hX : Fits k X) {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hL : Joined k.K view d s c p) (common private' : Bytes) (h : Host) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hk : p.H.l.task.slots ≠ 0) (hn : p.H.l.n + 1 ≠ 18) :
    ∀ l, (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1.1.links[c]? = some l → l.isOpen = true →
      l.task = p.H.l.task := by
  rcases hL with ⟨_, _, m, -⟩ | ⟨_, _, _, _, m, -⟩
  · exact reply_early_stay k X ch hX m common private' h f hH hk fun κ hp => hn (hp.2.2.2 hk)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hLI, -⟩ := m
    exact absurd hLI.k0 hk

end Refine.MoulinMajorityFull
