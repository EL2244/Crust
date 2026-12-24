import Refine.MoulinHelped.Join.Owing
import Refine.MoulinHelped.Join.SettleLateAfter
import Refine.MoulinHelped.Join.TakeCover
import Refine.MoulinHelped.Join.TakeSecrets
open Rust MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem tags_senders (t : MoulinHelped.Task G) : ∀ row ∈ t.rounds, ∀ fd ∈ row, Msg.Tags fd →
    ∃ s ∈ [t.partyList, t.receiverList, t.partyList ++ t.receiverList, Packed.dealtTo t true], fd.senders t = s := by
  cases t with
  | batch S key K => obtain ⟨K, k, w, T⟩ := K; cases k <;> simp [Task.rounds, checkRounds, testing_eq, Msg.Tags, Field.senders]
  | _ =>
    simp only [Task.rounds, checkRounds, testing_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons]
    and_intros <;> simp [Msg.Tags, Field.senders]

theorem cut_keys (l : Link G) (H : Here G) (sf : Safe G) (hSec : Secrets sf l H) (hd : Disjoint l.task.parties l.task.receivers)
    (hn : 1 ≤ l.n) (common private' : Bytes) (x : Cut G) (hx : l.cut common private' = some x) :
    ∀ y ∈ x.ps, TagsIn y.1.1 → sf.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2 := by
  intro y hy ht
  have hz : ∃ z : List Bytes, x.ps = (l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)).zip z := by
    unfold Link.cut at hx
    dsimp only at hx
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
    obtain ⟨z1, -, z2, -, hx⟩ := hx
    exact ⟨z2, by rw [← hx]⟩
  obtain ⟨z, hz⟩ := hz
  rw [hz] at hy
  have hy1 := (List.of_mem_zip hy).1
  obtain ⟨fd, hfd, hy2⟩ := List.mem_flatMap.1 hy1
  obtain ⟨j, hj, hyj⟩ := List.mem_map.1 hy2
  rw [← hyj] at ht ⊢
  have ht' : Msg.Tags fd := ht
  have hj' : j ∈ (fd.senders l.task).filter (fun x => decide (l.party ∈ fd.targets l.task x)) := by
    cases fd with
    | packed n => exact ht'.elim
    | _ => simpa [Field.sources] using hj
  simp only [List.mem_filter, decide_eq_true_eq] at hj'
  obtain ⟨hjs, hseat⟩ := hj'
  have key : j ∈ l.task.partyList ++ l.task.receiverList ∧ j ≠ l.party := by
    unfold Link.fields at hfd
    by_cases htr : l.attempts = 0 <;> [rw [if_pos htr] at hfd; rw [if_neg htr] at hfd]
    · obtain ⟨row, hrow, hx⟩ := Msg.mem_getD_row hfd
      obtain ⟨s', hs', htg⟩ := Msg.tags_rows l.task j row hrow fd hx ht'
      obtain ⟨s'', hs'', hsd⟩ := tags_senders l.task row hrow fd hx ht'
      rw [htg] at hseat
      rw [hsd] at hjs
      have hnd := (Msg.nodup_rows l.task hd s' hs').1
      refine ⟨(Msg.nodup_rows l.task hd s'' hs'').2 hjs, fun h => ?_⟩
      rw [h] at hseat
      exact (List.Nodup.not_mem_erase hnd) hseat
    · obtain ⟨row, hrow, hx⟩ := Msg.mem_getD_row hfd
      obtain ⟨hsd, htg⟩ := Msg.tags_online l.task j _ _ _ _ row hrow fd hx ht'
      rw [htg] at hseat
      rw [hsd] at hjs
      refine ⟨List.mem_append_left _ hjs, fun h => ?_⟩
      rw [h] at hseat
      exact (List.Nodup.not_mem_erase (Finset.sort_nodup _ _)) hseat
  exact (hSec.keys j key.1 key.2 (Or.inl hn)).1

theorem hereL_of_ne (H : Here G) (x : Cut G) (common : Bytes) (h : Host) (hn : H.l.n ≠ 0) :
    hereL X H x common h = { H with l := { stepped X H.l x common with ditherSalt := (if H.l.n = 1 then x.word else H.l.ditherSalt), audited := (if H.l.n = 2 then (commonL X H x common).audited else H.l.audited) } } := by
  simp only [hereL, if_neg hn]

theorem linkW_of_ne (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) (hn : l.n ≠ 0) :
    linkW X l x common w s = { stepped X l x common with ditherSalt := (if (stepped X l x common).n = 2 then x.word else (stepped X l x common).ditherSalt), audited := (if (stepped X l x common).n = 3 then ((stepped X l x common).common x w (auditW X l x common w s) common).audited else (stepped X l x common).audited), masked := maskedAt l.task l.attempts (l.n + 1) l.masked ((stepped X l x common).common x w (auditW X l x common w s) common).list } := by
  unfold linkW keyedW auditW
  rw [if_neg (by omega)]

theorem linkW_t (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) : (linkW X l x common w s).task = l.task := by
  unfold linkW keyedW; split <;> rfl

theorem late_rid_step (ar : OnlineRun G) (H : Here G) (x : Cut G) (common : Bytes) (nu : Bytes) (au : Finset ℕ) (hn : H.l.n ≠ 0)
    (h : (ar.transcript.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64 ∧ ar.transcript.past ≠ []) :
    (ar.transcript.reply 1).sid = fix 64 ({ stepped X H.l x common with ditherSalt := nu, audited := au } : Link G).sid ∧
      ({ stepped X H.l x common with ditherSalt := nu, audited := au } : Link G).sid.length = 64 ∧ ar.transcript.past ≠ [] := by
  have e : ({ stepped X H.l x common with ditherSalt := nu, audited := au } : Link G).sid = H.l.sid := by
    show ridOf X H.l x = _; unfold ridOf; rw [if_neg hn]
  rw [e]; exact h

theorem reply_late0 (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {keep : OutputShares} {γ : Type}
    {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β} (hM : MirrorL k.K s c p keep (serve keep) fin rest)
    (out : β → Option Bytes) (hL : EndsL out keep fin rest) (common private' : Bytes) (h : Host)
    (a : Option (Option Bytes)) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) :
    ∃ kf lock, p.Late k.K keep (serve keep) kf lock rest ∧ Agree k out c (fun s' p' => MirrorL k.K s' c p' keep (serve keep) fin rest) (EndsAt fin rest c keep)
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (Run.prog (Here.take0 k.K common private' >>= fun y => late k.K keep (serve keep) (kf y.1 y.2) >>= rest) p.H)
        ⟨h, a, none⟩) := by
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hLI, hwait, hLate, hlock, hOk, hopen, hn2, hn23, hbare, htaken,
    hseedlen, hlive, hland⟩ := hM
  refine ⟨kf, lock, hLate, ?_⟩
  rw [wire_reply k X ch c common private' s.1.1 _ f l hl, reply_pre_post, replyPre_eq]
  rw [take_eq, LawfulMonad.bind_assoc, lTests_bind]
  have hd := ok_disjoint l.task hOk
  have hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
      (s.1.2.2, s.2) f ⟨h, a, none⟩ (l.entry l.last fd) (p.H.entry l.last fd) := by
    intro fd hfd hse
    refine Msg.alike_entry l p.H fd hS (fun j => (hSec.sent j).1) hSec.seeds (fun h1 j hj => hSec.runs (by omega) j hj) ?_ l.last
    intro by' hb hn c hc
    subst hb
    have hr := Msg.octets_late l by' hfd hn
    exact hSec.audited (by rw [hr] at hse; simpa [Field.senders, Finset.mem_sort] using hse) c hc
  rcases tests_join l p.H c common private' _ _ s.1.1 (s.1.2.2, s.2) f ⟨h, a, none⟩ rfl hopen hS hbare hent
      (fun x hx => cut_keys l p.H s.2.1 hSec hd (by omega) common private' x hx) with ⟨hw, hloc⟩ | ⟨x, hx, hw, hloc⟩
  · rw [hw]
    obtain ⟨ee, hee, hloc⟩ := hloc
    rw [hloc]
    refine ⟨?_, fun _ => closed_set _ _ _⟩
    rcases hee with rfl | rfl <;> rfl
  · have hn0 : l.n ≠ 0 := by omega
    obtain ⟨-, hrest⟩ := rest_join k X ch l p.H common x _ (replyOwe c) takeRest s.1.1 _ (s.1.2.2, s.2) f h
      ⟨h, a, none⟩ ⟨rfl, rfl, rfl⟩ hS (.inl (hS.short.trans hLI.long))
    obtain ⟨hw2, -⟩ := hrest (fun h0 => hn0 h0.1)
    rw [hw, hw2, hloc]
    have hnH : p.H.l.n ≠ 0 := by rw [← hS.n]; exact hn0
    have hsafe : safeW k X l x common (s.1.2.2, s.2).2.1 (s.1.2.2, s.2).2.2 = s.2.1 := by simp [safeW, hn0]
    rw [hsafe, rest_late X k.K common p.H x _ h _ _ (by rw [← hS.n]; exact hn2) (fun h22 => by
      have ht : p.H.l.task = l.task := hS.t.symm
      have hn' := hS.n
      rw [ht] at h22; have := hn23 h22.2; omega) hLI.k0]
    rw [commonW_eq X hS x common s.1.1 s.2.1 hn0]
    have hc : c < ({ s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } : Wires G).links.length := by
      simp only [List.length_set]
      rcases Nat.lt_or_ge c s.1.1.links.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hl; simp at hl
    have hnd := olds_news_nodup l.task hOk
    have hsec1 := secrets_after k X (b := (s.1.2.2, s.2)) hS hSec hX.K h (by rw [hS.party]; exact hH.seed) x common s.1.1
      (fun h0 => absurd h0 hn0) (fun h0 => absurd h0 hn0) (partners_other l.task l.party hnd) hseedlen
    rw [hsafe] at hsec1
    have hl1 : (linkW X l x common s.1.1 s.2.1).runBelow = .inr e := by
      rw [← hat]; unfold linkW keyedW; split <;> rfl
    have hS1 := same_after X hS (Or.inr htaken) x common s.1.1 s.2.1 h
    obtain ⟨y, ow, o1, o2⟩ := owe_long k X ch (b := (s.1.2.2, s.2)) (f := f) hS1 hsec1 ((linkW_short X l x common _ _).trans (hS.short.trans hLI.long)) c l.task x
      (commonL X p.H x common) (badOf X l p.H x) { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
    rw [o1]
    have mk : (linkW X l x common s.1.1 s.2.1).masked = maskedAt l.task l.attempts (l.n + 1) l.masked (commonL X p.H x common).list := by
      rw [← commonW_eq X hS x common s.1.1 s.2.1 hn0, linkW_of_ne X l x common s.1.1 s.2.1 hn0, commonW, show keyedW X l x common s.1.1 s.2.1 = stepped X l x common from if_neg (by omega)]
    rw [hereL_of_ne X p.H x common h hnH] at hS1 hsec1 o2 ⊢
    rw [linkW_of_ne X l x common s.1.1 s.2.1 hn0] at hS1 hsec1 hl1 o2 mk ⊢
    exact late_after k X ch hX c e _ x (commonL X p.H x common) _ _ (s.1.2.2, s.2) f (by exact hl1) ar ha
      kf fin hwait _ ⟨h, a, none⟩ h rfl rfl rfl keep rest out hL
      { party := hLI.party, keep := hLI.keep, task := hLI.task, sent := hLI.sent, picks := hLI.picks, k0 := hLI.k0,
        rid := late_rid_step X ar p.H x common (if p.H.l.n = 1 then x.word else p.H.l.ditherSalt)
          (if p.H.l.n = 2 then (commonL X p.H x common).audited else p.H.l.audited) hnH hLI.rid, long := hLI.long }
      (hS1.owed y ow) (hsec1.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hOk (by show 3 ≤ l.n + 1; omega)
      (fun hm => by have := hn23 hm; show 24 ≤ l.n + 1; omega) hbare htaken
      (fun h2 => absurd h2 (by show l.n + 1 ≠ 2; omega)) hH hc hopen hlive (fun r z => (hland r z).1)
      (fun z u => by have := (hland _ z).2 u; rw [← mk] at this; exact this) (by exact o2)

/-- A reply at a link past its commit point carries the mirror to the next wait, or ends as the game's link does. -/
theorem reply_late' (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {keep : OutputShares} {γ : Type}
    {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β} (hM : MirrorL k.K s c p keep (serve keep) fin rest)
    (out : β → Option Bytes) (hL : EndsL out keep fin rest) (common private' : Bytes) (h : Host)
    (a : Option (Option Bytes)) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) :
    Agree k out c (fun s' p' => MirrorL k.K s' c p' keep (serve keep) fin rest) (EndsAt fin rest c keep)
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
  obtain ⟨kf, lock, hLa, hA⟩ := reply_late0 k X ch hX hM out hL common private' h a f hH
  rcases paused_reply0 k X p lock keep (serve keep) kf rest hLa common private' ⟨h, a, none⟩ with ⟨L', e'⟩ | e'
  · rw [e']; exact agree_spent _ _
  · rw [e']; exact hA
end Refine.Helped
