import Refine.MoulinHelped.Join.SettleLatePass
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem late_after (hX : Fits k X) (c e : ℕ) (l1 : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (w1 : Wires G)
    (b1 : GameState G × Safe G × KemState G) (f : Feed) (he : l1.runBelow = .inr e) (ar : OnlineRun G) (ha : b1.1.2.runs[e]? = some ar)
    {γ : Type} (kf : Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G γ) (fin : γ → PostCommit G (Option ReadyBatch))
    (hwait : ar.wait = some fun r lst => kf r lst >>= fin) (H : Here G) (L : Line) (h : Host) (hLp : L.past = [])
    (hLh : L.host = h) (hLs : L.stopped = false) (keep : OutputShares) (rest : Last γ → Run G β)
    (out : β → Option Bytes) (hL : EndsL out keep fin rest) (hLI : LateIs ar H keep) (hS : Same l1 H.l)
    (hSec : Secrets b1.2.1 l1 H) (hOk : l1.task.Ok) (hn3 : 3 ≤ l1.n) (hn24 : l1.task matches .keygen _ → 24 ≤ l1.n)
    (hbare : H.bare = false) (htaken : l1.taken = H.l.taken) (hseedlen : l1.n = 2 → l1.party ∈ l1.task.rounders → l1.task.candidates ≤ l1.seeds.length)
    (hH : HostIs k h H.l.party b1 f) (hc : c < w1.links.length) (hopen : l1.isOpen = true)
    (hlive : ∀ y, (ar.log.head?.elim .other (·.1.step)) = .testValue y → l1.live = (List.range 32).countP (y · ≠ none))
    (hland : ∀ r lst, Lands (l1.attempts = 0 ∧ l1.task.attempts ≠ 0 ∧ l1.party ∈ l1.task.parties) l1.n (kf r lst >>= fin))
    (hload : ∀ lst, (H.spread = false → lst = r.list) → Loads l1.task l1.attempts l1.n l1.masked (kf r lst >>= fin))
    (howe : l1.Loaded → ∀ p, Masks l1.masked (some p) → H.l.party ∈ H.l.task.parties → l1.owed = owedOf X H p.maskedKey) :
    Agree k out c (fun s' p' => MirrorL k.K s' c p' keep (serve keep) fin rest) (EndsAt fin rest c keep)
      (let y := Msg.runW k X ch (replyPost c l1.task l1 x r bad) w1 b1 f; (y.1.1, (y.1.2, y.2.1), y.2.2))
      (next X (Run.prog (takeEnd x r bad (lateMid r H) >>= fun y => late k.K keep (serve keep) (kf y.1 y.2) >>= rest)
        (lateMid r H)) L) := by
  obtain ⟨⟨sn, bd⟩, hhead, hecho, hlists, hspread, hlast⟩ := hLI.sent
  have hheard := heard_eq ar r ⟨fun _ => none, l1.received x, bad⟩ hwait hhead
  dsimp only at hecho hlists hspread hlast
  have hte := takeEnd_ends (X := X) x r bad (lateMid r H) L
  have hseat : ar.party = H.l.party := hLI.party
  have hhand : l1.received x = H.l.received x := handed_same hS x
  have hlen : ∀ s' : State G, s'.runs = b1.1.2.runs.set e { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ } →
      s'.runs.length = b1.1.2.runs.length := fun s' hs' => by rw [hs']; simp
  by_cases hT2 : H.lists ∧ (if H.spread then H.l.received x false else r.list) H.l.party ≠ H.l.last.entry H.l.party
  · have hq : ar.heard r ⟨fun _ => none, l1.received x, bad⟩ = some (.inl .quiet) := by
      rw [hheard]; simp only [hlists, hspread, hseat, hlast, hhand]; rw [if_pos hT2]
    rw [post_gen k X ch c l1.task l1 x r bad w1 b1 f e he (hS.short.trans hLI.long) .quiet _ (coreAt_next_inl X ch e r _ b1.1 f ar .quiet ha hq)
      (hlen _ rfl), show l1.deposits .quiet = .quiet from rfl, runW_put_other k X ch _ c .quiet (fun _ h => nomatch h)]
    have hT2' : (lateMid r H).lists ∧ (if (lateMid r H).spread then (lateMid r H).l.received x false else r.list)
        (lateMid r H).l.party ≠ (lateMid r H).l.last.entry (lateMid r H).l.party := hT2
    rw [next_run_bind, hte.2, if_pos hT2', if_pos hT2']
    exact ⟨rfl, fun _ => closed_of_set _ _ _ _ rfl rfl⟩
  · have hT2' : ¬ ((lateMid r H).lists ∧ (if (lateMid r H).spread then (lateMid r H).l.received x false else r.list)
        (lateMid r H).l.party ≠ (lateMid r H).l.last.entry (lateMid r H).l.party) := hT2
    have hfil : ((sn.echo.erase ar.party).filter (· ∈ (⟨fun _ => none, l1.received x, bad⟩ : Private G).spoiled)) =
        ((lateMid r H).echo.erase (lateMid r H).l.party).filter (· ∈ bad) := by
      rw [hecho, hseat]; rfl
    rcases hmin : (((lateMid r H).echo.erase (lateMid r H).l.party).filter (· ∈ bad)).min with _ | j
    · have hlst : (if sn.spread then l1.received x false else r.list) =
          (if (lateMid r H).spread then (lateMid r H).l.received x false else r.list) := by
        rw [hspread, hhand]; rfl
      have hq : ar.heard r ⟨fun _ => none, l1.received x, bad⟩ =
          some (.inr (kf r (if (lateMid r H).spread then (lateMid r H).l.received x false else r.list) >>= fin)) := by
        rw [hheard, if_neg (by rw [hlists, hspread, hseat, hlast]; simpa [hhand] using hT2), hfil, hmin]
        simp only [Option.elim]
        rw [← hlst]
      rw [next_run_bind, hte.2, if_neg hT2', if_neg hT2', hmin]
      exact late_pass k X ch hX c e l1 x r bad w1 b1 f he ar ha _ fin hq H L h hLp hLh hLs keep rest out hL hLI.keep hseat
        hLI.task hS hSec hOk hn3 hn24 hbare htaken hseedlen hlive hLI.picks hLI.k0 hH hc hopen hLI.rid hLI.long (hland _ _)
        (hload _ fun e => if_neg (by rw [show (lateMid r H).spread = H.spread from rfl, e]; nofun)) howe
    · have hq : ar.heard r ⟨fun _ => none, l1.received x, bad⟩ = some (.inl (.complaint j)) := by
        rw [hheard, if_neg (by rw [hlists, hspread, hseat, hlast]; simpa [hhand] using hT2), hfil, hmin]; rfl
      rw [post_gen k X ch c l1.task l1 x r bad w1 b1 f e he (hS.short.trans hLI.long) (.complaint j) _ (coreAt_next_inl X ch e r _ b1.1 f ar _ ha hq)
        (hlen _ rfl), show l1.deposits (.complaint j) = .complaint j from rfl, runW_put_other k X ch _ c (.complaint j) (fun _ h => nomatch h)]
      rw [next_run_bind, hte.2, if_neg hT2', if_neg hT2', hmin]
      by_cases ht : H.l.task.attempts = 0
      · have ht' : (lateMid r H).l.task.attempts = 0 := ht
        simp only [ht', ↓reduceIte]
        exact ⟨⟨_, rfl⟩, fun _ => closed_of_set _ _ _ _ rfl rfl⟩
      · have ht' : ¬ (lateMid r H).l.task.attempts = 0 := ht
        simp only [ht', ↓reduceIte]
        refine ⟨⟨le 1 (H.l.task.number j), by simp [Line.leave, lateMid], ?_⟩, fun _ => closed_of_set _ _ _ _ rfl rfl⟩
        simp only [hS.t]
end Refine.Helped
