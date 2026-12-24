import Refine.MoulinMajorityFull.Proof.JoinPointsWireStep
import Refine.MoulinMajorityFull.Proof.JoinSettlePost
import Refine.MoulinMajorityFull.Proof.JoinTakeRest
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

section Tests
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem ptsW_bind_right {p : W G α} {g : α → W G β} {w : Wires G} {b : GameState G × Safe G × KemState G} {f : Feed}
    {a : α} {w' : Wires G} {b' : GameState G × Safe G × KemState G} {f' : Feed} (h : Msg.runW k X ch p w b f = ((some a, w'), b', f'))
    {z : Point} (hz : z ∈ ptsW k X ch (g a) w' b' f') : z ∈ ptsW k X ch (p >>= g) w b f := by
  rw [ptsW_bind, h]
  exact List.mem_append_right _ hz
theorem ptsW_bind_left {p : W G α} {g : α → W G β} {w : Wires G} {b : GameState G × Safe G × KemState G} {f : Feed}
    {z : Point} (hz : z ∈ ptsW k X ch p w b f) : z ∈ ptsW k X ch (p >>= g) w b f := by
  rw [ptsW_bind]
  exact List.mem_append_left _ hz

theorem tests_pts (l : Link G) (H : Here G) (c : ℕ) (common private' : Bytes) (κ : Wires G → Cut G → Finset (Party G) → W G β)
    (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (hopen : l.isOpen = true)
    (x : Cut G) (hx : l.cut common private' = some x)
    (hent : ∀ y, x.listed l.party = some y → ∃ e, Msg.runW k X ch (l.entry l.last y.1)
      { w with links := w.links.set c { l with isOpen := false } } b f = ((some e, { w with links := w.links.set c { l with isOpen := false } }), b, f) ∧ y.2 = e)
    (hk : ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2) {z : Point}
    (hz : z ∈ ptsW k X ch (κ w x (((x.ps.filter (tagFails X l H x)).map (·.1.2)).toFinset))
      { w with links := w.links.set c { l with isOpen := false } } b f) :
    z ∈ ptsW k X ch (wTests l c common private' κ) w b f := by
  unfold wTests
  refine ptsW_bind_right k X ch (runW_get k X ch w b f) ?_
  refine ptsW_bind_right k X ch (by rw [runW_need, if_pos hopen]) ?_
  refine ptsW_bind_right k X ch (runW_modify k X ch _ w b f) ?_
  simp only [hx]
  rcases hy : x.listed l.party with _ | y
  · simp only
    exact ptsW_bind_right k X ch (runW_spoiled k X ch l H x _ b f hk) hz
  · simp only
    obtain ⟨e, he1, he2⟩ := hent y hy
    refine ptsW_bind_right k X ch he1 ?_
    refine ptsW_bind_right k X ch (by rw [runW_need, if_pos he2]) ?_
    exact ptsW_bind_right k X ch (runW_spoiled k X ch l H x _ b f hk) hz
end Tests
section Rest
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem ptsW_down (x : Vault G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    ptsW k X ch (MoulinMajority.down x) w b f = (vaultAtT k X ch x b f).2 := by
  show (vaultAtT k X ch x b f).2 ++ [] = _
  rw [List.append_nil]

theorem rest_pts (l : Link G) (common : Bytes) (x : Cut G) (bad : Finset (Party G))
    (κ : MoulinMajority.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β) (w w₁ : Wires G) (b : GameState G × Safe G × KemState G)
    (f : Feed) (hok : ¬ (l.n = 0 ∧ ¬ (∀ z ∈ x.ps, k.K.ct z.2))) :
    (l.n = 2 ∧ l.task.attempts ≠ 0 → .inr (.g (label "audit") (encode [l.sid, x.word])) ∈ ptsW k X ch (wRest k l common κ w x bad) w₁ b f) ∧
    (∀ z ∈ ptsW k X ch (κ l.task (linkW X l x common w b.2.1) x (commonW X l x common w b.2.1) bad) w₁
        (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f, z ∈ ptsW k X ch (wRest k l common κ w x bad) w₁ b f) := by
  have hdg : Msg.runW k X ch (Hash "view" [if l.n = 0 then sidOf X l x else l.digest, common]) w₁ b f =
      ((some (dgOf X l x common), w₁), b, f) := by
    unfold Hash; erw [Msg.runW_sec, safeAt_hash]; rfl
  unfold wRest
  dsimp only
  by_cases h0 : l.n = 0
  · have hall : ∀ z ∈ x.ps, k.K.ct z.2 := by
      by_contra hc; exact hok ⟨h0, hc⟩
    have hrid : Msg.runW k X ch (Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes)) w₁ b f =
        ((some (sidOf X l x), w₁), b, f) := by
      unfold sidOf Hash; rw [if_pos h0]; erw [Msg.runW_sec, safeAt_hash]
    have hk1 : keyedW X l x common w b.2.1 = linkK (stepped X l x common) x w b.2.1 := if_pos (by omega)
    have ha : ¬ ((linkK (stepped X l x common) x w b.2.1).n = 3 ∧ l.task.attempts ≠ 0) := fun ha => by
      have h3 : l.n + 1 = 3 := ha.1; omega
    have ha' : auditW X l x common w b.2.1 = 0 := by unfold auditW; rw [hk1, if_neg ha]
    refine ⟨fun h2 => absurd h2.1 (by omega), ?_⟩
    intro z hz
    rw [if_pos h0]
    refine ptsW_bind_right k X ch hrid ?_
    refine ptsW_bind_right k X ch hdg ?_
    rw [if_pos (by omega)]
    refine ptsW_bind_right k X ch ((runW_keyed k X ch _ x w w₁ b f).1 hall) ?_
    rw [if_neg ha]
    refine ptsW_bind_right k X ch (Msg.runW_pure k X ch _ _ _ _) ?_
    unfold linkW commonW safeW at hz
    rw [hk1, ha', if_pos h0] at hz
    exact hz
  · have hr : sidOf X l x = l.sid := if_neg h0
    have hdgB : Msg.runW k X ch (Hash "view" [l.digest, common]) w₁ b f = ((some (dgOf X l x common), w₁), b, f) := by
      unfold Hash dgOf; erw [Msg.runW_sec, safeAt_hash]; rw [if_neg h0]
    have hk1 : keyedW X l x common w b.2.1 = stepped X l x common := if_neg (by omega)
    simp only [if_neg h0]
    have hask : ∀ g : Fun, Msg.runW k X ch (MoulinMajority.down (.sec (.ask g))) w₁ b f = ((some (X.fn g), w₁), b, f) := fun g => by
      erw [Msg.runW_sec, safeAt_ask]
    refine ⟨fun h2 => ?_, fun z hz => ?_⟩
    · refine ptsW_bind_right k X ch (Msg.runW_pure k X ch _ _ _ _) ?_
      refine ptsW_bind_right k X ch hdgB ?_
      rw [if_neg (show ¬ (l.n + 1 = 1) by omega)]
      refine ptsW_bind_right k X ch (Msg.runW_pure k X ch _ _ _ _) ?_
      try dsimp only
      rw [if_pos (show l.n + 1 = 3 ∧ l.task.attempts ≠ 0 from ⟨by omega, h2.2⟩)]
      apply ptsW_bind_left
      rw [ptsW_down]
      show _ ∈ (runCT ch (vaultAnsT k X ch) (safely _) b f).2
      rw [vault_safely, safe_ask_pts]
      exact List.mem_singleton_self _
    · refine ptsW_bind_right k X ch (Msg.runW_pure k X ch _ _ _ _) ?_
      refine ptsW_bind_right k X ch hdgB ?_
      rw [if_neg (show ¬ (l.n + 1 = 1) by omega)]
      refine ptsW_bind_right k X ch (Msg.runW_pure k X ch _ _ _ _) ?_
      try dsimp only
      unfold linkW commonW safeW at hz
      rw [hk1, if_neg h0] at hz
      by_cases ha : l.n + 1 = 3 ∧ l.task.attempts ≠ 0
      · have haW : auditW X l x common w b.2.1 = X.fn (.g (label "audit") (encode [sidOf X l x, x.word])) := by
          unfold auditW; rw [hk1]; exact if_pos ha
        rw [if_pos ha]
        refine ptsW_bind_right k X ch (hask _) ?_
        rw [haW, hr] at hz
        dsimp only [stepped] at hz
        rw [hr] at hz
        exact hz
      · have haW : auditW X l x common w b.2.1 = 0 := by unfold auditW; rw [hk1]; exact if_neg ha
        rw [if_neg ha]
        refine ptsW_bind_right k X ch (Msg.runW_pure k X ch _ _ _ _) ?_
        rw [haW] at hz
        dsimp only [stepped] at hz
        rw [hr] at hz
        exact hz
end Rest
section Post
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem step_pts (l : Link G) (r : Broadcast G) (p : Private G) (e : ℕ) (he : l.runBelow = .inl e) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) : ∃ rest, ptsW k X ch (MoulinMajority.down (.step l r p)) w b f =
      (if l.n = 1 then namedPts l.task l.party (fun o => b.2.1.names.getD (l.runs o) []) (fun o => b.2.1.pairs.getD (l.keys o) []) l.sid
        else []) ++ (if l.n = 2 then ditherPts (l.seeds.map (b.2.1.names.getD · [])) l.dither else []) ++
      (if l.n = 23 ∧ l.task matches .keygen _ then (safeAtT k X ch .wideMask b.2 f).2 else []) ++ rest := by
  rw [ptsW_down]
  show ∃ rest, (runCT ch (vaultAnsT k X ch) (Vault.answer false (.step l r p)) b f).2 = _
  rw [vault_step_eq, he]
  exact stepIn_pts k X ch l _ b f

theorem wire_look_run (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (MoulinMajority.down .look) w b f = ((some (b.1.2.runs.map (·.log.head?.elim .other (·.1.step)),
      b.1.2.stored.map fun y => (y.1, y.2.1)), w), b, f) := by
  rw [runW_down, vaultAt_look]

theorem post_pts (c : ℕ) (t : MoulinMajority.Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) {z : Point}
    (hz : z ∈ ptsW k X ch (MoulinMajority.down (.step l r ⟨fun _ => none, l.received x, bad⟩)) w b f) :
    z ∈ ptsW k X ch (replyPost c t l x r bad) w b f := by
  unfold replyPost
  refine ptsW_bind_right k X ch (wire_look_run k X ch w b f) ?_
  exact ptsW_bind_left k X ch hz
end Post
section Whole
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem wireAtT_reply (c : ℕ) (common private' : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed)
    (l : Link G) (hl : w.links[c]? = some l) :
    (wireAtT k X ch (.reply c common private') w b f).2 = ptsW k X ch (l.reply k c common private') w b f := by
  have e : (wireAtT k X ch (.reply c common private') w b f).2 = ptsW k X ch (act k (.reply c common private')) w b f := rfl
  rw [e]
  simp only [act]
  rw [ptsW_bind, runW_get]
  simp only [hl]
  rfl

theorem reply_step_sub (l : Link G) (H : Here G) (c : ℕ) (common private' : Bytes) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (hopen : l.isOpen = true) (x : Cut G) (hx : l.cut common private' = some x)
    (hent : ∀ y, x.listed l.party = some y → ∃ e, Msg.runW k X ch (l.entry l.last y.1)
      { w with links := w.links.set c { l with isOpen := false } } b f = ((some e, { w with links := w.links.set c { l with isOpen := false } }), b, f) ∧ y.2 = e)
    (hk : ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2)
    (hok : ¬ (l.n = 0 ∧ ¬ (∀ z ∈ x.ps, k.K.ct z.2))) {z : Point}
    (hz : z ∈ ptsW k X ch (MoulinMajority.down (.step (linkW X l x common w b.2.1) (commonW X l x common w b.2.1)
      ⟨fun _ => none, (linkW X l x common w b.2.1).received x, ((x.ps.filter (tagFails X l H x)).map (·.1.2)).toFinset⟩))
      { w with links := w.links.set c { l with isOpen := false } } (b.1, safeW k X l x common b.2.1 b.2.2, b.2.2) f) :
    z ∈ ptsW k X ch (l.reply k c common private') w b f := by
  rw [reply_pre_post, replyPre_eq]
  refine tests_pts k X ch l H c common private' _ w b f hopen x hx hent hk ?_
  exact (rest_pts k X ch l common x _ (replyPost c) w _ b f hok).2 z (post_pts k X ch c _ _ x _ _ _ _ f hz)

theorem reply_audit (l : Link G) (H : Here G) (c : ℕ) (common private' : Bytes) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (hopen : l.isOpen = true) (x : Cut G) (hx : l.cut common private' = some x)
    (hent : ∀ y, x.listed l.party = some y → ∃ e, Msg.runW k X ch (l.entry l.last y.1)
      { w with links := w.links.set c { l with isOpen := false } } b f = ((some e, { w with links := w.links.set c { l with isOpen := false } }), b, f) ∧ y.2 = e)
    (hk : ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2)
    (h2 : l.n = 2 ∧ l.task.attempts ≠ 0) :
    .inr (.g (label "audit") (encode [l.sid, x.word])) ∈ ptsW k X ch (l.reply k c common private') w b f := by
  rw [reply_pre_post, replyPre_eq]
  refine tests_pts k X ch l H c common private' _ w b f hopen x hx hent hk ?_
  exact (rest_pts k X ch l common x _ (replyPost c) w _ b f (fun h => by omega)).1 h2
end Whole
end Refine.MoulinMajorityFull
