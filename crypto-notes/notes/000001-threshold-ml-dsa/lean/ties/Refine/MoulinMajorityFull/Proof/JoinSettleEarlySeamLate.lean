import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySeam
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySendCase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type}

inductive NumSim : PostCommit G β → PostCommit G β → Prop
  | done (b : β) : NumSim (.done b) (.done b)
  | fail : NumSim .fail .fail
  | send (m : Outgoing G OutputShares) {k k' : Broadcast G → (Party G → Vals) → PostCommit G β} (h : ∀ r l, NumSim (k r l) (k' r l)) :
      NumSim (.send m k) (.send m k')
  | ask (x : Ask) {k k' : x.Ans → PostCommit G β} (h : ∀ y, NumSim (k y) (k' y)) : NumSim (.ask x k) (.ask x k')
  | store {key key' : KeyInfo} (sh : OutputShares → Vals) (hrho : key.rho = key'.rho) (hT : key.t = key'.t) {k k' : Unit → PostCommit G β}
      (h : ∀ y, NumSim (k y) (k' y)) : NumSim (.ask (.store key sh) k) (.ask (.store key' sh) k')
  | report {key key' : KeyInfo} {k k' : Unit → PostCommit G β} (h : ∀ y, NumSim (k y) (k' y)) :
      NumSim (.ask (.report key) k) (.ask (.report key') k')

theorem NumSim.refl : ∀ F : PostCommit G β, NumSim F F
  | .done b => .done b
  | .fail => .fail
  | .send m k => .send m fun r l => NumSim.refl (k r l)
  | .ask x k => .ask x fun y => NumSim.refl (k y)

theorem NumSim.bind {x x' : PostCommit G β} (hx : NumSim x x') {g g' : β → PostCommit G γ} (hg : ∀ a, NumSim (g a) (g' a)) :
    NumSim (x >>= g) (x' >>= g') := by
  induction hx with
  | done b => exact hg b
  | fail => exact .fail
  | send m h ih => exact .send m fun r l => ih r l
  | ask x h ih => exact .ask x fun y => ih y
  | store sh hrho hT h ih => exact .store sh hrho hT fun y => ih y
  | report h ih => exact .report fun y => ih y

theorem NumSim.map {x x' : PostCommit G β} (hx : NumSim x x') (f : β → γ) : NumSim (f <$> x) (f <$> x') :=
  NumSim.bind hx fun a => .done (f a)

theorem storing_sim (s : Finset (Party G)) {key key' : KeyInfo} (sh : OutputShares → Vals) (hrho : key.rho = key'.rho) (hT : key.t = key'.t) :
    NumSim (storing s key sh) (storing s key' sh) := by
  unfold storing
  exact NumSim.bind (.store sh hrho hT fun y => .done y) fun _ =>
    NumSim.bind (NumSim.refl _) fun _ => .report fun y => .done y

variable (K : Kem)
theorem late_numSim (keep : OutputShares) (d : Duty G) {F F' : PostCommit G β} (h : NumSim F F') :
    late K keep (serve d keep) F = late K keep (serve d keep) F' := by
  induction h with
  | done b => rfl
  | fail => rfl
  | send m h ih =>
    simp only [late, lateP]
    congr 1; funext x
    cases x with
    | last m' => rfl
    | done p =>
      obtain ⟨r, l⟩ := p
      simp only [late] at ih
      simp only
      rw [ih r l]
  | ask x h ih =>
    simp only [late, lateP]
    congr 1; funext y
    simp only [late] at ih; exact ih y
  | @store key key' sh hrho hT k k' h ih =>
    have hs : store d key (sh keep) = store d key' (sh keep) := by
      obtain ⟨no1, of1, h1, rho1, T1⟩ := key
      obtain ⟨no2, of2, h2, rho2, T2⟩ := key'
      simp only at hrho hT
      subst hrho hT
      rfl
    simp only [late, lateP, serve]
    rw [hs]
    congr 1; funext y
    simp only [late] at ih; exact ih y
  | report h ih =>
    simp only [late, lateP, serve]
    congr 1; funext y
    simp only [late] at ih; exact ih y

theorem keygen_sim (t : MoulinMajority.Task G) (j : Party G) (rid : Dig) (no of no' of' : ℕ) :
    NumSim (keygenFinish t j rid no of) (keygenFinish t j rid no' of') := by
  unfold keygenFinish
  repeat (first
    | exact storing_sim _ _ rfl rfl
    | (refine NumSim.bind (NumSim.refl _) fun a => ?_; try (rcases a with ⟨_, _⟩); try dsimp only))

theorem resharing_sim (t : MoulinMajority.Task G) (j : Party G) (key : KeyInfo) (ρ no no' : ℕ) :
    NumSim (resharing t j key ρ no) (resharing t j key ρ no') := by
  unfold resharing
  repeat (first
    | exact storing_sim _ _ rfl rfl
    | (refine NumSim.bind (NumSim.refl _) fun a => ?_; try (rcases a with ⟨_, _⟩); try dsimp only))

theorem entered_sim (H : Here G) (κ : PrepResult G) (en : Entry G) (ht : en.transcript.task = H.l.task) (hs : en.party = H.l.party)
    (hrid : (en.transcript.reply 1).sid = (H.reply 1).sid) (hw : (en.transcript.reply 4).word = (H.reply 4).word) (htold : en.revealed = κ.revealed) :
    NumSim (entered H κ) (flowOf en) := by
  unfold entered flowOf
  rw [ht, hs, hrid, hw, htold]
  rcases H.l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · exact NumSim.map (keygen_sim _ _ _ _ _ _ _) _
  · exact NumSim.refl _
  · exact NumSim.map (resharing_sim _ _ _ _ _ _) _

theorem early_done_next (X : Tables) (κ : PrepResult G) (rest : Last (PrepResult G) → Run G β) (H : Here G) (L : Line) :
    next X (Run.prog (early K (.done κ) >>= rest) H) L = next X (Run.prog (rest (.done κ)) H) L := by
  rw [next_run_bind]; rfl

def EndsK (t : MoulinMajority.Task G) (share : Vals) (d : Duty G) (rest : Last (PrepResult G) → Run G β)
    (tail : OutputShares → Last (Option ReadyBatch) → Run G β) : Prop :=
  ∀ κ (H : Here G), H.l.task = t → (rest (.done κ)).run H =
    (do let keep ← pass κ share; let H ← get; late K keep (serve d keep) (entered H κ) >>= tail keep).run H
theorem rest_done_next (X : Tables) {t : MoulinMajority.Task G} {share : Vals} {d : Duty G} {rest : Last (PrepResult G) → Run G β}
    {tail : OutputShares → Last (Option ReadyBatch) → Run G β} (hE : EndsK K t share d rest tail) (κ : PrepResult G) (H : Here G) (ht : H.l.task = t)
    (L : Line) :
    next X (Run.prog (rest (.done κ)) H) L =
      next X (Run.prog (late K (enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share)
        (serve d (enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share))
        (entered H.passed κ) >>=
          tail (enterKeep H.l.task H.l.party (passOut κ H.l.party H.l.task H.own) H.wide share)) H.passed) L := by
  show next X ((rest (.done κ)).run H).run L = _
  rw [hE κ H ht]
  simp only [StateT.run_bind, pass_run, pure_bind, StateT.run_get]
  rfl

theorem flowOf_send (en : Entry G) : ∃ m k, flowOf en = .send m k ∧ (m.step matches .testValue _) = false := by
  unfold flowOf
  rcases en.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> exact ⟨_, _, rfl, rfl⟩

theorem Flow.bind_done {O Q : Type} {R : Q → Type} (F : PartySteps G O Q R β) : F.bind .done = F := by
  induction F with
  | done b => rfl
  | fail => rfl
  | send m k ih => simp only [PartySteps.bind]; congr; funext r l; exact ih r l
  | ask x k ih => simp only [PartySteps.bind]; congr; funext y; exact ih y

theorem coreAt_reply_done' (X : Tables) (ch : Pick) (e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals)
    (z : GameState G) (f : Feed) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (ha : z.1.runs[e]? = some a)
    (hs : a.heard r p = some (.inr (.done κ))) (hI : (runAfter a r p d).transcript.sid = some I) (hz : ∀ x ∈ z.1.committed, x.2 = 0) :
    ∃ (w' : World G) (en : Entry G), coreAt X ch (.reply e r p d v) z f =
      (let q := Tables.ev X.ora (State.settle realHooks z.2.runs.length (flowOf en)
          { z.2 with runs := z.2.runs ++ [⟨en.party, en.transcript, (en.runNo, enterKeep en.transcript.task en.party en.out v
            ((z.2.share en.transcript.task en.party).getD 0)), [], none, none⟩] }); (q.1, (w', q.2), f)) ∧
      en.party = (runAfter a r p d).party ∧ en.transcript = (runAfter a r p d).transcript.afterCommit ∧ en.revealed = κ.revealed ∧
      en.out = passOut κ (runAfter a r p d).party (runAfter a r p d).transcript.task (w'.own { runAfter a r p d with result := κ }) ∧
      w'.tables = z.1.tables := by
  refine ⟨_, _, coreAt_reply_done X ch e r p d v z f a κ I ha hs hI hz, rfl, rfl, rfl, rfl, ?_⟩
  split_ifs <;> rfl

def enteredLink (t : MoulinMajority.Task G) (l : Link G) (r : Broadcast G) (n : ℕ) (st : Step) : Link G :=
  let l' : Link G := if t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  { l' with runBelow := .inr n, live := liveStep (some st) l.live, taken := takenOf t r (liveStep (some st) l.live), picks := picksStep (some st) }

theorem replyTail_sent_enter (k : Kit G) (X : Tables) (ch : Pick) (c : ℕ) (t : MoulinMajority.Task G) (l : Link G) (r : Broadcast G)
    (B : Message G) (w : Wires G) (W : World G) (st st' : State G) (S : Safe G) (R : KemState G) (f : Feed) (msg : Bytes)
    (sstep : Step) (hlen : st'.runs.length = st.runs.length + 1) (hrecs : st'.stored.length = st.stored.length)
    (hstep : (st'.runs.map (·.log.head?.elim .other (·.1.step)))[st.runs.length]? = some sstep)
    (hm : ∀ w', Msg.runW k X ch ((enteredLink t l r st.runs.length sstep).message B) w' ((W, st'), S, R) f =
      ((some msg, w'), ((W, st'), S, R), f)) :
    Msg.runW k X ch (replyTail c t l r (st.runs.map (·.log.head?.elim .other (·.1.step)), st.stored.map fun y => (y.1, y.2.1))
      (.sent B)) w ((W, st'), S, R) f =
      ((some msg, { w with links := w.links.set c { enteredLink t l r st.runs.length sstep with last := B, isOpen :=
        !(lastOf (enteredLink t l r st.runs.length sstep)) } }), ((W, st'), S, R), f) := by
  unfold replyTail
  simp only [Msg.runW_bind]
  rw [runW_down, vaultAt_look]
  simp only [List.length_map, hlen, hrecs, lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte, Sum.getRight?_inr,
    Option.bind_some, hstep, true_and]
  exact runW_put_sent k X ch _ c B w _ f msg hm

end Refine.MoulinMajorityFull
