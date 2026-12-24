import MoulinMajority.Proof.Findings.Fail
import MoulinMajority.Proof.Findings.Hit
import MoulinMajority.Proof.Findings.Join
import MoulinMajority.Proof.PostPlan
open Common.Hop Shared.Gauss Moulin
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

def fixedOwn (w : World G) (c : Party G → ℕ) (v : View G) (j : Party G) : PartyState G :=
  (w.runs[c j]?).elim ⟨0, 0, 0⟩ fun a => { w.own a with received := (v.priv j).received }
def fixedTotals (w : World G) (t : Task G) (c : Party G → ℕ) (v : View G) : Dealt := totalsOf t (fixedOwn w c v)

def earlyTo (t : Task G) (key : KeyInfo) (N : ℕ) : PreCommit G (PrepResult G) → RoundLog G → View G → (Party G → ℕ) →
    Coordinator G (Finding G ⊕ PreCommit G (PrepResult G) × RoundLog G × View G × (Party G → ℕ))
  | .send s k, h, v, c => if h.rounds.length = N then pure (.inr (.send s k, h, v, c)) else
    gather t v (h.rounds.length = 0) (h.hand t v c) >>= fun y =>
      let n := h.rounds.length; let b := bodies y.2.1; let c := if n = 0 then fun j => (y.2.2 j).1 else c
      if (sortMessages t y.2.1 Sends).Nonempty then pure (.inl (sortMessages t y.2.1 Sends)) else
      h.bound t y.1 >>= fun h₁ => h₁.further t key v c b n >>= fun r => let v' := h₁.reply t y.1 b r n
        if n = 3 ∧ (h₁.audit t v.broadcast b).1 ≠ [] then pure (.inl { blamed := (h₁.audit t v.broadcast b).1 }) else
        if n = 3 ∧ ¬ (h₁.audit t v.broadcast b).2 ∨ n = 2 ∧ ¬ h₁.SquaresOk t b then .inl <$> (h₁.push b v').discloseAndReplay t c
        else earlyTo t key N (k v'.broadcast v'.broadcast.list) (h₁.push b v') v' c
  | .done κ, h, v, c => pure (.inr (.done κ, h, v, c))
  | .fail, h, _, c => .inl <$> h.discloseAndReplay t c
  | .ask x _, _, _, _ => x.elim

theorem early_split (t : Task G) (key : KeyInfo) (N : ℕ) : ∀ (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ),
    coordBeforeCommit t key p h v c = earlyTo t key N p h v c >>= fun r => match r with
      | .inl f => pure (.inl f)
      | .inr (p', h', v', c') => coordBeforeCommit t key p' h' v' c' := by
  intro p
  induction p with
  | done κ => intro h v c; simp [coordBeforeCommit, earlyTo]
  | fail => intro h v c; simp [coordBeforeCommit, earlyTo]
  | ask x k ih => exact x.elim
  | send s k ih =>
    intro h v c
    by_cases hN : h.rounds.length = N
    · simp only [earlyTo, if_pos hN, pure_bind]
    · rw [early_fly_eq]
      simp only [earlyTo, if_neg hN, LawfulMonad.bind_assoc]
      congr 1
      funext y
      by_cases h1 : (sortMessages t y.2.1 Sends).Nonempty
      · simp only [if_pos h1, pure_bind]
      · simp only [if_neg h1, LawfulMonad.bind_assoc]
        congr 1
        funext h₁
        congr 1
        funext r
        by_cases h2 : h.rounds.length = 3 ∧ (RoundLog.audit t h₁ v.broadcast (bodies y.2.1)).1 ≠ []
        · simp only [if_pos h2, pure_bind]
        · simp only [if_neg h2]
          by_cases h3 : h.rounds.length = 3 ∧ ¬ (RoundLog.audit t h₁ v.broadcast (bodies y.2.1)).2 ∨
              h.rounds.length = 2 ∧ ¬ RoundLog.SquaresOk t h₁ (bodies y.2.1)
          · simp only [if_pos h3]
            simp
          · simp only [if_neg h3]
            exact ih _ _ _ _ _

def OwnAll (t : Task G) (n₀ : ℕ) (c : Party G → ℕ) (m : CoordRuns G) : Prop :=
  ∀ c' ∈ m.prep, n₀ ≤ c' → ∃ j ∈ t.parties \ G.corrupt, c' = c j

def HitRid : Prop := OnBatch fun G _ μ t m z => ∀ (key : KeyInfo) (i : Party G) (h : RoundLog G) (c : Party G → ℕ) (n₀ : ℕ),
  Tied t h c m z.1 → h.rounds.length = 2 → h.rounds[0]?.elim True (fun y => y.2.broadcast.sid = ({} : Broadcast G).sid) →
  OwnAll t n₀ c m →
  Gives μ (coordBeforeCommit t key ((t.plan.party t i).after h.gots) h h.last c) m z fun _ m' z' =>
    OwnHit n₀ m' z'.1 → z'.1.FindHit (batchRid t c)

def HitFixed : Prop := OnBatch fun G _ μ t m z => ∀ (key : KeyInfo) (i : Party G) (h : RoundLog G) (c : Party G → ℕ) (n₀ : ℕ),
  Tied t h c m z.1 → h.rounds.length = 2 → h.rounds[0]?.elim True (fun y => y.2.broadcast.sid = ({} : Broadcast G).sid) →
  OwnAll t n₀ c m →
  Gives μ (coordBeforeCommit t key ((t.plan.party t i).after h.gots) h h.last c) m z fun _ m' z' =>
    OwnHit n₀ m' z'.1 → BadOf t (fixedTotals z.1 t c h.last)

def MidTied : Prop := OnBatch fun G _ μ t m z => (∀ c ∈ m.prep, c < z.1.runs.length) → ∀ (key : KeyInfo) (i : Party G),
  Gives μ (earlyTo t key 2 (t.plan.party t i) {} {} 0) m z fun y m' z' =>
    (∀ f, y = .inl f → f.Nonempty) ∧
    ∀ p h v c, y = .inr (p, h, v, c) → Tied t h c m' z'.1 ∧ h.rounds.length = 2 ∧ v = h.last ∧
      p = (t.plan.party t i).after h.gots ∧ h.rounds[0]?.elim True (fun y => y.2.broadcast.sid = ({} : Broadcast G).sid) ∧
      OwnAll t z.1.runs.length c m'

def QuietHit : Prop := ∀ (G : Setup) (U : Above G) (μ : Mode G (Laws U)) (t : Task G) (m : CoordRuns G) (z : St U), G.Ok →
  z.1.Sane Task.plan → ¬ t.Ok → (∀ c ∈ m.prep, c < z.1.runs.length) → ∀ (key : KeyInfo) (i : Party G),
  Gives μ (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun _ m' z' => ¬ OwnHit z.1.runs.length m' z'.1

def FixedRare : Prop := ∀ (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size)
  (m : CoordRuns G) (b : B.σ) (z : St (later G g)), G.Ok → Few (batchTask S key K) → Reaches g (.empty, GameState.init.2, false) z →
  (batchTask S key K).Ok →
  Hop.val (step Task.plan (realMode G g)) (fun y z' => if ∃ (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ),
      y.1.1 = .inr (p, h, v, c) ∧ BadOf (batchTask S key K) (fixedTotals z'.1 (batchTask S key K) c v) then 1 else 0)
    (runsBeside B (earlyTo (batchTask S key K) key 2 ((batchTask S key K).plan.party (batchTask S key K) i) {} {} 0) m b) z ≤
    .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8)

theorem reaches_sane (keeps : Keeps) (planned : Planned) {g : Oracles} (hG : G.Ok) {z : St (later G g)}
    (hz : Reaches g (.empty, GameState.init.2, false) z) : z.1.Sane Task.plan := by
  induction hz with
  | refl => exact (keeps G Task.plan hG (planned G hG)).1
  | tail _ hxy ih =>
    obtain ⟨x, y, hy⟩ := hxy
    exact sane_steady (μ := realMode G g) hG (planned G hG) x _ ih _ hy

theorem sane_supp (planned : Planned) {g : Oracles} (hG : G.Ok) (B : Cheaters G) {β : Type} (p : Coordinator G β) (m : CoordRuns G) (b : B.σ)
    {z : St (later G g)} (hz : z.1.Sane Task.plan) :
    ∀ r ∈ (lawWith (step Task.plan (realMode G g)) (runsBeside B p m b) z).support, r.2.1.Sane Task.plan :=
  fun r hr => Wp.sound B (Gives.steady (μ := realMode G g) (p := p) (m := m) (sane_steady hG (planned G hG)) hz
    (fun _ _ _ hz' => hz')) b r hr

theorem earlyHit_of (keeps : Keeps) (planned : Planned) (mid : MidTied) (fixed : HitFixed) (rare : FixedRare)
    (quiet : QuietHit) : EarlyHit := by
  intro G g B S i key K m b z hG few hiS hS hz hm
  have hρ := planned G hG
  have hsz := reaches_sane keeps planned hG hz
  by_cases hok : (batchTask S key K).Ok
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    refine avg_zero_of_support _ _ fun r hr => ?_
    have hw := Wp.sound B (quiet G _ (realMode G g) (batchTask S key K) m z hG hsz hok hm key i) b r hr
    simp [hw]
  have hb : (batchTask S key K).Batch := ⟨hok, S.toFinset, key, K, rfl⟩
  unfold runsBeside
  rw [show batchEarly S i key K = _ from early_split (batchTask S key K) key 2 _ {} {} 0, StateT.run_bind, serve_bind']
  change Hop.val (step Task.plan (realMode G g)) (fun (y : ((Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)) × CoordRuns G) × B.σ)
    (z' : St (later G g)) => if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧ OwnHit z.1.runs.length y.1.2 z'.1 then (1 : ℝ≥0∞) else 0) _ z ≤ _
  rw [Tool.Hyb.val_bind]
  refine le_trans ?_ (rare G g B S i key K m b z hG few hz hok)
  unfold Hop.val
  refine avg_mono_supp _ fun r hr => ?_
  have hw := Wp.sound B (mid G _ (realMode G g) (batchTask S key K) m z hG hρ hb hsz hm key i) b r hr
  have hsr : r.2.1.Sane Task.plan := sane_supp planned hG B _ m b hsz r hr
  obtain ⟨⟨⟨y, m'⟩, b'⟩, z'⟩ := r
  cases y with
  | inl f =>
    have hsome : f.Nonempty := hw.1 f rfl
    refine le_trans (le_of_eq ?_) zero_le
    show avg (PMF.pure (((Sum.inl f, m'), b'), z')) _ = 0
    rw [avg_pure]
    simp [hsome]
  | inr q =>
    obtain ⟨p, h, v, c⟩ := q
    obtain ⟨htied, hl, hv, hp, hrid, hown⟩ := hw.2 p h v c rfl
    subst hp hv
    dsimp only
    by_cases hbad : BadOf (batchTask S key K) (fixedTotals z'.1 (batchTask S key K) c h.last)
    · rw [if_pos ⟨_, h, h.last, c, rfl, hbad⟩]
      exact Tool.Hyb.avg_le_one _ fun r => by split_ifs <;> simp
    · refine le_trans (le_of_eq ?_) zero_le
      refine avg_zero_of_support _ _ fun r hr => ?_
      have hw' := Wp.sound B (fixed G _ (realMode G g) (batchTask S key K) m' z' hG hρ hb hsr key i h c z.1.runs.length
        htied hl hrid hown) b' r hr
      rw [if_neg fun e => hbad (hw' e.2)]

theorem bad_of_hit {t : Task G} (hb : t.Batch) {h : RoundLog G} {c : Party G → ℕ} {m : CoordRuns G} {w w' : World G}
    (hw : w.Sane Task.plan) (hw' : w'.Sane Task.plan) (htied : Tied t h c m w) (hl : h.rounds.length = 2)
    (_hrid : h.rounds[0]?.elim True (fun y => y.2.broadcast.sid = ({} : Broadcast G).sid)) (g : w.Grows w')
    (hhand : ∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ w'.runs[c j]?, 2 ≤ a.transcript.past.length →
      t.receives 1 0 a.own.1.received = t.receives 1 0 (h.last.priv j).received)
    (hf : w'.FindHit (batchRid t c)) : BadOf t (fixedTotals w t c h.last) := by
  obtain ⟨-, a, ha, haI, hcore, hbad⟩ := hf
  have hn : t.receivers = ∅ := by obtain ⟨-, S, key, K, rfl⟩ := hb; rfl
  have hpts : ∀ j ∈ t.parties \ G.corrupt, SameDeal t (w'.holds a.transcript j) (fixedOwn w c h.last j) := by
    intro j hjh
    obtain ⟨b, hb, hb2⟩ := hcore j hjh
    obtain ⟨hbm, hbs, hbr, hbe⟩ := mate_spec (Option.mem_def.1 hb)
    obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hbm
    have hbI : b.transcript.sid = some (batchRid t c) := hbe.trans haI
    have hcbj : cb = c j := by
      have hne : b.transcript.past ≠ [] := Transcript.rid_isSome.1 hbr
      obtain ⟨r, hr⟩ : ∃ r, b.transcript.past.getLast? = some r := Option.isSome_iff_exists.1 (by simpa [List.getLast?_isSome] using hne)
      have hn1 := ((hw'.runs cb b hcb).nonce r (by simp [hr])).1
      have e : (⟨b.transcript.task, fun j' => if j' ∈ b.transcript.task.parties ∪ b.transcript.task.receivers then some (r.nonces j') else none, r.sid⟩ : SessionId G) =
          batchRid t c := by
        have := hbI; simp only [Transcript.sid, hr, Option.map_some] at this; exact Option.some.inj this
      have e1 : b.transcript.task = t := congrArg (fun I : SessionId G => I.1) e
      have e2 := congrFun (congrArg (fun I : SessionId G => I.2.1) e) j
      have hjo : j ∈ t.parties := (mem_sdiff.1 hjh).1
      simp only [batchRid, e1, if_pos (mem_union_left _ hjo), if_pos hjh] at e2
      rw [hbs] at hn1
      rw [Option.some.inj e2] at hn1
      exact (Sum.inl.inj hn1).symm
    subst hcbj
    obtain ⟨-, a0, ha0, ha0s, ha0d, -⟩ := htied.runs j hjh
    obtain ⟨b', hb', hbs', hbt', hbp', -, hnm', -, -, -⟩ := g.runs (c j) a0 ha0
    have hbb : b' = b := Option.some.inj (hb'.symm.trans hcb)
    subst hbb
    have hne0 : a0.transcript.past ≠ [] := by
      rw [ha0d]
      obtain ⟨y0, y1, hf⟩ : ∃ y0 y1, h.rounds = [y0, y1] := by
        rcases e : h.rounds with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, l⟩⟩⟩ <;> simp [e] at hl
        exact ⟨y0, y1, rfl⟩
      simp [RoundLog.digest, hf]
    have hrid' : b'.transcript.sid = a0.transcript.sid := rid_grows hbt' hbp' (Transcript.rid_isSome.2 hne0)
    have hmate : w'.peerRun a.transcript j = some b' := Option.mem_def.1 hb
    obtain ⟨I, hI, hIs⟩ := World.index_isSome_iff.1 ((hw.runs (c j) a0 ha0).mate hne0).2
    have hT : w'.tables.lookup I = w.tables.lookup I := table_lookup_suffix g.tables hw'.tables hIs
    simp only [World.holds, hmate, Option.elim, fixedOwn, ha0]
    refine ⟨?_, (hhand j hjh b' hb' hb2).symm⟩
    simp only [World.own, hnm' hne0, hbs', hrid', hI, Option.bind_some, hT]
  exact badOf_congr hn hpts hbad

end MoulinMajority.Find
