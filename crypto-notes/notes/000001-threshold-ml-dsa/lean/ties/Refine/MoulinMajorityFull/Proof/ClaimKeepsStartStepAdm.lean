import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepCore
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepRisk
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepSeam
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Admit
import Refine.MoulinMajorityFull.Proof.JoinFrame
import Refine.MoulinMajorityFull.Proof.JoinShort
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

def RunFacts (X : Tables) (r0 : RunOf G) (d : Duty G) (t : MoulinMajority.Task G) (j : Party G) (parts : List Bytes) : Prop :=
  r0.party = j ∧ r0.parts = parts ∧ r0.round = 1 ∧
  match t with
  | .keygen ρ => r0.kind = 1 ∧ j ∈ G.members ρ ∧ r0.storedUnder = List.ofFn (X.hashOf "cohort" [d.committee]) ∧ r0.origin = d.origin
  | .batch S _ _ => r0.kind = 2 ∧ j ∈ S
  | .reshare S key ρ => j ∈ S ∪ G.members ρ ∧ r0.kind = (if j ∈ S then 3 else 4) ∧
      (j ∉ S → r0.storedUnder = List.ofFn (X.hashOf "cohort" [d.committee]) ∧ r0.origin = d.origin ∧ r0.rho = key.rho ∧ r0.t = key.t)

theorem startMeets_uniform {B W : Type} (pq : QParts B W) (hG : G.Ok) (X : Tables)
    (run : Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result (DoneQ B) EndQ × Line)) (d : Duty G) (t : MoulinMajority.Task G)
    (j : Party G) (parts : List Bytes) (r0 : RunOf G) (ht : t.Ok) (hsl : t.slots ≠ 0 → r0.slots ≠ 0) (hnp : r0.passed = false) (hrf : RunFacts X r0 d t j parts)
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568) (hm : StartMeets pq X run d t j parts) :
    ∃ (γ : Type) (rest : Last (PrepResult G) → Run G γ) (view : γ → Ending)
      (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop),
      (∀ r L b, R r L b → ∃ o, r = .Ok o) ∧ ViewOfParts pq X parts R view ∧
      (∀ past h, ShortPast (Line.start past (some h)) → Meets X id endKindQ (run (Line.start past (some h)))
        ((startRun X.K d rest).run (Here.begin j t parts)) (Line.start past (some h)) R) ∧
      Seam X.K view d t (startShare t d) rest ∧
      (t.slots ≠ 0 → ∀ m (H : Here G), ∃ v H', ((rest (.last m)).run H).run = pure (.ok (v, H')) ∧ (some (view v).shown).getD [] = m) ∧
      (∀ e H, NoSpent (Run.prog (rest e) H)) ∧ ShortWords (Run.prog (startRun X.K d rest) (Here.begin j t parts)) ∧
      ∀ l m kk l', next X (Run.prog (startRun X.K d rest) (Here.begin j t parts)) l = .wait m kk l' →
        RoundPlanAll X view d t r0 kk ∧
          (r0.kind = 1 ∨ r0.kind = 4 → r0.round ≤ storesAt r0.kind → StoresIn X r0.storedUnder (storesAt r0.kind - r0.round) kk) := by
  obtain ⟨hs, hp, hf, hk⟩ := hrf
  subst hs hp
  cases t with
  | keygen ρ =>
    obtain ⟨R, hR, hview, hmeet⟩ := hm
    obtain ⟨hk1, hj, hhome, horig⟩ := hk
    refine ⟨Last Bytes, keyRest X.K d, keyView, R, hR, hview, hmeet, key_seam X.K d ρ, fun u => absurd rfl u, fun e H => noSpent_keyRest X.K d H e,
      short_key hG henc d ht r0.party r0.parts,
      fun l m kk l' e => ⟨(key_plan X.K X d hG ht hj hk1 hf hhome horig e).all rfl, fun _ _ => ?_⟩⟩
    rw [hk1, hf, hhome]
    exact key_stores X.K X d hG ht (Finset.mem_union_left _ (by simpa [Task.parties] using hj)) _ e
  | batch S key n =>
    obtain ⟨R, hR, hview, hmeet⟩ := hm
    obtain ⟨hk2, hj⟩ := hk
    refine ⟨Last (ReadyBatch × OutputShares), batchRestK X.K d key, poolView, R, hR, hview, hmeet, batch_seam_any X.K d S key n, fun _ m H => ⟨_, H, rfl, rfl⟩,
      fun e H => noSpent_batchRestK X.K d H key e,
      short_batch hG henc d ht r0.party r0.parts key,
      fun l m kk l' e => ⟨batch_plan_any X.K d X hG ht hj hk2 hsl hnp hf e, fun hk => ?_⟩⟩
    rw [hk2] at hk; omega
  | reshare S key ρ =>
    obtain ⟨R, hR, hview, hmeet⟩ := hm
    obtain ⟨hj, hk3, hnew⟩ := hk
    refine ⟨Last Bytes, reshareRest X.K d key ρ, keyView, R, hR, hview, hmeet, reshare_seam X.K d S key ρ, fun u => absurd rfl u, fun e H => noSpent_reshareRest X.K d H key ρ e,
      short_reshare hG henc d ht r0.party r0.parts key ρ,
      fun l m kk l' e => ⟨(reshare_plan X.K X d hG ht hj hk3 hf key ρ hnew e).all rfl, fun hk _ => ?_⟩⟩
    by_cases hjS : r0.party ∈ S
    · rw [hk3, if_pos hjS] at hk; omega
    · rw [hk3, if_neg hjS, hf, (hnew hjS).1]
      exact reshare_stores X.K X d hG ht (by simpa [Task.parties, Task.receivers] using hj) key ρ _ e

theorem hostIs_enteredS (k : Kit G) {hst : Host} {j : Party G} {wh : GameState G} {sf : Safe G} {rg : KemState G}
    (u : Fin 3 → Sixty) (f : Fault) (disk : Dig → Option Bytes) (c : ℕ)
    (hseed : hst.seed = rg.1 (k.host j)) (pu : ℕ) :
    HostAt k pu (hst.enter ⟨u, f, disk, c⟩) j (wh, { sf with hedge := (hst.hedge, upTo pu c) }, rg) ⟨List.ofFn u, 0⟩ := by
  refine ⟨hseed, rfl, fun n hn => ?_⟩
  simp only [List.length_ofFn] at hn
  simp only [Host.enter, Box.tape, dif_pos hn]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hn]

theorem purpose_tied {X : Tables} {s : St G} {h j : Party G} {p p' : Proc G} {new : Bool} {x : TaskOf} {dd : Bytes} {c : ℕ}
    {d : Duty G} {t : MoulinMajority.Task G} {parts : List Bytes} (hj : s.partyFor h p' new x = some j) (ht : t.Ok)
    (hrf : RunFacts X (startedRun p new x j dd c) d t j parts) :
    (if x.kind = 2 ∨ x.kind = 4 then 2 else 0 : ℕ) = if t.attempts = 0 then 0 else 2 := by
  have hnew : new = true → x.kind = 3 := fun hn => by
    subst hn
    by_contra h3
    simp [St.partyFor, h3] at hj
  have hk := hrf.2.2.2
  have e : (startedRun p new x j dd c).kind = if new then 4 else if x.kind = 4 then 2 else x.kind := rfl
  cases t with
  | keygen ρ =>
    have h1 := hk.1
    rw [e] at h1
    rw [if_pos (show (Task.keygen ρ : MoulinMajority.Task G).attempts = 0 from rfl), if_neg]
    split_ifs at h1 <;> omega
  | batch S key n =>
    have h1 := hk.1
    rw [e] at h1
    have h4 : 4 ≤ n.attempts := by obtain ⟨K, c0, w⟩ := n; exact ht.2.2.2.1
    rw [if_neg (show ¬ (Task.batch S key n : MoulinMajority.Task G).attempts = 0 by show ¬ n.attempts = 0; omega), if_pos]
    split_ifs at h1 <;> omega
  | reshare S key ρ =>
    have h1 := hk.2.1
    rw [e] at h1
    rw [if_pos (show (Task.reshare S key ρ : MoulinMajority.Task G).attempts = 0 from rfl), if_neg]
    cases new
    · simp only [Bool.false_eq_true, if_false] at h1
      split_ifs at h1 <;> omega
    · have := hnew rfl; omega

theorem fresh_keeps (h : Host) : h.fresh.2.files = h.files ∧ h.fresh.2.seed = h.seed := by
  unfold Host.fresh; split_ifs <;> exact ⟨rfl, rfl⟩
theorem fresh_hedge (h : Host) : h.fresh.2.hedge = h.hedge := by
  unfold Host.fresh; split_ifs <;> rfl
theorem fresh_sound (h : Host) (hg : h.Gives) : h.fresh.2.sound = true := by
  unfold Host.fresh; rw [if_pos hg]; exact hg.1

theorem gives_enter (hst : Host) (u : Fin 3 → Sixty) (f : Fault) (disk : Dig → Option Bytes) (c : ℕ)
    (hs : hst.sound = true) (hf : f.fails = false) (hu : ∀ i, u i ≠ 0) :
    (hst.enter ⟨u, f, disk, c⟩).Gives ∧ (hst.enter ⟨u, f, disk, c⟩).fresh.2.Gives := by
  have hnz : ∀ i : Fin 3, ∃ b, u i b ≠ 0 := fun i => by
    by_contra hc; push Not at hc; exact hu i (funext hc)
  have g1 : (hst.enter ⟨u, f, disk, c⟩).Gives := by
    refine ⟨hs, by simp [Host.enter, hf], ?_⟩
    obtain ⟨b, hb⟩ := hnz 0
    exact ⟨b, by simpa [Host.enter, Box.tape] using hb⟩
  refine ⟨g1, ?_⟩
  unfold Host.fresh
  rw [if_pos g1]
  refine ⟨hs, by simp [Host.enter, hf], ?_⟩
  obtain ⟨b, hb⟩ := hnz 1
  exact ⟨b, by simpa [Host.enter, Box.tape] using hb⟩

theorem admitted_step (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (h : Party G) (new : Bool)
    (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (u : Fin 3 → Sixty) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t)
    (hn : n < M) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (liveCall new dd) ∧ (liveCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, liveCall new dd ≠ .start e ∧ liveCall new dd ≠ .join e))
    (hdead : p.dead = false) (hpass : w.Passes k N h (if new then .join dd else .start dd)) {tk : Asked} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    {d' : Hosts G} {b' : Lower k last} {l' : List Point} {y : Option Bytes}
    (hs : GateRun k last (Tables.of k r d) (.inl (.inr (.start j dd)))
      (t.held, (feedBelow t u).hedged p.hedge (upTo (if x.kind = 2 ∨ x.kind = 4 then 2 else 0) c), []) y (d', b', l')) (hgood : ∀ z ∈ hist ++ l', ¬ Bad (Tables.of k r d) z)
    (hseed : q.party.host.seed = t.2.2.2.2.1 (k.host j)) (hhedge : q.party.host.hedge = p.hedge)
    (hcalls : (q.party.host.enter ⟨u, f, w.disk h, c⟩).calls + 5 < 2 ^ 64)
    (hduty : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (∀ i ∈ openTargets task j, (needDuty task tk j need).hostKey i = committeeKey t.wires i) ∧
      (∀ i ∈ task.partyList ++ task.receiverList, i ≠ j → j ∈ task.parties → i ∈ task.parties → (∀ ρ, task ≠ .keygen ρ) →
        t.below.2.1.pairs.getD (keys i) [] = (needDuty task tk j need).keys i ∧ keys i < t.below.2.1.pairs.length))
    (hpiece : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      StartMeets pq (Tables.of k r d) (pq.run (Tables.of k r d) (dutyOf dd place need)) (needDuty task tk j need) task j parts)
    (hu : ∀ i, u i ≠ 0)
    (hkr : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → KeysReached k t.wires task j)
    (hrf : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      RunFacts (Tables.of k r d) (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links) (needDuty task tk j need) task j
        parts)
    (hshare : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      t.below.1.2.2.2.share task j = some (startShare task (needDuty task tk j need)))
    (hlisted : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links).ListedAll t.st.committees task ∧
      (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links).Writes t.st.committees (needDuty task tk j need) task)
    (hruns : t.below.1.2.2.1.runs.length ≤ t.st.links)
    (hleads : ∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
      if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links)
    (hrecs : ∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1)
    (hring : t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m)
    (hpk : t.below.2.1.pk = w.pk) :
    ∃ m, y = some m ∧ AdmittedStep k pq (Tables.of k r d) t q ⟨u, f, w.disk h, c⟩ p new x place need dd j d' b' m := by
  obtain ⟨x', j', g0, rr0, hx', hj', -, -, hN0, parts, task, keys, hT, htok, hjin, hOp⟩ :=
    t1_admit k N fin out last pq r hpq hG hw64 hR d n hn hist w t ht h q p hq hp new dd ⟨u, f, w.disk h, c⟩ rfl hpass
      hk.2.2.1 htk hadm hruns hleads hrecs hring hpk
  have ex : x' = x := by rw [hx] at hx'; exact (Option.some_inj.1 hx').symm
  subst x'
  have ej : j' = j := by rw [hj] at hj'; exact (Option.some_inj.1 hj').symm
  subst j'
  obtain ⟨hdk, hdp⟩ := hduty parts task keys hT
  have hOp0 : OpensAt k t.below j task keys (needDuty task tk j need) := hOp _ hdk hdp
  have hmeets := hpiece parts task keys hT
  let r0 : RunOf G := startedRun { p with calls := p.calls + 1 } new x j dd t.st.links
  have hpkd : task.slots ≠ 0 → r0.kind = 2 ∧ r0.slots ≠ 0 := fun z => by
    have h2 : r0.kind = 2 := by
      have := (hrf parts task keys hT).2.2.2
      cases task <;> first | exact absurd rfl z | exact this.1
    obtain ⟨S, key, K, e, -, -, eK⟩ := (hlisted parts task keys hT).1 (.inl h2)
    refine ⟨h2, fun s0 => z ?_⟩
    rw [e, eK, if_pos s0]; rfl
  have hhk : Linking.Helper task j → task.slots ≠ 0 := fun u z =>
    (Finset.mem_sdiff.1 u).2 (signers_of_zero z ▸ (Finset.mem_sdiff.1 u).1)
  obtain ⟨γ, rest, view, R, hR, hview, hmeet, hseam, hlast, hns, hshort, hplan⟩ :=
    startMeets_uniform pq hG (Tables.of k r d) (pq.run (Tables.of k r d) (dutyOf dd place need)) (needDuty task tk j need) task j
      parts r0 htok (fun u => (hpkd u).2) rfl (hrf parts task keys hT) hk.2.2.2 hmeets
  let box : Box := ⟨u, f, w.disk h, c⟩
  have hpu : (if x.kind = 2 ∨ x.kind = 4 then 2 else 0 : ℕ) = if task.attempts = 0 then 0 else 2 :=
    purpose_tied (by rw [hx] at hj; exact hj) htok (hrf parts task keys hT)
  rw [hpu] at hs
  let b0 := (feedBelow t u).hedged p.hedge (upTo (if task.attempts = 0 then 0 else 2) c)
  obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  have hsound : q.party.host.sound = true := by
    have e := hpt.mem.dead
    rw [hdead] at e
    cases hs : q.party.host.sound
    · rw [hs] at e; exact absurd e (by decide)
    · rfl
  have hff : f.fails = false := by
    cases hfl : f.fails
    · rfl
    · exfalso
      have := hok.2.2 hfl dd
      cases new <;> simp [liveCall] at this
  obtain ⟨hg1, hg2⟩ := gives_enter q.party.host u f (w.disk h) c hsound hff hu
  have hH : HostAt k (if task.attempts = 0 then 0 else 2) (q.party.host.enter box) j (b0.os.1.2.2, b0.os.2) ⟨List.ofFn u, 0⟩ := by
    have e := hostIs_enteredS k (hst := q.party.host) (j := j) (wh := b0.os.1.2.2) (sf := t.2.2.2.1) (rg := t.2.2.2.2)
      u f (w.disk h) c hseed (if task.attempts = 0 then 0 else 2)
    rw [hhedge] at e
    exact e
  have hkk : ∀ i ∈ openTargets task j, k.K.key ((needDuty task tk j need).hostKey i) := fun i hi => by
    rw [hdk i hi, hkr parts task keys hT i hi]
  have hOp1 : OpensAt k b0.os j task keys (needDuty task tk j need) := opensAt_hedged hOp0 p.hedge _
  have hcore := fun ch => admitted_core (D := DutyQ B W) k (Tables.of k r d) ch (s := b0.os) hT hOp1 rest (q.party.host.enter box)
    ⟨List.ofFn u, 0⟩ hH hG (by simp) hcalls hg1 (fun _ => hg2) hkk (pq.run (Tables.of k r d) (dutyOf dd place need))
    (dutyOf dd place need) endKindQ R endKindQ_err hR (hmeet [] _ (shortPast_start _))
  have hpost := starting_post k last (Tables.of k r d) j dd t.held b0 [] y d' b' l' hs
  rcases hpost with ⟨hno, -, -, -, -⟩ | ⟨g, rr, hN, qq, hact, hy, hd⟩ | ⟨g, rr, hN, qq, m, hact, hy, hd⟩
  · exact absurd ⟨g0, rr0, hN0⟩ hno
  · obtain ⟨ch, -, pts, hby, -⟩ := lowerAct_by k last (Tables.of k r d) _ b0 _ _ b' l' hact
    have hw := (lowerBy_wireAt' k last (Tables.of k r d) ch (.start j dd) b0 0).1
    rw [hby] at hw
    obtain ⟨a, -, -, -, -, -, -, -, -, -, hga, -⟩ := hcore (Packed ch)
    exact absurd (hw.trans hga) (by simp)
  · obtain ⟨ch, -, pts, hby, -⟩ := lowerAct_by k last (Tables.of k r d) _ b0 _ _ b' l' hact
    have hw := lowerBy_wireAt' k last (Tables.of k r d) ch (.start j dd) b0 0
    rw [hby] at hw
    obtain ⟨a, c', h', p', L, hstep, hdq, hnx, hh'e, htape, hga, hgrow, hruns0, hring0, hspk0, hcat, hM, hHh⟩ := hcore (Packed ch)
    obtain ⟨l0, hl0, hS0⟩ : ∃ l0, (joined (wireAt k (Tables.of k r d) (Packed ch) (.start j dd) b0.os.1.1 (b0.os.1.2.2, b0.os.2)
        ⟨List.ofFn u, 0⟩).2.1).1.1.links[b0.os.1.1.links.length]? = some l0 ∧ Same l0 p'.H.l := by
      split_ifs at hM <;> (obtain ⟨l0, -, -, -, -, a1, a2, -⟩ := hM; exact ⟨l0, a1, a2⟩)
    have hlk := start_link k (Tables.of k r d) (Packed ch) (s := b0.os) hT ⟨List.ofFn u, 0⟩ hl0
    have htj : p'.H.l.task = task ∧ p'.H.l.party = j := ⟨hS0.t ▸ hlk.1, hS0.party ▸ hlk.2.1⟩
    have hma : m = a := Option.some_inj.1 (hw.1.trans hga)
    subst hma
    have hb'os : b'.os = joined (wireAt k (Tables.of k r d) (Packed ch) (.start j dd) b0.os.1.1 (b0.os.1.2.2, b0.os.2)
        ⟨List.ofFn u, 0⟩).2.1 := by
      have hb : b' = _ := hw.2
      rw [hb]; rfl
    have hlinks : b0.os.1.1.links.length = t.st.links := ht.wire.links
    obtain ⟨hrs, hrp, hrfl, -⟩ := hrf parts task keys hT
    obtain ⟨hpl, hsto⟩ := hplan _ _ _ _ hnx
    have hkeep : h'.files = (q.party.host.enter box).files ∧ h'.seed = (q.party.host.enter box).seed := by
      rw [hh'e]
      split_ifs
      · obtain ⟨a1, b1⟩ := fresh_keeps ((q.party.host.enter box).aim 0).fresh.2
        obtain ⟨a2, b2⟩ := fresh_keeps ((q.party.host.enter box).aim 0)
        exact ⟨a1.trans a2, b1.trans b2⟩
      · exact fresh_keeps ((q.party.host.enter box).aim 2)
    have hkh : h'.hedge = (q.party.host.enter box).hedge := by
      rw [hh'e]
      split_ifs
      · exact (fresh_hedge _).trans (fresh_hedge ((q.party.host.enter box).aim 0))
      · exact fresh_hedge ((q.party.host.enter box).aim 2)
    have hframed := wire_framed (k := k) (X := Tables.of k r d) (ch := Packed ch) (s := b0.os) ht.apart ht.runsIn (.start j dd)
      ⟨List.ofFn u, 0⟩
    refine ⟨m, hy, c', h', g, rr, hstep, hdq, ?_, hkeep.1, by unfold Host.ek; rw [hkeep.2], hkeep.2, hkh, ?_, hN, hd, ?_, ?_,
      by rw [hb'os]; exact coreBare_wire k (Tables.of k r d) (Packed ch) (s := b0.os) ht.coreBare (.start j dd) ⟨List.ofFn u, 0⟩,
      by rw [hb'os]; exact hframed.1, by rw [hb'os]; exact hframed.2.1, ?_⟩
    · rw [hh'e]
      split_ifs with htr
      · exact fresh_sound _ ((StartAim.gives2 _ 0).2 hg2)
      · exact fresh_sound _ hg1
    · have hgood0 : ∀ z ∈ pointsAsked (Tables.of k r d) ((startRun (Tables.of k r d).K (needDuty task tk j need) rest).run
          (Here.begin j task parts)).run (Line.start [] (some (q.party.host.enter box))), Risky z → ¬ Bad (Tables.of k r d) z :=
        fun z hz hr => absurd (start_points (Tables.of k r d) _ _ rest j task parts _ rfl [] z hz hr) (List.not_mem_nil)
      exact first_fits (run := fun _ => pq.run (Tables.of k r d) (dutyOf dd place need)) hshort
        (noSpent_start (Tables.of k r d).K (needDuty task tk j need) _ hns) rfl (hmeet _ _ (shortPast_start _)) hgood0 hstep
    · rw [hb'os]
      exact ⟨hgrow.links, hgrow.linksAt, hgrow.committees, hgrow.recs, hgrow.pk, hgrow.barred, hgrow.early, hgrow.late,
        hgrow.kems, hgrow.names, hgrow.pairs, hgrow.fresh, hgrow.seeds⟩
    · rw [hb'os]
      have hng : NoGot (Line.start c'.tape none) := by
        intro a' ha rr
        have ha' : a' ∈ L.made := by rw [← htape]; exact ha
        exact next_made (Tables.of k r d) _ _ (fun b hb => by simp at hb) _ _ _ hnx a' ha' rr
      have hseam' : Seam k.K view (needDuty task tk j need) p'.H.l.task (startShare task (needDuty task tk j need)) rest := by
        rw [← hS0.t, hlk.1]; exact hseam
      refine ⟨γ, _, p', R, view, needDuty task tk j need, task, hR, ?_, hcat, ?_, fun hh => ?_, ?_,
        noSpent_start (Tables.of k r d).K (needDuty task tk j need) _ hns, hshort, hpl, ?_, hsto, (hlisted parts task keys hT).1, ?_, ?_,
        (hlisted parts task keys hT).2⟩
      · rw [hdq]; exact hmeet
      · show JoinedAny k.K view _ _ t.st.links p'
        rw [← hlinks]
        by_cases hh : Linking.Helper task j
        · rw [if_pos hh] at hM
          exact .inr ⟨htj.1 ▸ htj.2 ▸ hh, rest, hM, hseam.1, hlast (hhk hh)⟩
        · rw [if_neg hh] at hM
          refine .inl ⟨htj.1 ▸ htj.2 ▸ hh, .inl ⟨rest, _, hM, ?_, hseam'⟩⟩
          obtain ⟨new', uu, vv⟩ := wire_recs k (Tables.of k r d) (Packed ch) b0.os (.start j dd) ⟨List.ofFn u, 0⟩
          rw [htj.1, htj.2]
          exact share_grows uu (hshare parts task keys hT) (by rw [vv id]; nofun)
      · rw [htj.1, htj.2] at hh
        exact ⟨(hpkd (hhk hh)).1, (hpkd (hhk hh)).2, rfl, by rw [hrfl]; decide⟩
      · intro z hz hr
        exact absurd hr (SafeThen.noRisky' (Tables.of k r d)
          (start_safe (Tables.of k r d).K (needDuty task tk j need) rest j task parts) _ hng z hz)
      · refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
        · rw [← hS0.t]; exact hlk.1
        · rw [← hS0.party, hlk.2.1, hrs]
        · rw [← hS0.attempts]; exact hlk.2.2.1
        · rw [← hS0.n, hlk.2.2.2, hrfl]
      · intro c0 p0 n0 hm
        exact absurd rfl (hng _ hm (some (c0, p0, n0)))
      · unfold ViewOf; rw [hrp]; exact hview
    · intro parts' task' keys' hT'
      rw [hT] at hT'
      simp only [Option.some.injEq, Prod.mk.injEq] at hT'
      obtain ⟨rfl, rfl, rfl⟩ := hT'
      refine ⟨⟨l0, ?_, hlk.1⟩, ?_, ?_, ?_⟩
      · rw [hb'os]; exact hl0
      · rw [hb'os]; exact hruns0
      · rw [hb'os]; exact hring0
      · rw [hb'os]; exact hspk0
