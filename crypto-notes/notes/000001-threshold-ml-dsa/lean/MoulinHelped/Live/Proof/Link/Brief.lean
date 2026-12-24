import MoulinHelped.Live.Proof.Link.Short
import MoulinHelped.Live.Proof.Link.Walk
open MoulinMajority Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common Short
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (Mid G g)} {s s' : State G}

theorem sides_stepM {x : Move G} {r} (h : r ∈ (step Task.plan (midMode g) x z).support) : Sides z.2.1 r.2.2.1 := by
  have still (h : Still (g := g) z r.2) : Sides z.2.1 r.2.2.1 := by rw [h.above]; exact .of_eq rfl
  cases x with
  | online y => obtain ⟨u, hu, rfl⟩ := late_memM h; exact sides_answer y _ u hu
  | reply c r' p =>
    refine (mid_reply h).elim (still ·.1) fun ⟨_, _, _, _, h⟩ => ?_
    obtain ⟨u, e⟩ := enter_evalM h.enter
    rw [show r.2.2.1 = _ from congrArg Prod.snd e]
    exact .of_eq (settle_side ..)
  | look => cases (PMF.mem_support_pure_iff ..).1 (step_look (z := z) Task.plan ▸ h); exact .of_eq rfl
  | abort c =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_stop] at h
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .of_eq rfl
  | start j t =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_start] at h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 hu
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .of_eq rfl
theorem sides_steady (s : State G) : Steady (midMode (G := G) g) fun z => Sides s z.2.1 := fun _ _ h _ hr => h.trans (sides_stepM hr)
theorem sides_freeM (h : Free (midMode g) m z z') : Sides z.2.1 z'.2.1 := (sides_steady _).free h (.of_eq rfl)

theorem gave_answer {c : ℕ} {j no v} {a : OnlineRun G} (x : OnlineMove G) (ha : s.runs[c]? = some a) (h : Gave j no v a) :
    ∀ u ∈ (fixed g (State.answer realHooks x s)).support, ∃ a', u.2.runs[c]? = some a' ∧ Gave j no v a' := by
  intro u hu
  by_cases n : x.Names c
  swap
  · exact ⟨a, (spares_answer_mem x _ u hu).get n ha, h⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨h1, h2, ⟨pool, hp⟩, h4, h5⟩ := id h
  have same {u : Response G × State G} (e : u ∈ (fixed g (pure (Response.quiet, s) : X _)).support) : ∃ a', u.2.runs[c]? = some a' ∧ Gave j no v a' := by
    cases (PMF.mem_support_pure_iff ..).1 e; exact ⟨a, ha, h⟩
  have left {ts} {b : OnlineRun G} : (s.runs.set c (a.left pool ts) ++ [b])[c]? = some (a.left pool ts) :=
    (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
  cases x <;> first | exact n.elim | cases n
  · simp only [answer_next, ha, Run.take, h5] at hu; exact same hu
  · simp only [answer_wave, ha, hp] at hu
    split_ifs at hu
    · rw [fixed_eval g (noDraw_settle ..), PMF.mem_support_pure_iff] at hu
      subst hu
      exact ⟨a.left pool _, ((settle_frame (g := g) s.runs.length _ _).2.2 _ lt.ne).trans left, h1, h2, ⟨_, rfl⟩, h4, h5⟩
    · exact same hu
  · simp only [answer_brief, ha, hp] at hu
    split_ifs at hu
    · exact ⟨a.left pool _, (spares_brief _ _ _ _ u hu).get lt.ne left, h1, h2, ⟨_, rfl⟩, h4, h5⟩
    · exact same hu
  · rw [answer_onward, ha] at hu
    split at hu
    · rename_i e _; cases e
      rcases (brief_step _ _ (onward_get ha _) u hu).2 with ⟨-, hb⟩ | ⟨_, _, -, hb, -⟩ <;> exact ⟨_, hb, h1, h2, ⟨_, hp⟩, h4, h5⟩
    · exact same hu
def Deposited (I : SessionId G) (x : Vals) (j : Party G) (z : St (Mid G g)) : Prop := ∃ no, Numbered I no z.1 ∧ ∃ (c : ℕ) (a : OnlineRun G), z.2.1.runs[c]? = some a ∧ Gave j no x a
theorem deposited_stays (hG : G.Ok) (I : SessionId G) (x j) : Stays g (Deposited I x j) := fun y z hz r hr => by
  obtain ⟨no, h1, c, a, h2, h3⟩ := hz.2
  refine ⟨reached_steadyM y z hz.1 r hr, no, h1.grows (grows_step hG (planned G hG) (midCore hG hz.1).1 hr).passed, c, ?_⟩
  by_cases e : ∃ y', y = .online y'
  · obtain ⟨y, rfl⟩ := e
    obtain ⟨u, hu, rfl⟩ := late_memM hr
    exact gave_answer y h2 h3 u hu
  · exact ⟨a, (spares_earlyM (fun y e' => e ⟨y, e'⟩) hr fun _ => True).get trivial h2, h3⟩

def namedIn (sn : RoundSeen G) (j : Party G) : Vals := (sn.view.priv j).received false j
def Rounds (s : State G) (j : Party G) (o : OutputShares) (d : Transcript G) (l : List (RoundSeen G)) (log : List (Outgoing G OutputShares × Message G)) : Prop :=
  ∀ n sn, l[n]? = some sn → ∃ y, log.reverse[n]? = some y ∧ y.2 = sn.messages j ∧ (Masked s j o (dAt d (l.take n)) (namedIn sn j) y ∨
    Withheld s j (dAt d (l.take n)) y (0 < n ∧ ∀ y' ∈ log.reverse[n - 1]?, ∀ v, y'.1.holds v))
variable {j : Party G} {o : OutputShares} {d D : Transcript G} {l : List (RoundSeen G)} {log : List (Outgoing G OutputShares × Message G)}
theorem Rounds.mono (h : Rounds s j o d l log) (e : Sides s s') : Rounds s' j o d l log := fun n sn hn =>
  let ⟨y, h1, h2, h3⟩ := h n sn hn; ⟨y, h1, h2, h3.imp (·.mono e) (·.mono e)⟩
theorem Rounds.more (h : Rounds s j o d l log) (y) : Rounds s j o d l (y :: log) := fun n sn hn => by
  obtain ⟨y', h1, h2, h3⟩ := h n sn hn
  have lt := (List.getElem?_eq_some_iff.1 h1).1
  rw [List.reverse_cons, List.getElem?_append_left lt, List.getElem?_append_left (by omega)]
  exact ⟨y', h1, h2, h3⟩
theorem Rounds.push (h : Rounds s j o d l log) (len : log.length = l.length) (e : Sides s s') {y sn} (hy : y.2 = sn.messages j)
    (out : Masked s' j o (dAt d l) (namedIn sn j) y ∨ Withheld s' j (dAt d l) y (∃ u, ((j, before (dAt d l)), u) ∈ s.fast.marks)) :
    Rounds s' j o d (l ++ [sn]) (y :: log) := fun n sn' hn => by
  by_cases lt : n < l.length
  · rw [List.getElem?_append_left lt] at hn
    rw [List.take_append_of_le_length lt.le]
    exact (h.mono e).more y n sn' hn
  have := (List.getElem?_eq_some_iff.1 hn).1
  obtain rfl : n = l.length := by simp at this; omega
  obtain rfl : sn = sn' := by simpa using hn
  rw [List.take_left' rfl]
  refine ⟨y, by simp [← len], hy, out.imp_right fun ⟨l', h1, h2, h3⟩ => ⟨l', h1, h2, fun ⟨pos, all⟩ => h3 ?_⟩⟩
  obtain ⟨l₀, sn₀, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; cases pos)
  obtain ⟨y₀, g1, -, g3⟩ := h l₀.length sn₀ (by simp)
  rw [List.take_left' rfl] at g3
  have all' := all y₀ (by rw [List.reverse_cons, List.getElem?_append_left (by simp [len])]; simpa using g1)
  obtain ⟨v, -, -, mem⟩ := g3.resolve_right fun ⟨_, _, n, _⟩ => n (all' _)
  exact ⟨_, by simpa [before, dAt] using mem⟩
def Seat (I : SessionId G) (d D : Transcript G) (l : List (RoundSeen G)) (exact : Prop) (j : Party G) (c : ℕ) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  ∃ no a, Numbered I no z.1 ∧ SitsW c (fun a' b => a' = a ∧ (exact → b = true)) m z.2.1 ∧ a.party = j ∧ a.own.1 = no ∧ a.transcript = D ∧
    Rounds z.2.1 j a.own.2 d l a.log ∧ (exact → a.log.length = l.length)
variable {I : SessionId G} {ex : Prop} {c : Party G → ℕ}
theorem Seat.keep {c K} (h : Seat I d D l ex j c m z) (e : z.1.committed <+: z'.1.committed) (sp : z.2.1.Spares K z'.2.1) (sd : Sides z.2.1 z'.2.1)
    (le : m.online ⊆ m'.online) (k : K c) : Seat I d D l ex j c m' z' :=
  let ⟨no, a, h1, h2, h3, h4, h5, h6, h7⟩ := h; ⟨no, a, h1.grows e, h2.keep sp le k, h3, h4, h5, h6.mono sd, h7⟩
theorem Seat.mem {c} (h : Seat I d D l ex j c m z) : c ∈ m.online := let ⟨_, _, _, h, _⟩ := h; h.1
theorem Seat.at {c} (h : Seat I d D l ex j c m z) : At I D none j c m z := let ⟨no, a, h1, ⟨h2, _, ha, e, _⟩, h3, h4, h5, _⟩ := h
  ⟨no, h1, h2, a, e ▸ ha, h3, h4, h5, nofun⟩
theorem Seat.free {c} (hG : G.Ok) (hz : Reached z) (h : Seat I d D l ex j c m z) (hf : Free (midMode g) m z z') (le : m.Le m') : Seat I d D l ex j c m' z' :=
  h.keep (free_passed hG hz hf) (spares_freeM hf) (sides_freeM hf) le.2.1 h.mem

variable {t : Task G}
def DoorS (t : Task G) (I : SessionId G) (d : Transcript G) (l : List (RoundSeen G)) (named : Party G → Vals) (v : View G) (x : Party G → Coordinator G (Response G)) (new : Bool)
    (c : Party G → ℕ) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  Gives (midMode g) (gather t v new x) m z fun y m' z' => m.Le m' ∧ ∀ j ∈ t.parties \ G.corrupt, (new = false → Seat I d (dAt d l) l False j (c j) m' z') ∧
    ∀ sn, y.2.1 j = .sent (sn.messages j) → namedIn sn j = named j → Seat I d (dAt d l) (l ++ [sn]) True j (if new then (y.2.2 j).2 else c j) m' z'
theorem door_on (hG : G.Ok) (hz : Reached z) {r : Broadcast G} (hD : dAt d l = ⟨D.task, r :: D.past⟩) (plus : Party G → Vals) (v : View G)
    (h : ∀ j ∈ t.parties \ G.corrupt, Seat I d D l True j (c j) m z) :
    DoorS t I d l plus v (fun j => move (.online (.fastNext (c j) r (plus j)))) false c m z := by
  refine (Gives.gather (μ := midMode g) (fun _ z => Reached z) (fun j m z => Seat I d D l True j (c j) m z)
    (fun j y m z => Seat I d (dAt d l) l False j (c j) m z ∧ ∀ sn, y.1 = .sent (sn.messages j) → namedIn sn j = plus j → Seat I d (dAt d l) (l ++ [sn]) True j (c j) m z)
    (fun j hj m z hI hP => givesM_visit (Gives.move fun r' hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steadyM.free hf hI, fun j _ y h =>
      ⟨h.1.free hG hI hf le, fun sn e e' => (h.2 sn e e').free hG hI hf le⟩⟩) hz h).mono
    fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, fun j hj => ⟨fun _ => (hp j hj).1, fun sn e => (hp j hj).2 sn (heard_sent hd hj e)⟩⟩
  have st := reached_steadyM _ _ hI r' hr
  obtain ⟨u, hu, rfl⟩ := late_memM hr
  have sp : z.2.1.Spares (· ≠ c j) u.2 := spares_answer_mem _ _ u hu
  have sd := sides_answer _ _ u hu
  obtain ⟨no, a₀, hn, ⟨hc, a, ha, rfl, wt⟩, sa, na, da, kp, len⟩ := id hP
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (wt trivial)
  rw [answer_onward, ha, hk] at hu
  have db : (OnlineRun.on a r).transcript = dAt d l := by rw [hD, ← da]; rfl
  refine ⟨CoordRuns.le_append .., st, ?_, fun j' _ ne' => ?_⟩
  · rcases (brief_step _ _ (onward_get ha r) u hu).2 with ⟨e, hb⟩ | ⟨f, x, e, hb, wt', out⟩
    · exact ⟨⟨no, _, hn, ⟨List.mem_append_left _ hc, _, hb, rfl, nofun⟩, sa, na, db, kp.mono sd, nofun⟩, fun sn e' => by rw [e] at e'; cases e'⟩
    · refine ⟨⟨no, _, hn, ⟨List.mem_append_left _ hc, _, hb, rfl, nofun⟩, sa, na, db, (kp.mono sd).more _, nofun⟩, fun sn e' e'' =>
        ⟨no, _, hn, ⟨List.mem_append_left _ hc, _, hb, rfl, fun _ => wt'⟩, sa, na, db, kp.push (len trivial) sd (Response.sent.inj (e.symm.trans e')) ?_,
          fun _ => by simp [OnlineRun.on, len trivial]⟩⟩
      subst sa; rw [e'', ← db]; exact out
  have k {D' l' ex'} (h : Seat I d D' l' ex' j' (c j') m z) := h.keep (K := (· ≠ c j)) (z' := (z.1, u.2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length u.2.runs.length })
    (List.prefix_refl _) sp sd (List.subset_append_left _ _) (show c j' ≠ c j from h.at.ne hP.at ne')
  exact ⟨k, fun y h => ⟨k h.1, fun sn e e' => k (h.2 sn e e')⟩⟩
theorem door_brief (hG : G.Ok) (hz : Reached z) (ts msg) (hD : d = ⟨D.task, { request := (ts, msg), fast := true } :: D.past⟩) (plus : Party G → Vals)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I D none j (c j) m z) :
    DoorS t I d [] plus {} (fun j => move (.online (.fastSign (c j) ts msg (plus j)))) true c m z := by
  refine (Gives.gather (μ := midMode g) (fun _ z => Reached z) (fun j m z => At I D none j (c j) m z)
    (fun j y m z => ∀ sn : RoundSeen G, y.1 = .sent (sn.messages j) → namedIn sn j = plus j → Seat I d d [sn] True j y.2.2 m z)
    (fun j hj m z hI hP => givesM_visit (Gives.move fun r' hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steadyM.free hf hI, fun j _ y h sn e e' =>
      (h sn e e').free hG hI hf le⟩) hz h).mono
    fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, fun j hj => ⟨nofun, fun sn e => hp j hj sn (heard_sent hd hj e)⟩⟩
  have st := reached_steadyM _ _ hI r' hr
  obtain ⟨u, hu, rfl⟩ := late_memM hr
  have sp : z.2.1.Spares (· ≠ c j) u.2 := spares_answer_mem _ _ u hu
  have sd := sides_answer _ _ u hu
  obtain ⟨no, hn, hc, a, ha, sa, na, da, -⟩ := id hP
  refine ⟨CoordRuns.le_append .., st, fun sn e e' => ?_, fun j' _ ne' => ⟨fun h => h.keep (K := (· ≠ c j)) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c j' ≠ c j from h.ne hP ne'), fun y h sn e e' => (h sn e e').keep (K := (· ≠ c j)) (List.prefix_refl _) sp sd (List.subset_append_left _ _)
      (show y.2.2 ≠ c j from (h sn e e').at.ne hP ne')⟩⟩
  simp only [answer_brief, ha] at hu
  have quiet (h : u ∈ (fixed g (pure (Response.quiet, z.2.1) : X _)).support) : False := by cases (PMF.mem_support_pure_iff ..).1 h; cases e
  split at hu
  · split_ifs at hu
    · rcases (brief_step _ _ (briefed_get ..) u hu).2 with ⟨e₀, -⟩ | ⟨f, x, e₀, hb, wt', out⟩
      · rw [show u.1 = _ from e] at e₀; cases e₀
      have db : (OnlineRun.short a ts msg).transcript = d := by rw [hD, ← da]; rfl
      refine ⟨no, _, hn, ⟨List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, (List.getElem?_eq_some_iff.1 hb).1⟩), _, hb, rfl, fun _ => wt'⟩, sa, na, db,
        Rounds.push (s := z.2.1) (l := []) (log := []) nofun rfl sd (Response.sent.inj (e₀.symm.trans e)) ?_, fun _ => rfl⟩
      subst sa; rw [e', show dAt d [] = d from rfl, ← db]; exact out
    · exact (quiet hu).elim
  · exact (quiet hu).elim

variable (g) in
def PathS (hub : OutputShares) : PostCommit G β → List (RoundSeen G) → Bool → Prop
  | .ask x k, l, full => PathS hub (k (x.at g)) l full
  | .send s k, sn :: l, full => sn.fitted = some (fun _ => (s.body hub).sum) ∧
      if ∃ v, s.step = .release v then l = [] ∧ full = true else PathS hub (k sn.view.broadcast 0) l full
  | .send .., [], _ => False
  | _, l, full => l = [] ∧ full = false
variable {i : Party G} {S : Finset (Party G)}
theorem short_ruleL (hG : G.Ok) (hub) (p : PostCommit G β) : ∀ {pre v x new c named m} {z : St (Mid G g)}, Reached z →
    DoorS (t.among t.signers) I d pre named v (fun j => forgetCommands (x j)) new c m z → (new = false ∨ ∃ f k, p.run g = .send f k) →
    Gives (midMode g) (forgetCommands (Recording.fastSession t i S hub p v x new c named)) m z fun y m' z' => y.1 = none → ∃ full, PathS g hub p y.2 full ∧
      ∀ j ∈ (t.among t.signers).parties \ G.corrupt, ∃ c', Seat I d (dAt d (pre ++ if full then y.2.dropLast else y.2)) (pre ++ y.2) (full = true) j c' m' z' := by
  have ends {pre v} {x : Party G → Coordinator G (Response G)} {c named m} {z : St (Mid G g)} (door : DoorS (t.among t.signers) I d pre named v x false c m z) (F : _ → Option (Finding G)) :
      Gives (midMode g) (gather (t.among t.signers) v false x >>= fun y => pure (F y, ([] : List (RoundSeen G)))) m z fun y m' z' => y.2 = [] ∧
        ∀ j ∈ (t.among t.signers).parties \ G.corrupt, ∃ c', Seat I d (dAt d (pre ++ y.2)) (pre ++ y.2) (false = true) j c' m' z' :=
    Gives.bind (door.mono fun y m' z' h => Gives.pure ⟨rfl, fun j hj => ⟨_, by simpa using (h.2 j hj).1 rfl⟩⟩)
  induction p with
  | done b =>
    rintro pre v x new c named m z hz door (rfl | ⟨f, k, e⟩)
    · simp only [Recording.fastSession, drop_bind, drop_gather, drop_pure]
      exact (ends door _).mono fun y _ _ h _ => ⟨false, ⟨h.1, rfl⟩, h.2⟩
    · cases e
  | fail =>
    rintro pre v x new c named m z hz door (rfl | ⟨f, k, e⟩)
    · simp only [Recording.fastSession, drop_bind, drop_gather, drop_pure]
      exact (ends door _).mono fun y _ _ h _ => ⟨false, ⟨h.1, rfl⟩, h.2⟩
    · cases e
  | ask y k ih =>
    intro pre v x new c named m z hz door first
    rw [Recording.fastSession, drop_bind, drop_oraclesS]
    refine Gives.bind (givesM_oracles (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz door first
  | send f k ih =>
    intro pre v x new c named m z hz door _
    rw [Recording.fastSession, drop_bind, drop_gather]
    refine Gives.bind (door.both reached_steadyM hz fun ⟨a, w, at'⟩ m₁ z₁ h₁ ⟨_, h⟩ => ?_)
    dsimp only at h ⊢
    rw [drop_ite]
    refine ite_gives (fun _ => Gives.pure nofun) fun h0 => ?_
    let seen (r : Broadcast G) : RoundSeen G := ⟨fun j => (w j).body, { broadcast := r, priv := fun j => ⟨fun _ => none, fun _ _ => named j, ∅⟩ }, some fun _ => (f.body hub).sum⟩
    have st (r) (j) (hj : j ∈ (t.among t.signers).parties \ G.corrupt) : Seat I d (dAt d pre) (pre ++ [seen r]) True j ((if new then fun j => (at' j).2 else c) j) m₁ z₁ := by
      have := (h j hj).2 (seen r) (all_sent h0 (mem_sdiff.1 hj).1) rfl
      cases new <;> exact this
    rw [drop_ite]
    refine ite_gives (fun e => Gives.pure fun _ => ⟨true, by rw [PathS, if_pos (by revert e; cases f.step <;> simp)]; exact ⟨rfl, rfl, rfl⟩, fun j hj => ⟨_, by simpa using st {} j hj⟩⟩) fun e => ?_
    rw [drop_bind]
    refine Gives.bind ((ih _ _ (pre := pre ++ [seen { sum := a.sum }]) h₁ (by
      simpa only [drop_onward'] using door_on hG h₁ (by simp [dAt, seen]) a.plus _ (st _)) (.inl rfl)).mono fun q _ _ hq => Gives.pure fun e' => ?_)
    obtain ⟨full, pa, hq⟩ := hq e'
    refine ⟨full, by rw [PathS, if_neg (by revert e; cases f.step <;> simp)]; exact ⟨rfl, pa⟩, fun j hj => ?_⟩
    have := hq j hj
    cases full
    · simpa using this
    have ne : q.2 ≠ [] := by
      generalize k { sum := a.sum } 0 = p at pa
      induction p with
      | ask x k ih => exact ih _ pa
      | send => intro e; rw [e] at pa; exact pa
      | done => cases pa.2
      | fail => cases pa.2
    simpa [List.dropLast_cons_of_ne_nil ne] using this
end MoulinHelped.Live
