import MoulinHelped.Fallback.Proof.CalmRun
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Calm
open Classical Finset Shared.Games Moulin.Proof Common Link Short
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)} {s s' : State G}

abbrev Seen (G : Setup) := (Party G → Vals) × Broadcast G × Vals
def dS (d : Transcript G) (l : List (Seen G)) : Transcript G := ⟨d.task, (l.map (·.2.1)).reverse ++ d.past⟩
def Rounds (s : State G) (j : Party G) (o : OutputShares) (d : Transcript G) (l : List (Seen G)) (log : List (Outgoing G OutputShares × Message G)) : Prop :=
  ∀ n sn, l[n]? = some sn → ∃ y, log.reverse[n]? = some y ∧ y.2.sum = sn.1 j ∧ (Masked s j o (dS d (l.take n)) 0 y ∨
    Withheld s j (dS d (l.take n)) y (0 < n ∧ ∀ y' ∈ log.reverse[n - 1]?, ∀ v, y'.1.holds v))
variable {j : Party G} {o : OutputShares} {d D : Transcript G} {l : List (Seen G)} {log : List (Outgoing G OutputShares × Message G)}
theorem Rounds.mono (h : Rounds s j o d l log) (e : Sides s s') : Rounds s' j o d l log := fun n sn hn =>
  let ⟨y, h1, h2, h3⟩ := h n sn hn; ⟨y, h1, h2, h3.imp (·.mono e) (·.mono e)⟩
theorem Rounds.more (h : Rounds s j o d l log) (y) : Rounds s j o d l (y :: log) := fun n sn hn => by
  obtain ⟨y', h1, h2, h3⟩ := h n sn hn
  have lt := (List.getElem?_eq_some_iff.1 h1).1
  rw [List.reverse_cons, List.getElem?_append_left lt, List.getElem?_append_left (by omega)]
  exact ⟨y', h1, h2, h3⟩
theorem Rounds.push (h : Rounds s j o d l log) (len : log.length = l.length) (e : Sides s s') {y sn} (hy : y.2.sum = sn.1 j)
    (out : Masked s' j o (dS d l) 0 y ∨ Withheld s' j (dS d l) y (∃ u, ((j, before (dS d l)), u) ∈ s.fast.marks)) :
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
  exact ⟨_, by simpa [before, dS] using mem⟩
def Seat (I : SessionId G) (d D : Transcript G) (l : List (Seen G)) (exact : Prop) (j : Party G) (c : ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  ∃ no a, Numbered I no z.1 ∧ SitsW c (fun a' b => a' = a ∧ (exact → b = true)) m z.2.1 ∧ a.party = j ∧ a.own.1 = no ∧ a.transcript = D ∧
    Rounds z.2.1 j a.own.2 d l a.log ∧ (exact → a.log.length = l.length)
variable {I : SessionId G} {ex : Prop} {c : Party G → ℕ}
theorem Seat.keep {c K} (h : Seat I d D l ex j c m z) (e : z.1.committed <+: z'.1.committed) (sp : z.2.1.Spares K z'.2.1) (sd : Sides z.2.1 z'.2.1)
    (le : m.online ⊆ m'.online) (k : K c) : Seat I d D l ex j c m' z' :=
  let ⟨no, a, h1, h2, h3, h4, h5, h6, h7⟩ := h; ⟨no, a, h1.grows e, h2.keep sp le k, h3, h4, h5, h6.mono sd, h7⟩
theorem Seat.mem {c} (h : Seat I d D l ex j c m z) : c ∈ m.online := let ⟨_, _, _, h, _⟩ := h; h.1
theorem Seat.at {c} (h : Seat I d D l ex j c m z) : At I D none j c m z := let ⟨no, a, h1, ⟨h2, _, ha, e, _⟩, h3, h4, h5, _⟩ := h
  ⟨no, h1, h2, a, e ▸ ha, h3, h4, h5, nofun⟩
theorem Seat.free {c} (hG : G.Ok) (hz : Reached g z) (h : Seat I d D l ex j c m z) (hf : Free (strict G g) m z z') (le : m.Le m') : Seat I d D l ex j c m' z' :=
  h.keep (free_passed hG hz hf) (spares_free hf) (sides_free hf) le.2.1 h.mem

variable {t : Task G}
def DoorS (t : Task G) (I : SessionId G) (d : Transcript G) (l : List (Seen G)) (v : View G) (x : Party G → Coordinator G (Response G)) (new : Bool)
    (c : Party G → ℕ) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  Gives (strict G g) (gather t v new x) m z fun y m' z' => m.Le m' ∧ ∀ j ∈ t.parties \ G.corrupt, (new = false → Seat I d (dS d l) l False j (c j) m' z') ∧
    ∀ b, y.2.1 j = .sent b → ∀ sn : Seen G, b.sum = sn.1 j → Seat I d (dS d l) (l ++ [sn]) True j (if new then (y.2.2 j).2 else c j) m' z'
theorem door_on (hG : G.Ok) (hz : Reached g z) {r : Broadcast G} (hD : dS d l = ⟨D.task, r :: D.past⟩) (v : View G)
    (h : ∀ j ∈ t.parties \ G.corrupt, Seat I d D l True j (c j) m z) :
    DoorS t I d l v (fun j => move (.online (.fastNext (c j) r 0))) false c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => Reached g z) (fun j m z => Seat I d D l True j (c j) m z)
    (fun j y m z => Seat I d (dS d l) l False j (c j) m z ∧ ∀ b, y.1 = .sent b → ∀ sn : Seen G, b.sum = sn.1 j → Seat I d (dS d l) (l ++ [sn]) True j (c j) m z)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r' hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steady.free hf hI, fun j _ y h =>
      ⟨h.1.free hG hI hf le, fun b e sn e' => (h.2 b e sn e').free hG hI hf le⟩⟩) hz h).mono
    fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, fun j hj => ⟨fun _ => (hp j hj).1, fun sn e => (hp j hj).2 sn (heard_sent hd hj e)⟩⟩
  have st := reached_steady _ _ hI r' hr
  obtain ⟨u, hu, rfl⟩ := late_mem hr
  have sp : z.2.1.Spares (· ≠ c j) u.2 := spares_answer_mem _ _ u hu
  have sd := sides_answer _ _ u hu
  obtain ⟨no, a₀, hn, ⟨hc, a, ha, rfl, wt⟩, sa, na, da, kp, len⟩ := id hP
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (wt trivial)
  rw [answer_onward, ha, hk] at hu
  have db : (OnlineRun.on a r).transcript = dS d l := by rw [hD, ← da]; rfl
  refine ⟨CoordRuns.le_append .., st, ?_, fun j' _ ne' => ?_⟩
  · rcases (brief_step _ _ (onward_get ha r) u hu).2 with ⟨e, hb⟩ | ⟨f, x, e, hb, wt', out⟩
    · exact ⟨⟨no, _, hn, ⟨List.mem_append_left _ hc, _, hb, rfl, nofun⟩, sa, na, db, kp.mono sd, nofun⟩, fun sn e' => by rw [e] at e'; cases e'⟩
    · refine ⟨⟨no, _, hn, ⟨List.mem_append_left _ hc, _, hb, rfl, nofun⟩, sa, na, db, (kp.mono sd).more _, nofun⟩, fun b e' sn e'' =>
        ⟨no, _, hn, ⟨List.mem_append_left _ hc, _, hb, rfl, fun _ => wt'⟩, sa, na, db, kp.push (len trivial) sd ((congrArg (·.sum) (Response.sent.inj (e.symm.trans e'))).trans e'') ?_,
          fun _ => by simp [OnlineRun.on, len trivial]⟩⟩
      subst sa; rw [← db]; exact out
  have k {D' l' ex'} (h : Seat I d D' l' ex' j' (c j') m z) := h.keep (K := (· ≠ c j)) (z' := (z.1, u.2, z.2.2)) (m' := { m with
    prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length u.2.runs.length })
    (List.prefix_refl _) sp sd (List.subset_append_left _ _) (show c j' ≠ c j from h.at.ne hP.at ne')
  exact ⟨k, fun y h => ⟨k h.1, fun b e sn e' => k (h.2 b e sn e')⟩⟩
theorem door_brief (hG : G.Ok) (hz : Reached g z) (ts msg) (hD : d = ⟨D.task, { request := (ts, msg), fast := true } :: D.past⟩)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I D none j (c j) m z) :
    DoorS t I d [] {} (fun j => move (.online (.fastSign (c j) ts msg 0))) true c m z := by
  refine (Gives.gather (μ := strict G g) (fun _ z => Reached g z) (fun j m z => At I D none j (c j) m z)
    (fun j y m z => ∀ b, y.1 = .sent b → ∀ sn : Seen G, b.sum = sn.1 j → Seat I d d [sn] True j y.2.2 m z)
    (fun j hj m z hI hP => Gives.visit_late (Gives.move fun r' hr => ?_)) (fun m m' z z' hf le hI => ⟨reached_steady.free hf hI, fun j _ y h b e sn e' =>
      (h b e sn e').free hG hI hf le⟩) hz h).mono
    fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, fun j hj => ⟨nofun, fun sn e => hp j hj sn (heard_sent hd hj e)⟩⟩
  have st := reached_steady _ _ hI r' hr
  obtain ⟨u, hu, rfl⟩ := late_mem hr
  have sp : z.2.1.Spares (· ≠ c j) u.2 := spares_answer_mem _ _ u hu
  have sd := sides_answer _ _ u hu
  obtain ⟨no, hn, hc, a, ha, sa, na, da, -⟩ := id hP
  refine ⟨CoordRuns.le_append .., st, fun b e sn e' => ?_, fun j' _ ne' => ⟨fun h => h.keep (K := (· ≠ c j)) (List.prefix_refl _) sp (List.subset_append_left _ _)
    (show c j' ≠ c j from h.ne hP ne'), fun y h b e sn e' => (h b e sn e').keep (K := (· ≠ c j)) (List.prefix_refl _) sp sd (List.subset_append_left _ _)
      (show y.2.2 ≠ c j from (h b e sn e').at.ne hP ne')⟩⟩
  simp only [answer_brief, ha] at hu
  have quiet (h : u ∈ (fixed g (pure (Response.quiet, z.2.1) : X _)).support) : False := by cases (PMF.mem_support_pure_iff ..).1 h; cases e
  split at hu
  · split_ifs at hu
    · rcases (brief_step _ _ (briefed_get ..) u hu).2 with ⟨e₀, -⟩ | ⟨f, x, e₀, hb, wt', out⟩
      · rw [show u.1 = _ from e] at e₀; cases e₀
      have db : (OnlineRun.short a ts msg).transcript = d := by rw [hD, ← da]; rfl
      refine ⟨no, _, hn, ⟨List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, (List.getElem?_eq_some_iff.1 hb).1⟩), _, hb, rfl, fun _ => wt'⟩, sa, na, db,
        Rounds.push (s := z.2.1) (l := []) (log := []) nofun rfl sd ((congrArg (·.sum) (Response.sent.inj (e₀.symm.trans e))).trans e') ?_, fun _ => rfl⟩
      subst sa; rw [show dS d [] = d from rfl, ← db]; exact out
    · exact (quiet hu).elim
  · exact (quiet hu).elim

variable (g t) in
def PathS (hub : OutputShares) : PostCommit G β → List (Seen G) → Bool → Prop
  | .ask x k, l, full => PathS hub (k (x.at g)) l full
  | .send s k, sn :: l, full => sn.2.2 = (s.body hub).sum ∧
      if ∃ v, s.step = .release v then l = [] ∧ full = true else sn.2.1.sum = ∑ j ∈ t.signers, sn.1 j + sn.2.2 ∧ PathS hub (k sn.2.1 0) l full
  | .send .., [], _ => False
  | _, l, full => l = [] ∧ full = false
variable {i : Party G} {S : Finset (Party G)}
theorem short_rule (hG : G.Ok) (hon : Disjoint t.signers G.corrupt) {hub} (p : PostCommit G β) : ∀ {pre v x new c m} {z : St (later G g)}, Reached g z →
    DoorS (t.among t.signers) I d pre v x new c m z → (new = false ∨ ∃ f k, p.run g = .send f k) →
    Gives (strict G g) (seenFourRounds t i S hub p v x new c) m z fun y m' z' => y.1 = none → ∃ full, PathS g t hub p y.2 full ∧
      ∀ j ∈ (t.among t.signers).parties \ G.corrupt, ∃ c', Seat I d (dS d (pre ++ if full then y.2.dropLast else y.2)) (pre ++ y.2) (full = true) j c' m' z' := by
  have ends {pre v} {x : Party G → Coordinator G (Response G)} {c m} {z : St (later G g)} (door : DoorS (t.among t.signers) I d pre v x false c m z) (F : _ → Option (Finding G)) :
      Gives (strict G g) (gather (t.among t.signers) v false x >>= fun y => pure (F y, ([] : List (Seen G)))) m z fun y m' z' => y.2 = [] ∧
        ∀ j ∈ (t.among t.signers).parties \ G.corrupt, ∃ c', Seat I d (dS d (pre ++ y.2)) (pre ++ y.2) (false = true) j c' m' z' :=
    Gives.bind (door.mono fun y m' z' h => Gives.pure ⟨rfl, fun j hj => ⟨_, by simpa using (h.2 j hj).1 rfl⟩⟩)
  induction p with
  | done b =>
    rintro pre v x new c m z hz door (rfl | ⟨f, k, e⟩)
    · exact (ends door _).mono fun y _ _ h _ => ⟨false, ⟨h.1, rfl⟩, h.2⟩
    · cases e
  | fail =>
    rintro pre v x new c m z hz door (rfl | ⟨f, k, e⟩)
    · exact (ends door _).mono fun y _ _ h _ => ⟨false, ⟨h.1, rfl⟩, h.2⟩
    · cases e
  | ask y k ih =>
    intro pre v x new c m z hz door first
    rw [seenFourRounds]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ hz door first
  | send f k ih =>
    intro pre v x new c m z hz door _
    rw [seenFourRounds]
    refine Gives.bind (door.both reached_steady hz fun ⟨a, w, at'⟩ m₁ z₁ h₁ ⟨_, h⟩ => ?_)
    dsimp only at h ⊢
    refine ite_gives (fun _ => Gives.pure nofun) fun h0 => ?_
    have st (r) (j) (hj : j ∈ (t.among t.signers).parties \ G.corrupt) :
        Seat I d (dS d pre) (pre ++ [(fun j => (w j).body.sum, r, (f.body hub).sum)]) True j ((if new then fun j => (at' j).2 else c) j) m₁ z₁ := by
      have := (h j hj).2 _ (all_sent h0 (mem_sdiff.1 hj).1) (fun j => (w j).body.sum, r, (f.body hub).sum) rfl
      cases new <;> exact this
    refine ite_gives (fun e => Gives.pure fun _ => ⟨true, by rw [PathS, if_pos (by revert e; cases f.step <;> simp)]; exact ⟨rfl, rfl, rfl⟩,
      fun j hj => ⟨_, by simpa using st {} j hj⟩⟩) fun e => ?_
    rw [show sharedPad t a = fun _ => 0 from funext fun _ => if_pos hon]
    refine Gives.bind ((ih _ _ (pre := pre ++ [(fun j => (w j).body.sum, { sum := ∑ j ∈ t.signers, (w j).body.sum + (f.body hub).sum }, (f.body hub).sum)]) h₁
      (door_on (D := dS d pre) hG h₁ (by simp [dS]) _ (st _)) (.inl rfl)).mono fun q _ _ hq => Gives.pure fun e' => ?_)
    obtain ⟨full, pa, hq⟩ := hq e'
    refine ⟨full, by rw [PathS, if_neg (by revert e; cases f.step <;> simp)]; exact ⟨rfl, rfl, pa⟩, fun j hj => ?_⟩
    have := hq j hj
    cases full
    · simpa using this
    have ne : q.2 ≠ [] := by
      generalize k _ 0 = p at pa
      induction p with
      | ask x k ih => exact ih _ pa
      | send => intro e; rw [e] at pa; exact pa
      | done => cases pa.2
      | fail => cases pa.2
    simpa [List.dropLast_cons_of_ne_nil ne] using this
def chOn (g : Oracles) (t : Task G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (w : Vals) (τ : ℕ) : Option Shared.Gauss.Chal :=
  ((Ask.offsets t.row p.A (Up.Table.mu g (p.key.pk p.A) m) (tildes p ts w)).ans g τ).map (·.c)
theorem path_short {p ts msg full hub} (h : PathS g t hub (fastSigning t i p ts msg) l full) : ∃ s₀ l', l = s₀ :: l' ∧
    s₀.2.2 = ((sentW (G := G) p.A ts (p.on ts)).body hub).sum ∧ s₀.2.1.sum = ∑ j ∈ t.signers, s₀.1 j + s₀.2.2 ∧
    let w := s₀.2.1.sum; let c := chOn g t p ts msg w; let lv := liveOn g t p ts msg w
    (l' = [] ∧ full = false ∧ lv = []) ∨ ∃ s₁ s₂ s₃, l' = [s₁, s₂, s₃] ∧ full = true ∧
      s₁.2.2 = ((sentGv t p.maskedKey c ts lv w).body hub).sum ∧ s₂.2.2 = ((sentAcc t i c lv s₁.2.1.sum).body hub).sum ∧
      s₃.2.2 = ((sentShut t i c lv s₁.2.1.sum s₂.2.1.sum).body hub).sum ∧ s₁.2.1.sum = ∑ j ∈ t.signers, s₁.1 j + s₁.2.2 ∧ s₂.2.1.sum = ∑ j ∈ t.signers, s₂.1 j + s₂.2.2 := by
  rw [short_eq, PathS, at_ans] at h
  rcases l with _ | ⟨s₀, l⟩
  · exact h.elim
  rw [PathS, if_neg (by simp [sentW, briefSent]), shortGv, PathS, at_ans] at h
  refine ⟨s₀, l, rfl, h.1, h.2.1, ?_⟩
  replace h := h.2.2
  change PathS g t hub (if liveOn g t p ts msg s₀.2.1.sum ≠ [] then _ else _) l full at h
  by_cases e : liveOn g t p ts msg s₀.2.1.sum = []
  · rw [if_neg (not_not.2 e)] at h
    exact .inl ⟨h.1, h.2, e⟩
  rw [if_pos e] at h
  rcases l with _ | ⟨s₁, l⟩
  · exact h.elim
  rw [PathS, if_neg (by simp [sentGv, briefSent]), shortAcc] at h
  rcases l with _ | ⟨s₂, l⟩
  · exact h.2.2.elim
  rw [PathS, if_neg (by simp [sentAcc, briefSent]), shortShut] at h
  rcases l with _ | ⟨s₃, l⟩
  · exact h.2.2.2.2.elim
  rw [PathS, if_pos (by simp [sentShut, briefSent])] at h
  exact .inr ⟨s₁, s₂, s₃, by rw [h.2.2.2.2.2.1], h.2.2.2.2.2.2, h.1, h.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.2.1⟩
end MoulinHelped.Fallback.Calm
