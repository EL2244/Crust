import MoulinMajority.Sealed.Identify.Proof.SureLateAkin
import MoulinMajority.Sealed.Identify.Proof.SureLateCommit
import MoulinMajority.Sealed.Identify.Proof.SureLateNext
/-! # The load and the online phases -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ} {γ : Type}
variable {o : Party G → OutputShares} {rid v : Dig} {pool : ReadyBatch} {phase : Option ℕ} {opens : Bool} {q : Party G → PostCommit G (Option ReadyBatch)}
  {x : Party G → Input G V}
/-- The process has lost its input, or complained, or gone on. -/
def After (w : World D) (t : Task G) (o : Party G → OutputShares) (rid : Dig) (h : Record G) (v : Dig) (pool : ReadyBatch) (j : Party G)
    (p : PostCommit G (Option ReadyBatch)) (a : Proc G) (phase : Option ℕ) : Prop :=
  Before t o rid false h pool j a phase ∨ Kept t o rid h pool j a phase ∨ ∃ y, Settled w t o rid h v pool j p y a phase
theorem Settled.aged {j p y a b} (u : Settled w t o rid h v pool j p y b phase) : Settled w t o rid h v pool j p y (aged a b) phase := by
  cases phase
  · rcases p with ⟨_ | _⟩ | _ | _ | _ <;> exact u
  · cases p <;> exact u
theorem Settled.word {j p y a} (u : Settled w t o rid h v pool j p y a phase) (i) : y ≠ .complaint i := by
  cases phase
  · rcases p with ⟨_ | _⟩ | _ | _ | _
    · rw [show y = .nothing from u]; nofun
    · rw [u.1]; nofun
    · rw [show y = .nothing from u]; nofun
    · obtain ⟨_, _, -, -, -, -, -, rfl⟩ := u; nofun
    · rw [show y = .nothing from u]; nofun
  · cases p
    case send => obtain ⟨-, _, -, -, -, -, -, -, rfl⟩ := u; nofun
    all_goals rw [show y = .nothing from u.2]; nofun
theorem door_give (b : Base w z) (door : Door w t o rid c phase opens h v pool q x m z) :
    Gives w.o (give (D := D) t.signers opens c x) m z fun y m' z' => Base w z' ∧ Le m m' ∧ ∀ j ∈ t.signers \ G.corrupt, (j, c j) ∈ m'.procs ∧
      ∃ a, proc z' j (c j) = some a ∧ (y j = .nothing ∧ j ∈ m'.missed ∧ (opens ∨ After w t o rid h v pool j ((q j).run (ora w)) a phase) ∨
        Blames t.parties j (y j) ∧ Kept t o rid h pool j a phase ∨ Settled w t o rid h v pool j ((q j).run (ora w)) (y j) a phase) := by
  haveI : Nonempty (Proc G) := ⟨{ t := t, source := (0, 0), nonce := 0 }⟩
  choose! a ha using fun j hj => (door j hj).2
  refine (give_rule (a := a) b fun j hj => ⟨(door j hj).1, (ha j hj).1⟩).mono fun y m' z' ⟨armed, b', le, _, _, hd, st⟩ => ⟨b', le, fun j hj => ⟨le.1 (door j hj).1, ?_⟩⟩
  obtain ⟨-, pre, out⟩ := ha j hj
  rcases st j hj with ⟨e₁, e₂, e₃⟩ | e₃
  · refine ⟨_, e₃, .inl ⟨e₁, e₂, ?_⟩⟩
    cases phase
    · exact .inr (.inl pre)
    · exact pre.imp_right fun u => .inl (.inr u)
  rcases out (armed j) with ⟨op, r⟩ | ⟨y', b'', r, u⟩ <;> simp only [r, Option.elim] at e₃
  · refine ⟨_, e₃, .inl ?_⟩
    rcases hd j hj with ⟨e₁, e₂⟩ | ⟨-, e₂⟩
    · exact ⟨e₁, e₂, .inl op⟩
    · exact absurd (by simp only [r, Option.elim]) (e₂ op)
  have u' : Blames t.parties j y' ∧ Kept t o rid h pool j (aged (a j) b'') phase ∨ Settled w t o rid h v pool j ((q j).run (ora w)) y' (aged (a j) b'') phase :=
    u.imp (fun u => ⟨u.1, by cases phase <;> exact u.2⟩) Settled.aged
  refine ⟨_, e₃, ?_⟩
  rcases hd j hj with ⟨e₁, e₂⟩ | ⟨e₁, -⟩
  · exact .inl ⟨e₁, e₂, .inr (u'.elim (fun u => .inr (.inl u.2)) fun u => .inr (.inr ⟨_, u⟩))⟩
  · simp only [r, Option.elim] at e₁; rw [e₁]; exact .inr u'
/-- How the steps after the commit point end with no finding. -/
def Ended (t : Task G) (o : Party G → OutputShares) (rid : Dig) (c : Party G → ℕ) (φ : β → Option ReadyBatch) (h : Record G) (pool : ReadyBatch) (m : Held G) (z : St D)
    (y : Option β × Record G) : Option ℕ → Prop
  | none => ∀ b ∈ y.1, ∀ p, φ b = some p → Rests t o rid c y.2.th p m z
  | some _ => y.2 = h ∧ Rests t o rid c h.th pool m z
def Result (w : World D) (t : Task G) (o : Party G → OutputShares) (rid : Dig) (c : Party G → ℕ) (φ : β → Option ReadyBatch) (h : Record G) (pool : ReadyBatch)
    (phase : Option ℕ) (y : Finding G ⊕ Option β × Record G) (m : Held G) (z : St D) : Prop := Clashed w m ∨ match y with
  | .inl f => True' t f m ∨ Crooked w m z ∧ f = { misfit := f.misfit }
  | .inr y => Ended t o rid c φ h pool m z y phase
theorem true_of {f : Finding G} (u : f.Sound t.committee G.corrupt (G.corrupt ∪ m.missed) t.sortedParties) (n : f.misfit = none) : True' t f m := by
  unfold True'; rw [n]; exact u
def lastReply (t : Task G) (c : Party G → ℕ) (b : Option β) (h : Record G) (x : Party G → Input G V) : Coordinator D (Finding G ⊕ Option β × Record G) := do
  let y := sorted t.signers t.parties (← give t.signers false c x) fun _ _ => True
  pure (if y.disputes ≠ [] then .inl { disputes := y.disputes } else .inr (b, h))
theorem last_rule {φ : β → Option ReadyBatch} {b : Option β} (bz : Base w z) (door : Door w t o rid c phase false h v pool q x m z)
    (done : ∀ b' ∈ b, ∀ j ∈ t.signers \ G.corrupt, (q j).run (ora w) = .done (φ b')) :
    Gives w.o (lastReply (D := D) t c b h x) m z (Result w t o rid c φ h pool phase) := by
  refine Gives.bind ((door_give bz door).mono fun y m' z' ⟨_, _, u⟩ => Gives.pure (.inr ?_))
  split_ifs
  · have := (sorted_sound (m := { m' with missed := univ }) (x := y) (due := fun _ _ => True) (ρ := t.committee) signers_sub fun j hj => by
      obtain ⟨-, a, -, u | u | u⟩ := u j hj
      · exact .inl ⟨u.1, mem_univ _⟩
      · exact .inr (.inl u.1)
      · by_cases n : y j = .nothing
        exacts [.inl ⟨n, mem_univ _⟩, .inr (.inr ⟨trivial, n, u.word⟩)]).1.2.1
    exact .inl (true_of ⟨nofun, this, ⟨List.nodup_nil, nofun⟩, nofun⟩ rfl)
  have aft (j) (hj : j ∈ t.signers \ G.corrupt) : (j, c j) ∈ m'.procs ∧ ∃ a, proc z' j (c j) = some a ∧ After w t o rid h v pool j ((q j).run (ora w)) a phase := by
    obtain ⟨held, a, ha, u | u | u⟩ := u j hj
    exacts [⟨held, a, ha, u.2.2.resolve_left nofun⟩, ⟨held, a, ha, .inr (.inl u.2)⟩, ⟨held, a, ha, .inr (.inr ⟨_, u⟩)⟩]
  rename_i quiet
  cases phase
  · intro b' hb p hp j hj
    obtain ⟨held, a, ha, ⟨-, late, u⟩ | ⟨⟨i, hi, e⟩, -⟩ | u⟩ := u j hj
    · refine ⟨held, a, ha, ?_, .inl late⟩
      obtain u | u | ⟨_, u⟩ := u.resolve_left nofun
      exacts [.inr (.inl u), .inl u, by rw [done b' hb j hj, hp] at u; exact .inr (.inr u.2)]
    · exact (quiet (List.ne_nil_of_mem (mem_pairs.2 ⟨j, (mem_sdiff.1 hj).1, i, (mem_inter.1 hi).1, e, rfl⟩))).elim
    · rw [done b' hb j hj, hp] at u; exact ⟨held, a, ha, .inr (.inr u.2), .inr u.2⟩
  · refine ⟨rfl, fun j hj => ?_⟩
    obtain ⟨held, a, ha, u⟩ := aft j hj
    have : Idle t o rid h.th pool j a := by
      obtain u | u | ⟨_, u⟩ := u
      exacts [u.resolve_left nofun, u, u.1]
    exact ⟨held, a, ha, .inr (.inr this), .inr this⟩
/-- The messages of a round. -/
def hearing (dec : Reader G) (t : Task G) (c : Party G → ℕ) (phase : Option ℕ) (h : Record G) (y : Party G → Word G) :
    Coordinator D (Finding G ⊕ (Party G → Inner G × Option Mark)) :=
  if phase = none then h.opened dec t t.signers (fun _ => False) c y else
    let f := sorted t.signers t.parties y fun _ x => x matches .clear ..
    pure (if f.Nonempty then .inl f else .inr fun j => if j ∈ t.signers then (((y j).body, fun _ => none, (y j).tags), none) else (({}, fun _ => none, 0), none))
theorem legible_run {O : Type} {E} {j} {p : PostCommit G O} {past} (g) (u : Legible D dec t j E p past) : Legible D dec t j E (p.run g) past := by
  induction p with
  | ask x k ih => exact ih _ (u _)
  | _ => exact u
theorem hearing_rule (hb : t.Batch) {s' : Party G → Outgoing G OutputShares}
    {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {y : Party G → Word G} (bz : Base w z)
    (run : ∀ j ∈ t.signers \ G.corrupt, (q j).run (ora w) = .send (s' j) (k' j))
    (load : phase = none → v = h.th ∧ ∀ j ∈ t.signers \ G.corrupt, Legible D dec t j (fun _ _ => True) (q j) h.past)
    (u : ∀ j ∈ t.signers \ G.corrupt, (j, c j) ∈ m.procs ∧ ∃ a, proc z j (c j) = some a ∧ (y j = .nothing ∧ j ∈ m.missed ∨
      Blames t.parties j (y j) ∨ Settled w t o rid h v pool j (.send (s' j) (k' j)) (y j) a phase)) :
    Gives w.o (hearing (D := D) dec t c phase h y) m z fun r m' z' => Clashed w m' ∨ match r with
      | .inl f => True' t f m'
      | .inr f => z' = z ∧ m'.procs = m.procs ∧ Sent w t o s' v (fun j => (f j).1.1) (fun j => (f j).1.2.2) ∧
          (phase = none → ∀ j ∈ t.signers \ G.corrupt, (f j).2 = some (dueAt w.o w.K .view h.th t.signers j)) ∧
          ∀ j ∈ t.signers \ G.corrupt, ∃ a x, proc z j (c j) = some a ∧ Settled w t o rid h v pool j (.send (s' j) (k' j)) x a phase := by
  unfold hearing
  rcases phase with _ | n
  · obtain ⟨rfl, leg⟩ := load rfl
    rw [if_pos rfl]
    have pick (j) : ∃ sd : Fin 64 → Dig, ∀ a, j ∈ t.signers \ G.corrupt → proc z j (c j) = some a → Settled w t o rid h h.th pool j (.send (s' j) (k' j)) (y j) a none →
        y j = closed w .view h.th t.signers false j (List.ofFn (D.wire.code t j h.past
          ({ (s' j).body (o j) with seeds := fun _ => none }, fun c => (((s' j).body (o j)).seeds c).map fun _ => sd c, tagsOf w o j (s' j) h.th))) := by
      by_cases e : ∃ a, Settled w t o rid h h.th pool j (.send (s' j) (k' j)) (y j) a none
      · obtain ⟨_, _, sd, -, -, -, -, -, e⟩ := e; exact ⟨sd, fun _ _ _ _ => e⟩
      · exact ⟨0, fun a _ _ u => absurd ⟨a, u⟩ e⟩
    choose sd hsd using pick
    have rd (j) (hj : j ∈ t.signers \ G.corrupt) := (run j hj ▸ legible_run (ora w) (leg j hj) : Legible D dec t j _ (.send (s' j) (k' j)) h.past).1 (o j) (sd j)
      (tagsOf w o j (s' j) h.th) fun n => if_neg n
    haveI : Nonempty (Inner G) := ⟨({}, fun _ => none, 0)⟩
    choose! r hr using rd
    refine (opened_rule (ρ := t.committee) (y := r) (b := fun j => ({ (s' j).body (o j) with seeds := fun _ => none },
      fun c => (((s' j).body (o j)).seeds c).map fun _ => sd j c, tagsOf w o j (s' j) h.th)) bz signers_sub (fun j hj => ?_) fun j hj => (hr j hj).1).mono
      fun f m' z' out => out.imp_right fun out => ?_
    · obtain ⟨held, a, ha, u | u | u⟩ := u j hj
      · exact .inl u
      · exact .inr (.inl u)
      refine .inr (.inr ⟨by rw [hsd j a hj ha u, decide_false], by rw [List.length_ofFn]; exact D.wire.fits .., fun _ => ⟨rfl, held, a, ha, ?_⟩⟩)
      obtain ⟨b, -, ⟨live, task, -, th, len, ⟨y', hy⟩, ph, -⟩, -, wt, -⟩ := u
      have dp : a.depth = a.past.length + 1 := by simp [Proc.depth, hy]
      have lk : 16 ≤ lock t := by unfold lock; split_ifs <;> omega
      refine ⟨live, by simp [Proc.waits, ph, wt], by omega, th, ?_⟩
      rw [task, taggers]
      split_ifs with big
      · rfl
      · refine (signers_plain ?_).symm
        by_contra n
        rw [lock, if_neg n] at len; omega
    rcases f with f | f
    · exact true_of out.1 out.2
    refine ⟨out.1, out.2.1, fun j hj => ?_, fun _ j hj => by rw [(out.2.2 j hj).2], fun j hj => ?_⟩
    · simp only [(out.2.2 j hj).2, (hr j hj).2.1]; exact ⟨trivial, trivial, (hr j hj).2.2.2⟩
    obtain ⟨-, a, ha, u | ⟨_, _, u⟩ | u⟩ := u j hj
    · exact absurd ((out.2.2 j hj).1.symm.trans u.1) nofun
    · exact absurd ((out.2.2 j hj).1.symm.trans u) nofun
    · exact ⟨a, _, ha, u⟩
  rw [if_neg nofun]
  refine Gives.pure (.inr ?_)
  have word {j a} (u : Settled w t o rid h v pool j (.send (s' j) (k' j)) (y j) a (some n)) : y j = .clear ((s' j).body (o j)) (tagsOf w o j (s' j) v) := by
    obtain ⟨-, _, -, -, -, -, -, -, e⟩ := u; exact e
  split_ifs with ne
  · refine (And.elim true_of) (sorted_sound signers_sub fun j hj => ?_)
    obtain ⟨-, a, -, u | u | u⟩ := u j hj
    exacts [.inl u, .inr (.inl u), .inr (.inr (by rw [word u]; exact ⟨rfl, nofun, nofun⟩))]
  have on' (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ a, proc z j (c j) = some a ∧ Settled w t o rid h v pool j (.send (s' j) (k' j)) (y j) a (some n) := by
    obtain ⟨-, a, ha, u | ⟨i, hi, u⟩ | u⟩ := u j hj
    exacts [absurd u.1 (sorted_none ne (mem_sdiff.1 hj).1).1, absurd u ((sorted_none ne (mem_sdiff.1 hj).1).2.1 i (mem_inter.1 hi).1), ⟨a, ha, u⟩]
  refine ⟨rfl, rfl, fun j hj => ?_, nofun, fun j hj => (on' j hj).imp fun a u => ⟨_, u⟩⟩
  obtain ⟨a, -, u⟩ := on' j hj
  simp only [if_pos (mem_sdiff.1 hj).1, word u]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
theorem late_send (i s) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (due) : late (D := D) dec t i c phase (.send s k) h x opens due =
    give t.signers opens c x >>= fun y => hearing dec t c phase h y >>= fun r => r.elim (fun f => pure (.inl f)) fun f =>
      let u := t.afterCommit; let b (j : Party G) := (f j).1.1
      let names := u.sortedParties.filter fun j => ∃ d ∈ due, shownAt s b j ≠ codeword u.f d (G.point j)
      if names ≠ [] then pure (.inl { blamed := names }) else (tested u s b).elim (pure (.inl { misfit := some (shownAt s b) })) fun g =>
        if s.echo = ∅ then pure (.inr (none, h)) else
          let v := replyTo u s.spread b {}; let l (j : Party G) := if s.spread then (v.priv j).received false else v.broadcast.list
          phase.elim (h.wrap t.signers f v) (fun n => pure (h, fun j => .online n (l j) fun e => (f e).1.2.2 j)) >>= fun y =>
            late dec t i c phase (k v.broadcast (l i)) y.1 y.2 false (if s.spread then some (g 0) else none) := by
  rw [late]
  refine congrArg _ (funext fun y => ?_)
  unfold hearing
  dsimp only
  by_cases ph : phase = none
  all_goals
    simp only [ph, if_true, if_false]
    refine congrArg _ (funext fun r => ?_)
    rcases r with r | f
    · rfl
    refine if_congr Iff.rfl rfl ?_
    change (match tested t.afterCommit s (fun j => (f j).1.1) with | some f => _ | _ => _) = _
    cases tested t.afterCommit s (fun j => (f j).1.1) <;> rfl
theorem eval_answered (g : Oracles) (x : Ask) : NoDraw (answered x) ∧ eval g (answered x) = x.at g := by
  have : answered x = x.code := by cases x <;> rfl
  rw [this]; exact ⟨noDraw_code x, rfl⟩
theorem clashed_on {p : Coordinator D α} {s q'} (u : Spares w s c q' p) (b : Base w z) (cl : Clashed w m) {Q : α → Held G → St D → Prop} :
    Gives w.o p m z fun y m' z' => Clashed w m' ∨ Q y m' z' := (u m z b).mono fun _ _ _ a => .inl (cl.mono a.2.1)
theorem late_rule (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) {i} (hi : i ∈ t.signers) (φ : β → Option ReadyBatch)
    (p : PostCommit G β) : ∀ {h v x opens due q m} {z : St D}, Base w z → Door w t o rid c phase opens h v pool q x m z →
    (phase = none → v = h.th ∧ h.log.rounds ≠ [] ∧ ∀ j ∈ t.signers \ G.corrupt, Legible D dec t j (fun _ _ => True) (q j) h.past) →
    Akin (ora w) t.afterCommit i o (Lined t.afterCommit o) φ p q due → (opens = false ∨ ∃ s k, p.run (ora w) = .send s k) →
    Gives w.o (late (D := D) dec t i c phase p h x opens due) m z (Result w t o rid c φ h pool phase) := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  induction p with
  | done b =>
    rintro h v x opens due q m z bz door - akin (rfl | ⟨s, k, e⟩)
    · exact last_rule (b := some b) bz door fun b' e j hj => by cases e; exact akin j (by rwa [Task.after_old])
    · cases e
  | fail =>
    rintro h v x opens due q m z bz door - akin (rfl | ⟨s, k, e⟩)
    · exact last_rule (b := none) bz door nofun
    · cases e
  | ask y k ih =>
    intro h v x opens due q m z bz door load akin first
    rw [late]
    refine Gives.bind (Gives.oracles (eval_answered (ora w) y).1 ?_)
    rw [(eval_answered (ora w) y).2]
    exact ih _ bz door load akin first
  | send s k ih =>
    intro h v x opens due q m z bz door load akin _
    obtain ⟨echo, sl, s', k', shape, rest⟩ := akin
    simp only [Task.after_old] at echo shape rest
    rw [late_send]
    refine Gives.bind ((door_give bz door).mono fun y m₁ z₁ ⟨b₁, _, u⟩ => Gives.bind ?_)
    have hear := hearing_rule (dec := dec) (y := y) hb b₁ (fun j hj => (shape j hj).1) (fun e => ⟨(load e).1, (load e).2.2⟩) fun j hj => by
      obtain ⟨held, a, ha, u⟩ := u j hj
      exact ⟨held, a, ha, u.imp (fun u => ⟨u.1, u.2.1⟩) (Or.imp (·.1) fun u => (shape j hj).1 ▸ u)⟩
    refine (hear.both base_steady b₁ fun r m₂ z₂ b₂ out => ?_)
    rcases r with f | f
    · exact Gives.pure (out.imp_right .inl)
    rcases out with cl | ⟨rfl, same, sent, sums, at'⟩
    · dsimp only [Sum.elim]
      split_ifs
      · exact Gives.pure (.inl cl)
      all_goals cases tested t.afterCommit s fun j => (f j).1.1
      any_goals exact Gives.pure (.inl cl)
      all_goals
        refine Gives.bind ?_
        cases phase
        · exact ((keeps_wrap (w := w) (s := ∅) (c := c) (q := true) (q' := true)).spares m₂ z₂ b₂).mono fun y m₃ z₃ a => clashed_on spares_late a.1 (cl.mono a.2.1)
        · exact Gives.pure (clashed_on spares_late b₂ cl)
    have held (j) (hj : j ∈ t.signers \ G.corrupt) : (j, c j) ∈ m₂.procs := same ▸ (u j hj).1
    obtain ⟨due', fits, next⟩ := rest (fun j => (f j).1.1) fun j hj => ⟨(sent j hj).1, (sent j hj).2.1⟩
    dsimp only [Sum.elim]
    by_cases nm : (t.afterCommit.sortedParties.filter fun j => ∃ d ∈ due, shownAt s (fun j => (f j).1.1) j ≠ codeword t.afterCommit.f d (G.point j)) ≠ []
    · rw [if_pos nm]
      refine Gives.pure (.inr (.inl (true_of ⟨fun j hj => ?_, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩ rfl)))
      obtain ⟨hj, hn⟩ := List.mem_filter.1 hj
      obtain ⟨d', hd', hn⟩ := of_decide_eq_true hn
      have hj : j ∈ t.signers := by simpa [Task.sortedParties] using hj
      exact ⟨(mem_sort _).2 (signers_sub hj), by_contra fun hc => hn (due' j (mem_sdiff.2 ⟨hj, hc⟩) d' hd')⟩
    rw [if_neg nm]
    have idle (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ a b, proc z₂ j (c j) = some a ∧ Past t o rid h.th j a b := by
      obtain ⟨a, _, ha, u⟩ := at' j hj
      cases phase
      · obtain ⟨b, -, u, -⟩ := u; exact ⟨a, b, ha, u⟩
      · obtain ⟨⟨b, u, -⟩, -⟩ := u; exact ⟨a, b, ha, u⟩
    rcases e : tested t.afterCommit s (fun j => (f j).1.1) with _ | g
    · refine Gives.pure (.inr ?_)
      rw [tested] at e
      split_ifs at e with hl
      by_cases ln : Lined t.afterCommit o
      · refine .inl ⟨nofun, nofun, ⟨List.nodup_nil, nofun⟩, fun x hx => ?_⟩
        cases hx
        rw [if_pos (by rfl), Task.sortedParties, sort_toFinset, Task.after_old]
        rw [Task.after_old, Task.after_f] at e
        exact ⟨by have := fits ln hl; rwa [Task.after_f] at this, e⟩
      refine .inr ⟨?_, rfl⟩
      obtain ⟨j₀, hj₀⟩ := honest_nonempty hG (ok.after hG)
      rw [Task.after_old] at hj₀
      haveI : Nonempty (Phase G) := let ⟨_, b, _⟩ := idle j₀ hj₀; ⟨b⟩
      haveI : Nonempty (Proc G) := let ⟨a, _⟩ := idle j₀ hj₀; ⟨a⟩
      choose! a b ha using idle
      subst ht
      refine ⟨S, key, K, rid, h.th, b, kept, ok, fun j hj => ⟨c j, a j, held j hj, (ha j hj).1, (ha j hj).2.1, (ha j hj).2.2.1, (ha j hj).2.2.2.1,
        (ha j hj).2.2.2.2.1, (ha j hj).2.2.2.2.2.2.2.1⟩, fun ⟨d, hd⟩ => ln ⟨d, fun j hj => ?_⟩⟩
      rw [← hd j hj, ← (ha j (by rwa [Task.after_old] at hj)).2.2.2.2.2.2.2.2.2.1]
    dsimp only [Option.elim]
    by_cases h2 : s.echo = ∅
    · rw [if_pos h2]
      refine Gives.pure (.inr ?_)
      cases phase
      · exact nofun
      · exact ⟨rfl, fun j hj => ⟨held j hj, (at' j hj).imp fun a ⟨_, ha, u⟩ => ⟨ha, .inr (.inr u.1), .inr u.1⟩⟩⟩
    rw [if_neg h2]
    have like : Like t o s s' := ⟨echo.resolve_left h2, sl, fun j hj => (shape j hj).2⟩
    have own (j) : s.lists → ∀ e ∈ t.signers, (if s.spread then ((replyTo t.afterCommit s.spread (fun j => (f j).1.1) {}).priv j).received false
        else (replyTo t.afterCommit s.spread (fun j => (f j).1.1) {}).broadcast.list) e = hub t.afterCommit s (fun j => (f j).1.1) j e := fun _ e he => by
      unfold hub replyTo
      by_cases sp : s.spread <;> simp [sp, he]
    refine Gives.bind ?_
    rcases phase with _ | n
    · obtain ⟨rfl, two, leg⟩ := load rfl
      obtain ⟨h', x', rd, two', past, door'⟩ := door_load (k' := k') hb two like sent (sums rfl) fun j hj => ⟨held j hj, at' j hj⟩
      refine rd _ _ _ ((ih _ _ b₂ door' (fun _ => ⟨rfl, two', fun j hj => ?_⟩) (next g e h2 _ _ (fun _ => _) _ fun l => ⟨own i l, fun j _ => own j l⟩) (.inl rfl)).mono
        fun _ _ _ a => a)
      rw [past]
      exact ((shape j hj).1 ▸ legible_run (ora w) (leg j hj) : Legible D dec t j _ (.send (s' j) (k' j)) h.past).2 _ _
    · obtain ⟨v', r', l', agree, door'⟩ := door_online (k' := k') hb like sent fun j hj => ⟨held j hj, at' j hj⟩
      exact Gives.pure (ih _ _ b₂ door' nofun (next g e h2 _ _ r' l' fun l => ⟨own i l, agree l⟩) (.inl rfl))
theorem Rests.free {th p} (u : Rests t o rid c th p m z) (b : Base w z) (f : Free w.o m z z') (x) : Rests t o rid c th p m (noted x z') := fun j hj =>
  ⟨(u j hj).1, (u j hj).2.imp fun _ a => ⟨free_proc (z' := z') b f (u j hj).1 (mem_sdiff.1 hj).2 a.1, a.2⟩⟩
theorem phases_rule (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) {i} (hi : i ∈ t.signers) {pub} (n : ℕ) :
    ∀ {p signed m} {z : St D}, Base w z → Rests t o rid c h.th p m z → Gives w.o (phases (D := D) dec t pub i c h n p signed) m z fun y m' z' =>
      Clashed w m' ∨ ∀ f ∈ y.1, True' t f m' ∨ Crooked w m' z' ∧ f = { misfit := f.misfit } := by
  induction n with
  | zero => exact fun _ _ => Gives.pure (.inr nofun)
  | succ n ih =>
    intro p signed m z bz rests
    rw [phases]
    refine Gives.bind (Gives.hear fun a z₁ f => ?_)
    have b₁ := base_steady.2 (m, {}) _ (base_steady.free f bz)
    split
    swap
    · exact Gives.pure (.inr nofun)
    rename_i ts msg _
    obtain ⟨v', door⟩ := door_sign (w := w) ⟨ok, S, key, K, ht⟩ (rests.free bz f (m, {})) n ts msg (holding G V D.level pub p.key)
    refine Gives.bind (((late_rule hG ht ok kept hi _ _ b₁ door nofun (akin_sign hG (ok.after hG) (by rwa [Task.after_old]) p ts msg) (.inr ⟨_, _, rfl⟩)).both
      base_steady b₁ fun y m₂ z₂ b₂ out => ?_))
    rcases y with y | y
    · exact Gives.pure (out.imp_right fun u f e => by cases e; exact u)
    refine Gives.bind (Gives.hear fun a z₃ f' => ?_)
    have b₃ := base_steady.2 (m₂, {}) _ (base_steady.free f' b₂)
    rcases out with cl | out
    · exact clashed_on spares_phases b₃ cl
    · exact ih b₃ (out.2.free b₂ f' _)
theorem rest_rule (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) (reads : Reads D dec) {i} (hi : i ∈ t.signers) {n κ x}
    (b : Base w z) (tied : Tied w t h e c m z) (valid : ∀ j ∈ t.signers \ G.corrupt, Valid w t h e j (x j))
    (done : (t.plan.party t i).after h.log.gots = .done κ) (len : h.log.rounds.length = lock t + 1) :
    Gives w.o (rest (D := D) t h dec w.pub.1 i key c n κ x) m z fun y m' z' => Clashed w m' ∨ ∀ f ∈ y.1, True' t f m' ∨ Crooked w m' z' ∧ f = { misfit := f.misfit } := by
  obtain ⟨o, door⟩ := door_commit (w := w) hG ht ok hi ⟨key, 0, 0, fun _ => none⟩ tied valid done len
  refine Gives.bind (((late_rule hG ht ok kept hi some _ b door (fun _ => ⟨rfl, fun e => by simp [e] at len, fun j hj =>
    legible_load hG ht ok reads hi tied done len _ j (mem_sdiff.1 hj).1⟩) (akin_load hG (ok.after hG) (by rwa [Task.after_old]) key _ _) (.inl rfl)).both
    base_steady b fun y m₁ z₁ b₁ out => ?_))
  rcases y with y | ⟨_ | p, h'⟩
  · exact Gives.pure (out.imp_right fun u f e => by cases e; exact u)
  · exact Gives.pure (.inr nofun)
  rcases out with cl | out
  · exact clashed_on spares_phases b₁ cl
  · exact phases_rule hG ht ok kept hi n b₁ (out p rfl p rfl)
end MoulinMajority.Sealed.Identify.Sure
