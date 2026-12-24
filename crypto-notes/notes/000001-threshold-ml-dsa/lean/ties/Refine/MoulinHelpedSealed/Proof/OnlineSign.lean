import Refine.MoulinHelpedSealed.Proof.OnlineRound
/-! # Requests for six rounds, refusals, and the claim on online phases from that on four rounds -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Helped.Sign
open Refine.Helped (mem_olds hashed)
open Refine.MoulinHelpedSealed.Ev (answers sendP tookLate eval_reply eval_after eval_sign)
open Aeneas.Std.WP
namespace Online
variable {F : Fixed G V} {B : Brief G} {b : moulin_helped.deposit.Ready} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
  {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option Going)} {y : Bytes}
/-- The process on a request. -/
theorem takes_sign (h : Held F b a H0 c0 p) {S key K} (e : a.t.afterCommit = .batch S key K) (armed) (r : Request (types G V)) {ts} (ea : r.aux = .attempts ts)
    (er : r.share = holding G V F.N.level (F.store.1.map (·.2.1)) key ∧ r.signers = a.t.signers) :
    F.runs (a.take F.i F.D F.store.1 armed (.sign k r)) =
      if (F.i ∈ a.t.signers → r ∈ armed) ∧ a.memory.phases (k + 1) = none ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, p.image n ≠ none then
        let th := F.point (.hash (.opening a.th false ts r.msg))
        let c : Sessions.Phase G := { Ev.opened F.i c0 ts r.msg with
          wait := some fun x l => shut (after1 c0.transcript.task F.i p ts (muAt F.X p r.msg) x l), log := [({ echo := c0.transcript.task.parties }, {})] }
        some (.clear {} (tagsAt F th (faceAt c) (.sent {})), { a with
          memory := { a.memory with phases := update (update a.memory.phases 0 (some { c0 with result := some (some (less p ts)) })) (k + 1) (some c) }
          phase := update a.phase k (th, th) })
      else none := by
  obtain ⟨bt, eb⟩ := Option.isSome_iff_exists.1 h.begun
  obtain ⟨hd, S', msg, aux⟩ := r
  cases ea
  rw [Proc.take, if_neg (not_not.2 h.live)]
  by_cases ar : F.i ∈ a.t.signers → (⟨hd, S', msg, .attempts ts⟩ : Request (types G V)) ∈ armed
  swap
  · exact (congrArg F.runs (if_neg fun u => ar u.2)).trans (if_neg fun u => ar u.1).symm
  obtain ⟨κ, ei⟩ := inner_eq F a 0 (F.point (.hash (.opening a.th false ts msg))) (F.point (.hash (.opening a.th false ts msg))) (k + 1) (.inl (.sign ⟨hd, S', msg, .attempts ts⟩))
  refine (congrArg F.runs (if_pos ⟨is_ready h, ar⟩)).trans ?_
  show F.runs (want (.hash (.opening a.th false ts msg)) >>= _) = _
  rw [runs_bind, runs_bind]
  erw [ei]
  have st : Sessions.step F.D.level F.i F.store.1 0 a.memory (k + 1) (.inl (.sign ⟨hd, S', msg, .attempts ts⟩)) =
      Sessions.sign bt.transcript.task F.D.level F.i F.store.1 a.memory (k + 1) c0 ⟨hd, S', msg, .attempts ts⟩ ts := by
    simp only [Sessions.step, eb, h.load, Option.elim]
  rw [st]
  have es := eval_sign (o := F.X.ora) (κ := κ) (τ := fun _ _ => 0) (ok := okAt F (F.point (.hash (.opening a.th false ts msg))) (faceOf a.memory (k + 1))) (t := bt.transcript.task) (i := F.i)
    (l := F.store.1) (m := a.memory) (level := F.D.level) (k := k + 1) (r := ⟨hd, S', msg, .attempts ts⟩) (ts := ts) (h.task.1.trans e) h.ended.2
  by_cases u : a.memory.phases (k + 1) = none ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, p.image n ≠ none
  · have ev : Hop.eval F.X.ora (Sessions.asked (G := G) (.ask (.spend p.key p.A msg) fun mu => .send { echo := c0.transcript.task.parties } fun r l =>
        shut (after1 c0.transcript.task F.i p ts mu r l))) = .send { echo := c0.transcript.task.parties } fun r l =>
        shut (after1 c0.transcript.task F.i p ts (muAt F.X p msg) r l) := by
      show Hop.eval _ (digest MoulinHelped.hash _ _ >>= _) = _
      rw [Hop.eval_bind, digest_eq]; rfl
    rw [if_pos ⟨u.1, er.1, er.2.trans (by rw [h.task.1, after_signers]), u.2⟩, signing_eq, ev] at es
    refine Eq.trans ?_ (if_pos ⟨ar, u⟩).symm
    simp only [es, face_up]; rfl
  · rw [if_neg fun v => u ⟨v.1, v.2.2.2⟩] at es
    refine Eq.trans ?_ (if_neg fun v => u v.2).symm
    simp only [es]; rfl
theorem sign_runs (g : F.Good) (h : Held F b a H0 c0 p) (hs : ∀ k, Slot F B H0 c0.own p a k (phases k)) (hy : y.length < 2 ^ 60) (hq : d.procs q = some s)
    (st : Sits s a) (e : s.stands = .ready b phases) (kind : part y 3 ≠ [1]) :
    F.Agrees BatchAt (ReadyAt F B) d q a (.sign k y) (feeds F.N F.X F.i F.store d q s (.sign k y)) (F.takes d.armed a (.sign k y)) := by
  obtain ⟨cc, ecc, hcc⟩ := Refine.Helped.Short.wraps.among h.code
  obtain ⟨pub, Gd, rdi, -, back⟩ := Refine.Helped.Short.wraps _ _ _ _ h.code
  have rd := rdi.batch
  obtain ⟨S, K, T, et⟩ := rd.task
  have ea : a.t.afterCommit = .batch S p.key ⟨K, 0, 0, T⟩ := h.task.2.symm.trans et
  have here : ReadyAt F B b phases a := .inl ⟨H0, c0, p, h, hs⟩
  have nf : a.live → ¬ a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 (.sign k y))) .nothing := fun _ => by simp [sign_stands]
  set ts := (part y 1).tail.map (·.val) with ets
  set msg := part y 2 with em
  set rq : Request (types G V) := ⟨holding G V F.N.level (F.store.1.map (·.2.1)) p.key, a.t.signers, msg, .attempts ts⟩
  have dec {u} (v : Admits H0 p y msg 2 u) : decodeParts y = some [H0.l.sid, counted u, msg, [2]] := v.decode hy
  have same {u} (v : Admits H0 p y msg 2 u) : u = ts := by rw [ets, Refine.Helped.part, dec v]; exact (counted_back u (v.asked rd).low).symm
  have lm : msg.length < 2 ^ 60 := part_lt hy 2
  have no (u : ¬ (phases k = none ∧ (F.i ∈ a.t.signers → rq ∈ d.armed) ∧ msg.take 1 ≠ [255] ∧ Admits H0 p y msg 2 ts)) : F.takes d.armed a (.sign k y) = none := by
    rw [Fixed.takes]
    simp only [Proc.reads, ea]
    show F.runs (a.take _ _ _ _ (match decodeParts y, Task.batch S p.key ⟨K, 0, 0, T⟩ with | some [rid, count, msg, [kind]], .batch _ key _ => _ | _, _ => _)) = _
    have pass : F.runs (a.take F.i F.D F.store.1 d.armed .pass) = none := by rw [Proc.take]; split <;> rfl
    split
    swap
    · exact pass
    rename_i rid count m' kd _ _ _ e1 e2
    cases e2
    have m1 : m' = msg := by rw [em, Refine.Helped.part, e1]; rfl
    have t1 : count.tail.map (·.val) = ts := by rw [ets, Refine.Helped.part, e1]; rfl
    subst m1
    split
    swap
    · exact pass
    rename_i v
    rw [if_neg fun z => kind (by rw [Refine.Helped.part, e1, z]; rfl)]
    split
    swap
    · exact pass
    rename_i two
    subst two
    rw [t1] at v ⊢
    refine (takes_sign h ea d.armed rq rfl ⟨rfl, rfl⟩).trans (if_neg fun w => u ⟨(slot_none (hs k)).2 w.2.1, w.1, v.2.2, ?_, w.2.2.1, w.2.2.2.2⟩)
    rw [h.rid, ← v.1, ← v.2.1]; exact (Byte.decode_sound _ _ e1).symm
  unfold feeds
  simp only [e, st.1, ea, if_neg kind]
  split
  swap
  · rename_i u; rw [no fun v => u ⟨v.1, v.2.1⟩]; exact agrees_refused st hq e here nf
  rename_i u
  have role : decide (F.i ∈ a.t.signers) = cc := Bool.eq_iff_iff.2 (by rw [hcc, h.party.2, h.task.2, after_signers]; simp)
  have sgn := signing_spec (X := F.X) rdi (slice y) (slice msg) (by rw [← bytes_length, slice_eq' g hy]; exact hy) (by rw [← bytes_length, slice_eq' g lm]; exact lm)
  obtain ⟨⟨res, b'⟩, er, sp⟩ := spec_imp_exists (by_role (X := F.X) (slice y) (slice msg) (decide (F.i ∈ a.t.signers)) cc ecc rdi.batch.toLoaded.party (fun _ => sgn) fun z => absurd role z)
  simp only [decide_eq_true_eq] at er
  rw [slice_eq' g hy, slice_eq' g lm] at sp
  rw [after_ok' er]
  have refuse (v : (res, b') = (.Err .Task, b)) (w : ¬ (msg.take 1 ≠ [255] ∧ Admits H0 p y msg 2 ts)) : F.Agrees BatchAt (ReadyAt F B) d q a (.sign k y)
      (some ((.nothing, none), { d with procs := update d.procs q (some { s with stands := .ready b phases }) })) (F.takes d.armed a (.sign k y)) := by
    rw [no fun z => w z.2.2]; exact agrees_stays st here nf
  split at sp <;> rename_i first
  · have := refuse sp fun w => w.1 first
    cases sp; simpa only [st.1] using this
  by_cases ad : Admits H0 p y msg 2 ts
  swap
  · have sp := sp.2 fun u v => ad (same v ▸ v)
    have := refuse sp fun w => ad w.2
    cases sp; simpa only [st.1] using this
  obtain ⟨sg, v, rfl, ev, rd', sm, sa⟩ := sp.1 ts ad
  have ask := ad.asked rd
  have tk : F.takes d.armed a (.sign k y) = F.runs (a.take F.i F.D F.store.1 d.armed (.sign k rq)) := by
    have rs : F.runs (a.reads F.i F.D F.store.1 (.sign k y)) = .sign k rq := by
      simp only [Proc.reads, ea, dec ad, counted_back ts ask.low]
      exact (if_pos ⟨h.rid, trivial, first⟩).trans ((if_neg (by decide)).trans (if_pos trivial))
    rw [Fixed.takes, rs]
  rw [tk, (takes_sign h ea d.armed rq rfl ⟨rfl, rfl⟩).trans (if_pos ⟨u.2, (slot_none (hs k)).1 u.1, ask.ne, ask.le, ad.2.2⟩)]
  dsimp only
  set th := F.point (.hash (.opening a.th false ts msg)) with eth
  have ct : c0.transcript.task = H0.l.task := h.task.1.trans h.task.2.symm
  set c : Sessions.Phase G := { Ev.opened F.i c0 ts msg with
    wait := some fun x l => shut (after1 c0.transcript.task F.i p ts (muAt F.X p msg) x l), log := [({ echo := c0.transcript.task.parties }, {})] }
  have sn : Since c ts [] := ⟨ask.ne, nofun, msg, _, rfl⟩
  have fs : (firstSent F.X H0 p.maskedKey ts msg).l.fields = [.echo "sign" H0.l.task.partyList H0.l.task.partyList] := sa.phase.fields ask
  obtain ⟨-, lk⟩ := sn.link (m := { echo := c0.transcript.task.parties }) (b := {}) rfl
  have bs : Beside F c (firstSent F.X H0 p.maskedKey ts msg) th { echo := c0.transcript.task.parties } :=
    ⟨⟨rfl, h.party.2⟩, ct, rfl, congrArg Task.parties ct.symm, rfl, rfl, fun j => (lk j).1.trans (by rw [fs, ← ct]; rfl), fun j => (lk j).2,
      by rw [eth, Fixed.point_opening (by omega) (by have := ask.le; omega) fun τ z => by have := ask.low τ z; omega, ← h.th]; rfl,
      fun j hj => h.keys j (by rw [← after_parties, ← h.task.2]; exact hj), fun j hj => home_of g h hj, ⟨S, _, K, T, et⟩, h.party.2 ▸ rd.toLoaded.old,
      rd.ch.group.sound, Nat.zero_le _⟩
  have sh : Shape (firstSent F.X H0 p.maskedKey ts msg) 0 := .quiet rfl fs rfl rfl rfl rfl
  rw [← st.1]
  refine agrees (fd := .sign k y) (w := .octets (bytes v.val)) (w' := .clear {} (tagsAt F th (faceAt c) (.sent {}))) h st (by rw [st.1]; exact ⟨rfl, rfl, rfl⟩)
    (by rw [Feed.slot, face_up]; exact congrArg Word.octets (ev.trans (clear_eq bs sh rfl).symm)) ?_
  rw [st.1]
  refine ready_put (h.spend (back _ ts rd' sm) c _ _ _ (by rw [sign_stands, h.live]; rfl)) hs rfl ⟨rfl, rfl, rfl⟩
    (fun j w => ⟨(update_of_ne (show j + 1 ≠ k + 1 by omega) (some c) (update a.memory.phases 0 _)).trans (update_of_ne (Nat.succ_ne_zero j) _ a.memory.phases), update_of_ne w .., rfl⟩)
    ⟨p, c, ⟨rfl, rfl, rfl⟩, update_self .., ?_, pub, ts, _, 0, _, _, _, { echo := c0.transcript.task.parties }, [], sa, rfl, by rw [← ct, h.party.2], sn, rfl, ?_, sh, rfl⟩
  · have := hs k; rw [u.1] at this; exact this.2
  · show Beside F _ _ (update a.phase k (th, th) k).2 _
    rw [update_self]; exact bs
/-- A reply to no phase, or to one that has ended, is refused. -/
theorem idle_runs (h : Held F b a H0 c0 p) (hs : ∀ k, Slot F B H0 c0.own p a k (phases k)) (hq : d.procs q = some s) (st : Sits s a) (e : s.stands = .ready b phases)
    (u : (phases k).join = none) :
    F.Agrees BatchAt (ReadyAt F B) d q a (.online k y) (feeds F.N F.X F.i F.store d q s (.online k y)) (F.takes d.armed a (.online k y)) := by
  have rd : F.runs (a.reads F.i F.D F.store.1 (.online k y)) = .pass := by
    have hk := hs k
    rcases v : phases k with _ | _ | _ <;> rw [v] at hk u
    · simp only [Proc.reads, hk.1]; rfl
    · obtain ⟨c, e1, e2⟩ := hk
      simp only [Proc.reads, e1]
      show (match c.wait, c.log.head? with | some _, some (_, m) => _ | _, _ => _) = _
      split
      · have := e2.resolve_left (by simp [*])
        split_ifs at this ⊢ with z z' z'
        · rfl
        · exact (z' this).elim
        · rfl
        · exact (z' (of_decide_eq_true this)).elim
      · rfl
    · cases u
  rw [takes_pass _ rd]
  simp only [feeds, e, u]
  exact agrees_refused st hq e (.inl ⟨H0, c0, p, h, hs⟩) fun _ => by rw [rd]; simp [Proc.falls]
/-- An erased batch refuses each call, as the process that has dropped it. -/
theorem erased_runs (g : F.Good) (lv : a.live = false) (h : Erased G b) (hq : d.procs q = some s) (st : Sits s a) (e : s.stands = .ready b phases) (fd : Feed)
    (hy : Short (G := G) (V := V) (.inr (.feed q fd))) :
    F.Agrees BatchAt (ReadyAt F B) d q a fd (feeds F.N F.X F.i F.store d q s fd) (F.takes d.armed a fd) := by
  have tk : F.takes d.armed a fd = none := by rw [Fixed.takes]; unfold Proc.take; rw [if_pos (by simp [lv])]; rfl
  have here (ph) : ReadyAt F B b ph a := .inr ⟨lv, h⟩
  have nf : a.live → ¬ a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 fd)) .nothing := fun z => by simp [lv] at z
  have no := agrees_refused (BatchAt := BatchAt) st hq e (here _) nf
  have stay (ph) := agrees_stays (BatchAt := BatchAt) (d := d) (q := q) st (here ph) nf
  obtain ⟨e1, e2, e3, e4⟩ := erased_spec (X := F.X) h
  rw [tk]
  cases fd with
  | sign k y =>
    have l1 : (slice y).val.length < 2 ^ 60 := by rw [← bytes_length, slice_eq' g hy]; exact hy
    have l2 : (slice (part y 2)).val.length < 2 ^ 60 := by rw [← bytes_length, slice_eq' g (part_lt hy 2)]; exact part_lt hy 2
    simp only [feeds, e]
    split
    swap
    · exact no
    split
    swap
    · exact no
    split
    · obtain ⟨_, er, rfl⟩ := spec_imp_exists (e2 _ _ l1 l2)
      rw [after_ok' er]; exact stay _
    · obtain ⟨_, er, rfl⟩ := spec_imp_exists (e1 _ _ (decide (F.i ∈ s.t.signers)) l1 l2)
      simp only [decide_eq_true_eq] at er
      rw [after_ok' er]; exact stay _
  | online k y =>
    simp only [feeds, e]
    split
    · obtain ⟨⟨_, _, _⟩, er, rfl, rfl, -⟩ := spec_imp_exists (e3 ‹_› (slice y))
      rw [after_ok' er]; exact stay _
    · obtain ⟨⟨_, _, _⟩, er, rfl, rfl, -⟩ := spec_imp_exists (e4 ‹_› (slice y))
      rw [after_ok' er]; exact stay _
    · exact no
  | _ => simp only [feeds, e]; exact no
end Online
theorem onlinePart_of (four : ∀ (G : Setup) (V : Type) (F : Fixed G V), F.Good → ∃ B, Online.Briefly F B) : OnlinePart := fun G V F g => by
  obtain ⟨B, hB⟩ := four G V F g
  refine ⟨Online.ReadyAt F B, fun b a H c p h e => .inl ⟨H, c, p, Online.held_of h, fun k => ⟨e k, h.quick k⟩⟩, fun BatchAt d q s b phases a y hy hq e ⟨s1, s2, s3, hr⟩ => ?_⟩
  rw [e] at hr
  have st : Online.Sits s a := ⟨s1, s2, s3⟩
  obtain ⟨H, c, p, h, hs⟩ | ⟨lv, gone⟩ := hr
  swap
  · exact Online.erased_runs g lv gone hq st e y hy
  have pass {y} (u : F.runs (a.reads F.i F.D F.store.1 y) = .pass) (v : feeds F.N F.X F.i F.store d q s y = some ((.nothing, none), d)) :
      F.Agrees BatchAt (Online.ReadyAt F B) d q a y (feeds F.N F.X F.i F.store d q s y) (F.takes d.armed a y) := by
    rw [Online.takes_pass _ u, v]; exact Online.agrees_refused st hq e (.inl ⟨H, c, p, h, hs⟩) fun _ => by rw [u]; simp [Proc.falls]
  have r := Online.is_ready h
  cases y with
  | reply y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | handed y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | stop => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | sign k y =>
    by_cases kind : part y 3 = [1]
    exacts [hB.opens _ _ _ _ _ _ _ _ _ _ _ _ h hs hy hq st e kind, Online.sign_runs g h hs hy hq st e kind]
  | online k y =>
    rcases u : phases k with _ | _ | sg | sg
    exacts [Online.idle_runs h hs hq st e (by rw [u]; rfl), Online.idle_runs h hs hq st e (by rw [u]; rfl), Online.long_runs g h hs hy st e u,
      hB.turns _ _ _ _ _ _ _ _ _ _ _ _ _ h hs hy hq st e u]
end Refine.MoulinHelpedSealed
