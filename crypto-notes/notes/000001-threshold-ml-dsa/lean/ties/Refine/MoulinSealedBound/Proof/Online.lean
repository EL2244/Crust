import Refine.MoulinSealedBound.Proof.OnlineRound
/-! # Requests, and the claim on online phases -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Moulin.Sign
open Refine.Moulin (mem_olds hashed)
open MoulinMajority.Sealed.Core (answers sendP tookLate eval_reply eval_after eval_sign)
open Aeneas.Std.WP
namespace Online
variable {F : Fixed G V} {b : sign.Batch} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
  {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option sign.Signing)} {y : Bytes}
theorem slot_none (h : Slot F H0 c0.own p a k (phases k)) : phases k = none ↔ a.memory.phases (k + 1) = none := by
  rcases u : phases k with _ | _ | sg <;> rw [u] at h
  · exact iff_of_true rfl h
  · obtain ⟨c, e, -⟩ := h; simp [e]
  · obtain ⟨_, _, _, _, _, _, _, _, c, _, _, -, -, e, -⟩ := h; simp [e]
theorem home_of (g : F.Good) (h : F.Loaded b a H0 c0 p) {j} (hj : j ∈ H0.l.task.parties) : F.In j := by
  obtain ⟨ok, bt, hi, sh⟩ := h.ok
  rw [h.task.2, after_parties] at hj
  rcases e : a.t with _ | ⟨S, key, K⟩ | _ <;> rw [e] at ok bt hi sh hj
  · cases bt
  · have : key.committee = F.N.home := by
      simp only [Sessions.share, State.share, if_pos hi, Option.isSome_map] at sh
      obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 sh
      have u := List.find?_some ex
      exact (of_decide_eq_true u).2 ▸ g.home x (List.mem_of_find?_eq_some ex)
    rw [Fixed.In, ← this]
    refine ok.1 (?_ : j ∈ S)
    rcases K with ⟨K, _ | n, w⟩
    · exact hj
    · exact (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  · cases bt
/-- The process on a request. -/
theorem takes_sign (h : F.Loaded b a H0 c0 p) {S key K} (e : a.t.afterCommit = .batch S key K) (armed) (r : Request (types G V)) {ts} (ea : r.aux = .attempts ts)
    (er : r.share = holding G V F.N.level (F.store.1.map (·.2.1)) key ∧ r.signers = S) :
    F.runs (a.take F.i F.D F.store.1 armed (.sign k r)) =
      if r ∈ armed ∧ a.memory.phases (k + 1) = none ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, p.image n ≠ none then
        let th := F.point (.hash (.opening a.th ts r.msg))
        let c : Sessions.Phase G := { MoulinMajority.Sealed.Core.opened F.i c0 ts r.msg with
          wait := some fun x l => shut (after1 c0.transcript.task F.i p ts (muAt F.X p r.msg) x l), log := [({ echo := c0.transcript.task.parties }, {})] }
        some (.clear {} (tagsAt F th (faceAt c) (.sent {})), { a with
          memory := { a.memory with phases := update (update a.memory.phases 0 (some { c0 with result := some (some (less p ts)) })) (k + 1) (some c) }
          phase := update a.phase k (th, th) })
      else none := by
  obtain ⟨bt, eb⟩ := Option.isSome_iff_exists.1 h.begun
  obtain ⟨hd, S', msg, aux⟩ := r
  cases ea
  rw [Proc.take, if_neg (not_not.2 h.live)]
  by_cases ar : (⟨hd, S', msg, .attempts ts⟩ : Request (types G V)) ∈ armed
  swap
  · exact (congrArg F.runs (if_neg fun u => ar u.2)).trans (if_neg fun u => ar u.1).symm
  obtain ⟨κ, ei⟩ := inner_eq F a 0 (F.point (.hash (.opening a.th ts msg))) (F.point (.hash (.opening a.th ts msg))) (k + 1) (.inl (.sign ⟨hd, S', msg, .attempts ts⟩))
  refine (congrArg F.runs (if_pos ⟨is_ready h, ar⟩)).trans ?_
  show F.runs (want (.hash (.opening a.th ts msg)) >>= _) = _
  rw [runs_bind, runs_bind]
  erw [ei]
  have st : Sessions.step F.D.level F.i F.store.1 0 a.memory (k + 1) (.inl (.sign ⟨hd, S', msg, .attempts ts⟩)) =
      Sessions.sign bt.transcript.task F.D.level F.i F.store.1 a.memory (k + 1) c0 ⟨hd, S', msg, .attempts ts⟩ ts := by
    simp only [Sessions.step, eb, h.load, Option.elim]
  rw [st]
  have es := eval_sign (o := F.X.ora) (κ := κ) (τ := fun _ _ => 0) (ok := okAt F (F.point (.hash (.opening a.th ts msg))) (faceOf a.memory (k + 1))) (t := bt.transcript.task) (i := F.i)
    (l := F.store.1) (m := a.memory) (level := F.D.level) (k := k + 1) (r := ⟨hd, S', msg, .attempts ts⟩) (ts := ts) (h.task.1.trans e) h.ended.2
  by_cases u : a.memory.phases (k + 1) = none ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, p.image n ≠ none
  · have ev : Hop.eval F.X.ora (Sessions.asked (G := G) (.ask (.spend p.key p.A msg) fun mu => .send { echo := c0.transcript.task.parties } fun r l =>
        shut (after1 c0.transcript.task F.i p ts mu r l))) = .send { echo := c0.transcript.task.parties } fun r l =>
        shut (after1 c0.transcript.task F.i p ts (muAt F.X p msg) r l) := by
      show Hop.eval _ (digest MoulinMajority.hash _ _ >>= _) = _
      rw [Hop.eval_bind, digest_eq]; rfl
    rw [if_pos ⟨u.1, er.1, er.2, u.2⟩, signing_eq, ev] at es
    refine Eq.trans ?_ (if_pos ⟨ar, u⟩).symm
    simp only [es, face_up]; rfl
  · rw [if_neg fun v => u ⟨v.1, v.2.2.2⟩] at es
    refine Eq.trans ?_ (if_neg fun v => u v.2).symm
    simp only [es]; rfl
theorem sign_runs (g : F.Good) (h : F.Loaded b a H0 c0 p) (hs : ∀ k, Slot F H0 c0.own p a k (phases k)) (hy : y.length < 2 ^ 60) (hq : d.procs q = some s)
    (st : s.t = a.t ∧ s.rid = (if a.depth = 0 then none else some a.rid) ∧ s.age = a.age) (e : s.stands = .ready b phases) :
    F.Agrees BatchAt (ReadyAt F) d q a (.sign k y) (feeds F.N F.X F.store d q s (.sign k y)) (F.takes d.armed a (.sign k y)) := by
  obtain ⟨pub, rd⟩ := h.code
  obtain ⟨S, K, et⟩ := rd.task
  have ea : a.t.afterCommit = .batch S p.key ⟨K, 0, 0⟩ := h.task.2.symm.trans et
  set ts := (part y 1).tail.map (·.val) with ets
  set msg := part y 2 with em
  set rq : Request (types G V) := ⟨holding G V F.N.level (F.store.1.map (·.2.1)) p.key, S, msg, .attempts ts⟩
  have dec {u} (v : Admits H0 p y msg u) : decodeParts y = some [H0.l.sid, counted u, msg] := by
    have := Refine.Moulin.Code.decodeParts_encode (p := [H0.l.sid, counted u, msg]) (v.1 ▸ by omega)
    rwa [← v.1] at this
  have same {u} (v : Admits H0 p y msg u) : u = ts := by rw [ets, Refine.Moulin.part, dec v]; exact (counted_back u (v.asked rd).low).symm
  have lm : msg.length < 2 ^ 60 := by
    rw [em, Refine.Moulin.part]
    rcases v : decodeParts y with _ | l
    · simp
    · rcases w : l[2]? with _ | z
      · simp [List.getD_eq_getElem?_getD, w]
      · have := Byte.length_lt_of_mem (List.mem_of_getElem? w)
        rw [Byte.decode_sound _ _ v] at this
        simpa [List.getD_eq_getElem?_getD, w] using this.trans_lt hy
  have no (u : ¬ (phases k = none ∧ rq ∈ d.armed ∧ msg.take 1 ≠ [255] ∧ Admits H0 p y msg ts)) : F.takes d.armed a (.sign k y) = none := by
    rw [Fixed.takes]
    simp only [Proc.reads, ea]
    show F.runs (a.take _ _ _ _ (match decodeParts y, Task.batch S p.key ⟨K, 0, 0⟩ with | some [rid, count, msg], .batch S key _ => _ | _, _ => _)) = _
    have pass : F.runs (a.take F.i F.D F.store.1 d.armed .pass) = none := by rw [Proc.take]; split <;> rfl
    split
    swap
    · exact pass
    rename_i rid count m' _ _ _ e1 e2
    cases e2
    have m1 : m' = msg := by rw [em, Refine.Moulin.part, e1]; rfl
    have t1 : count.tail.map (·.val) = ts := by rw [ets, Refine.Moulin.part, e1]; rfl
    subst m1
    split
    swap
    · exact pass
    rename_i v
    rw [t1] at v ⊢
    refine (takes_sign h ea d.armed rq rfl ⟨rfl, rfl⟩).trans (if_neg fun w => u ⟨(slot_none (hs k)).2 w.2.1, w.1, v.2.2, ?_, w.2.2.1, w.2.2.2.2⟩)
    rw [h.rid, ← v.1, ← v.2.1]; exact (Byte.decode_sound _ _ e1).symm
  unfold feeds
  simp only [e, show s.t.afterCommit = _ from st.1 ▸ ea]
  split
  swap
  · rename_i u; rw [no fun v => u ⟨v.1, v.2.1⟩]; rfl
  rename_i u
  obtain ⟨⟨res, b'⟩, er, sp⟩ := spec_imp_exists (sign_spec (X := F.X) rd (slice y) (slice msg) (by rw [← bytes_length, slice_eq' g hy]; exact hy)
    (by rw [← bytes_length, slice_eq' g lm]; exact lm))
  rw [slice_eq' g hy, slice_eq' g lm] at sp
  rw [after_ok' er]
  have refuse (v : (res, b') = (.Err .Task, b)) (w : ¬ (msg.take 1 ≠ [255] ∧ Admits H0 p y msg ts)) : F.Agrees BatchAt (ReadyAt F) d q a (.sign k y)
      (some ((.nothing, none), { d with procs := update d.procs q (some ⟨s.t, s.rid, s.age, .ready b phases⟩) })) (F.takes d.armed a (.sign k y)) := by
    rw [no fun z => w z.2.2, ← e, ← hq, update_eq_self]; rfl
  split at sp <;> rename_i first
  · have := refuse sp fun w => w.1 first
    cases sp; exact this
  by_cases ad : Admits H0 p y msg ts
  swap
  · have sp := sp.2 fun u v => ad (same v ▸ v)
    have := refuse sp fun w => ad w.2
    cases sp; exact this
  obtain ⟨sg, v, rfl, ev, rd', sa⟩ := sp.1 ts ad
  have ask := ad.asked rd
  have tk : F.takes d.armed a (.sign k y) = F.runs (a.take F.i F.D F.store.1 d.armed (.sign k rq)) := by
    have rs : F.runs (a.reads F.i F.D F.store.1 (.sign k y)) = .sign k rq := by
      simp only [Proc.reads, ea, dec ad, counted_back ts ask.low]
      exact if_pos ⟨h.rid, trivial, first⟩
    rw [Fixed.takes, rs]
  rw [tk, (takes_sign h ea d.armed rq rfl ⟨rfl, rfl⟩).trans (if_pos ⟨u.2, (slot_none (hs k)).1 u.1, ask.ne, ask.le, ad.2.2⟩)]
  dsimp only
  set th := F.point (.hash (.opening a.th ts msg)) with eth
  have ct : c0.transcript.task = H0.l.task := h.task.1.trans h.task.2.symm
  set c : Sessions.Phase G := { MoulinMajority.Sealed.Core.opened F.i c0 ts msg with
    wait := some fun x l => shut (after1 c0.transcript.task F.i p ts (muAt F.X p msg) x l), log := [({ echo := c0.transcript.task.parties }, {})] }
  have sn : Since c ts [] := ⟨ask.ne, nofun, msg, _, rfl⟩
  have fs : (firstSent F.X H0 ts msg).l.fields = [.echo "sign" H0.l.task.partyList H0.l.task.partyList] := sa.phase.fields ask
  obtain ⟨-, lk⟩ := sn.link (m := { echo := c0.transcript.task.parties }) (b := {}) rfl
  have bs : Beside F c (firstSent F.X H0 ts msg) th { echo := c0.transcript.task.parties } :=
    ⟨⟨rfl, h.party.2⟩, ct, rfl, congrArg Task.parties ct.symm, rfl, rfl, fun j => (lk j).1.trans (by rw [fs, ← ct]; rfl), fun j => (lk j).2,
      by rw [eth, Fixed.point_opening (by omega) (by have := ask.le; omega) fun τ z => by have := ask.low τ z; omega, ← h.th]; rfl,
      fun j hj => h.keys j (by rw [← after_parties, ← h.task.2]; exact hj), fun j hj => home_of g h hj, ⟨S, _, K, et⟩, h.party.2 ▸ rd.toLoaded.old,
      rd.ch.group.sound, Nat.zero_le _⟩
  have sh : Shape (firstSent F.X H0 ts msg) 0 := .quiet rfl fs rfl rfl rfl rfl
  refine agrees (fd := .sign k y) (w := .octets (bytes v.val)) (w' := .clear {} (tagsAt F th (faceAt c) (.sent {}))) (m := update (update a.memory.phases 0 (some { c0 with result := some (some (less p ts)) })) (k + 1) (some c)) h st
    (by rw [Feed.slot, face_up]; exact congrArg Word.octets (ev.trans (clear_eq bs sh rfl).symm))
    ⟨H0, { c0 with result := some (some (less p ts)) }, less p ts, ⟨⟨pub, rd'⟩, h.live, h.begun, (update_of_ne (Nat.succ_ne_zero k).symm (some c) (update a.memory.phases 0 _)).trans (update_self ..), h.batch, h.ok,
      h.party, h.task, ⟨h.ended.1, rfl⟩, h.quiet, h.rid, h.th, h.keys, h.mine⟩, fun j => ?_⟩
  by_cases e : j = k
  · subst e
    rw [update_self]
    exact ⟨pub, p, ts, _, 0, _, _, _, c, _, [], sa, ⟨rfl, rfl, rfl⟩, update_self .., rfl, by rw [← ct, h.party.2], sn, rfl, by simp only [update_self]; exact bs, sh, rfl⟩
  · rw [update_of_ne e]
    exact (hs j).keep ((update_of_ne (show j + 1 ≠ k + 1 by omega) (some c) (update a.memory.phases 0 _)).trans (update_of_ne (Nat.succ_ne_zero j) _ a.memory.phases)) (update_of_ne e ..) ⟨rfl, rfl, rfl⟩
end Online
theorem onlinePart : OnlinePart := fun G V F g => by
  refine ⟨Online.ReadyAt F, fun b a H c p h e => ⟨H, c, p, h, e⟩, fun BatchAt d q s b phases a y hy hq e ⟨s1, s2, s3, hr⟩ => ?_⟩
  rw [e] at hr
  obtain ⟨H, c, p, h, hs⟩ := hr
  have pass {y} (u : F.runs (a.reads F.i F.D F.store.1 y) = .pass) (v : feeds F.N F.X F.store d q s y = some ((.nothing, none), d)) :
      F.Agrees BatchAt (Online.ReadyAt F) d q a y (feeds F.N F.X F.store d q s y) (F.takes d.armed a y) := by rw [Online.takes_pass _ u, v]; rfl
  have r := Online.is_ready h
  cases y with
  | reply y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | handed y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | stop => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [feeds, e])
  | sign k y => exact Online.sign_runs g h hs hy hq ⟨s1, s2, s3⟩ e
  | online k y => exact Online.online_runs g h hs hy ⟨s1, s2, s3⟩ e
end Refine.MoulinSealedBound
