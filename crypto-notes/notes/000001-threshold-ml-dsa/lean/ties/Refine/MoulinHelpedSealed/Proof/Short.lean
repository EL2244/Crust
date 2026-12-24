import Refine.MoulinHelpedSealed.Proof.ShortRound
/-! # Four rounds: the request, and the claim -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner gvOf toldOf
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here hashed)
open Refine.Helped.Short (ShortAt sentAs sizeAt placeAs picked Signer)
open Refine.Helped.Sign (chosen gvOf Asked pickAt muAt less Erased)
open Refine.MoulinHelpedSealed.Ev (tookLate)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Online
open Aeneas.Std.WP
variable {F : Fixed G V} {b : moulin_helped.deposit.Ready} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
  {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option Going)} {y : Bytes}
/-- The run in which four rounds open. -/
def briefed (i : Party G) (c : Sessions.Phase G) (ts : List ℕ) (msg : Bytes) : Sessions.Phase G :=
  ⟨i, ⟨c.transcript.task, { request := (ts, msg), fast := true } :: c.transcript.past⟩, c.own, [], none, none⟩
/-- The process on a request for four rounds. -/
theorem takes_fast (h : Held F b a H0 c0 p) (armed) (r : Request (types G V)) {ts} (ea : r.aux = .attempts ts)
    (er : r.share = holding G V F.N.level (F.store.1.map (·.2.1)) p.key ∧ r.signers = a.t.signers) :
    F.runs (a.take F.i F.D F.store.1 armed (.fast k r)) =
      if (F.i ∈ a.t.signers ∧ r ∈ armed) ∧ a.memory.phases (k + 1) = none ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, p.image n ≠ none then
        let th := F.point (.hash (.opening a.th true ts r.msg))
        F.runs (Proc.padded { a with
            memory := { a.memory with phases := update a.memory.phases 0 (some { c0 with result := some (some (less p ts)) }) }, phase := update a.phase k (th, th) }
          F.i k (briefed F.i c0 ts r.msg) th (Helped.Short.first p ts)
          fun x l => mute (Helped.Short.after1 H0.l.task (placeAs .live H0) p ts (muAt F.X p r.msg) x l))
      else none := by
  obtain ⟨hd, S', msg, aux⟩ := r
  cases ea
  have ct : c0.transcript.task = H0.l.task := h.task.1.trans h.task.2.symm
  rw [Proc.take, if_neg (not_not.2 h.live)]
  by_cases ar : F.i ∈ a.t.signers ∧ (⟨hd, S', msg, .attempts ts⟩ : Request (types G V)) ∈ armed
  swap
  · exact (congrArg F.runs (if_neg ar)).trans (if_neg fun u => ar u.1).symm
  refine (congrArg F.runs (if_pos ar)).trans ?_
  simp only [Proc.fast, pool_eq h]
  by_cases u : a.memory.phases (k + 1) = none ∧ ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ n ∈ ts, p.image n ≠ none
  · refine (congrArg F.runs (if_neg (not_not.2 ⟨u.1, er.1, er.2.trans (by rw [ct]; exact signers_eq h), u.2⟩))).trans (Eq.trans ?_ (if_pos ⟨ar, u⟩).symm)
    have ev : Hop.eval F.X.ora (Sessions.asked ((fun _ => none) <$> fastSigning c0.transcript.task F.i p ts msg : PostCommit G (Option ReadyBatch))) =
        .send (Helped.Short.first p ts) fun x l => mute (Helped.Short.after1 H0.l.task (placeAs .live H0) p ts (muAt F.X p msg) x l) := by
      rw [Helped.Short.short_eq, ct, placeAs, if_neg nofun, h.party.2]
      show Hop.eval _ (digest MoulinHelped.hash _ _ >>= _) = _
      rw [Hop.eval_bind, digest_eq]; rfl
    rw [runs_bind, runs_bind, Fixed.runs_asked, ev]; rfl
  · exact (congrArg F.runs (if_pos fun v => u ⟨v.1, v.2.2.2⟩)).trans (if_neg fun v => u v.2).symm
theorem short_opens (g : F.Good) (h : Held F b a H0 c0 p) (hs : ∀ k, Slot F (Quick F) H0 c0.own p a k (phases k)) (hy : y.length < 2 ^ 60) (hq : d.procs q = some s)
    (st : Sits s a) (e : s.stands = .ready b phases) (one : part y 3 = [1]) :
    F.Agrees BatchAt (ReadyAt F (Quick F)) d q a (.sign k y) (feeds F.N F.X F.i F.store d q s (.sign k y)) (F.takes d.armed a (.sign k y)) := by
  obtain ⟨pub, rd, sn⟩ := h.code
  obtain ⟨S, K, T, et⟩ := rd.batch.task
  have ea : a.t.afterCommit = .batch S p.key ⟨K, 0, 0, T⟩ := h.task.2.symm.trans et
  set ts := (part y 1).tail.map (·.val) with ets
  set msg := part y 2 with em
  set rq : Request (types G V) := ⟨holding G V F.N.level (F.store.1.map (·.2.1)) p.key, a.t.signers, msg, .attempts ts⟩
  have same {u} (v : Helped.Sign.Admits H0 p y msg 1 u) : u = ts := by
    rw [ets, Refine.Helped.part, v.decode hy]; exact (Helped.Sign.counted_back u (v.asked rd.batch).low).symm
  have lm : msg.length < 2 ^ 60 := part_lt hy 2
  have here : ReadyAt F (Quick F) b phases a := .inl ⟨H0, c0, p, h, hs⟩
  have nf : a.live → ¬ a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 (.sign k y))) .nothing := fun _ => by rw [sign_stands]; nofun
  have no (u : ¬ (phases k = none ∧ F.i ∈ a.t.signers ∧ rq ∈ d.armed ∧ msg.take 1 ≠ [255] ∧ Helped.Sign.Admits H0 p y msg 1 ts)) : F.takes d.armed a (.sign k y) = none := by
    rw [Fixed.takes]
    simp only [Proc.reads, ea]
    show F.runs (a.take _ _ _ _ (match decodeParts y, Task.batch S p.key ⟨K, 0, 0, T⟩ with | some [rid, count, msg, [kind]], .batch _ key _ => _ | _, _ => _)) = _
    have pass : F.runs (a.take F.i F.D F.store.1 d.armed .pass) = none := by rw [Proc.take]; split <;> rfl
    split
    swap
    · exact pass
    rename_i rid count m' kind _ _ _ e1 e2
    cases e2
    have m1 : m' = msg := by rw [em, Refine.Helped.part, e1]; rfl
    have t1 : count.tail.map (·.val) = ts := by rw [ets, Refine.Helped.part, e1]; rfl
    obtain rfl : kind = 1 := by rw [Refine.Helped.part, e1] at one; exact (List.cons.inj one).1
    subst m1
    split
    swap
    · exact pass
    rename_i v
    rw [t1] at v ⊢
    rw [if_pos rfl]
    refine (takes_fast h d.armed rq rfl ⟨rfl, rfl⟩).trans (if_neg fun w => u ⟨(slot_none (hs k)).2 w.2.1, w.1.1, w.1.2, v.2.2, ?_, w.2.2.1, w.2.2.2.2⟩)
    rw [h.rid, ← v.1, ← v.2.1]; exact (Byte.decode_sound _ _ e1).symm
  unfold feeds
  have ea' : s.t.afterCommit = .batch S p.key ⟨K, 0, 0, T⟩ := by rw [st.1]; exact ea
  have sg' : s.t.signers = a.t.signers := by rw [st.1]
  simp only [e, ea', sg', one, if_true]
  split
  swap
  · rename_i u; rw [no fun v => u ⟨v.1, fun _ => v.2.2.1⟩]; exact agrees_refused st hq e here nf
  rename_i u
  have refuse (w : ¬ (F.i ∈ a.t.signers ∧ msg.take 1 ≠ [255] ∧ Helped.Sign.Admits H0 p y msg 1 ts)) := no fun z => w ⟨z.2.1, z.2.2.2⟩
  have stay := agrees_stays (BatchAt := BatchAt) (d := d) (q := q) st here nf
  have op : moulin_helped.deposit.Ready.sign_short (X := F.X.ext) b (slice y) (slice msg) = moulin_helped.deposit.Ready.opening (X := F.X.ext) b (slice y) (slice msg) := by
    unfold moulin_helped.deposit.Ready.sign_short
    simp only [rd.batch.toLoaded.party, Helped.Sign.req_true, Helped.Sign.try_ok, bind_tc_ok]
  by_cases mem : H0.l.party ∈ H0.l.task.signers
  swap
  · rw [if_neg mem] at sn
    have er : moulin_helped.deposit.Ready.sign_short (X := F.X.ext) b (slice y) (slice msg) = .ok (.Err .Task, b) := by
      rw [op]; unfold moulin_helped.deposit.Ready.opening
      simp only [alloc.vec.Vec.is_empty, bind_tc_ok, sn.1.2.2.2.1, List.isEmpty_nil, not_true_eq_false, decide_false, Helped.Sign.req_false, Helped.Sign.try_err,
        Helped.Sign.try_back]
    rw [after_ok' er, refuse fun z => mem (by rw [h.party.2, ← signers_eq h]; exact z.1)]
    exact stay
  rw [if_pos mem] at sn
  have mi : F.i ∈ a.t.signers := by rw [signers_eq h, ← h.party.2]; exact mem
  obtain ⟨⟨res, b'⟩, er, sp⟩ := spec_imp_exists (Helped.Short.opening_spec (X := F.X) rd sn.1 sn.2 (slice y) (slice msg)
    (by rw [← bytes_length, slice_eq' g hy]; exact hy) (by rw [← bytes_length, slice_eq' g lm]; exact lm))
  rw [slice_eq' g hy, slice_eq' g lm] at sp
  rw [after_ok' (op.trans er)]
  split at sp <;> rename_i first
  · rw [refuse fun w => w.2.1 first]; cases sp; exact stay
  by_cases ad : Helped.Sign.Admits H0 p y msg 1 ts
  swap
  · have sp := sp.2 fun u v => ad (same v ▸ v)
    rw [refuse fun w => ad w.2.2]; cases sp; exact stay
  obtain ⟨sg, v, rfl, ev, rd', sm, sa⟩ := sp.1 ts ad
  have ask := ad.asked rd.batch
  have rs : F.runs (a.reads F.i F.D F.store.1 (.sign k y)) = .fast k rq := by
    simp only [Proc.reads, ea, ad.decode hy, Helped.Sign.counted_back ts ask.low]
    exact (if_pos ⟨h.rid, trivial, first⟩).trans (if_pos trivial)
  have em := (slot_none (hs k)).1 u.1
  rw [Fixed.takes, rs, (takes_fast h d.armed rq rfl ⟨rfl, rfl⟩).trans (if_pos ⟨⟨mi, u.2 mi⟩, em, ask.ne, ask.le, ad.2.2⟩)]
  dsimp only
  rw [runs_padded]
  set th := F.point (.hash (.opening a.th true ts msg)) with eth
  have ct : c0.transcript.task = H0.l.task := h.task.1.trans h.task.2.symm
  have sn0 {c : Sessions.Phase G} (e : c.transcript = (briefed F.i c0 ts msg).transcript) : SinceFast c ts [] := ⟨ask.ne, nofun, msg, _, congrArg (·.past) e⟩
  set H1 := Helped.Sign.opened F.X H0 p.maskedKey ts msg 1
  have hv : List.ofFn th = H1.contextAt F.X (Helped.Short.first (G := G) p ts).step := by
    rw [eth, Fixed.point_opening (by omega) (by have := ask.le; omega) fun τ z => by have := ask.low τ z; omega, ← h.th]; rfl
  obtain ⟨s1, s2, s3⟩ := sent_parts (H := H1) (f := Helped.Short.first p ts) g h mem rfl rfl rfl (additiveShares H0.l.task H0.l.party c0.own) trivial hv
  have own : additiveShares (briefed F.i c0 ts msg).transcript.task F.i (briefed F.i c0 ts msg).own = additiveShares H0.l.task H0.l.party c0.own := by
    rw [h.party.2, ← ct]; rfl
  dsimp only
  rw [own, (sn0 rfl).attempts]
  set c : Sessions.Phase G := { briefed F.i c0 ts msg with
    wait := some fun x l => mute (Helped.Short.after1 H0.l.task (placeAs .live H0) p ts (muAt F.X p msg) x l), log := [(Helped.Short.first p ts, {})] }
  have inS : F.i ∈ H0.l.task.signers.sort (· ≤ ·) := (Finset.mem_sort _).2 (h.party.2 ▸ mem)
  have lf : (linkOf (faceAt c) F.i).fields = [.sum (H0.l.task.signers.sort (· ≤ ·)) (Helped.Short.formOf (sizeAt H0 ts 0 0))] :=
    ((sn0 (c := c) rfl).link rfl _).trans (ct ▸ fast_fields (live := 0) (r := 0) ask.ne sn.1.some (by decide) fun z => absurd rfl z)
  have rb : Helped.Short.Ready b' H0 c0.own (less p ts) := ⟨pub, rd', by
    rw [if_pos mem]; exact ⟨sn.1.same sm rd'.batch.toLoaded rd'.live, fun z => sn.2 (sm.2.2.2.1.1 z)⟩⟩
  refine agrees (fd := .sign k y) h st ⟨rfl, rfl, rfl⟩ ?_ (ready_put (k := k) (h.spend rb c _ _ _ (by rw [sign_stands]; simp [h.live])) hs rfl ⟨rfl, rfl, rfl⟩
    (fun j z => ⟨(update_of_ne (show j + 1 ≠ k + 1 by omega) _ _).trans (update_of_ne (Nat.succ_ne_zero j) _ _), (update_of_ne z _ _).trans (update_of_ne z _ _),
      update_of_ne z _ _⟩)
    ⟨p, c, _, ⟨rfl, rfl, rfl⟩, update_self .., update_self .., mem, pub, ts, _, 0, _, _, _, Helped.Short.first p ts, [], sa, rfl, ct, rfl, rfl, sn0 rfl, rfl,
      by simp only [update_self]; exact s3, s2, rfl, rfl, rfl, nofun⟩)
  rw [Feed.slot, face_up]
  refine congrArg Word.octets (ev.trans ((message_sum sa.fields (by rw [sa.phase.party, h.party.2]; exact inS) (sa.phase.t ▸ sn.1.plain.2.1) _).trans
    (Eq.trans ?_ (clear_sum F lf inS _ (show c0.transcript.task.receivers = ∅ from ct ▸ sn.1.plain.2.1)).symm)))
  rw [s1]
  refine congrArg _ ((shown_false ..).trans (Eq.trans ?_ (leaves_false ..).symm))
  rw [zero_mul]; rfl
/-- Four rounds keep the relation. -/
theorem briefly (g : F.Good) : Briefly F (Quick F) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h hs hy hq st e one => short_opens g h hs hy hq st e one,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hs hy _ st e u => short_turns g h hs hy st e u⟩
end Online
end Refine.MoulinHelpedSealed
