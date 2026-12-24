import Refine.MoulinHelpedSealed.Proof.OnlineNext
import Refine.MoulinHelpedSealed.Proof.Loads
/-! # A ready batch and its phases: the relation -/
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
variable (F : Fixed G V)
/-- The batch b is ready, and the process a holds its points, its attempts and its hashes in the load c. -/
structure Held (b : moulin_helped.deposit.Ready) (a : Proc G) (H : Here G) (c : Sessions.Phase G) (p : ReadyBatch) : Prop where
  (code : Refine.Helped.Short.Ready b H c.own p) (live : a.live = true) (begun : a.memory.batch.isSome) (load : a.memory.phases 0 = some c)
  (batch : ∀ x ∈ a.memory.batch, x.transcript.task = a.t) (ok : Admits F.i F.store.1 a.t)
  (party : c.party = F.i ∧ H.l.party = F.i) (task : c.transcript.task = a.t.afterCommit ∧ H.l.task = a.t.afterCommit)
  (ended : c.wait = none ∧ c.result = some (some p)) (quiet : ∀ r ∈ c.transcript.past, r.request.1 = [])
  (rid : H.l.sid = List.ofFn a.rid) (th : H.l.digest = List.ofFn a.th)
  (keys : ∀ j ∈ a.t.holders, j ≠ F.i → H.keys j = List.ofFn (F.store.2.1 j)) (mine : H.keys F.i = [])
/-- How a phase of four rounds is read: the batch, the run, its context and its last message before the pad. -/
abbrev Brief (G : Setup) := Here G → OutputShares → ReadyBatch → Sessions.Phase G → Dig → Vals → moulin_helped.short.Short → Prop
variable (B : Brief G)
/-- The run c of six rounds stands beside the phase s of the code, on the batch that ended in H0. -/
def Running (H0 : Here G) (keep : OutputShares) (p0 : ReadyBatch) (c : Sessions.Phase G) (v : Dig) (s : sign.Signing) : Prop :=
  ∃ pub ts mu r wt H kf m X, SignAt F.X .live pub H0 keep p0 ts mu r wt s H kf ∧
    c.own = keep ∧ c.wait = some (fun r l => shut (kf r l)) ∧ Since c ts X ∧ X.length = r ∧ Beside F c H v m ∧ Shape H r ∧ H.echo = H.l.task.parties
/-- Two pools of one batch. -/
def Kin (p p0 : ReadyBatch) : Prop := p.key = p0.key ∧ p.A = p0.A ∧ p.maskedKey = p0.maskedKey
def Slot (H0 : Here G) (keep : OutputShares) (p : ReadyBatch) (a : Proc G) (k : ℕ) : Option (Option Going) → Prop
  | none => a.memory.phases (k + 1) = none ∧ a.quick k = none
  | some none => ∃ c, a.memory.phases (k + 1) = some c ∧
      (c.wait = none ∨ if (a.quick k).isSome then (faceAt c).step matches .release _ else (faceAt c).echo = ∅)
  | some (some (.long s)) => ∃ p0 c, Kin p p0 ∧ a.memory.phases (k + 1) = some c ∧ a.quick k = none ∧ Running F H0 keep p0 c (a.phase k).2 s
  | some (some (.short s)) => ∃ p0 c m, Kin p p0 ∧ a.memory.phases (k + 1) = some c ∧ a.quick k = some m ∧ B H0 keep p0 c (a.phase k).2 m s
/-- The batch is ready with its phases, or a failed step has erased it. -/
def ReadyAt (b : moulin_helped.deposit.Ready) (phases : ℕ → Option (Option Going)) (a : Proc G) : Prop :=
  (∃ H c p, Held F b a H c p ∧ ∀ k, Slot F B H c.own p a k (phases k)) ∨ a.live = false ∧ Erased G b
variable {F B} {b : moulin_helped.deposit.Ready} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
theorem held_of (h : F.Loaded b a H0 c0 p) : Held F b a H0 c0 p :=
  ⟨h.code, h.live, h.begun, h.load, h.batch, h.ok, h.party, h.task, h.ended, h.quiet, h.rid, h.th, h.keys, h.mine⟩
theorem after_ok' {β γ : Type} {r : Result β} {x : β} (h : r = .ok x) (f : β → Option γ) : after r f = f x := by
  have e : ∃ x, r = .ok x := ⟨x, h⟩
  rw [after, dif_pos e, Result.ok_injective (e.choose_spec.symm.trans h)]
theorem slice_eq' (g : F.Good) {y : Bytes} (h : y.length < 2 ^ 60) : bytes (slice y).val = y :=
  bytes_slice' (by rw [Usize.max, Usize.numBits, UScalarTy.numBits, g.suits.wide]; omega)
theorem after_parties (t : MoulinHelped.Task G) : t.afterCommit.parties = t.holders := by
  rcases t with _ | ⟨S, key, K, _ | k', w, T⟩ | _ <;> rfl
theorem after_signers (t : MoulinHelped.Task G) : t.afterCommit.signers = t.signers := by
  rcases t with _ | ⟨S, key, K, _ | k', w, T⟩ | _
  any_goals rfl
  ext j
  simp only [Task.afterCommit, Task.signers, Task.holders, Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
  refine ⟨fun u => ⟨u.1.elim (·.1) fun v => ?_, u.2⟩, fun u => ⟨.inl u, u.2⟩⟩
  exact (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take v))).1
theorem is_ready (h : Held F b a H0 c0 p) : ready a.memory = true := by simp [ready, h.load, h.ended.2]
theorem pool_eq (h : Held F b a H0 c0 p) : pool a.memory = some (c0, p) := by simp [pool, h.load, h.ended.2]
theorem depth_ne (h : Held F b a H0 c0 p) : a.depth ≠ 0 := by simp [Proc.depth, h.begun]
theorem takes_pass (armed) {y} (e : F.runs (a.reads F.i F.D F.store.1 y) = .pass) : F.takes armed a y = none := by
  rw [Fixed.takes, e, Proc.take]; split <;> rfl
theorem home_of (g : F.Good) (h : Held F b a H0 c0 p) {j} (hj : j ∈ H0.l.task.parties) : F.In j := by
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
    rcases K with ⟨K, _ | n, w, T⟩
    · exact hj
    · exact (Finset.mem_union.1 hj).elim (fun u => (Finset.mem_filter.1 u).1) fun v =>
        (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 v)))).1
  · cases bt
/-- The other slots stay as they are. -/
theorem Slot.keep {keep p'} {a' : Proc G} {j x} (h : Slot F B H0 keep p a j x) (e : a'.memory.phases (j + 1) = a.memory.phases (j + 1)) (e' : a'.phase j = a.phase j)
    (e'' : a'.quick j = a.quick j) (u : Kin p' p) : Slot F B H0 keep p' a' j x := by
  have kin {p0} (v : Kin p p0) : Kin p' p0 := ⟨u.1.trans v.1, u.2.1.trans v.2.1, u.2.2.trans v.2.2⟩
  rcases x with _ | _ | s | s
  · exact ⟨e.trans h.1, e''.trans h.2⟩
  · obtain ⟨c, u, v⟩ := h; exact ⟨c, e.trans u, e'' ▸ v⟩
  · obtain ⟨p0, c, a1, a2, a3, a4⟩ := h; exact ⟨p0, c, kin a1, e.trans a2, e''.trans a3, e' ▸ a4⟩
  · obtain ⟨p0, c, m, a1, a2, a3, a4⟩ := h; exact ⟨p0, c, m, kin a1, e.trans a2, e''.trans a3, e' ▸ a4⟩
theorem slot_none {phases : ℕ → Option (Option Going)} (h : Slot F B H0 c0.own p a k (phases k)) : phases k = none ↔ a.memory.phases (k + 1) = none := by
  rcases u : phases k with _ | _ | sg | sg <;> rw [u] at h
  · exact iff_of_true rfl h.1
  · obtain ⟨c, e, -⟩ := h; simp [e]
  · obtain ⟨_, _, -, e, -⟩ := h; simp [e]
  · obtain ⟨_, _, _, -, e, -⟩ := h; simp [e]
/-- A step of phase k leaves the load as it is. -/
theorem Held.put (h : Held F b a H0 c0 p) (c : Sessions.Phase G) (v qk n) {lv} (hl : lv = true) : Held F b { a with
    memory := { a.memory with phases := update a.memory.phases (k + 1) (some c) }, phase := v, quick := qk, age := n, live := lv } H0 c0 p :=
  ⟨h.code, hl, h.begun, (update_of_ne (Nat.succ_ne_zero k).symm (some c) a.memory.phases).trans h.load, h.batch, h.ok, h.party, h.task, h.ended, h.quiet, h.rid, h.th, h.keys, h.mine⟩
/-- The opening of phase k takes attempts from the load. -/
theorem Held.spend (h : Held F b a H0 c0 p) {b' ts} (hb : Refine.Helped.Short.Ready b' H0 c0.own (less p ts)) (c : Sessions.Phase G) (v qk n) {lv} (hl : lv = true) :
    Held F b' { a with
      memory := { a.memory with phases := update (update a.memory.phases 0 (some { c0 with result := some (some (less p ts)) })) (k + 1) (some c) }
      phase := v, quick := qk, age := n, live := lv } H0 { c0 with result := some (some (less p ts)) } (less p ts) :=
  ⟨hb, hl, h.begun, (update_of_ne (Nat.succ_ne_zero k).symm (some c) (update a.memory.phases 0 _)).trans (update_self ..), h.batch, h.ok,
    h.party, h.task, ⟨h.ended.1, rfl⟩, h.quiet, h.rid, h.th, h.keys, h.mine⟩
/-- After a step of phase k its slot holds x. -/
theorem ready_put {phases b' c' p'} {a' : Proc G} (h : Held F b' a' H0 c' p') (hs : ∀ k, Slot F B H0 c0.own p a k (phases k)) (eo : c'.own = c0.own) (u : Kin p' p)
    (e : ∀ j ≠ k, a'.memory.phases (j + 1) = a.memory.phases (j + 1) ∧ a'.phase j = a.phase j ∧ a'.quick j = a.quick j) {x}
    (hx : Slot F B H0 c0.own p' a' k x) : ReadyAt F B b' (update phases k x) a' := by
  refine .inl ⟨H0, c', p', h, fun j => ?_⟩
  rw [eo]
  by_cases w : j = k
  · subst w; rw [update_self]; exact hx
  · rw [update_of_ne w]; exact (hs j).keep (e j w).1 (e j w).2.1 (e j w).2.2 u
theorem heard_names {e : Abort} {l : Refine.Helped.Line} (g : F.Good) {j} (hj : F.In j) (h : Refine.Helped.Names e .blame { l with left := some (some (le 1 (G.point j))) }) :
    heard F.N e = .complaint j := by
  obtain ⟨i, rfl, u⟩ := h
  have p := (g.suits.laid.ok.1 j).2
  have : i.val = G.point j := by
    have := congrArg Fin.val (List.cons.inj (Option.some.inj (Option.some.inj u))).1
    change G.point j / 256 ^ 0 % 256 = i.val at this
    omega
  have e : (G.members F.N.home).filter (G.point · = i.val) = {j} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, this]
    exact ⟨fun u => (g.suits.laid.ok.2 _).1.injOn u.1 hj u.2, fun u => by rw [u]; exact ⟨hj, rfl⟩⟩
  rw [heard, e, Finset.min_singleton]; rfl
variable {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option Going)} {y : Bytes}
/-- The seat names the process. -/
abbrev Sits (s : Seat G) (a : Proc G) : Prop := s.t = a.t ∧ s.rid = (if a.depth = 0 then none else some a.rid) ∧ s.age = a.age
/-- The answer of the code to a step on a ready batch. -/
theorem agrees (h : Held F b a H0 c0 p) (st : Sits s a) {fd : Feed} {w w' b' phases'} {a' : Proc G} (e : a'.t = a.t ∧ a'.rid = a.rid ∧ a'.depth = a.depth)
    (ew : w = printed F.i F.D (faceOf a'.memory fd.slot) w')
    (hr : ReadyAt F B b' phases' { a' with age := a.age + 1, live := a'.live && !a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 fd)) w' }) :
    F.Agrees BatchAt (ReadyAt F B) d q a fd (some ((w, s.rid.map (s.t, ·, s.age)),
      { d with procs := update d.procs q (some ⟨s.t, s.rid, if s.rid.isSome then s.age + 1 else 0, .ready b' phases'⟩) })) (some (w', a')) := by
  have n := depth_ne h
  refine ⟨⟨s.t, s.rid, if s.rid.isSome then s.age + 1 else 0, .ready b' phases'⟩, ?_, ?_⟩
  · rw [ew, e.2.2, if_neg n, st.2.1, if_neg n, st.1, st.2.2, e.1, e.2.1]; rfl
  · rw [e.2.2, if_neg n]
    refine ⟨st.1.trans e.1.symm, ?_, ?_, hr⟩
    · show _ = if a'.depth = 0 then none else some a'.rid
      rw [e.2.2, e.2.1]; exact st.2.1
    · rw [st.2.1, if_neg n, st.2.2]; rfl
/-- A refusal on both sides, where the code may hand back its state. -/
theorem agrees_stays (st : Sits s a) {fd : Feed} {b' phases'} (hr : ReadyAt F B b' phases' a)
    (nf : a.live → ¬ a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 fd)) .nothing) :
    F.Agrees BatchAt (ReadyAt F B) d q a fd (some ((.nothing, none), { d with procs := update d.procs q (some { s with stands := .ready b' phases' }) })) none :=
  ⟨_, rfl, ⟨st.1, st.2.1, st.2.2, hr⟩, nf⟩
theorem agrees_refused (st : Sits s a) (hq : d.procs q = some s) (e : s.stands = .ready b phases) {fd : Feed} (hr : ReadyAt F B b phases a)
    (nf : a.live → ¬ a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 fd)) .nothing) :
    F.Agrees BatchAt (ReadyAt F B) d q a fd (some ((.nothing, none), d)) none := by
  have := agrees_stays (BatchAt := BatchAt) (d := d) (q := q) st hr nf
  rwa [← e, ← hq, update_eq_self] at this
/-- A request never fails a phase. -/
theorem sign_stands (w) : a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 (.sign k y))) w = false := by
  simp only [Proc.reads]
  show a.falls _ _ (match decodeParts y, a.t.afterCommit with | some [rid, count, msg, [kind]], .batch _ key _ => _ | _, _ => _) w = false
  split
  · split_ifs <;> rfl
  · rfl
theorem face_at {m : Memory G} {c} (e : m.phases k = some c) : faceOf m k = faceAt c := by rw [faceOf, e]
theorem face_up (bt) (ph : ℕ → Option (Sessions.Phase G)) (k c) : faceOf ⟨bt, update ph k (some c)⟩ k = faceAt c := face_at (update_self ..)
/-- The parts of a request are short. -/
theorem part_lt (hy : y.length < 2 ^ 60) (n : ℕ) : (part y n).length < 2 ^ 60 := by
  rw [Refine.Helped.part]
  rcases v : decodeParts y with _ | l
  · simp
  · rcases w : l[n]? with _ | z
    · simp [List.getD_eq_getElem?_getD, w]
    · have := Byte.length_lt_of_mem (List.mem_of_getElem? w)
      rw [Byte.decode_sound _ _ v] at this
      simpa [List.getD_eq_getElem?_getD, w] using this.trans_lt hy
/-- What four rounds owe: the request of kind 1, and a reply in a phase of this kind. -/
structure Briefly (F : Fixed G V) (B : Brief G) : Prop where
  opens : ∀ BatchAt (d : Bench G V) q s b phases a H0 c0 p k y, Held F b a H0 c0 p → (∀ k, Slot F B H0 c0.own p a k (phases k)) → y.length < 2 ^ 60 →
    d.procs q = some s → Sits s a → s.stands = .ready b phases → part y 3 = [1] →
    F.Agrees BatchAt (ReadyAt F B) d q a (.sign k y) (feeds F.N F.X F.i F.store d q s (.sign k y)) (F.takes d.armed a (.sign k y))
  turns : ∀ BatchAt (d : Bench G V) q s b phases a H0 c0 p k y sg, Held F b a H0 c0 p → (∀ k, Slot F B H0 c0.own p a k (phases k)) → y.length < 2 ^ 60 →
    d.procs q = some s → Sits s a → s.stands = .ready b phases → phases k = some (some (.short sg)) →
    F.Agrees BatchAt (ReadyAt F B) d q a (.online k y) (feeds F.N F.X F.i F.store d q s (.online k y)) (F.takes d.armed a (.online k y))
end Online
end Refine.MoulinHelpedSealed
