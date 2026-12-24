import Refine.SeedEngineFirm.Proof.Honest.Rows.Kept
import Refine.SeedEngineFirm.Proof.Safe
import Refine.SeedEngineFirm.Proof.Calls
import Refine.SeedEngineFirm.Proof.Party.Send
import Refine.SeedEngineFirm.Proof.Party.Join
import Refine.SeedEngineFirm.Proof.Crew
import Refine.SeedEngine.Proof.Run
import Refine.SeedEngine.Proof.Long.Witness
import Refine.SeedEngineFirm.Proof.Plans
import Refine.SeedEngineFirm.Proof.Vectors
import Refine.SeedEngineFirm.Proof.Slots
import Refine.SeedEngineFirm.Proof.Tally
import Refine.SeedEngineFirm.Proof.Words
import Refine.SeedEngineFirm.Proof.Pads
/-! # Honest runs: the memory is pure, and the code can hold it -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing now_eq)
variable {aes : Cipher} {k : keys.Keys} {x y : Member} {m : Mem}

theorem Pure.gift (L : Live k x) (O : Single x.plan) (h : Pure aes k x x.mem) (le : Within x.mem m)
    (a : ∀ w, (node x.plan w).op ≠ .Given → m.points w = x.mem.points w) (b : ∀ u, (shown x.plan u).given = false → m.publics u = x.mem.publics u) :
    Pure aes k x m := Func.gift L.firm.toFramed O h (Within.le le) (fun w _ => a w) fun u _ => b u
theorem pour_keeps {t u} (a : ∀ a ∈ t.wires.val, (node x.plan a.2.val).op = .Given) (b : ∀ a ∈ t.publics.val, (shown x.plan a.2.val).given) :
    (∀ w, (node x.plan w).op ≠ .Given → (pourInto t u x.mem).points w = x.mem.points w) ∧
      ∀ v, (shown x.plan v).given = false → (pourInto t u x.mem).publics v = x.mem.publics v :=
  ⟨fun _ n => poured_other fun c hc e => n (e ▸ a c hc), fun _ n => poured_other fun c hc e => by simp [← e, b c hc] at n⟩
/-- The memories before the vectors and after the tail of a message. -/
theorem send_func (L : Live k x) (h : Pure aes k x x.mem) {l hd li st} {b : Member}
    (eb : b = { ready x l hd with lists := li, mem.handed := fun p => if p ∈ (ready x l hd).parted then .none else hd p, mem.stars := st })
    (em : m = b.mem ∨ ∃ i, ∃ D : ℕ → Prop, (∀ r, D r → (region x.plan r).«name».1.val = i) ∧ m = drawnOn aes x.plan k x.names[i]! D b.mem) :
    Le x.plan x.mem (ready x l hd).mem ∧ Le x.plan (ready x l hd).mem m ∧ Pure aes k x m := by
  obtain ⟨f, le⟩ := form_func L h
  have fb : Pure aes k x b.mem := f.same (by rw [eb]; rfl) (by rw [eb]; rfl)
  have lb : Le x.plan (ready x l hd).mem b.mem := by rw [eb]; exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨le, ?_⟩
  rcases em with rfl | ⟨i, D, hD, rfl⟩
  · exact ⟨lb, fb⟩
  · exact ((fb.drawnOn L.firm hD).imp_right lb.trans).symm
theorem pure_close (h : Pure aes k x x.mem) : Pure aes k x.close x.close.mem := by
  rcases close_eq x with e | e <;> rw [e] <;> exact h
theorem plan_close : x.close.plan = x.plan := by rcases close_eq x with e | e <;> rw [e]
theorem grow_func (L : Live k x) {P} (F : FirmOk P) (E : Extends P x.plan x.done) (O : Single P) (h : Pure aes k x x.mem) :
    let m := masksOn aes k x.names P x.plan.regions.val.length (roomOf x.plan x.mem)
    (Func aes k x.names P m fun p => (step P p).round.val ≤ x.done) ∧ Le x.plan x.mem m := by
  obtain ⟨a, b⟩ := (h.room L.firm F E O).masks F x.plan.regions.val.length
  exact ⟨a, le_room.trans ⟨fun w hw => b.1 w (hw.trans_le E.earlier.1.length_le), fun w hw => b.2 w (hw.trans_le E.earlier.2.2.1.length_le)⟩⟩
theorem ran_func (h : Ran aes k x) (O : Single x.plan) : Pure aes k x x.mem := by
  induction h with
  | «open» id coins names P x F e =>
    obtain ⟨r, t, p, z, e1, e2, -, -, -, -, -, -, e9, e10, rfl⟩ := open_run e
    have no {p : Prop} {n i} (t : (if i < n then noVecs i else Vec.none).There) : p := absurd (by simp [noVecs]) t
    refine e9 ▸ (Func.masks F (m := (z.room P).mem) ?_ 0).1
    simp only [Online.room, e10]
    refine ⟨fun _ _ _ _ _ => no, fun _ _ _ _ _ _ _ _ => no, fun _ _ _ => no, fun p hp u hu => ⟨no, fun c => ?_⟩, fun _ _ => no⟩
    have := (Safe.round_in (F.steps p hp)).1
    simp only [Member.fresh, e1] at c
    omega
  | grow x P y h F e ih =>
    have L := ran_live h
    obtain ⟨ph, s, E, rfl⟩ := grow_run e
    exact (grow_func L F E O (ih (O.old L.firm E L.views.2 F))).1
  | send x out y h e ih =>
    have L := ran_live h
    obtain ⟨ph, hd, a, b, c, u, vec, rest, e1, e2, e3, q⟩ := send_run L.phase L.prepared e
    obtain ⟨s, l, hand, rfl, -⟩ := prepare_run L.toBase e1
    obtain ⟨-, -, li, st, rfl⟩ := vectors_run e2
    obtain ⟨m, l', t, rfl, em, -⟩ := tail_run (by exact ⟨L.firm, L.run, L.empty, L.me⟩) e3
    rcases q with rfl | rfl
    · exact (send_func L (ih O) rfl em).2.2
    · exact pure_close (send_func L (ih (plan_close ▸ O :)) rfl em).2.2
  | take x reply a h e n ih =>
    have L := ran_live h
    rcases take_run L.toBase L.phase e n with q | ⟨ph, s, -, ok, g, more, t, p, f, l, q, -⟩ <;> rw [q] at O ⊢
    · exact ih O
    exact (after_func L O (L.stage.resolve_left fun c => by simp [s] at c).2.2 (ih O) ok).1
  | settle x y h e ih =>
    unfold Member.settle at e
    split at e <;> cases e
    exact (form_func (ran_live h) (ih O)).1
  | close x _ ih => exact pure_close (ih (plan_close ▸ O :))
  | gift x y h g w ih =>
    have L := ran_live h
    obtain ⟨m, e, -, a, b⟩ := gift_run L.toBase g
    obtain rfl : y.mem = m := congrArg (·.mem) e
    rw [e] at O ⊢
    exact Pure.gift (x := x) L O (ih O) w a b
  | pour x t Q s u y h _ _ e w a b ih =>
    obtain rfl := pour_run e
    exact Pure.gift (x := x) (ran_live h) O (ih O) w (pour_keeps a b).1 (pour_keeps a b).2

/-- Outside calls can keep the laws on AES and on alignment. -/
theorem lawful (aes : Cipher) : ∃ X : seed_engine.Ext, Aes X aes ∧ Aligns X := by
  obtain ⟨Y, h, -⟩ := aes_witness ⟨fun _ => .fail .panic, fun _ _ _ => .fail .panic, fun _ _ _ _ _ => .fail .panic, fun _ => .fail .panic,
    fun _ => .fail .panic, fun _ _ => .fail .panic, fun _ _ => .fail .panic⟩ aes
  exact ⟨{ Y with ext_to_line := fun _ => .ok 0#usize }, ⟨h.1, h.2, h.3⟩, fun _ => (WP.spec_ok _).2 trivial⟩
theorem below : Below := ⟨loads_holds, reads_holds, counts_holds, onFirm_holds, factors, scales, parts, SeedEngineFirm.vectors, padStreams_holds, padUnits_holds,
  wordCalls_holds, births_holds, commitCalls_holds, entryCalls_holds, wholes_holds, crewed_holds, spreads_holds⟩
theorem slice_of (b : Bytes) (h : b.length ≤ Usize.max) : ∃ s : Slice U8, bytes s.val = b :=
  ⟨.from (unbytes b) (by simpa [unbytes] using h), by rw [Slice.from_val, bytes_unbytes]⟩
theorem ran_reached (W : Words64) (K : Either k) (h : Ran aes k x) : Member.Reached aes x := by
  induction h with
  | «open» id coins names P x F e => exact .open k id coins names P x K F e
  | grow x P y _ F e ih => exact (show (x.grow aes k P).2 = y by rw [e]) ▸ .grow x k P ih K F
  | send x out y _ e ih => exact .send x k _ ih K e
  | take x reply a h e n ih =>
    have L := ran_live h
    rcases take_run L.toBase L.phase e n with q | ⟨-, s, len, -⟩
    · exact q ▸ ih
    have hd := (L.stage.resolve_left fun c => by simp [s] at c).2.2
    have := L.firm.repliedTo_lt (r := x.done + 1) (by omega) hd x.me
    have := Plans.appended_lt L.firm (x.done + 1)
    have := (Plans.tails_le L.firm.laid (x.done + 1)).2
    obtain ⟨s, rfl⟩ := slice_of reply (by rw [len, repliedFirm, umax W]; rw [cap_eq] at *; omega)
    exact .take x k s a ih K e
  | settle x y _ e ih => exact (show x.settle.2 = y by rw [e]) ▸ .settle x ih
  | close x _ ih => exact .close x ih
  | gift x y _ g _ ih => exact .gift x y ih g
  | pour x t Q s u y _ S A e _ _ _ ih => exact (show (x.pour t x.me u).2 = y by rw [e]) ▸ .pour x t _ Q s u ih S A
theorem ran_stands (W : Words64) (K : Either k) (h : Ran aes k x) : ∃ s, Stands x.plan s x.mem := by
  obtain ⟨X, A, L⟩ := lawful aes
  obtain ⟨r, R⟩ := Safe.reached_acts (startsFirm below) growsFirm (takesFirm others below) (sendsFirm others below) (endsFirm below) opening
    W X A L (ran_reached W K h)
  exact ⟨_, R.store⟩
theorem nodup_at {α β : Type} [Inhabited α] {l : List α} {f : α → Option β} (h : (l.filterMap f).Nodup) {p q} (hp : p < l.length) (hq : q < l.length) {o}
    (a : f l[p]! = some o) (b : f l[q]! = some o) : p = q := by
  rw [List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem] at h
  rw [bang hp] at a
  rw [bang hq] at b
  rcases lt_trichotomy p q with c | c | c
  exacts [absurd rfl (h p q hp hq c _ a _ b), c, absurd rfl (h q p hq hp c _ b _ a)]
theorem flat_at {α β : Type} [Inhabited α] {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup) {p q} (hp : p < l.length) (hq : q < l.length) {o}
    (a : o ∈ f l[p]!) (b : o ∈ f l[q]!) : p = q := by
  have := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  rw [bang hp] at a
  rw [bang hq] at b
  rcases lt_trichotomy p q with c | c | c
  exacts [(this p q hp hq c a b).elim, c, (this q p hq hp c b a).elim]
theorem single_of (F : FirmOk x.plan) (O : Once x) : Single x.plan := by
  refine ⟨fun p hp q hq o a b => nodup_at O.kept hp hq a b, fun p hp q hq o a b => ((F.fresh p hp o a).2 q hq b).symm,
    fun p hp u hu => (F.fresh p hp u hu).1, fun ⟨c, i⟩ ⟨c', i'⟩ r r' p a b => ?_⟩
  have t {c i} (r : IsRing x.plan (c, i)) : i < (tallies x.plan)[c]!.tests.val.length := by simpa [ringsOf] using r.2
  obtain rfl : c = c' := flat_at O.checks r.1 r'.1 (List.mem_flatMap.2 ⟨_, bang_mem (t r), a⟩) (List.mem_flatMap.2 ⟨_, bang_mem (t r'), b⟩)
  rw [flat_at ((List.nodup_flatMap.1 O.checks).1 _ (bang_mem r.1)) (t r) (t r') a b]

end Refine.SeedEngineFirm.Honest.Rows
