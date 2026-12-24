import Refine.MoulinHelpedSealed.Proof.BatchDefs
import Refine.MoulinHelpedSealed.Proof.Loads
/-! # The wrapper: where a process stands, and the calls that end a batch -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Aeneas.Std.WP
open Refine.HelpedLayer (Among Seated Waits Tested Wrapped Cuts onChannel digest closedBytes Leaves Octets)
variable {G : Setup} {V α : Type}

theorem after_ok {β γ : Type} {r : Result β} {x : β} (h : r = .ok x) (f : β → Option γ) : after r f = f x := by
  have e : ∃ x, r = .ok x := ⟨x, h⟩
  rw [after, dif_pos e, Result.ok_injective (e.choose_spec.symm.trans h)]
theorem slice_bytes {y : Bytes} (h : y.length < 2 ^ 60) (hw : System.Platform.numBits = 64) : bytes (slice y).val = y :=
  bytes_slice' (by rw [HelpedLayer.wide_max hw]; omega)
theorem holders_in (t : MoulinHelped.Task G) : t.holders ⊆ t.parties := Task.holders_subset t
theorem taggers_sub (t : MoulinHelped.Task G) (d) : taggers t d ⊆ t.parties := by unfold taggers; split; exacts [holders_in t, subset_rfl]
theorem holders_plain {t : MoulinHelped.Task G} (h : t.slots = 0) : t.holders = t.parties := by
  rcases t with _ | ⟨S, key, ⟨K, _ | k, w, T⟩⟩ | _ <;> first | rfl | cases h
namespace Fixed
variable {F : Fixed G V} {key : KeyInfo} {v : Vals} {a : Proc G} {H : Here G} {pl : Place G} {s : sealed.party.Prepare prepare.Either}
  {BatchAt : sealed.party.Prepare prepare.Either → Proc G → Prop} {ReadyAt : moulin_helped.deposit.Ready → (ℕ → Option (Option Going)) → Proc G → Prop}
theorem Beside.members (h : F.Beside key v a H pl) : ∀ j ∈ a.t.parties, F.In j := fun j m => by
  obtain ⟨S, K, e⟩ := h.task
  have := h.ok.1.1 m
  rwa [show a.t.committee = F.N.home by rw [e]; exact h.home] at this
theorem Beside.member (h : F.Beside key v a H pl) : F.In F.i := h.members _ h.ok.2.2.1
/-- The count of replies, by place. -/
def depthAt (t : MoulinHelped.Task G) (H : Here G) : Place G → ℕ
  | .first _ => 0 | .early _ | .locked _ => H.l.n | .spread .. => 17 + if t.slots = 0 then 0 else 1 | .listed .. => 18 + if t.slots = 0 then 0 else 1
/-- What the tests on an input read of the process. -/
theorem Beside.stands (h : F.Beside key v a H pl) : a.depth = depthAt a.t H pl ∧ ready a.memory = false ∧ (∀ k, a.memory.phases (k + 1) = none) ∧
    (a.depth = 0 ∨ a.waits = true) ∧ (a.depth ≠ 0 → a.waits = true ∧ F.Begun a H) ∧
    ((a.depth = 0 ∨ (a.memory.phases 0).isSome ∨ commits a.memory) ↔ ¬ ∃ k, pl = .early k) := by
  have p := h.placed
  cases pl with
  | first z =>
    obtain ⟨b, ph, -⟩ := p
    have d : a.depth = 0 := by simp [Proc.depth, b]
    exact ⟨d, by simp [ready, ph], fun _ => ph _, .inl d, fun n => (n d).elim, by simp [d]⟩
  | early k =>
    obtain ⟨b, e, w, -⟩ := p
    obtain ⟨-, x, l, lg, -, -, -, st, -⟩ := e.last
    have d : a.depth = H.l.n := by simp [Proc.depth, e.batch, e.count]
    have wt : a.waits = true := by simp [Proc.waits, e.phases, e.batch, w]
    exact ⟨d, by simp [ready, e.phases], fun _ => e.phases _, .inr wt, fun _ => ⟨wt, e.begun⟩,
      by simp [d, e.count, e.phases, commits, e.batch, lg]; exact st⟩
  | locked κ =>
    obtain ⟨b, k, e, w, -⟩ := p
    obtain ⟨-, x, l, lg, -, -, -, st, -⟩ := e.last
    have d : a.depth = H.l.n := by simp [Proc.depth, e.batch, e.count]
    have wt : a.waits = true := by simp [Proc.waits, e.phases, e.batch, w]
    exact ⟨d, by simp [ready, e.phases], fun _ => e.phases _, .inr wt, fun _ => ⟨wt, e.begun⟩,
      by simp [e.phases, commits, e.batch, lg]; exact .inr st⟩
  | spread keep word told =>
    obtain ⟨c, e, w⟩ := p
    obtain ⟨b, eb, -⟩ := e.batch
    have wt : a.waits = true := by simp [Proc.waits, e.load, w]
    exact ⟨by simp only [Proc.depth, eb, Option.isSome_some, if_true]; exact e.count.2.2, by simp [ready, e.load, e.open'], e.phases, .inr wt,
      fun _ => ⟨wt, e.begun⟩, by simp [e.load]⟩
  | listed keep word told =>
    obtain ⟨c, e, w⟩ := p
    obtain ⟨b, eb, -⟩ := e.batch
    have wt : a.waits = true := by simp [Proc.waits, e.load, w]
    exact ⟨by simp only [Proc.depth, eb, Option.isSome_some, if_true]; exact e.count.2.2, by simp [ready, e.load, e.open'], e.phases, .inr wt,
      fun _ => ⟨wt, e.begun⟩, by simp [e.load]⟩
/-- No part of the relation reads the age. -/
theorem Beside.aged (h : F.Beside key v a H pl) (n : ℕ) : F.Beside key v { a with age := n } H pl := by
  refine ⟨h.task, h.ok, h.home, h.share, h.live, h.party, h.keys, h.mine, h.requests, h.quick, ?_⟩
  have bg {H : Here G} (e : F.Begun a H) : F.Begun { a with age := n } H := ⟨e.rid, e.th, e.nonce, e.seeds⟩
  have ea {b c} (e : F.Early a H b c) : F.Early { a with age := n } H b c :=
    ⟨bg e.begun, e.batch, e.phases, e.task, e.transcript, e.count, e.last, e.own, e.replies, e.audited, e.runs⟩
  have ld {c keep m} (e : F.Loading a H c keep m) : F.Loading { a with age := n } H c keep m :=
    ⟨bg e.begun, e.batch, e.load, e.phases, e.task, e.count, e.last, e.own, e.quiet, e.open'⟩
  have p := h.placed
  cases pl with
  | first z => exact p
  | early k => obtain ⟨b, e, r⟩ := p; exact ⟨b, ea e, r⟩
  | locked κ => obtain ⟨b, k, e, r⟩ := p; exact ⟨b, k, ea e, r⟩
  | spread keep word told => obtain ⟨c, e, r⟩ := p; exact ⟨c, ld e, r⟩
  | listed keep word told => obtain ⟨c, e, r⟩ := p; exact ⟨c, ld e, r⟩
theorem Loaded.aged {z c p} (h : F.Loaded z a H c p) (n : ℕ) : F.Loaded z { a with age := n } H c p :=
  ⟨h.code, h.live, h.begun, h.load, h.batch, h.ok, h.party, h.task, h.ended, h.quiet, h.rid, h.th, h.quick, h.keys, h.mine⟩
theorem seats {R R' : HelpedLayer.Reading G} {i keys} {p : prepare.Prepare prepare.Either} {L S} (h : Among R i keys p L S) (e : R'.number = R.number) :
    Among R' i keys p L S :=
  ⟨⟨h.seated.rising, h.seated.few, h.seated.old, h.seated.new, e ▸ h.seated.number, h.seated.me, h.seated.keys⟩, h.batch, h.holders, h.rising, h.plain, h.holds⟩
/-- The seat after a step of the code, as feeds forms it. -/
def seatAfter (d : Bench G V) (p : ℕ) (e : Seat G) (w : Word G) (rid : Option Dig) (st : Stands) : Option (Said G × Bench G V) :=
  some ((w, rid.map (e.t, ·, e.age)), { d with procs := update d.procs p (some ⟨e.t, rid, if rid.isSome then e.age + 1 else 0, st⟩) })
variable {d : Bench G V} {p : ℕ} {e : Seat G} {y : Feed}
/-- A process with no phase has no failed step of a phase. -/
theorem falls_none (h : ∀ k, a.memory.phases (k + 1) = none) (x w) : a.falls F.i F.D x w = false := by cases x <;> simp [Proc.falls, h]
theorem agrees_step {w u rid st b} (np : ∀ k, a.memory.phases (k + 1) = none) (S : e.t = a.t ∧ e.age = a.age) (hw : w = printed F.i F.D (faceOf b.memory y.slot) u) (ht : b.t = a.t)
    (hr : rid = if b.depth = 0 then none else some b.rid)
    (hs : ∀ n, match st with | .batch x => BatchAt x { b with age := n } | .ready z ph => ReadyAt z ph { b with age := n } | .dropped => b.live = false) :
    F.Agrees BatchAt ReadyAt d p a y (seatAfter d p e w rid st) (some (u, b)) := by
  simp only [Agrees, falls_none np, Bool.not_false, Bool.and_true]
  refine ⟨⟨e.t, rid, if rid.isSome then e.age + 1 else 0, st⟩, ?_, S.1.trans ht.symm, hr, ?_, ?_⟩
  · rw [seatAfter, hw, hr, ht, ← S.1, ← S.2]; split <;> rfl
  · rw [hr, ← S.2]; dsimp only; split <;> simp [*]
  · have := hs (if b.depth = 0 then 0 else a.age + 1); cases st <;> exact this
/-- Both sides drop the batch with one word that is no message. -/
theorem agrees_drop {w o} (np : ∀ k, a.memory.phases (k + 1) = none) (S : Seated BatchAt ReadyAt e a) (D : Drops a w o) (hw : w = .nothing ∨ ∃ j, w = .complaint j) :
    F.Agrees BatchAt ReadyAt d p a y (seatAfter d p e w e.rid .dropped) o := by
  obtain ⟨b, rfl, l, t, z, r⟩ := D
  refine agrees_step np ⟨S.1, S.2.2.1⟩ (by rcases hw with rfl | ⟨j, rfl⟩ <;> rfl) t ?_ fun _ => l
  rw [S.2.1]
  by_cases c : a.depth = 0
  · rw [if_pos c, if_pos (z.2 c)]
  · rw [if_neg c, if_neg fun u => c (z.1 u), r c]
theorem drops_self (w : Word G) : Drops a w (some (w, { a with live := false })) := ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
theorem Beside.drop (h : F.Beside key v a H pl) (armed) : F.runs (a.take F.i F.D F.store.1 armed .drop) = some (.nothing, { a with live := false }) := by
  simp only [Proc.take, h.live, not_true_eq_false, if_false, if_pos h.stands.2.2.2.1, runs_drop]
/-- A complaint names the party of the committee with this index. -/
theorem heard_complaint (g : F.Good) {j} (hj : F.In j) {b : U8} (e : b.val = G.point j) : heard F.N (.Complaint b) = .complaint j := by
  have : (G.members F.N.home).filter (G.point · = b.val) = {j} := by
    ext k
    simp only [mem_filter, mem_singleton, e]
    exact ⟨fun ⟨m, q⟩ => (g.suits.laid.ok.2 _).1.injOn m hj q, fun q => by subst q; exact ⟨hj, rfl⟩⟩
  simp only [heard, this, min_singleton]; rfl

/-! ## Requests and replies of phases on a batch that runs -/
theorem batch_sign (h : F.Beside key v a H pl) (armed k y) : F.takes armed a (.sign k y) = none := by
  have r := h.stands.2.1
  unfold takes
  generalize hx : F.runs (a.reads F.i F.D F.store.1 (.sign k y)) = x
  have pl : pool a.memory = none := by
    unfold ready at r; unfold pool; cases e : a.memory.phases 0 with
    | none => rfl
    | some b => rw [e] at r; cases u : b.result.join <;> simp_all
  have : x = .pass ∨ (∃ r, x = .sign k r) ∨ ∃ r, x = .fast k r := by
    rw [← hx]; simp only [Proc.reads, runs_pure]
    split
    · split_ifs; exacts [.inr (.inr ⟨_, rfl⟩), .inr (.inl ⟨_, rfl⟩), .inl rfl, .inl rfl]
    · exact .inl rfl
  rcases this with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simp [Proc.take]
  · simp [Proc.take, r]
  · simp only [Proc.take, Proc.fast, pl]; split_ifs <;> first | rfl | (cases q.aux <;> rfl)
theorem batch_online (h : F.Beside key v a H pl) (armed k y) : F.takes armed a (.online k y) = none := by
  simp [takes, Proc.reads, h.stands.2.2.1, Proc.take]
/-- Both sides refuse, and nothing changes. -/
theorem agrees_none (np : ∀ k, a.memory.phases (k + 1) = none) (ep : d.procs p = some e) (S : Seated BatchAt ReadyAt e a) :
    F.Agrees BatchAt ReadyAt d p a y (some ((.nothing, none), d)) none :=
  ⟨e, by rw [← ep, update_eq_self], S, fun _ => by simp [falls_none np]⟩
end Fixed
end Refine.MoulinHelpedSealed
