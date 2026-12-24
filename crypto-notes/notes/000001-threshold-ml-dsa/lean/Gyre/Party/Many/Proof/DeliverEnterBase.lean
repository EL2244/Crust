import Gyre.Party.Many.Proof.DeliverLaws
import Gyre.Party.Bridge.Proof.DeliverRunA
/-! # Tools for a member that enters a node: the typed node and the node of the code -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x x' : Member} {wl : Wallet p} {t' : TProc p κ K}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)}
theorem Base.congr (b : Base gt gp z.public c sl x t)
    (hx : x'.me = x.me ∧ x'.task = x.task ∧ x'.s1 = x.s1 ∧ x'.hello = x.hello ∧ x'.spareSeed = x.spareSeed := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (ht : t'.party = t.party ∧ t'.duty = t.duty ∧ t'.slot = t.slot ∧ t'.s1 = t.s1 ∧ t'.nonce = t.nonce ∧ t'.spare = t.spare := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (ha : ∀ d ∈ x'.approved, ∃ e ∈ t'.approved, d = digestBytes e) : Base gt gp z.public c sl x' t' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hx; obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ha⟩ <;> simp only [Records.Typed.Proc.com, a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₃, b₄, b₅, b₆]
  exacts [b.me, b.who, b.next, b.task, b.name, b.key, b.share, b.hello]
theorem Dealt.congr (h : Dealt gt x wl t B) (hx : x'.batch = x.batch ∧ x'.task = x.task ∧ x'.seed = x.seed := by exact ⟨rfl, rfl, rfl⟩)
    (ht : t'.party = t.party ∧ t'.duty = t.duty ∧ t'.batch = t.batch ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.own = t.own := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) : Dealt gt x' wl t' B := by
  obtain ⟨a₁, a₂, a₃⟩ := hx; obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Records.Typed.Proc.com, b₆, b₄, b₁, b₂]; exact h.own⟩ <;>
    simp only [Records.Typed.Proc.com, a₁, a₂, a₃, b₁, b₂, b₃, b₄, b₅]
  exacts [h.batch, h.sid, h.listed, h.spare, h.objections, h.size, h.keys]
theorem Sits.congr {σ} (h : Sits z σ sl t) (a : t'.party = t.party) (b : t'.duty = t.duty) : Sits z σ sl t' := by
  unfold Sits Slotted Placing Records.Typed.Proc.com; rw [a, b]; exact h
/-- The task is a resharing on both sides, or on neither. -/
theorem Base.moves (b : Base gt gp z.public c sl x t) : x.task.kind = .reshare ↔ ∃ a n, t.duty.job = .reshare a n := by
  rcases b.job with ⟨k, e⟩ | ⟨k, _, -, e⟩ | ⟨k, _, -, e⟩ <;> simp [k, e]
theorem opens_marks (V : Records.Typed.Seen p) (W : View p) : opens (t.plan su H E B V) W = (marks (code su H E t B V) W).2.2 := by
  rw [typed_opens, code, relay_marks]
theorem place_marks {rest V} (hb : t.batch = some B) (hs : t.seen = some ⟨D, rest, V⟩) :
    ∃ k, Records.Typed.place su H E t = (k, (marks (code su H E t B ⟨D, rest, V⟩) rest).2.1) ∧
      relay (laid t.duty) k = (marks (code su H E t B ⟨D, rest, V⟩) rest).1 := by
  simp only [Records.Typed.place, hb, hs, code, relay_marks]; exact ⟨_, (marks_run _ _).symm, rfl⟩
variable (H E t) in
/-- The typed process stands at the node that the code lays out as `k`. -/
def Placed (k : Plan Fq) (l : Bool) : Prop := ∃ k', Records.Typed.place su H E t = (k', l) ∧ relay (laid t.duty) k' = k
theorem Placed.echo {k l} (h : Placed H E t (.echo k) l) : ∃ k', Records.Typed.place su H E t = (.echo k', l) := by
  obtain ⟨k', a, b⟩ := h; cases k' <;> cases b; exact ⟨_, a⟩
theorem Placed.ask {k l} (h : Placed H E t (.ask k) l) : ∃ k', Records.Typed.place su H E t = (.ask k', l) := by
  obtain ⟨k', a, b⟩ := h; cases k' <;> cases b; exact ⟨_, a⟩
theorem Placed.sum {a k l} (h : Placed H E t (.sum a k) l) : ∃ k', Records.Typed.place su H E t = (.sum a k', l) := by
  obtain ⟨k', a, b⟩ := h; cases k' <;> cases b; exact ⟨_, a⟩
theorem Placed.show {a note k l} (h : Placed H E t (.show a note k) l) :
    ∃ k', Records.Typed.place su H E t = (.show a note k', l) ∧ ∀ sid V o, storing gt t sid V (k' o) = storing gt t sid V (k o) := by
  obtain ⟨k', a, b⟩ := h; cases k' <;> cases b
  next k => exact ⟨_, a, fun _ _ o => by dsimp only; cases k o <;> rfl⟩
/-- The translator finds the form of the node from public data. -/
theorem skeleton_spec (b : Base gt gp z.public c sl x t) (h : Dealt gt x wl t B)
    (hy : y.task = x.task ∧ y.batch = x.batch ∧ y.com = t.com ∧ y.next = t.duty.next.com) (hD : u.D = numbers t.com D)
    (live : u.halted = false) {V} (hs : t.seen = some ⟨D, u.events, V⟩) :
    (skeleton H E y u).1.map (fun _ => PUnit.unit) = (Records.Typed.place su H E t).1.map (fun _ => PUnit.unit) ∧
      (skeleton H E y u).2 = (Records.Typed.place su H E t).2 := by
  have e : skeleton H E y u = (Reshare.program su H E (t.duty.rows B.M * (#D - t.com.f)) (0 : Vec 5 Fq) 0 t.duty.kind).run u.events := by
    simp only [skeleton, live, Bool.false_eq_true, if_false, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hD, h.size.1, h.size.2.1, Nat.add_sub_cancel,
      Records.Typed.numbers_length, Task.suite, b.task.2.1, ← b.task.2.2.1, Records.Typed.Duty.kind, sharingKey]
    rcases b.job with ⟨-, e⟩ | ⟨-, s, hs, e⟩ | ⟨-, s, hs, e⟩ <;> simp only [e]
    · rfl
    all_goals
      obtain ⟨k₁, k₂, -⟩ := b.key s hs
      rw [← k₁, ← k₂, Option.mem_def.1 hs]; rfl
  have m : (Reshare.program su H E (t.duty.rows B.M * (#D - t.com.f)) (0 : Vec 5 Fq) 0 t.duty.kind).map (fun _ => PUnit.unit) =
      (t.plan su H E B ⟨D, u.events, V⟩).map fun _ => PUnit.unit :=
    (Reshare.program_map H E (forget Fq) Bridge.su_good _ 0 0 _).symm.trans
      (Reshare.program_map H E (forget Fq) Bridge.su_good _ t.s1 (Reshare.tape t.com D t.points) _)
  have := (Plan.run_map _ _ u.events).symm.trans ((congrArg (·.run u.events) m).trans (Plan.run_map _ _ u.events))
  simp only [e, Records.Typed.place, h.batch, hs]
  exact Prod.mk.inj this
theorem neat_at (b : Base gt gp z.public c sl x t) (V : Records.Typed.Seen p) (rest : View p) :
    let y := marks (code su H E t B V) rest
    (y.1.front.1 ≠ 4 → y.1.front.2.1.length ≤ 2 ^ 24) ∧ y.2.2 ≤ 3 ∧
      (∀ e : Event p, (advance y e).1.front.1 = 7 → (∃ o, e = .shown o) ∧ (y.1.pre e).front.1 = 7 ∧ y.2.1 = true) ∧
      (y.1.front.1 = 4 → y.2.1 = true) ∧ (∀ W : View p, (∀ e ∈ W, ∃ γ, e = .coin γ) →
        (marks (code su H E t B V) (rest ++ W)).1.front.1 = 1 → W.length < 60) ∧ (y.1.front.1 = 3 → x.task.kind ≠ .reshare) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := neat H E (t.duty.rows B.M * (#V.D - t.com.f)) t.s1 (Reshare.tape t.com V.D t.points) t.duty.kind rest fun a k n e => by
    rcases b.job with ⟨-, j⟩ | ⟨s, _, -, j⟩ | ⟨-, _, -, j⟩ <;> simp only [Records.Typed.Duty.kind, j] at e <;> cases e
    have := b.sign s; omega
  simp only [code, relay_marks, relay_front, advance, relay_pre, relay_arrive]
  refine ⟨fun q => ?_, n₂, n₃, n₄, n₅, fun q k => ?_⟩
  · rw [relay_front' q]; exact n₁ fun e => absurd e q
  · obtain ⟨a, _, j⟩ := b.moves.1 k
    simp only [Records.Typed.Proc.plan, Records.Typed.Duty.kind, j] at q
    rcases marks_reshare su H E _ t.s1 _ _ t.duty.next.com rest with e | e | e | ⟨_, e⟩ <;> rw [e] at q <;> cases q
theorem Gives.noteKept (k b) (hb : b.length + 1 < 2 ^ 64) : Gives gt gp z H E sign (noteKept κ K wd k b) w ((seen κ gt gp).digest k b)
    { w with d := { w.d with
      kept := (byte k :: b, (seen κ gt gp).digest k b) :: w.d.kept
      twin := w.d.twin || decide (∃ e ∈ w.d.kept, e.2 = (seen κ gt gp).digest k b ∧ e.1 ≠ byte k :: b) } } := by
  refine (dig k b).bind ((modify _).bind ?_)
  dsimp only
  rw [if_pos (by simpa using hb)]
  exact pure _
end Gyre.Party.Many
