import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTop
/-! # What a step logs of its identifier and of the hash on which it stores -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Gate
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.Core (reply_eq afterInner)
variable {G : Setup} {α β : Type} {W : Wire G} {g : Fix G} {i : Party G} {s : Mid G} {Q : α → Seen G → Prop}

variable (g i) in
/-- The result of p and the log after it. -/
def Past (p : Acts G α) (s : Mid G) (Q : α → Seen G → Prop) : Prop := Q (lefts g i p s).1 (lefts g i p s).2.seen
theorem Past.leaves {p : Acts G α} (h : Leaves (fun a => ∀ l, s.seen ⊆ l → Q a l) p) : Past g i p s Q := leaves_runs h s _ (grown_runs p s).seen
theorem Past.any {p : Acts G β} {f : β → Acts G α} (h : ∀ y s', s.seen ⊆ s'.seen → Past g i (f y) s' Q) : Past g i (p >>= f) s Q := by
  unfold Past; rw [left_then f (x := (lefts g i p s).1) (s' := (lefts g i p s).2) rfl]; exact h _ _ (grown_runs p s).seen
theorem Past.hash {κ x} {f : Dig → Acts G α} (h : ∀ y s', s.seen ⊆ s'.seen → (.inl x, y) ∈ s'.seen → Past g i (f y) s' Q) : Past g i (wish (.old κ (.hash x)) >>= f) s Q := by
  unfold Past; rw [left_then f (left_hash κ x)]; exact h _ _ (List.subset_cons_self ..) (.head _)
theorem Past.bind {p : Acts G β} {f : β → Acts G α} {P : β → Seen G → Prop} (h : Past g i p s P) (h' : ∀ y s', P y s'.seen → Past g i (f y) s' Q) : Past g i (p >>= f) s Q := by
  unfold Past; rw [left_then f (x := (lefts g i p s).1) (s' := (lefts g i p s).2) rfl]; exact h' _ _ h
theorem Past.ite {c : Prop} [Decidable c] {p q : Acts G α} (h : c → Past g i p s Q) (h' : ¬ c → Past g i q s Q) : Past g i (if c then p else q) s Q := by
  split_ifs with u; exacts [h u, h' u]
theorem weaker {Z : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (e : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret x => exact e x h
  | draw q k ih => exact fun y => ih y (h y)
  | ask x k ih => exact fun y => ih y (h y)
/-- The process b follows a: it has a new identifier that the log holds, or the same, and it is new if a was. -/
def Trails (a b : Proc G) (l : Seen G) : Prop := a.live ∧ b.t = a.t ∧ ((∃ n, (.inl (.rid a.t n), b.rid) ∈ l) ∨ b.rid = a.rid ∧ (a.memory = {} → b.memory = {}))
theorem waits_new {a : Proc G} (w : a.waits) (e : a.memory = {}) : False := by unfold Proc.waits at w; rw [e] at w; cases w
theorem batch_trails {a : Proc G} {κ} {D : Form G Unit} {sh armed x} : Past g i (old κ (a.take i D sh armed x)) s fun y l => ∀ z ∈ y, Trails a z.2 l := by
  let P (y : Option (Word G × Proc G)) : Prop := ∀ l, s.seen ⊆ l → ∀ z ∈ y, Trails a z.2 l
  have any {γ} {p : Steps G γ} {f : γ → Steps G (Option (Word G × Proc G))} (h : ∀ y, Leaves P (f y)) : Leaves P (p >>= f) := Rule.leaves_bind (Rule.leaves_true p) fun y _ => h y
  have no : Leaves P (pure none : Steps G (Option (Word G × Proc G))) := fun _ _ => nofun
  have fin {p : Steps G _} (h : Leaves P p) : Past g i (old κ p) s fun y l => ∀ z ∈ y, Trails a z.2 l := .leaves (leaves_old κ h)
  unfold Proc.take
  split
  · exact fin no
  rename_i lv; replace lv : a.live = true := by simpa using lv
  have one {z : Word G × Proc G} (h : z.2.t = a.t ∧ z.2.rid = a.rid) (e : a.memory = {} → z.2.memory = {}) : Leaves P (pure (some z) : Steps G _) :=
    fun _ _ _ m => by cases m; exact ⟨lv, h.1, .inr ⟨h.2, e⟩⟩
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact fin no
    unfold Proc.begin
    rw [old_bind]
    refine .any fun _ s₁ _ => ?_
    split
    · exact .leaves fun _ _ _ m => by cases m; exact ⟨lv, rfl, .inr ⟨rfl, id⟩⟩
    rw [old_bind, old_want]
    refine .hash fun rid s₂ _ m => .leaves (leaves_old κ ?_)
    have any' {γ} {p : Steps G γ} {f : γ → Steps G (Option (Word G × Proc G))} {P} (h : ∀ y, Leaves P (f y)) : Leaves P (p >>= f) := Rule.leaves_bind (Rule.leaves_true p) fun y _ => h y
    exact any' fun _ => any' fun _ => any' fun _ => any' fun _ => any' fun _ => fun _ u _ e => by cases e; exact ⟨lv, rfl, .inl ⟨_, u m⟩⟩
  | reply r handed tags sum list own =>
    refine fin ?_
    dsimp only; split
    swap; · exact no
    rename_i wa
    rw [reply_eq]
    refine any fun _ => ?_
    split
    · exact one ⟨rfl, rfl⟩ id
    refine any fun _ => ?_
    split
    · exact one ⟨rfl, rfl⟩ id
    refine any fun _ => any fun _ => any fun y => ?_
    unfold afterInner; split
    · exact any fun _ => any fun _ => one ⟨rfl, rfl⟩ fun e => (waits_new wa e).elim
    · exact one ⟨rfl, rfl⟩ fun e => (waits_new wa e).elim
    · unfold Proc.deposit; split
      · exact any fun _ => any fun _ => any fun _ => one ⟨rfl, rfl⟩ fun e => (waits_new wa e).elim
      · exact one ⟨rfl, rfl⟩ fun e => (waits_new wa e).elim
  | handed marks => refine fin ?_; dsimp only; split; exacts [any fun _ => one ⟨rfl, rfl⟩ id, no]
  | stop =>
    refine fin ?_
    dsimp only; split
    swap; · exact no
    unfold Proc.stop; split
    exacts [no, any fun _ => any fun _ => any fun _ => one ⟨rfl, rfl⟩ id]
  | sign k r =>
    refine fin ?_
    dsimp only; split
    swap; · exact no
    rename_i rd
    unfold Proc.sign; split
    swap; · exact no
    refine any fun _ => any fun _ => ?_
    split; exacts [one ⟨rfl, rfl⟩ fun e => (by rw [e] at rd; cases rd.1), no]
  | online k x tags =>
    refine fin ?_
    dsimp only; split
    swap; · exact no
    unfold Proc.online; split
    swap; · exact no
    rename_i b eb
    split
    swap; · exact no
    exact any fun _ => any fun _ => one ⟨rfl, rfl⟩ fun e => by rw [e] at eb; cases eb
  | fast k r =>
    refine fin ?_
    dsimp only; split
    swap; · exact no
    unfold Proc.fast; split
    swap; · exact no
    rename_i eb
    have nw : a.memory ≠ {} := fun e => by rw [e] at eb; cases (Prod.mk.inj eb).2
    split
    · exact no
    refine any fun _ => any fun _ => ?_
    split
    swap; · exact no
    exact any fun _ => one ⟨rfl, rfl⟩ fun e => (nw e).elim
  | sum k y =>
    refine fin ?_
    dsimp only; unfold Proc.sum; split
    swap; · exact no
    rename_i eb
    have nw : a.memory ≠ {} := fun e => by rw [e] at eb; cases eb
    split
    swap; · exact no
    refine any fun _ => ?_
    split
    swap; · exact one ⟨rfl, rfl⟩ fun e => (nw e).elim
    have rest (ok : Bool) {p q : Steps G (Option (Word G × Proc G))} (hp : Leaves P p) (hq : Leaves P q) : Leaves P (if ¬ ok then p else q) := by split <;> assumption
    dsimp only; split <;> exact any fun _ => rest _ (one ⟨rfl, rfl⟩ fun e => (nw e).elim) (any fun _ => any fun _ => one ⟨rfl, rfl⟩ fun e => (nw e).elim)
  | drop => refine fin ?_; dsimp only; split; exacts [one ⟨rfl, rfl⟩ id, no]
  | spoil k =>
    refine fin fun _ _ z m => ?_
    obtain ⟨b, eb, rfl⟩ := Option.map_eq_some_iff.1 m
    exact ⟨lv, rfl, .inr ⟨rfl, fun e => by rw [e] at eb; cases eb⟩⟩
  | pass => exact fin no
theorem onward_batch {t m a p} : Leaves (fun y : ChosenMoves.Moved G => y.2.1.batch = m.batch) (onward t m a p) :=
  Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl
theorem replied_batch {t m share rid w r handed tags} : Leaves (fun y : ChosenMoves.Moved G => m.batch.isSome → y.2.1.batch.isSome) (replied i t m share rid w r handed tags) := by
  have any {γ} {p : Code G γ} {f : γ → Code G (ChosenMoves.Moved G)} {P} (h : ∀ y, Leaves P (f y)) : Leaves P (p >>= f) := Rule.leaves_bind (Rule.leaves_true p) fun y _ => h y
  have fwd {t m' a p} {P : ChosenMoves.Moved G → Prop} (h : ∀ y : ChosenMoves.Moved G, y.2.1.batch = m'.batch → P y) : Leaves P (onward t m' a p) :=
    any fun _ => any fun _ => h _ rfl
  unfold replied; split
  · refine any fun _ => ?_
    split; exacts [fwd fun _ e u => e ▸ u, id]
  · refine any fun _ => ?_
    split
    swap; · exact id
    dsimp only; split
    · unfold entered; dsimp only; split
      exacts [fwd fun _ e _ => e ▸ rfl, fwd fun _ e _ => e ▸ rfl, fun _ => rfl]
    · exact any fun _ _ => rfl
  · exact id
/-- A step that stores keeps its identifier, and the log holds its new hash. -/
def Stores (a b : Proc G) (l : Seen G) : Prop := b.rid = a.rid ∧ a.waits ∧ ¬ a.t matches .batch .. ∧ (a.memory.batch.isSome → b.depth ≠ 0) ∧ ∃ r u, (.inl (.view a.th r u), b.th) ∈ l
theorem leaves_via' {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} (f : (z : Z) → Prog Z' V' (V z)) {p : Prog Z V α} (h : Leaves P p) : Leaves P (p.via f) := by
  induction p with
  | ret x => exact h
  | draw q k ih => exact fun y => ih y (h y)
  | ask x k ih => exact Rule.leaves_bind (Rule.leaves_true _) fun y _ => ih y (h y)
theorem take_trails {a : Seat G} {armed x} : Past g i (a.take i W armed x) s fun y l => ∀ z ∈ y, Trails a.proc z.2.1.proc l ∧ (z.2.2.isSome → Stores a.proc z.2.1.proc l) := by
  have no {s} : Past g i (pure none : Acts G (Result G)) s fun y l => ∀ z ∈ y, Trails a.proc z.2.1.proc l ∧ (z.2.2.isSome → Stores a.proc z.2.1.proc l) := nofun
  have drop (lv : a.proc.live = true) {s} {b : Seat G} (e : b.proc.t = a.proc.t ∧ b.proc.rid = a.proc.rid) (e' : a.proc.memory = {} → b.proc.memory = {}) :
      Past g i b.drop s fun y l => ∀ z ∈ y, Trails a.proc z.2.1.proc l ∧ (z.2.2.isSome → Stores a.proc z.2.1.proc l) :=
    fun _ m => by cases m; exact ⟨⟨lv, e.1, .inr ⟨e.2, e'⟩⟩, nofun⟩
  rcases x with x | ⟨nonces, cts, list, own⟩ <;> unfold Seat.take <;> dsimp only
  swap
  · refine .ite (fun c => ?_) fun _ => no
    unfold Seat.greet; dsimp only
    refine .any fun _ s₁ _ => .ite (fun _ => drop c.1 ⟨rfl, rfl⟩ id) fun _ => ?_
    rw [old_want]
    refine .hash fun rid s₂ _ m => .any fun _ s₃ u₃ => .any fun _ s₄ u₄ => .any fun _ s₅ u₅ => fun _ e => ?_
    cases e; exact ⟨⟨c.1, rfl, .inl ⟨_, u₅ (u₄ (u₃ m))⟩⟩, nofun⟩
  refine .ite (fun _ => ?_) fun kb => ?_
  · refine Past.bind (f := fun y => pure _) batch_trails fun y s' u z m => ?_
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨u y e, nofun⟩
  split
  · refine .ite (fun c => ?_) fun _ => no
    unfold Seat.reply; dsimp only
    refine .any fun _ s₁ _ => .ite (fun _ => drop c.1 ⟨rfl, rfl⟩ id) fun _ => .ite (fun _ => ?_) fun _ => ?_
    all_goals
      refine .any fun _ s₂ _ => .ite (fun _ => drop c.1 ⟨rfl, rfl⟩ id) fun _ => ?_
      rw [old_want]
      refine .hash fun th s₃ _ m => .ite (fun _ => ?_) fun _ => ?_
    all_goals
      refine .any fun _ s₄ u₄ => Past.bind (P := fun y l => s₄.seen ⊆ l ∧ (a.proc.memory.batch.isSome → y.2.1.batch.isSome))
        (.leaves (leaves_via' _ (weaker replied_batch fun _ u l v => ⟨v, u⟩))) fun y s₅ u₅ => ?_
      split
      swap; · exact fun _ m => by cases m; exact ⟨⟨c.1, rfl, .inr ⟨rfl, id⟩⟩, nofun⟩
      refine .any fun _ s₆ u₆ => .any fun _ s₇ u₇ => fun _ e => ?_
      cases e
      exact ⟨⟨c.1, rfl, .inr ⟨rfl, fun e => (waits_new c.2 e).elim⟩⟩, fun _ => ⟨rfl, c.2, kb, fun b => by simp [Proc.depth, u₅.2 b], _, _, u₇ (u₆ (u₅.1 (u₄ m)))⟩⟩
  · exact .ite (fun c => drop c.1 ⟨rfl, rfl⟩ id) fun _ => no
  · exact no
/-- What a step shows comes from one process a and the process b that follows it. -/
def Shows (d : Desk G) (y : Said G) (l : Seen G) : Prop := y.mark = none ∧ y.stored = none ∨ ∃ p a b, d.procs p = some a ∧ Trails a.proc b l ∧
  y.mark = (if b.depth = 0 then none else some (b.t, b.rid, a.proc.age)) ∧ (y.stored.isSome → Stores a.proc b l ∧ y.name = List.ofFn b.th)
theorem step_shows (d : Desk G) (x) : Past g i (d.step i W x) s fun y l => Shows d y.1 l := by
  have same {s} {d' : Desk G} : Past g i (pure ({}, d')) s fun y l => Shows d y.1 l := .inl ⟨rfl, rfl⟩
  have give (p x s) : Past g i (d.give i W p x) s fun y l => Shows d y.1 l := by
    unfold Desk.give; split
    swap; · exact same
    rename_i a ea
    refine Past.bind take_trails fun y s' u => ?_
    split
    swap; · exact same
    rename_i wd b z
    obtain ⟨u₁, u₂⟩ := u _ rfl
    refine .inr ⟨p, a, b.proc, ea, u₁, rfl, fun e => ?_⟩
    cases z with
    | none => cases e
    | some z => exact ⟨u₂ rfl, rfl⟩
  rcases x with c | ⟨q, t, u, pt⟩ | ⟨q, q'⟩ | ⟨q, z⟩ | ⟨q, y⟩
  · cases c <;> exact same
  · unfold Desk.step; dsimp only; split
    swap; · exact same
    split
    swap; · exact same
    refine .any fun _ _ _ => ?_
    split
    · exact same
    exact .any fun _ _ _ => .any fun _ _ _ => .inl ⟨rfl, rfl⟩
  · exact same
  · exact give ..
  · rw [Desk.step]
    exact .any fun _ _ _ => Past.bind (give ..) fun _ _ u => u
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Gate
