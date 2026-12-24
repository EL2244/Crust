import Gyre.Party.Witness.HonestKept
/-! # Members of a key generation or a resharing begin no attempt to sign, and those of a resharing store nothing -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical
open Gyre.Engine (Plan bySums byShows fold folds check)
open Gyre.Circuit (Circ)
open Gyre.Party.Witness (answer_eq)
variable {st : Prop} {α : Type}

/-- No opening begins an attempt to sign, and the program stores a share only if `st` holds. -/
def Tame (st : Prop) : Plan Fq → Prop
  | .sum _ k => ∀ o, Tame st (k o)
  | .coin k => ∀ γ, Tame st (k γ)
  | .echo k | .tell _ k | .lock k => Tame st k
  | .show _ n k => n = [] ∧ ∀ o, Tame st (k o)
  | .ask k => ∀ m, Tame st (k m)
  | .store .. => st
  | .stop => True
theorem tame_bySums {k : α → List (Engine.Claim Fq) → Plan Fq} (h : ∀ a cs, Tame st (k a cs)) : ∀ (c : Circ Fq α) cs, Tame st (bySums k c cs)
  | .ret _, _ => h ..
  | .ask _ c, _ => fun o => tame_bySums h (c o) _
theorem tame_byShows {k : α → Plan Fq} (h : ∀ a, Tame st (k a)) : ∀ c : Circ Fq α, Tame st (byShows k c)
  | .ret _ => h _
  | .ask _ c => ⟨rfl, fun o => tame_byShows h (c o)⟩
theorem tame_fold {n m w l X Y Z k} (h : ∀ r A B C, Tame st (k r A B C)) : Tame st (fold n m w l X Y Z k) := fun _ _ => h ..
theorem tame_ite {c : Prop} [Decidable c] {a b : Plan Fq} (ha : Tame st a) (hb : Tame st b) : Tame st (if c then a else b) := by
  split <;> assumption
theorem tame_folds {τ : ℕ → Fq} {k : Plan Fq} (h : Tame st k) (i : ℕ) : ∀ m w X Y Z, Tame st (folds τ k i m w X Y Z) := by
  have last {v} {c : List Fq → Prop} {d : ∀ o, Decidable (c o)} (r : Engine.Ext Fq) : Tame st (if r = 0 then .stop else .echo <| .show v [] fun o =>
      @ite _ (c o) (d o) (.lock k) .stop) := tame_ite (a := .stop) trivial ⟨rfl, fun o => @tame_ite _ _ (d o) (.lock k) .stop h trivial⟩
  induction i with
  | zero => exact fun _ _ _ _ _ => tame_fold fun r _ _ _ => last r
  | succ i ih =>
    rintro (_ | _ | m) w X Y Z
    exacts [tame_fold fun r _ _ _ => last r, tame_fold fun r _ _ _ => last r, tame_fold fun _ => ih _ _]
theorem tame_keygen (E : Rho → Mat) (τ : ℕ → Fq) : Tame True (Engine.keygen E τ) := tame_bySums (fun k cs => by
  refine tame_ite trivial fun _ => tame_folds ?_ ..
  cases k with
  | none => trivial
  | some k => exact tame_byShows (k := fun x : Rho × Vec 6 Fq => .store x.1 x.2 k.s1) (fun _ => trivial) _) ..

variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {x₀ : Task} {x y : Member}
variable (O x₀ st) in
/-- The member has read the list of its batch from a short message. -/
structure Listed (x : Member) : Prop where
  task : x.task = x₀
  zero : ∀ e ∈ x.log, e.2 = 0
  batch : ∃ b : Bytes, b.length < 2 ^ 62 ∧ batchOf O x₀ b = some x.batch
  plan : ∀ r, x.phase = .running r → Tame st r.plan
  stored : ∀ a ∈ x.stored, st ∧ a.1.sharing.name.length = 64
variable (O x₀ st) in
/-- The member has only said hello, or it is listed. -/
def Plain (x : Member) : Prop := (x.task = x₀ ∧ (∃ s, x.phase = .hello s) ∧ x.log = [] ∧ x.stored = none) ∨ Listed st O x₀ x
variable (long : ∀ k b, (O.digest k b).length = 64)
include long
theorem Listed.enter (h : Listed st O x₀ x) (me req) : ∀ (P : Plan Fq) (r : Run), Tame st P → Listed st O x₀ (x.enter O E Ends me req r P).2
  | .coin k, _, t => h.enter me req (k _) _ (t _)
  | .lock k, _, t => h.enter me req k _ t
  | .store .., _, t => ⟨h.task, h.zero, h.batch, by rintro _ ⟨⟩; trivial, fun a ha => by
      unfold Member.enter at ha
      dsimp only at ha
      split at ha
      · cases ha; exact ⟨t, long ..⟩
      · exact h.stored a ha⟩
  | .tell .., _, t => by
    unfold Member.enter; split_ifs
    · exact ⟨h.task, h.zero, h.batch, by rintro _ ⟨⟩; exact t, h.stored⟩
    · exact ⟨h.task, fun e he => (List.mem_cons.1 he).elim (· ▸ rfl) (h.zero e), h.batch, by rintro _ ⟨⟩; exact t, h.stored⟩
  | .show .., r, t => ⟨h.task, fun e he => by
      unfold Member.enter at he
      dsimp only at he
      split at he
      · exact (List.mem_cons.1 he).elim (fun z => by rw [z, t.1]; rfl) (h.zero e)
      · exact h.zero e he, h.batch, by rintro _ ⟨⟩; exact t, h.stored⟩
  | .sum .., _, t | .echo _, _, t | .ask _, _, t | .stop, _, t => ⟨h.task, h.zero, h.batch, by rintro _ ⟨⟩; exact t, h.stored⟩
theorem Listed.run (h : Listed st O x₀ x) {me r kind b rep} (p : x.phase = .running r) (e : x.run O E Ends me r kind b = .ok (rep, y)) :
    Listed st O x₀ y := by
  have t := h.plan r p
  have en : ∀ {z : Member} {req r P}, Listed st O x₀ z → Tame st P → (pure (z.enter O E Ends me req r P) : Reply) = .ok (rep, y) → Listed st O x₀ y :=
    fun hz tP e => by
      obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
      exact hz.enter long _ _ _ _ tP
  have h' : Listed st O x₀ { x with approved := none } := ⟨h.task, h.zero, h.batch, h.plan, h.stored⟩
  unfold Member.run at e
  simp only [bind, Except.bind, Option.elim] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact answer_eq e ▸ h | (cases e; exact h) |
    (cases e; exact ⟨h.task, h.zero, h.batch, by rintro _ ⟨⟩; exact t, h.stored⟩) |
    (first | refine en h ?_ e | refine en h' ?_ e) <;> simp only [*] at t <;> first | exact t | exact t _ | exact t.2 _
theorem Plain.handle (prog : ∀ n s1 τ, Tame st (x₀.program H E n s1 τ)) (h : Plain st O x₀ x) {me kind b rep} (short : b.length < 2 ^ 62)
    (e : x.handle O H E Ends me kind b = .ok (rep, y)) : Listed st O x₀ y := by
  rcases h with ⟨t, ⟨s, p⟩, l, n⟩ | h
  · unfold Member.handle Member.start at e
    rw [p] at e
    simp only [bind, Except.bind] at e
    repeat' split at e
    all_goals first | (cases e; done) | contradiction | skip
    cases e
    exact ⟨t, by simp [l], ⟨b, short, by rw [← t]; assumption⟩, nofun, by simp [n]⟩
  have bg : ∀ {own got failed D b req}, (pure (x.begin O H E Ends me own got failed D b req) : Reply) = .ok (rep, y) → Listed st O x₀ y := fun e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    refine h.enter long _ _ _ _ ?_
    rw [h.task]
    have (o : Option (List (List Fq))) (f : List (List Fq) → Plan Fq) (hf : ∀ v, Tame st (f v)) : Tame st (o.elim .stop f) := by
      cases o; exacts [trivial, hf _]
    exact this _ _ fun _ => tame_ite trivial (prog ..)
  unfold Member.handle Member.start Member.test Member.answered at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact answer_eq e ▸ h | exact h.run long (by assumption) e | exact bg e |
    (cases e; refine ⟨h.task, h.zero, h.batch, fun _ e => ?_, h.stored⟩; cases e; done) |
    (have := h.plan _ ‹x.phase = _›; cases e; refine ⟨h.task, h.zero, h.batch, fun _ e => ?_, h.stored⟩; cases e; exact this) |
    (cases e; refine ⟨h.task, h.zero, ⟨b, short, h.task ▸ ‹batchOf O x.task b = _›⟩, fun _ e => ?_, h.stored⟩; cases e)
theorem Plain.frames (prog : ∀ n s1 τ, Tame st (x₀.program H E n s1 τ)) (me) : ∀ n (x : Member) last (b : Bytes), b.length < 2 ^ 62 → Plain st O x₀ x →
    Plain st O x₀ (Member.frames O H E Ends me n x last b).2 := by
  intro n
  induction n with
  | zero => exact fun x _ _ _ h => h
  | succ n ih =>
    intro x last b short h
    obtain _ | ⟨a, l⟩ := b
    · exact h
    have less (k) : ((a :: l).drop k).length < 2 ^ 62 := by rw [List.length_drop]; omega
    rw [Member.frames]
    dsimp only
    split_ifs
    any_goals first | exact h | exact ih _ _ _ (less _) h
    have h' : Plain st O x₀ { x with last := (a :: l).length = 8 + number (cut (a :: l) 4 4) } :=
      h.imp id fun h => ⟨h.task, h.zero, h.batch, h.plan, h.stored⟩
    split
    · next e =>
      have k := h'.handle long prog (by simp only [cut, List.length_tail, List.length_take, List.length_drop]; omega) e
      exact ih _ _ _ (less _) (.inr ⟨k.task, k.zero, k.batch, k.plan, k.stored⟩)
    · exact h'
theorem Plain.step (prog : ∀ n s1 τ, Tame st (x₀.program H E n s1 τ)) (h : Plain st O x₀ x) (me) {b : Bytes} (short : b.length < 2 ^ 62) :
    Plain st O x₀ (x.step O H E Ends me b).2 := by
  have := Plain.frames (Ends := Ends) long prog (me.map fun id => { id with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) })
    b.length { x with calls := (x.calls + 1) % 2 ^ 64 } (if b = [] then pure (9 :: word x.seen) else throw .outOfTurn) b short
    (h.imp id fun h => ⟨h.task, h.zero, h.batch, h.plan, h.stored⟩)
  unfold Member.step
  dsimp only
  split <;> first | (next e => rw [e] at this; exact this) | exact this
omit long in
theorem Plain.clear (h : Plain st O x₀ x) : Plain st O x₀ { x with stored := none } :=
  h.imp (fun ⟨a, b, c, _⟩ => ⟨a, b, c, rfl⟩) fun h => ⟨h.task, h.zero, h.batch, h.plan, nofun⟩
omit long in
theorem plain_join {me i link held fresh z} (h : join O me x₀ i link held fresh = some z) : Plain st O x₀ z.1 := by
  simp only [join] at h
  split_ifs at h
  cases h
  exact .inl ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
end Gyre.Party.Many.Witness
