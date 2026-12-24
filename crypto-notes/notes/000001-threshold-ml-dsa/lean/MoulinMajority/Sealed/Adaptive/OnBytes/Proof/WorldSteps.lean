import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsNoDraws
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.World
import Common.Hops.Proof.Eval
/-! # What the steps of a machine keep

A step draws nothing. A process keeps its task and its source, and reads seeds on this source alone. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The program draws nothing, its calls meet ok, and its results meet P. -/
inductive Tidy (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | ret {a} : P a → Tidy ok P (.ret a)
  | ask {x k} : ok x → (∀ r, Tidy ok P (k r)) → Tidy ok P (.ask x k)
namespace Tidy
variable {ok ok' : Q → Prop} {P P₁ : α → Prop} {P' : β → Prop} {p : Prog Q R α}
theorem pure {a : α} (h : P a) : Tidy ok P (Pure.pure a : Prog Q R α) := .ret h
theorem bind {f : α → Prog Q R β} (h : Tidy ok P p) (h' : ∀ a, P a → Tidy ok P' (f a)) : Tidy ok P' (p >>= f) := by
  induction h with
  | ret u => exact h' _ u
  | ask u _ ih => exact .ask u ih
theorem once {x} {k : R x → α} (h : ok x) : Tidy ok (fun _ => True) (.ask x fun r => .ret (k r)) := .ask h fun _ => .ret trivial
theorem next {f : α → Prog Q R β} (h : Tidy ok (fun _ => True) p) (h' : ∀ a, Tidy ok P' (f a)) : Tidy ok P' (p >>= f) := h.bind fun a _ => h' a
theorem map {f : α → β} (h : Tidy ok (fun a => P' (f a)) p) : Tidy ok P' (f <$> p) := h.bind fun _ u => .ret u
theorem mono (h : Tidy ok P p) (u : ∀ x, ok x → ok' x) (v : ∀ a, P a → P₁ a) : Tidy ok' P₁ p := by
  induction h with
  | ret w => exact .ret (v _ w)
  | ask w _ ih => exact .ask (u _ w) ih
theorem via {q : Prog Q' R' α} {r : (x : Q') → Prog Q R (R' x)} (h : NoDraw q) (hr : ∀ x, Tidy ok (fun _ => True) (r x)) :
    Tidy ok (fun _ => True) (q.via r) := by
  induction q with
  | ret a => exact .ret trivial
  | draw _ _ _ => exact h.elim
  | ask x k ih => exact (hr x).next fun v => ih v (h v)
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ j, Tidy ok (fun _ => True) (f j)) : Tidy ok (fun _ => True) (each n f) := by
  induction n with
  | zero => exact .ret trivial
  | succ n ih => exact (h 0).next fun _ => (ih fun j => h j.succ).next fun _ => .ret trivial
theorem mapM {f : β → Prog Q R α} (h : ∀ j, Tidy ok (fun _ => True) (f j)) (l : List β) : Tidy ok (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => exact .ret trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).next fun _ => ih.next fun _ => .ret trivial
theorem noDraw (h : Tidy ok P p) : NoDraw p := by
  induction h with
  | ret => trivial
  | ask _ _ ih => exact ih
theorem eval (h : Tidy ok P p) (g) : P (eval g p) := by
  induction h with
  | ret u => exact u
  | ask _ _ ih => exact ih _
end Tidy

/-- The call draws no nonce, and reads seeds on the source u alone. -/
def Calm (u : Source) : Want G → Prop | .nonce _ => False | .seeds s _ => s = u | _ => True
theorem tidy_needs {u} (i : Party G) (D : Form G V) (rid old f) (x : Need G) : Tidy (Calm u) (fun _ => True) (needs i D rid old f x) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  exacts [.once trivial, Tidy.next (.once trivial) fun _ => .once trivial, Tidy.next (.once trivial) fun _ => .once trivial, .ret trivial, .once trivial]
variable (a : Proc G) (i : Party G) (D : Form G V) (l : Shares G)
theorem tidy_inner {u} (c old new k x) : Tidy (Calm u) (fun _ => True) (a.inner i D l c old new k x) := by
  refine Tidy.next (.via (still_step ..).1 (tidy_needs i D _ _ _)) fun y => ?_
  dsimp only
  split
  · split
    exacts [Tidy.next (.each fun _ => .once trivial) fun _ => .ret trivial, .ret trivial]
  · exact .ret trivial
theorem tidy_coins (salt) : Tidy (Calm a.source) (fun _ => True) (a.coins i salt) := by
  unfold Proc.coins; split
  exacts [Tidy.next (.once rfl) fun _ => .map (.each fun _ => .map (.once trivial)), .ret trivial]
/-- The process keeps its task and its source. -/
def Proc.Keeps (y : Option (Word G × Proc G)) : Prop := ∀ z ∈ y, z.2.t = a.t ∧ z.2.source = a.source
theorem tidy_some {a b : Proc G} {w : Word G} (h : b.t = a.t) (h' : b.source = a.source) :
    Tidy (R := Want.Ans) (Calm (G := G) a.source) a.Keeps (pure (some (w, b))) := .ret fun _ m => by cases m; exact ⟨h, h'⟩
theorem tidy_begin (nonces list) : Tidy (Calm a.source) a.Keeps (a.begin i D l nonces list) := by
  refine .next (.once trivial) fun _ => ?_
  split
  · exact tidy_some rfl rfl
  exact .next (.once trivial) fun _ => .next (.once trivial) fun _ => .next (tidy_inner ..) fun _ => .next (.once rfl) fun _ =>
    .next (.mapM (fun _ => .once trivial) _) fun _ => .next (.mapM (fun _ => .next (.once trivial) fun _ => .once trivial) _) fun _ => tidy_some rfl rfl
theorem tidy_reply (r handed tags sum list own) : Tidy (Calm a.source) a.Keeps (a.reply i D l r handed tags sum list own) := by
  refine .next (.once trivial) fun _ => ?_
  split
  · exact tidy_some rfl rfl
  have rest (b : Bool) : Tidy (Calm a.source) a.Keeps (if ¬ b ∨ r.request.1 ≠ [] then a.drop .nothing else do
      let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
      let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
      let a := { a with th := th, past := r :: a.past, memory := y.2 }
      match y.1.1 with
      | .sent b => do
        let last := i ∉ a.t.signers ∧ commits a.memory
        let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
        pure (some (.sealed z, { a with live := ¬ last }))
      | .complaint j => a.drop (.complaint j)
      | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) := by
    split
    · exact tidy_some rfl rfl
    refine .next (.once trivial) fun _ => .next (tidy_coins ..) fun _ => .next (tidy_inner ..) fun y => ?_
    dsimp only
    split
    · exact .next (.once rfl) fun _ => .next (.once trivial) fun _ => tidy_some rfl rfl
    · exact tidy_some rfl rfl
    · split <;> exact tidy_some rfl rfl
  dsimp only
  split
  · exact (Tidy.pure trivial).next rest
  · cases sum
    exacts [(Tidy.pure (a := false) trivial).next rest, .next (.once trivial) rest]
theorem tidy_stop : Tidy (Calm a.source) a.Keeps (a.stop i) := by
  unfold Proc.stop; split
  exacts [.ret nofun, .next (.once rfl) fun _ => .next (.mapM (fun _ => .once trivial) _) fun _ => .next (.once trivial) fun _ => tidy_some rfl rfl]
theorem tidy_sign (k r) : Tidy (Calm a.source) a.Keeps (a.sign i D l k r) := by
  unfold Proc.sign; split
  swap; · exact .ret nofun
  refine .next (.once trivial) fun _ => .next (tidy_inner ..) fun _ => .ret fun b e => ?_
  split at e <;> cases e
  exact ⟨rfl, rfl⟩
theorem tidy_online (k x tags) : Tidy (Calm a.source) a.Keeps (a.online i D l k x tags) := by
  unfold Proc.online; split
  swap; · exact .ret nofun
  split
  exacts [.next (.once trivial) fun _ => .next (tidy_inner ..) fun _ => tidy_some rfl rfl, .ret nofun]
theorem tidy_take (armed x) : Tidy (Calm a.source) a.Keeps (a.take i D l armed x) := by
  unfold Proc.take
  split
  · exact .ret nofun
  cases x with
  | first nonces list => dsimp only; split; exacts [tidy_begin .., .ret nofun]
  | reply r handed tags sum list own => dsimp only; split; exacts [tidy_reply .., .ret nofun]
  | handed marks =>
    dsimp only; split
    exacts [.next (.mapM (fun _ => .once trivial) _) fun _ => tidy_some rfl rfl, .ret nofun]
  | stop => dsimp only; split; exacts [tidy_stop .., .ret nofun]
  | sign k r => dsimp only; split; exacts [tidy_sign .., .ret nofun]
  | online k x tags => exact tidy_online ..
  | drop => dsimp only; split; exacts [tidy_some rfl rfl, .ret nofun]
  | spoil k =>
    refine .ret fun b e => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨rfl, rfl⟩
  | pass => exact .ret nofun
theorem tidy_reads {u} (y) : Tidy (Calm u) (fun _ => True) (a.reads i D l y) := by
  cases y with
  | reply y =>
    simp only [Proc.reads]
    split_ifs
    all_goals first | exact .ret trivial | exact Tidy.next (.once trivial) fun _ => .ret trivial
  | _ => exact .ret trivial
/-- The task and the source of each process meet P. -/
def Desk.All (d : Desk G V) (P : Task G → Source → Prop) : Prop := ∀ p, ∀ a ∈ d.procs p, P a.t a.source
variable {i l} {d : Desk G V} {P : Task G → Source → Prop}
theorem Desk.All.put (h : d.All P) (p) {o : Option (Proc G)} (u : ∀ a ∈ o, P a.t a.source) : Desk.All { d with procs := update d.procs p o } P := fun q a m => by
  by_cases e : q = p
  · subst e; exact u a (by simpa using m)
  · exact h q a (by simpa [update_of_ne e] using m)
theorem tidy_give (h : d.All P) (p z) :
    Tidy (fun w => ∃ t u, P t u ∧ Calm u w) (fun y => y.2.All P ∧ ∀ z ∈ y.1.2, ∃ u, P z.1 u) (d.give i D l p z) := by
  rw [Desk.give]; split
  swap; · exact .ret ⟨h, nofun⟩
  rename_i a e
  refine ((tidy_take a i D l d.armed z).mono (fun w c => ⟨_, _, h p a e, c⟩) fun _ c => c).bind fun y hy => ?_
  rcases y with _ | ⟨w, b⟩
  · exact .ret ⟨h, nofun⟩
  have hb : P b.t b.source := by rw [(hy _ rfl).1, (hy _ rfl).2]; exact h p a e
  refine .ret ⟨h.put _ fun _ m => by cases m; exact hb, fun z m => ?_⟩
  dsimp only at m; split_ifs at m <;> cases m
  exact ⟨_, hb⟩
theorem tidy_desk (h : d.All P) (x) (hx : ∀ p t s parts, x = .inr (.start p t s parts) →
      d.procs p = none ∧ Admits i l t ∧ D.wire.task (l.map (·.2.1)) parts = some t → P t s) :
    Tidy (fun w => (∃ p t s parts, x = .inr (.start p t s parts)) ∨ ∃ t u, P t u ∧ Calm u w) (fun y => y.2.All P ∧ ∀ z ∈ y.1.2, ∃ u, P z.1 u) (d.step i D l x) := by
  rcases x with x | ⟨p, t, s, parts⟩ | ⟨p, p'⟩ | ⟨p, z⟩ | ⟨p, z⟩
  · cases x <;> exact .ret ⟨h, nofun⟩
  · rw [Desk.step]; split_ifs with c
    exacts [.ask (.inl ⟨_, _, _, _, rfl⟩) fun _ => .ret ⟨h.put _ fun _ m => by cases m; exact hx _ _ _ _ rfl c, nofun⟩, .ret ⟨h, nofun⟩]
  · refine .ret ⟨?_, nofun⟩
    dsimp only; split_ifs
    exacts [h.put _ (h p), h]
  · exact (tidy_give D h p z).mono (fun _ => .inr) fun _ c => c
  · refine Tidy.next ?_ fun _ => ((tidy_give D h p _).mono (fun _ => .inr) fun _ c => c).bind fun _ c => .ret c
    cases e : d.procs p with
    | none => exact .ret trivial
    | some a => exact (tidy_reads a i D l z).mono (fun w c => .inr ⟨_, _, h p a e, c⟩) fun _ c => c
theorem noDraw_desk (d : Desk G V) (x) : NoDraw (d.step i D l x) :=
  (tidy_desk D (P := fun _ _ => True) (fun _ _ _ => trivial) x fun _ _ _ _ _ _ => trivial).noDraw
theorem noDraw_real (keys hedge) (x : Want G) : NoDraw (x.real i keys hedge) := by
  refine Tidy.noDraw (ok := fun _ => True) (P := fun _ => True) ?_
  cases x with
  | ora | hash | pub | runKey | tag => exact .once trivial
  | nonce => exact Tidy.next (.once trivial) fun _ => .once trivial
  | seeds => exact Tidy.next (.once trivial) fun _ => Tidy.next (.once trivial) fun _ => .once trivial
  | check | expects => exact .map (.once trivial)
  | due => exact .map (.mapM (fun _ => .once trivial) _)
  | close l v s last m =>
    refine Tidy.next (.mapM (fun _ => .once trivial) _) fun _ => Tidy.next (.mapM (fun _ => .once trivial) _) fun _ => ?_
    cases last
    exacts [.ask trivial fun _ => .ret trivial, Tidy.next (.mapM (fun _ => .once trivial) _) fun _ => .ask trivial fun _ => .ret trivial]
end MoulinMajority.Adaptive.Sealed.OnBytes
