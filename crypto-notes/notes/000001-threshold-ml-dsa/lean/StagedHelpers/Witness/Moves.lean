import StagedHelpers.Witness.Kit
/-! # One signer's steps, read on a small state

A control follows one honest signer `j` of a set `S`, beside the dealer (helper 0) and the first evaluator (helper 1). The second evaluator (helper 2) is corrupt. `Local` is the part of
the book that these steps read, and `Gives` says what a player gets from such a state. -/
noncomputable section
namespace StagedHelpers.Witness
open Classical Finset Function Common Common.Hop Nunatak StagedHelpers.Honest
open Nunatak.Protocol (Party Role Roles ModPair lackedBy lacking roleOf xi xi')
variable {L : Lock} {α β : Type}

/-- The signer's memory, the attempts with a message, what it took and fixed, and whether the log is known to be empty. -/
structure Local (L : Lock) where
  (m : Memory L := {}) (tries : Finset Item := ∅) (took : Item → Option Bytes := fun _ => none) (fixed : Set Item := ∅) (quiet : Prop := True)
namespace Local
variable (keep : Rule → Prop) (l : Shelf L) (u : Local L)
def markAt (t : Item) : Item := if keep .byMaker then nonceAt l t else (t.1, (nonceAt l t).2)
def accepted (b : ℕ) (list : Ix → High) : Local L :=
  { u with m := { u.m with waiting := none, lists := update u.m.lists b (some list), held := u.m.held ∪ {ν | ν.1 = b ∧ ν.2.val < (batchAt l b).rq.plan.fresh} } }
def started (t : Item) (msg : Bytes) : Local L :=
  let shut (β : Item) : Record L := if nonceAt l β = nonceAt l t ∧ (u.m.records β).stage.Open then { u.m.records β with stage := .closed } else u.m.records β
  { u with
    m := { u.m with
      records := update shut t { stage := .started, msg }
      mark := if (batchAt l t.1).rq.pool.form = .early ∧ keep .once then update u.m.mark (markAt keep l t) (some t) else u.m.mark }
    tries := insert t u.tries, took := update u.took t (some msg) }
def fixing (t : Item) (told : Piece → L.F) (w1 : High) (ch : Chal) : Local L :=
  { u with
    m := { u.m with records := update u.m.records t { u.m.records t with stage := .fixed, told, w1, c := ch } }
    fixed := insert t u.fixed, quiet := u.quiet ∧ (batchAt l t.1).rq.pool.form ≠ .early }
def spending (t : Item) : Local L :=
  { u with
    m := { u.m with
      records := update u.m.records t { u.m.records t with stage := .spent }
      mark := if keep .marked then update u.m.mark (markAt keep l t) (some t) else u.m.mark }
    quiet := False }
def closing (t : Item) : Local L := { u with m := { u.m with records := update u.m.records t { u.m.records t with stage := .closed } } }
end Local

variable (c : Scene L) (S : Finset ℕ) (j : ℕ) (l : Shelf L) (u : Local L)
/-- The book and the log agree with the small state. -/
structure Sees (B : Book L) (log : Log) : Prop where
  shelf : B.batches = l
  memory : B.signer j = u.m
  tries : B.tries = u.tries
  took : ∀ t, B.took t j = u.took t
  fixed : ∀ t, B.fixed t j ≠ none ↔ t ∈ u.fixed
  quiet : u.quiet → log = []
  listed : ∀ h, h ≠ 2 → S ⊆ (B.helper h).listed
  idle : (B.helper 1).work = none
  drawn : ∀ k, k ∈ B.drawn (.inl 1) ∨ k ∈ B.drawn (.inr j) → u.m.lists k ≠ none
  given : ∀ ν ∈ u.m.held, Mac.token 1 ν ((c.outputs l ν.1).1 ν.2) ∈ B.given
  calm : ¬ B.slip
/-- From each book that agrees with the small state, the player's result and last state meet `P`. -/
def Gives (p : Play L α) (P : Option α × Book L × Log → Prop) : Prop := ∀ B log, Sees c S j l u B log → P (c.play p (B, log))

variable {c S j l u} {P : Option β × Book L × Log → Prop}
theorem play_bind (p : Play L α) (f : α → Play L β) (st) : c.play (p >>= f) st =
    (c.play p st).1.elim (none, (c.play p st).2) fun a => c.play (f a) (c.play p st).2 := by
  refine (go_bind c.step p.run _ st).trans ?_
  unfold Scene.play
  cases (go c.step p.run st).1 <;> rfl
theorem play_ok {p : Play L α} {f : α → Play L β} {st st' a} (h : c.play p st = (some a, st')) : c.play (p >>= f) st = c.play (f a) st' := by
  rw [play_bind, h]; rfl
theorem play_no {p : Play L α} {f : α → Play L β} {st st'} (h : c.play p st = (none, st')) : c.play (p >>= f) st = (none, st') := by
  rw [play_bind, h]; rfl
theorem play_tell (x : Move L) (st) : c.play (tell x) st = (some (c.step x st).1, (c.step x st).2) := rfl
theorem Gives.pure {a : β} (h : ∀ B log, Sees c S j l u B log → P (some a, B, log)) : Gives c S j l u (pure a) P := h
theorem Gives.assoc {γ : Type} {p : Play L α} {f : α → Play L γ} {k : γ → Play L β} (h : Gives c S j l u (p >>= fun a => f a >>= k) P) :
    Gives c S j l u (p >>= f >>= k) P := by rwa [LawfulMonad.bind_assoc]
theorem Gives.mono {p : Play L β} {P' : Option β × Book L × Log → Prop} (h : Gives c S j l u p P') (h' : ∀ y, P' y → P y) : Gives c S j l u p P :=
  fun B log hB => h' _ (h B log hB)

/-! ## Calls of the oracle -/
theorem play_hash (z : Hash L) (st) : c.play (hash z) st = (some (c.g (.hash z)), st) := rfl
theorem Gives.hash {z : Hash L} {f : z.Val → Play L β} (h : Gives c S j l u (f (c.g (.hash z))) P) : Gives c S j l u (hash z >>= f) P :=
  fun B log hB => by rw [play_ok (play_hash z _)]; exact h B log hB
/-- The sum of the three masks on the high bits, at the seeds `R`. -/
def Scene.masks (c : Scene L) (t : Item) (R : Piece → L.F) : High :=
  (c.g (.hash (.eta t 0 (R 0))) : High) + (c.g (.hash (.eta t 1 (R 1))) : High) + (c.g (.hash (.eta t 2 (R 2))) : High)
theorem Gives.unmask {t w R} {f : High → Play L β} (h : Gives c S j l u (f (w - c.masks t R)) P) : Gives c S j l u (unmask t w R >>= f) P :=
  fun B log hB => by rw [play_ok (a := w - c.masks t R) (st' := (B, log)) rfl]; exact h B log hB
/-- A loop of calls that leave the state as it is. -/
theorem play_mapM {ι : Type} (i : List ι) {f : ι → Play L α} {v : ι → α} (h : ∀ x st, c.play (f x) st = (some (v x), st)) (st) :
    c.play (i.mapM f) st = (some (i.map v), st) := by
  induction i with
  | nil => rfl
  | cons x i ih => rw [List.mapM_cons, play_ok (h x st), play_ok ih]; rfl
theorem Gives.still {p : Play L α} {a : α} {f : α → Play L β} (hp : ∀ st, c.play p st = (some a, st)) (h : Gives c S j l u (f a) P) :
    Gives c S j l u (p >>= f) P := fun B log hB => by rw [play_ok (hp _)]; exact h B log hB

/-! ## The four steps -/
section Steps
variable {t : Item} {msg : Bytes}
/-- The tests of step 1. -/
def Starts (c : Scene L) (l : Shelf L) (u : Local L) (t : Item) : Prop :=
  u.m.lists t.1 ≠ none ∧ t.2.val < (batchAt l t.1).rq.plan.attempts.length ∧ (u.m.records t).stage = .unused ∧ nonceAt l t ∈ u.m.held ∧
    u.m.mark (Local.markAt c.keep l t) = none ∧ #(insert t u.tries) ≤ c.Γ.cap
theorem markAt_eq (keep) (B : Book L) (t) : B.markAt keep t = Local.markAt keep B.batches t := rfl
theorem Gives.start {f : (Piece → L.F) → Play L β} (ok : Starts c l u t)
    (h : Gives c S j l (u.started c.keep l t msg) (f fun K => (c.seeds l t.1 K j).reta t.2) P) : Gives c S j l u (start j t msg >>= f) P := by
  intro B log hB
  obtain ⟨rfl, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hB
  have : ∃ B', c.play (Witness.start j t msg) (B, log) = (some fun K => (c.seeds B.batches t.1 K j).reta t.2, B', log) ∧
      Sees c S j B.batches (u.started c.keep B.batches t msg) B' log := by
    show ∃ B', c.step (.start j t msg) (B, log) = _ ∧ _
    simp only [Scene.step, parties, real, eval_ite, eval_map, Scene.eval_seeds, plan_eq, pool_eq, nonce_eq, markAt_eq, e1, e2]
    unfold Starts at ok
    rw [if_pos ok]
    by_cases hc : (batchAt B.batches t.1).rq.pool.form = .early ∧ c.keep .once
    · simp only [Book.setMemory, hc, and_self, if_true]
      refine ⟨_, rfl, rfl, ?_, rfl, fun t' => ?_, e4, e5, e6, e7, e8, e9, e10⟩
      · simp [Local.started, hc, markAt_eq, Book.spendOn, Book.setMemory]
      · by_cases e : t' = t <;> simp [Local.started, e, e3, Book.spendOn, Book.setMemory]
    · simp only [Book.setMemory, hc, if_false]
      refine ⟨_, rfl, rfl, ?_, rfl, fun t' => ?_, e4, e5, e6, e7, e8, e9, e10⟩
      · simp [Local.started, hc]
      · by_cases e : t' = t <;> simp [Local.started, e, e3]
  obtain ⟨B', e, hB'⟩ := this
  rw [play_ok e]
  exact h _ _ hB'
theorem Gives.start_no {f : (Piece → L.F) → Play L β} (no : ¬ Starts c l u t) (h : ∀ B log, Sees c S j l u B log → P (none, B, log)) :
    Gives c S j l u (Witness.start j t msg >>= f) P := by
  intro B log hB
  have : c.play (Witness.start j t msg) (B, log) = (none, B, log) := by
    show c.step (.start j t msg) (B, log) = _
    simp only [Scene.step, parties, eval_ite, plan_eq, pool_eq, nonce_eq, markAt_eq, hB.shelf, hB.memory, hB.tries]
    unfold Starts at no
    rw [if_neg no]; rfl
  rw [play_no this]
  exact h _ _ hB

/-- The test of step 2. -/
def Fixes (c : Scene L) (u : Local L) (t : Item) : Prop := (u.m.records t).stage = .started ∨ ((u.m.records t).stage = .fixed ∧ ¬ c.keep .fixedOnce)
theorem eval_fix (B : Book L) (log : Log) : ∃ log', eval c.g ((real c.Γ c.H c.a c.s c.piece).fix B j t log) =
    (c.second B.batches j t ((B.signer j).records t).c, log') ∧ ((batchAt B.batches t.1).rq.pool.form ≠ .early → log' = log) := by
  simp only [real, eval_bind, Scene.eval_seeds, pool_eq, nonce_eq, Scene.second]
  cases (batchAt B.batches t.1).rq.pool.form <;> simp only [eval_bind, eval_pure, Scene.eval_padShare]
  exacts [⟨_, rfl, fun _ => rfl⟩, ⟨_, rfl, fun _ => rfl⟩, ⟨_, rfl, fun _ => rfl⟩, ⟨_, rfl, fun h => absurd rfl h⟩]
/-- Step 2, where the signer took `msg` and holds the entry `w` of the list. -/
theorem Gives.fix {told : Piece → L.F} {w : High} {f : ModPair → Play L β} (ok : Fixes c u t) (hm : (u.m.records t).msg = msg) (hw : (u.m.lists t.1).getD 0 t.2 = w)
    (h : Gives c S j l (u.fixing l t told (w - c.masks t told) (c.chal msg (w - c.masks t told))) (f (c.second l j t (c.chal msg (w - c.masks t told)))) P) :
    Gives c S j l u (fix j t told >>= f) P := by
  intro B log hB
  obtain ⟨rfl, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hB
  subst hm hw
  set w1 := (u.m.lists t.1).getD 0 t.2 - c.masks t told
  set ch := c.chal (u.m.records t).msg w1
  let B' : Book L := { B.setRecord j t { u.m.records t with stage := .fixed, told, w1, c := ch } with
    fixed := update B.fixed t (update (B.fixed t) j (some (told, ch))) }
  obtain ⟨log', e, e'⟩ := eval_fix (c := c) (j := j) (t := t) B' log
  have : c.play (Witness.fix j t told) (B, log) = (some (c.second B.batches j t ch), B', log') := by
    show c.step (.fix j t told) (B, log) = _
    unfold Fixes at ok
    simp only [Scene.step, parties, eval_ite, e1]
    rw [if_pos ok]
    refine (eval_map c.g (fun r : ModPair × Log => (some r.1, B', r.2)) ((real c.Γ c.H c.a c.s c.piece).fix B' j t log)).trans ?_
    rw [e]
    simp [B', Book.setRecord, Book.setMemory]
  rw [play_ok this]
  refine h _ _ ⟨rfl, ?_, e2, e3, fun t' => ?_, fun hq => (e' hq.2).trans (e5 hq.1), e6, e7, e8, e9, e10⟩
  · simp [B', Book.setRecord, Book.setMemory, Local.fixing, e1]
  · by_cases e : t' = t <;> simp [B', Local.fixing, e, ← e4]
theorem Gives.fix_no {told : Piece → L.F} {f : ModPair → Play L β} (no : ¬ Fixes c u t) (h : ∀ B log, Sees c S j l u B log → P (none, B, log)) :
    Gives c S j l u (Witness.fix j t told >>= f) P := by
  intro B log hB
  have : c.play (Witness.fix j t told) (B, log) = (none, B, log) := by
    show c.step (.fix j t told) (B, log) = _
    unfold Fixes at no
    simp only [Scene.step, parties, eval_ite, hB.memory]
    rw [if_neg no]; rfl
  rw [play_no this]
  exact h _ _ hB

/-- The tests of step 3. -/
def Spends (c : Scene L) (l : Shelf L) (u : Local L) (t : Item) : Prop :=
  (batchAt l t.1).rq.pool.form ≠ .early ∧ ((u.m.records t).stage = .fixed ∨ ((u.m.records t).stage = .closed ∧ t ∈ u.fixed ∧ ¬ c.keep .closed)) ∧
    nonceAt l t ∈ u.m.held ∧ (c.keep .ownMark → u.m.mark (Local.markAt c.keep l t) = none)
/-- Step 3, where the record holds the challenge `ch`. -/
theorem Gives.spend {ch : Chal} {f : Vec 5 Fq × (Piece → Word) × (Piece → L.F) → Play L β} (ok : Spends c l u t) (hc : (u.m.records t).c = ch)
    (h : Gives c S j l (u.spending c.keep l t) (f (c.third l j t ch)) P) : Gives c S j l u (spend j t >>= f) P := by
  intro B log hB
  obtain ⟨rfl, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hB
  subst hc
  have : ∃ B' log', c.play (Witness.spend j t) (B, log) = (some (c.third B.batches j t (u.m.records t).c), B', log') ∧
      Sees c S j B.batches (u.spending c.keep B.batches t) B' log' := by
    show ∃ B' log', c.step (.spend j t) (B, log) = _ ∧ _
    unfold Spends at ok
    simp only [Scene.step, parties, real, eval_ite, eval_map, eval_bind, eval_pure, Scene.eval_seeds, pool_eq, nonce_eq, markAt_eq, e1, e4]
    rw [if_pos ok]
    by_cases hc : c.keep .marked
    · simp only [hc, if_true, Book.spendOn, Book.setRecord, Book.setMemory, update_self]
      refine ⟨_, _, rfl, rfl, ?_, e2, e3, e4, False.elim, e6, e7, e8, e9, e10⟩
      simp [Local.spending, hc, markAt_eq, e1]
    · simp only [hc, if_false, Book.setRecord, Book.setMemory, update_self]
      refine ⟨_, _, rfl, rfl, ?_, e2, e3, e4, False.elim, e6, e7, e8, e9, e10⟩
      simp [Local.spending, hc, e1]
  obtain ⟨B', log', e, hB'⟩ := this
  rw [play_ok e]
  exact h _ _ hB'
theorem Gives.spend_no {f : Vec 5 Fq × (Piece → Word) × (Piece → L.F) → Play L β} (no : ¬ Spends c l u t) (h : ∀ B log, Sees c S j l u B log → P (none, B, log)) :
    Gives c S j l u (Witness.spend j t >>= f) P := by
  intro B log hB
  have : c.play (Witness.spend j t) (B, log) = (none, B, log) := by
    show c.step (.spend j t) (B, log) = _
    unfold Spends at no
    simp only [Scene.step, parties, eval_ite, pool_eq, nonce_eq, markAt_eq, hB.shelf, hB.memory, hB.fixed]
    rw [if_neg no]; rfl
  rw [play_no this]
  exact h _ _ hB

/-- The test of order in step 4. -/
def Releases (c : Scene L) (l : Shelf L) (u : Local L) (t : Item) : Prop :=
  (u.m.records t).stage = .spent ∨ ((u.m.records t).stage = .fixed ∧ ((batchAt l t.1).rq.pool.form = .early ∨ ¬ c.keep .ordered))
theorem play_release (v : ModPair) (st) :
    c.play (release j t v) st = (Option.join (c.step (.release j t v) st).1, (c.step (.release j t v) st).2) := rfl
theorem Sees.closing {B log} (hB : Sees c S j l u B log) (an) :
    Sees c S j l (u.closing t) { B.setRecord j t { u.m.records t with stage := .closed } with answered := an } log := by
  obtain ⟨rfl, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hB
  exact ⟨rfl, by simp [Book.setRecord, Book.setMemory, Local.closing, e1], e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
/-- Step 4 on values that pass the test, where `r` is the record. -/
theorem Gives.release {v : ModPair} {r : Record L} {f : (Piece → L.F × L.F) → Play L β} (ok : Releases c l u t) (hr : u.m.records t = r)
    (pass : Passes c.pk.2 r.c (r.w1, v.2, v.1)) (h : Gives c S j l (u.closing t) (f (c.fourth l j t r v)) P) : Gives c S j l u (release j t v >>= f) P := by
  intro B log hB
  subst hr
  have : ∃ an, c.play (Witness.release j t v) (B, log) = (some (c.fourth l j t (u.m.records t) v),
      { B.setRecord j t { u.m.records t with stage := .closed } with answered := an }, log) := by
    have e : ∃ an, c.step (.release j t v) (B, log) = (some (some (c.fourth l j t (u.m.records t) v)),
        { B.setRecord j t { u.m.records t with stage := .closed } with answered := an }, log) := by
      unfold Releases at ok
      obtain rfl := hB.shelf
      rw [← hB.memory] at ok pass ⊢
      simp only [Scene.step, parties, real, eval_ite, eval_map, eval_bind, eval_pure, Scene.eval_seeds, pool_eq, nonce_eq]
      erw [if_pos ok, if_pos pass]
      exact ⟨_, by simp only [Book.setRecord, Book.setMemory, update_self, Option.getD_some]; rfl⟩
    obtain ⟨an, e⟩ := e
    exact ⟨an, by rw [play_release, e]; rfl⟩
  obtain ⟨an, e⟩ := this
  rw [play_ok e]
  exact h _ _ (hB.closing an)
theorem Gives.release_no {v : ModPair} {f : (Piece → L.F × L.F) → Play L β}
    (no : ¬ (Releases c l u t ∧ Passes c.pk.2 (u.m.records t).c ((u.m.records t).w1, v.2, v.1))) (h : ∀ B log, Sees c S j l (u.closing t) B log → P (none, B, log)) :
    Gives c S j l u (Witness.release j t v >>= f) P := by
  intro B log hB
  have : c.play (Witness.release j t v) (B, log) = (none, B.setRecord j t { u.m.records t with stage := .closed }, log) := by
    have e : ∃ o : Option (Option (Piece → L.F × L.F)), o.join = none ∧
        c.step (.release j t v) (B, log) = (o, B.setRecord j t { u.m.records t with stage := .closed }, log) := by
      obtain rfl := hB.shelf
      simp only [Scene.step, parties, eval_ite, pool_eq, hB.memory]
      by_cases ok : Releases c B.batches u t
      · have np := fun h => no ⟨ok, h⟩
        unfold Releases at ok
        erw [if_pos ok, if_neg np]
        exact ⟨some none, rfl, rfl⟩
      · unfold Releases at ok
        erw [if_neg ok]
        exact ⟨none, rfl, rfl⟩
    obtain ⟨o, ho, e⟩ := e
    rw [play_release, e, ho]
  rw [play_no this]
  exact h _ _ (hB.closing B.answered)
end Steps

/-! ## The set-up -/
/-- The dealer and the first evaluator list all of `S`. -/
def enrol (S : Finset ℕ) : Play L Unit := do
  let _ ← S.toList.mapM fun i => do tell (.list 0 i); tell (.list 1 i)
  pure ()
/-- A request in the given form with the helpers in the roles of their numbers, the fresh value `b` and the named streams. -/
def request (form : Form) (S : Finset ℕ) (plan : Plan) (b : ℕ) (streams : Seeds L) : Batch L := ⟨⟨⟨form, 1, S⟩, plan, fun _ => b, fun _ => b⟩, streams, 0⟩
/-- The batch `b` on the request `x`, where signer `j` is given the list plus `shift`. It gives the rows of both honest helpers, the outputs and the tokens. -/
def prepare (j b : ℕ) (x : Batch L) (olds : Item → Top × Word) (shift : Ix → High) : Play L (Rows L × Rows L × Outputs × (Ix → Word)) := do
  let dealt ← deal b
  let _ ← tell (.open j x.rq.pool x.rq.plan b)
  let _ ← tell (.ready 0 x.rq.pool x.rq.plan b)
  let _ ← tell (.begin 0 b olds)
  let y ← deliver 0 b
  accept j b (y.2.1.2 + shift) fun _ => y.2.2.2 j
  pure (dealt, y.1, y.2.1, y.2.2.1)
instance (S) : Sure (enrol (L := L) S).run := by unfold enrol; infer_instance
instance (j b x olds shift) : Sure (prepare (L := L) j b x olds shift).run := by unfold prepare; infer_instance
/-- Helper 2 is corrupt, and `S` has `T` signers of whom `j` alone is honest. All forms are served, and two attempts may take a message. -/
structure Cast (Γ : Setting) (S : Finset ℕ) (j : ℕ) : Prop where
  (corrupt : Γ.corrupt = 2) (honest : Γ.honest S = {j}) (size : #S = Γ.T) (forms : Γ.forms = Set.univ) (cap : 2 ≤ Γ.cap)
theorem Cast.mem {Γ : Setting} (h : Cast Γ S j) : j ∈ S ∧ j ∉ Γ.bad := mem_honest.1 (h.honest ▸ mem_singleton_self j)
theorem Cast.bad {Γ : Setting} (h : Cast Γ S j) {i : ℕ} (hi : i ∈ S) (e : i ≠ j) : i ∈ Γ.bad := by
  by_contra hb
  exact e (mem_singleton.1 (h.honest ▸ mem_honest.2 ⟨hi, hb⟩))
theorem Cast.few {Γ : Setting} (h : Cast Γ S j) : #{i ∈ S | i ∈ Γ.bad} < Γ.T :=
  h.size ▸ card_lt_card (filter_ssubset.2 ⟨j, h.mem.1, h.mem.2⟩)
/-- The setting with threshold `T`, where all signers below `T` but signer 0 are corrupt. -/
theorem cast_range {T : ℕ} (hT : 1 ≤ T) : Cast ⟨T, Set.univ, 2, {i | 0 < i ∧ i < T}, 2⟩ (range T) 0 :=
  ⟨rfl, by ext i; simp only [mem_honest, mem_range, Set.mem_setOf, mem_singleton]; omega, card_range T, rfl, le_rfl⟩

theorem play_enrol (few : #{i ∈ S | i ∈ c.Γ.bad} < c.Γ.T) : ∃ B, c.play (enrol S) ({}, []) = (some (), B, []) ∧ Sees c S j [] {} B [] := by
  let I (D : Finset ℕ) (st : Book L × Log) : Prop := ∃ d : Party → Desk, st = ({ helper := d }, []) ∧ (∀ h, h ≠ 2 → (d h).listed = D) ∧ (d 1).work = none
  have one (D) (hD : D ⊆ S) (i) (hi : i ∈ S) (st) (hs : I D st) : ∃ st', c.play (do tell (.list 0 i); tell (.list 1 i)) st = (some (), st') ∧ I (insert i D) st' := by
    obtain ⟨d, rfl, h1, h2⟩ := hs
    have ok : #{k ∈ insert i D | k ∈ c.Γ.bad} < c.Γ.T := (card_le_card (filter_subset_filter _ (insert_subset hi hD))).trans_lt few
    rw [play_ok (play_tell _ _), play_tell]
    simp only [Scene.step, parties, eval_pure, h1 0 (by decide), ok, if_true, Book.setDesk, update_of_ne (show (1 : Party) ≠ 0 by decide), h1 1 (by decide)]
    refine ⟨_, rfl, _, rfl, fun h hh => ?_, by simpa using h2⟩
    fin_cases h <;> simp_all
  have all (i : List ℕ) (hi : ∀ k ∈ i, k ∈ S) (D) (hD : D ⊆ S) (st) (hs : I D st) :
      ∃ v st', c.play (i.mapM fun i => do tell (.list 0 i); tell (.list 1 i)) st = (some v, st') ∧ I (D ∪ i.toFinset) st' := by
    induction i generalizing D st with
    | nil => exact ⟨_, _, rfl, by simpa using hs⟩
    | cons k i ih =>
      obtain ⟨st', e, h'⟩ := one D hD k (hi k (by simp)) st hs
      obtain ⟨v, st'', e', h''⟩ := ih (fun x hx => hi x (by simp [hx])) _ (insert_subset (hi k (by simp)) hD) _ h'
      exact ⟨_, _, by rw [List.mapM_cons, play_ok e, play_ok e']; rfl, by rwa [List.toFinset_cons, union_insert, ← insert_union]⟩
  obtain ⟨v, st, e, d, rfl, h1, h2⟩ := all S.toList (by simp) ∅ (empty_subset _) _ ⟨fun _ => {}, rfl, fun _ _ => rfl, rfl⟩
  refine ⟨_, by rw [enrol, play_ok e]; rfl, rfl, rfl, rfl, fun _ => rfl, by simp, fun _ => rfl, fun h hh => ?_, h2, by simp, by simp, id⟩
  simp [h1 h hh]
/-- A player that begins with the lists. -/
theorem Gives.enrol {f : Unit → Play L β} (few : #{i ∈ S | i ∈ c.Γ.bad} < c.Γ.T) (h : Gives c S j [] {} (f ()) P) : P (c.play (enrol S >>= f) ({}, [])) := by
  obtain ⟨B, e, hB⟩ := play_enrol (c := c) (j := j) few
  rw [play_ok e]
  exact h _ _ hB
theorem Gives.name {b : ℕ} {x : Batch L} {f : Unit → Play L β} (new : l.lookup b = none)
    (old : ∀ ν ∈ x.rq.plan.old, (l.lookup ν.1).isSome ∧ (batchAt l ν.1).rq.pool = x.rq.pool) (h : Gives c S j (l ++ [(b, x)]) {} (f ()) P) :
    Gives c S j l {} (tell (.name b x) >>= f) P := by
  intro B log hB
  obtain ⟨rfl, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hB
  rw [play_ok (play_tell _ _)]
  have : c.step (.name b x) (B, log) = ((), { B with batches := B.batches ++ [(b, x)] }, log) := by
    simp only [Scene.step, parties, eval_pure, Book.name]
    rw [if_pos ⟨by simp [Book.Named, new], old⟩]
  rw [this]
  exact h _ _ ⟨rfl, e1, e2, e3, e4, e5, e6, e7, e8, by simp, e10⟩
section Batch
variable {b : ℕ} {form : Form} {plan : Plan} {σ : Seeds L}
theorem Gives.deal {f : Rows L → Play L β} (hb : l.lookup b = some (request form S plan b σ)) (hc : c.Γ.corrupt = 2) (fits : Fits c.Γ c.keep ⟨form, 1, S⟩ plan)
    (size : c.keep .threshold → c.Γ.T ≤ #S) (h : Gives c S j l u (f (c.rows l b 0)) P) : Gives c S j l u (deal b >>= f) P := by
  intro B log hB
  have e : B.batch b = request form S plan b σ := by simp [Book.batch, hB.shelf, hb]
  have : c.play (Witness.deal b) (B, log) = (some (c.rows l b 0), B, log) := by
    show c.step (.deal b) (B, log) = _
    simp only [Scene.step, parties, eval_ite, eval_map, Scene.eval_rows, Book.pool, Book.plan, e, hB.shelf]
    exact if_pos ⟨by simp [Book.Named, hB.shelf, hb], by rw [hc]; exact (by decide : (0 : Party) ≠ 2), fits, size, hB.listed 0 (by decide)⟩
  rw [play_ok this]
  exact h _ _ hB
theorem Gives.deal_no {f : Rows L → Play L β} (hb : l.lookup b = some (request form S plan b σ))
    (no : ¬ (Fits c.Γ c.keep ⟨form, 1, S⟩ plan ∧ (c.keep .threshold → c.Γ.T ≤ #S))) (h : ∀ B log, Sees c S j l u B log → P (none, B, log)) :
    Gives c S j l u (Witness.deal b >>= f) P := by
  intro B log hB
  have e : B.batch b = request form S plan b σ := by simp [Book.batch, hB.shelf, hb]
  have : c.play (Witness.deal b) (B, log) = (none, B, log) := by
    show c.step (.deal b) (B, log) = _
    simp only [Scene.step, parties, eval_ite, Book.pool, Book.plan, e]
    exact if_neg fun h => no ⟨h.2.2.1, h.2.2.2.1⟩
  rw [play_no this]
  exact h _ _ hB
/-- The tokens of the first evaluator on the new nonces of the batch `b`. -/
def Scene.tokens (c : Scene L) (l : Shelf L) (b : ℕ) : Ix → Word := fun n =>
  if n.val < (batchAt l b).rq.plan.fresh then c.g (.mac (.token 1 (b, n) ((c.outputs l b).1 n))) else 0
/-- The verdict on the true list passes on the list plus `shift`. -/
def Scene.Takes (c : Scene L) (l : Shelf L) (j b : ℕ) (shift : Ix → High) : Prop :=
  c.g (.mac (verdictOn c.keep b 0 j (c.outputs l b).2)) = c.g (.mac (verdictOn c.keep b 0 j ((c.outputs l b).2 + shift)))
theorem Gives.prepareFor' {olds shift} {f : Rows L × Rows L × Outputs × (Ix → Word) → Play L β} (hb : l.lookup b = some (request form S plan b σ))
    (hc : c.Γ.corrupt = 2) (hh : c.Γ.honest S = {j}) (hs : #S = c.Γ.T) (fits : Fits c.Γ c.keep ⟨form, 1, S⟩ plan) (new : u.m.lists b = none)
    (old : ∀ ν ∈ plan.old, ν ∈ u.m.held ∧ u.m.mark ν = none ∧ olds ν = ((c.outputs l ν.1).1 ν.2, c.g (.mac (.token 1 ν ((c.outputs l ν.1).1 ν.2)))))
    (h : c.Takes l j b shift → Gives c S j l (u.accepted l b ((c.outputs l b).2 + shift)) (f (c.rows l b 0, c.rows l b 1, c.outputs l b, c.tokens l b)) P)
    (h' : ¬ c.Takes l j b shift → ∀ B log, P (none, B, log)) : Gives c S j l u (prepare j b (request form S plan b σ) olds shift >>= f) P := by
  have hj : j ∈ S := (mem_honest.1 (hh ▸ mem_singleton_self j)).1
  refine .assoc (.deal hb hc fits (fun _ => hs.ge) ?_)
  intro B log hB
  obtain ⟨rfl, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hB
  have eb : batchAt B.batches b = request form S plan b σ := by simp [batchAt, Book.batch, hb]
  have named : (B.batches.lookup b).isSome := by simp [hb]
  have n1 : b ∉ B.drawn (.inl 1) := fun h => e8 b (.inl h) new
  have n2 : b ∉ B.drawn (.inr j) := fun h => e8 b (.inr h) new
  have c1 : (1 : Party) ≠ c.Γ.corrupt := by rw [hc]; decide
  let pool : Pool := ⟨form, 1, S⟩
  let B₁ : Book L := (B.setMemory j { u.m with waiting := some (pool, plan, b) }).draw (.inr j) b
  let B₂ : Book L := (B₁.setDesk 1 { B.helper 1 with waiting := some (pool, plan, b) }).draw (.inl 1) b
  let tk : List (Mac × Word) := plan.old.map fun ν => (Mac.token 1 ν (olds ν).1, (olds ν).2)
  let B₃ : Book L := { B₂.setDesk 1 { B.helper 1 with waiting := none, work := some b } with slip := B.slip ∨ ∃ x ∈ tk, x.1 ∉ B.given }
  let out := c.outputs B.batches b
  let B₄ : Book L := { B₃.setDesk 1 { B.helper 1 with waiting := none, work := none } with
    given := B.given ∪ (fun n : Ix => Mac.token 1 (b, n) (out.1 n)) '' {n | n.val < plan.fresh} ∪ (fun i => verdictOn c.keep b 0 i out.2) '' S }
  have s1 : c.step (.open j pool plan b) (B, log) = (True, B₁, log) := by
    simp only [Scene.step, parties, eval_pure, e1]
    exact if_pos ⟨n2, by rw [hh]; exact mem_singleton_self j, fits, fun ν hν => ⟨(old ν hν).1, (old ν hν).2.1⟩⟩
  have s2 : c.step (.ready 0 pool plan b) (B₁, log) = (True, B₂, log) := by
    simp only [Scene.step, parties, eval_pure]
    exact if_pos ⟨by simpa [B₁, Book.draw, Book.setMemory, pool] using n1, e7, c1, fits, fun _ => hs.ge, e6 1 (by decide)⟩
  have h2 : B₂.helper 1 = { B.helper 1 with waiting := some (pool, plan, b) } := by simp [B₂, Book.setDesk, Book.draw]
  have s3 : c.step (.begin 0 b olds) (B₂, log) = (True, B₃, log) := by
    have e : B₂.batch b = request form S plan b σ := eb
    simp only [Scene.step, parties, eval_ite, eval_bind, eval_pure, Source.hold, eval_map, eval_mapM, real, e]
    erw [h2, if_pos ⟨named, rfl, c1, fits, fun _ => hs.ge, by erw [h2]; exact e6 1 (by decide)⟩, if_pos]
    · rfl
    · simp only [List.forall_mem_map]
      exact fun ν hν => by rw [(old ν hν).2.2]; rfl
  have h3 : B₃.helper 1 = { B.helper 1 with waiting := none, work := some b } := by simp [B₃, Book.setDesk]
  have s4 : ∃ v : ℕ → Word, c.step (.deliver 0 b) (B₃, log) = (some (c.rows B.batches b 1, out, c.tokens B.batches b, v), B₄, log) ∧
      v j = c.g (.mac (verdictOn c.keep b 0 j out.2)) := by
    have e : B₃.pool b = pool := congrArg (·.rq.pool) eb
    have e' : B₃.plan b = plan := congrArg (·.rq.plan) eb
    simp only [Scene.step, parties, eval_ite, eval_bind, eval_pure, eval_each, eval_mapM, eval_map, Scene.eval_outputs, Scene.eval_rows, e, e']
    erw [h3, if_pos rfl]
    refine ⟨_, Prod.ext (congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))) rfl, ?_⟩
    · funext n
      simp only [Scene.tokens, eb]
      rfl
    · have : ∀ (i : List ℕ) (w : ℕ → Word), j ∈ i → (i.map fun k => (k, w k)).lookup j = some (w j) := fun i w hi => by
        induction i with
        | nil => simp at hi
        | cons k i ih =>
          by_cases e : j = k
          · simp [e]
          · simpa [List.lookup_cons, beq_false_of_ne e] using ih (by simpa [e] using hi)
      exact congrArg (·.getD 0) (this S.toList _ (mem_toList.2 hj))
  obtain ⟨v, s4, hv⟩ := s4
  have m4 : B₄.signer j = { u.m with waiting := some (pool, plan, b) } := update_self ..
  have s5 : c.step (.accept j b (out.2 + shift) fun _ => v j) (B₄, log) = if c.Takes B.batches j b shift then
      (True, B₄.setMemory j (u.accepted B.batches b (out.2 + shift)).m, log) else (False, B₄.setMemory j { u.m with waiting := none }, log) := by
    have e : B₄.batch b = request form S plan b σ := eb
    have e' : ([0, 1].filter fun e : Fin 2 => (1 : Roles) (roleOf e) ≠ c.Γ.corrupt) = [0] := by rw [hc]; decide
    simp only [Scene.step, parties, eval_ite, eval_bind, eval_pure, Source.hold, eval_map, eval_mapM, real, e, m4]
    erw [if_pos ⟨named, rfl⟩, e']
    refine if_congr ?_ ?_ rfl
    · simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq, hv]
      rfl
    · simp only [Local.accepted, eb, request]
  simp only [LawfulMonad.bind_assoc]
  erw [play_ok (play_tell _ _), s1, play_ok (play_tell _ _), s2, play_ok (play_tell _ _), s3, play_ok (p := deliver 0 b) s4]
  have s6 : c.play (accept j b (out.2 + shift) fun _ => v j) (B₄, log) = _ :=
    congrArg (fun r : Prop × Book L × Log => ((if r.1 then some () else none : Option Unit), r.2)) s5
  by_cases ht : c.Takes B.batches j b shift
  · simp only [ht, if_true] at s6
    erw [play_ok s6]
    refine h ht _ _ ⟨rfl, update_self .., e2, e3, e4, e5, fun k hk => ?_, by simp [B₄, Book.setDesk, Book.setMemory], fun k hk => ?_, fun ν hν => ?_, ?_⟩
    · by_cases e : k = 1
      · subst e; simpa [B₄, Book.setDesk, Book.setMemory] using e6 1 hk
      · simpa [B₄, B₃, B₂, B₁, Book.setDesk, Book.setMemory, Book.draw, e] using e6 k hk
    · by_cases e : k = b
      · simp [Local.accepted, e]
      · simpa [Local.accepted, e] using e8 k (by simpa [B₄, B₃, B₂, B₁, Book.setDesk, Book.setMemory, Book.draw, e] using hk)
    · rcases hν with hν | ⟨rfl, hν⟩
      · exact .inl (.inl (e9 ν hν))
      · exact .inl (.inr ⟨ν.2, by rwa [eb] at hν, rfl⟩)
    · rintro (h | ⟨x, hx, h⟩)
      · exact e10 h
      · obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hx
        exact h (by rw [(old ν hν).2.2]; exact e9 ν (old ν hν).1)
  · simp only [ht, if_false] at s6
    erw [play_no s6]
    exact h' ht _ _
theorem Gives.prepare' {olds shift} {f : Rows L × Rows L × Outputs × (Ix → Word) → Play L β} (hb : l.lookup b = some (request form S plan b σ))
    (cast : Cast c.Γ S j) (fits : Fits c.Γ c.keep ⟨form, 1, S⟩ plan) (new : u.m.lists b = none)
    (old : ∀ ν ∈ plan.old, ν ∈ u.m.held ∧ u.m.mark ν = none ∧ olds ν = ((c.outputs l ν.1).1 ν.2, c.g (.mac (.token 1 ν ((c.outputs l ν.1).1 ν.2)))))
    (h : c.Takes l j b shift → Gives c S j l (u.accepted l b ((c.outputs l b).2 + shift)) (f (c.rows l b 0, c.rows l b 1, c.outputs l b, c.tokens l b)) P)
    (h' : ¬ c.Takes l j b shift → ∀ B log, P (none, B, log)) : Gives c S j l u (prepare j b (request form S plan b σ) olds shift >>= f) P :=
  .prepareFor' hb cast.corrupt cast.honest cast.size fits new old h h'
/-- A batch whose true list is given to the signer. -/
theorem Gives.prepare {olds} {f : Rows L × Rows L × Outputs × (Ix → Word) → Play L β} (hb : l.lookup b = some (request form S plan b σ))
    (cast : Cast c.Γ S j) (fits : Fits c.Γ c.keep ⟨form, 1, S⟩ plan) (new : u.m.lists b = none)
    (old : ∀ ν ∈ plan.old, ν ∈ u.m.held ∧ u.m.mark ν = none ∧ olds ν = ((c.outputs l ν.1).1 ν.2, c.g (.mac (.token 1 ν ((c.outputs l ν.1).1 ν.2)))))
    (h : Gives c S j l (u.accepted l b (c.outputs l b).2) (f (c.rows l b 0, c.rows l b 1, c.outputs l b, c.tokens l b)) P) :
    Gives c S j l u (prepare j b (request form S plan b σ) olds 0 >>= f) P :=
  .prepare' hb cast fits new old (fun _ => by rwa [add_zero]) fun no => absurd (by rw [Scene.Takes, add_zero]) no
theorem Gives.prepareFor {olds} {f : Rows L × Rows L × Outputs × (Ix → Word) → Play L β} (hb : l.lookup b = some (request form S plan b σ))
    (hc : c.Γ.corrupt = 2) (hh : c.Γ.honest S = {j}) (hs : #S = c.Γ.T) (fits : Fits c.Γ c.keep ⟨form, 1, S⟩ plan) (new : u.m.lists b = none)
    (old : ∀ ν ∈ plan.old, ν ∈ u.m.held ∧ u.m.mark ν = none ∧ olds ν = ((c.outputs l ν.1).1 ν.2, c.g (.mac (.token 1 ν ((c.outputs l ν.1).1 ν.2)))))
    (h : Gives c S j l (u.accepted l b (c.outputs l b).2) (f (c.rows l b 0, c.rows l b 1, c.outputs l b, c.tokens l b)) P) :
    Gives c S j l u (Witness.prepare j b (request form S plan b σ) olds 0 >>= f) P :=
  .prepareFor' hb hc hh hs fits new old (fun _ => by rwa [add_zero]) fun no => absurd (by rw [Scene.Takes, add_zero]) no
theorem Gives.prepare_no {olds shift} {f : Rows L × Rows L × Outputs × (Ix → Word) → Play L β} (hb : l.lookup b = some (request form S plan b σ))
    (no : ¬ Fits c.Γ c.keep ⟨form, 1, S⟩ plan) (h : ∀ B log, Sees c S j l u B log → P (none, B, log)) :
    Gives c S j l u (Witness.prepare j b (request form S plan b σ) olds shift >>= f) P := .assoc (.deal_no hb (fun h => no h.1) h)
end Batch

end StagedHelpers.Witness
