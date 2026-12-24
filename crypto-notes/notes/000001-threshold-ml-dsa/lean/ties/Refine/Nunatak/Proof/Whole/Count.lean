import Refine.Nunatak.Statement.Whole
import Refine.Nunatak.Proof.Game.Count
/-! # The counts of the forger's asks -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function Finset
open _root_.Nunatak.Engine (Call FAsk)
open Refine.Nunatak.Engine Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (leaves_bind leaves_mono leaves_true leaves_map)
open nunatak (Abort)

abbrev Asks := (world.Q ⊕ Call gfField etaMac) ⊕ Batch.Ask
variable {α β : Type}

/-! ## Marked asks -/

def Cost (o : Asks → Bool) (k : ℕ) (x : Act α) : Prop := ∀ B, (x.run.run B).Calls o k
section Cost
variable {o : Asks → Bool} {k : ℕ}
theorem Cost.bind {x : Act α} {f : α → Act β} (a : ℕ) {b : ℕ} (h : Cost o a x) (hf : ∀ r, Cost o b (f r)) (l : a + b ≤ k := by omega) :
    Cost o k (x >>= f) := fun B => by
  rw [ex_bind]
  refine (h B).bind_le (fun r => ?_) l
  rcases r with ⟨_ | r, B'⟩
  exacts [trivial, hf r B']
theorem Cost.zero {x : Act α} {f : α → Act β} (h : Cost o 0 x) (hf : ∀ r, Cost o k (f r)) : Cost o k (x >>= f) := .bind 0 h hf
theorem Cost.pure (a : α) : Cost o k (pure a : Act α) := fun _ => trivial
theorem Cost.throw (e) : Cost o k (throw e : Act α) := fun _ => trivial
theorem Cost.refuse (e) : Cost o k (refuse e : Act α) := fun _ => trivial
theorem Cost.stop (e) (f : α → Act β) : Cost o k (MonadExcept.throw e >>= f) := fun _ => trivial
theorem Cost.stop' (e) (f : α → Act β) : Cost o k (Batch.refuse e >>= f) := fun _ => trivial
theorem Cost.get : Cost o k (get : Act Books) := fun _ => trivial
theorem Cost.modify (f) : Cost o k (modify f : Act PUnit) := fun _ => trivial
theorem Cost.given (x : Option α) : Cost o k (given x) := by cases x <;> exact fun _ => trivial
theorem Cost.asks {x} (h : (o (.inr x)).toNat ≤ k) : Cost o k (asks x) := fun _ => ⟨h, fun _ => trivial⟩
theorem Cost.nameOf {rq} (h : (o (.inl (.inr (.sid rq)))).toNat ≤ k) : Cost o k (nameOf rq) := fun _ => ⟨h, fun _ => trivial⟩
theorem Cost.note (p f) : Cost o k (note p f) := fun _ => trivial
theorem Cost.enter (p s) : Cost o k (enter p s) := fun _ => trivial
theorem Cost.see (p s) : Cost o k (see p s) := fun _ => trivial
theorem Cost.newRun : Cost o k newRun := fun _ => trivial
theorem Cost.outOfTurn (p) : Cost o k (outOfTurn p : Act α) := fun _ => trivial
theorem Cost.holdsOld (p plan) : Cost o k (holdsOld p plan) := Cost.get.zero fun _ => by split; exacts [.refuse _, .pure _]
theorem Cost.idle (p) : Cost o k (Batch.idle p) := Cost.get.zero fun _ => by split; exacts [.pure _, .pure _, .refuse _]
theorem Cost.tryCatch {x : Act α} {f} (h : Cost o k x) (hf : ∀ e, Cost o 0 (f e)) : Cost o k (tryCatch x f) := fun B => by
  show Prog.Calls o ((x.run.run B) >>= _) k
  refine (h B).bind_le (b := 0) (fun r => ?_) le_rfl
  rcases r with ⟨e | r, B'⟩
  exacts [hf e B', trivial]
/-- Bounds on the marks of each kind of ask. -/
structure Marks (o : Asks → Bool) (start join adopt deal part bytes key sid : ℕ) : Prop where
  start : ∀ m, (o (.inr (.pass (.start m) rfl))).toNat ≤ start
  join : ∀ m n, (o (.inr (.pass (.join m n) rfl))).toNat ≤ join
  adopt : ∀ r n, (o (.inr (.pass (.adopt r n) rfl))).toNat ≤ adopt
  deal : ∀ r a b, (o (.inr (.pass (.deal r a b) rfl))).toNat ≤ deal
  part : ∀ r x t, (o (.inr (.part r x t))).toNat ≤ part
  bytes : ∀ r x, (o (.inr (.bytes r x))).toNat ≤ bytes
  key : ∀ r, (o (.inr (.pass (.onlineKey r) rfl))).toNat ≤ key
  sid : ∀ rq, (o (.inl (.inr (.sid rq)))).toNat ≤ sid
variable {k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ : ℕ} (M : Marks o k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈)
include M
theorem Marks.unseen (p rq) : Cost o k₈ (unseen p rq) :=
  .bind k₈ (b := 0) (.nameOf (M.sid _)) fun _ => Cost.get.zero fun _ => by split; exacts [.refuse _, .pure _]
theorem Marks.begin (p plan) : Cost o k₁ (begin p plan) := by
  refine (Cost.idle p).zero fun _ => ?_
  split
  swap; exact .refuse _
  dsimp only
  split
  · exact .stop' _ _
  · exact (Cost.holdsOld _ _).zero fun _ => .bind k₁ (b := 0) (.asks (M.start _)) fun _ =>
      (Cost.given _).zero fun _ => Cost.newRun.zero fun _ => (Cost.enter _ _).zero fun _ => .pure _
theorem Marks.ask (tr p x) : Cost o k₃ (ask tr p x) := by
  refine Cost.get.zero fun _ => ?_
  split
  swap; exact .outOfTurn _
  split
  · exact fun _ => trivial
  · exact (Cost.enter _ _).zero fun _ => .bind k₃ (b := 0) (.asks (M.adopt ..)) fun _ =>
      (Cost.given _).zero fun _ => (Cost.enter _ _).zero fun _ => .pure _
theorem Marks.deals (tr p roles x) : Cost o k₄ (Batch.deal tr p roles x) := by
  unfold Batch.deal
  dsimp only
  split
  · exact .stop' _ _
  split
  swap; exact .refuse _
  split
  · exact .stop' _ _
  refine .bind k₄ (b := 0) (.asks (M.deal ..)) fun _ => ?_
  split
  exacts [.pure _, .refuse _]
theorem Marks.dealt (p x) : Cost o (k₈ + k₅) (dealt p x) := by
  refine Cost.get.zero fun _ => ?_
  split
  swap; exact .outOfTurn _
  refine (Cost.enter _ _).zero fun _ => .bind k₈ (b := k₅) (M.unseen _ _) fun _ => ?_
  split
  swap; exact .refuse _
  refine (Cost.holdsOld _ _).zero fun _ => ?_
  dsimp only
  split
  · exact .stop _ _
  · exact .bind k₅ (b := 0) (.asks (M.part ..)) fun _ => (Cost.given _).zero fun _ =>
      (Cost.given _).zero fun _ => (Cost.see _ _).zero fun _ => (Cost.enter _ _).zero fun _ => .pure _
theorem Marks.joins (p roles x) : Cost o k₂ (Batch.join p roles x) := by
  refine (Cost.idle p).zero fun _ => ?_
  split
  swap; exact .refuse _
  dsimp only
  split
  · exact .stop' _ _
  · exact (Cost.holdsOld _ _).zero fun _ => .bind k₂ (b := 0) (.asks (M.join ..)) fun _ =>
      (Cost.given _).zero fun _ => Cost.newRun.zero fun _ => (Cost.enter _ _).zero fun _ => .pure _
theorem Marks.after (p run plan rq sid out) : Cost o k₇ (after p run plan rq sid out) := by
  unfold Batch.after
  dsimp only
  have last {k} : Cost o k (do
      modify fun B : Books => { B with notes := { B.notes with kept := (b64Bytes sid, p) :: B.notes.kept } }
      match keep (b64Bytes sid) plan ((← get).notes.party p) with
      | .ok n => do note p fun _ => n; pure out.1
      | .error e => do Batch.refuse e; pure out.1) :=
    (Cost.modify _).zero fun _ => Cost.get.zero fun _ => by split; exacts [(Cost.note _ _).zero fun _ => .pure _, .stop' _ _]
  split
  · refine Cost.get.zero fun _ => ?_
    split
    · exact .bind k₇ (b := 0) (.asks (M.key _)) fun _ => (Cost.given _).zero fun _ => (Cost.modify _).zero fun _ => last
    · exact last
  · exact (Cost.enter _ _).zero fun _ => .pure _
theorem Marks.exchange (p x) : Cost o (k₈ + k₅ + k₆ + k₇) (Batch.exchange p x) := by
  unfold Batch.exchange
  dsimp only
  have ends {drop : Note → Note} {body : Act (Option Bytes)} (h : Cost o (k₈ + k₅ + k₆ + k₇) body) : Cost o (k₈ + k₅ + k₆ + k₇) (do
      enter p none
      let r ← tryCatch body fun e => do note p (Note.forget ∘ drop); throw e
      note p Note.forget
      pure r) := (Cost.enter _ _).zero fun _ => .bind _ (b := 0) (h.tryCatch fun _ => (Cost.note _ _).zero fun _ => .throw _)
    fun _ => (Cost.note _ _).zero fun _ => .pure _
  refine Cost.get.zero fun _ => ?_
  split
  · refine ends (.bind k₈ (b := k₅ + k₆ + k₇) (M.unseen _ _) fun _ => (Cost.holdsOld _ _).zero fun _ => ?_)
    split
    swap; exact .refuse _
    split
    · exact .stop _ _
    · exact .bind k₅ (b := k₆ + k₇) (.asks (M.part ..)) fun _ => (Cost.given _).zero fun _ =>
        .bind k₆ (b := k₇) (.asks (M.bytes ..)) fun _ => (Cost.given _).zero fun _ => (Cost.see _ _).zero fun _ => M.after _ _ _ _ _ _
  · exact ends (.bind k₆ (b := k₇) (.asks (M.bytes ..)) fun _ => (Cost.given _).zero fun _ => M.after _ _ _ _ _ _)
  · exact .outOfTurn _
end Cost

section Price
variable {o : Asks → Bool} {k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ : ℕ} (M : Marks o k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈) (c : Corruption) (mac : Mac) (k : Key)
theorem cost_play {prog : Act α} {n} (h : Cost o n prog) (p len B) : (play c k p len B prog).Calls o n := by
  unfold play; split; exacts [(h B).map, trivial]
theorem cost_spare (B) (r : α × Books) : (spare B r).Calls o 0 := by unfold spare; split; exacts [fun _ => trivial, trivial]
theorem cost_signing (hs : ∀ x, o (.inr (.pass (.sign x) rfl)) = false) (q : Below α) : (signing q).Calls o 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0)
    (fun | .inl y => y.elim | .inr x => Prog.Calls.call_zero (hs x) _) (Prog.Calls.none q 0)
/-- The marked asks of a move. -/
def price (o : Asks → Bool) (k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ : ℕ) : Move → ℕ
  | .begin .. => k₁ | .ask .. => k₃ | .deal .. => k₄ | .dealt .. => k₈ + k₅ | .join .. => k₂
  | .exchange .. => k₈ + k₅ + k₆ + k₇ | .step _ => 0
  | .oracle z => (o (.inl (.inr z))).toNat | .hash y => (o (.inr (.hash y))).toNat
include M in
theorem cost_batch (m : Move) (B) (h : ∀ s, m = .step s → (relay c mac k m B).Calls o 0) :
    (relay c mac k m B).Calls o (price o k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ m) := by
  cases m with
  | begin p plan => exact (cost_play c k (M.begin p plan) ..).map.bind fun _ => cost_spare ..
  | ask p x => exact (cost_play c k (M.ask _ _ _) ..).map
  | deal p roles x => exact (cost_play c k (M.deals _ _ _ _) ..).map
  | dealt p x => exact (cost_play c k (M.dealt _ _) ..).map
  | join p roles x => exact (cost_play c k (M.joins _ _ _) ..).map.bind fun _ => cost_spare ..
  | exchange p x => exact (cost_play c k (M.exchange _ _) ..).map
  | step s => exact h s rfl
  | oracle z => exact (Prog.Calls.call (o := o) _).map
  | hash y => exact (Prog.Calls.call (o := o) _).map
include M in
theorem counts_of (hs : ∀ x, o (.inr (.pass (.sign x) rfl)) = false) {u : Move → Bool} (j : ℕ)
    (h : ∀ m, price o k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ m ≤ j * (u m).toNat) (A : Adversary Code.Output) {n} (hA : ∀ x, (A.rest x).Calls u n) (x) :
    ((toWire c mac A).rest x).Calls o (j * n) := by
  refine (Prog.Calls.serve (fun m B => (cost_batch M c mac _ m B ?_).mono (h m)) (hA _) _).map
  rintro s rfl
  simp only [relay]
  cases long s
  exacts [(cost_signing hs _).bind fun _ => .pure _ 0, trivial]
end Price

/-! ## Signing requests -/

def request : Asks → Bool | .inr (.pass (.sign y) _) => y.isRequest | _ => false
/-- At most n requests on any answers, and each result meets P with what is left of n. -/
def Sp : Above α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw _ k, n, P => ∀ b, Sp (k b) n P
  | .ask x k, n, P => (request x).toNat ≤ n ∧ ∀ r, Sp (k r) (n - (request x).toNat) P
theorem Sp.bind {p : Above α} {n P} {f : α → Above β} {Q} (h : Sp p n P) (hf : ∀ a m, P a m → Sp (f a) m Q) : Sp (p >>= f) n Q := by
  induction p generalizing n with
  | ret a => exact hf a n h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Sp.calls {p : Above α} {n P} (h : Sp p n P) : p.Calls request n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem sp_free {p : Above α} {P : α → Prop} (h : p.Calls request 0) (l : Leaves P p) (n) : Sp p n fun a m => m = n ∧ P a := by
  induction p with
  | ret a => exact ⟨rfl, l⟩
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih =>
    have e : (request x).toNat = 0 := Nat.le_zero.1 h.1
    exact ⟨e ▸ Nat.zero_le _, fun r => by rw [e]; exact ih r (by simpa [e] using h.2 r) (l r)⟩
theorem sp_signing {q : Below α} {n P} (h : Code.Spends true q n P) : Sp (signing q) n P := by
  induction q generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with y | x
    · exact y.elim
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- The attempts of a stage's plan. -/
def weight : Option Batch.Stage → ℕ
  | none => 0
  | some (.begun _ plan ..) | some (.asked _ plan _) | some (.joined _ plan _) | some (.running _ plan ..) => plan.attempts.val.length
def unused (N : Notes) : ℕ := ∑ p, (N.party p).attempts.countP (!·.used)
/-- The attempts that are not used yet, and those of the batches in work. -/
def ahead (B : Books) : ℕ := unused B.notes + ∑ p, weight (B.stage p)
theorem sum_update {γ : Type} (f : Party → γ) (g : γ → ℕ) (p : Party) (v : γ) : ∑ q, g (update f p v q) + g (f p) = ∑ q, g (f q) + g v := by
  rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ (fun q => g (f q)) (mem_univ p), update_self,
    sum_congr rfl fun q h => by rw [update_of_ne (ne_of_mem_erase h)]]
  omega
def Tri (P : Books → Prop) (x : Act α) (Q : Books → Prop) : Prop := ∀ B, P B → Leaves (Q ·.2) (x.run.run B)
section Tri
variable {P Q S : Books → Prop} {n e : ℕ} {p : Party}
theorem Tri.bind {x : Act α} {f : α → Act β} (h : Tri P x S) (l : ∀ B, S B → Q B) (hf : ∀ a, Tri S (f a) Q) : Tri P (x >>= f) Q :=
  fun B i => by
    rw [ex_bind]
    refine leaves_bind (h B i) fun r j => ?_
    rcases r with ⟨_ | a, B'⟩
    exacts [l _ j, hf a B' j]
theorem Tri.read {f : Books → Act β} (hf : ∀ B₀, Tri (fun B => B = B₀ ∧ P B) (f B₀) Q) : Tri P (get >>= f) Q := fun B i => hf B B ⟨rfl, i⟩
theorem Tri.weaken {x : Act α} {P'} (h : Tri P x Q) (l : ∀ B, P' B → P B) : Tri P' x Q := fun B i => h B (l B i)
theorem Tri.post {x : Act α} {Q'} (h : Tri P x Q) (l : ∀ B, Q B → Q' B) : Tri P x Q' := fun B i => leaves_mono (h B i) fun _ => l _
theorem Tri.asks (x) : Tri P (asks x) P := fun _ i _ => i
theorem Tri.given (x : Option α) : Tri P (given x) P := by cases x <;> exact fun _ i => i
theorem Tri.unseen (rq) : Tri P (unseen p rq) P :=
  Tri.bind (S := P) (fun _ i _ => i) (fun _ => id) fun _ => Tri.read fun _ => by split <;> exact fun _ i => i.2
theorem Tri.holdsOld (plan) : Tri P (holdsOld p plan) P := Tri.read fun _ => by split <;> exact fun _ i => i.2
theorem Tri.idle : Tri P (Batch.idle p) P := Tri.read fun _ => by split <;> exact fun _ i => i.2
/-- e more than the attempts ahead fit in n. -/
def Fit (n e : ℕ) (B : Books) : Prop := ahead B + e ≤ n
theorem Fit.less {B} (h : Fit n e B) : Fit n 0 B := by unfold Fit at *; omega
theorem tri_see (s) : Tri (Fit n e) (see p s) (Fit n e) := fun _ i => i
theorem tri_newRun : Tri (Fit n e) newRun (Fit n e) := fun _ i => i
theorem Tri.ret (a : α) : Tri P (pure a : Act α) P := fun _ i => i
theorem tri_same {f : Books → Books} (h : ∀ B, ahead (f B) = ahead B) : Tri (Fit n e) (modify f : Act PUnit) (Fit n e) :=
  fun B i => show ahead (f B) + e ≤ n from h B ▸ i
theorem tri_note {f : Note → Note} {d : ℕ} (h : ∀ m, (f m).attempts.countP (!·.used) ≤ m.attempts.countP (!·.used) + d) :
    Tri (Fit n (e + d)) (note p f) (Fit n e) := fun B i => by
  have a := sum_update B.notes.party (fun m : Note => m.attempts.countP (!·.used)) p (f (B.notes.party p))
  have b := h (B.notes.party p)
  show Fit n e _
  unfold Fit ahead unused at *
  dsimp only at a ⊢
  omega
theorem tri_enter (s) {s₀} : Tri (fun B => weight (B.stage p) = s₀ ∧ ahead B + e + weight s ≤ n + s₀) (enter p s) (Fit n e) :=
  Tri.bind (S := Fit n e) (fun B i => by
    have a := sum_update B.stage weight p s
    show Fit n e _
    unfold Fit ahead at *
    dsimp only
    omega) (fun _ => id) fun _ => tri_note (d := 0) fun _ => le_rfl
theorem tri_leave {B₀ : Books} {s} (h : B₀.stage p = some s) (w : ℕ) (hw : weight (some s) = w := by rfl) :
    Tri (fun B => B = B₀ ∧ Fit n 0 B) (enter p none) (Fit n w) :=
  (tri_enter (s₀ := w) none).weaken fun B i => ⟨by rw [i.1, h, hw], by have := i.2; unfold Fit at this; simp only [weight]; omega⟩
theorem tri_come (s) (h : weight s ≤ e := by exact le_rfl) : Tri (Fit n e) (enter p s) (Fit n 0) := fun B i =>
  tri_enter s B ⟨rfl, by unfold Fit at i; omega⟩
theorem drop_count (plan) (m : Note) : (dropPlan plan m).attempts.countP (!·.used) ≤ m.attempts.countP (!·.used) + 0 := le_rfl
theorem forget_count (m : Note) : m.forget.attempts.countP (!·.used) ≤ m.attempts.countP (!·.used) + 0 := by
  unfold Note.forget
  split
  · exact le_rfl
  · dsimp only
    rw [List.countP_map]
    exact List.filter_sublist.countP_le
theorem tri_quit (e) : Tri (Fit n 0) (quit p e : Act α) (Fit n 0) :=
  Tri.bind (tri_note (d := 0) fun m => by cases m.working.bind (·.drops) <;> exact le_rfl) (fun _ => id) fun _ =>
    Tri.bind (tri_come none le_rfl) (fun _ => id) fun _ _ i => i
theorem tri_out : Tri (Fit n 0) (outOfTurn p : Act α) (Fit n 0) := tri_quit _
theorem plan_short {r m} (h : IsPlan r m) (ok : m.Ok) : r.attempts.val.length ≤ 64 := by
  have := congrArg List.length h.attempts
  have b : m.attempts.length ≤ 64 := by unfold Nunatak.Engine.Plan.Ok at ok; tauto
  simp only [Rust.nats, List.length_map] at this
  omega
theorem of_the {γ : Type} {P : γ → Prop} {a} (h : the P = some a) : P a := by
  unfold the at h; split at h
  · next x => exact Option.some.inj h ▸ x.choose_spec
  · cases h
theorem tri_begin (plan) : Tri (Fit n 64) (begin p plan) (Fit n 0) := by
  refine Tri.idle.bind (fun _ => Fit.less) fun _ => ?_
  split
  swap; exact fun _ i => i.less
  next m h =>
  dsimp only
  split
  · exact fun _ i => i.less
  refine (Tri.holdsOld _).bind (fun _ => Fit.less) fun _ => (Tri.asks _).bind (fun _ => Fit.less) fun _ =>
    (Tri.given _).bind (fun _ => Fit.less) fun _ => tri_newRun.bind (fun _ => Fit.less) fun _ =>
    (tri_come _ (plan_short (of_the h).1 (of_the h).2)).bind (fun _ => id) fun _ => Tri.ret _
theorem tri_join (roles x) : Tri (Fit n 64) (Batch.join p roles x) (Fit n 0) := by
  refine Tri.idle.bind (fun _ => Fit.less) fun _ => ?_
  split
  swap; exact fun _ i => i.less
  next plan m n₁ h =>
  dsimp only
  split
  · exact fun _ i => i.less
  refine (Tri.holdsOld _).bind (fun _ => Fit.less) fun _ => (Tri.asks _).bind (fun _ => Fit.less) fun _ =>
    (Tri.given _).bind (fun _ => Fit.less) fun _ => tri_newRun.bind (fun _ => Fit.less) fun _ =>
    (tri_come _ (plan_short (of_the h).1 (of_the h).2.1)).bind (fun _ => id) fun _ => Tri.ret _
theorem tri_ask (tr x) : Tri (Fit n 0) (ask tr p x) (Fit n 0) := by
  refine Tri.read fun B₀ => ?_
  split
  swap; exact tri_out.weaken fun _ i => i.2
  next _ plan _ _ h =>
  split
  · exact (tri_quit _).weaken fun _ i => i.2
  refine (tri_leave h plan.attempts.val.length).bind (fun _ => Fit.less) fun _ => ?_
  refine (Tri.asks _).bind (fun _ => Fit.less) fun _ => (Tri.given _).bind (fun _ => Fit.less) fun _ =>
    (tri_come _ ?_).bind (fun _ => id) fun _ => Tri.ret _
  exact le_rfl
theorem tri_deal (tr roles x) : Tri (Fit n 0) (Batch.deal tr p roles x) (Fit n 0) := by
  unfold Batch.deal
  dsimp only
  split
  · exact fun _ i => i
  split
  swap; exact fun _ i => i
  split
  · exact fun _ i => i
  refine (Tri.asks _).bind (fun _ => id) fun _ => ?_
  split <;> exact fun _ i => i
theorem tri_dealt (x) : Tri (Fit n 0) (dealt p x) (Fit n 0) := by
  refine Tri.read fun B₀ => ?_
  split
  swap; exact tri_out.weaken fun _ i => i.2
  next _ plan _ h =>
  refine (tri_leave h plan.attempts.val.length).bind (fun _ => Fit.less) fun _ => (Tri.unseen _).bind (fun _ => Fit.less) fun _ => ?_
  split
  swap; exact fun _ i => i.less
  refine (Tri.holdsOld _).bind (fun _ => Fit.less) fun _ => ?_
  dsimp only
  split
  · exact fun _ i => i.less
  refine (Tri.asks _).bind (fun _ => Fit.less) fun _ => (Tri.given _).bind (fun _ => Fit.less) fun _ =>
    (Tri.given _).bind (fun _ => Fit.less) fun _ => (tri_see _).bind (fun _ => Fit.less) fun _ =>
    (tri_come _ ?_).bind (fun _ => id) fun _ => Tri.ret _
  exact le_rfl
theorem tri_after (run plan rq sid out) : Tri (Fit n plan.attempts.val.length) (after p run plan rq sid out) (Fit n 0) := by
  unfold Batch.after
  dsimp only
  have last : Tri (Fit n plan.attempts.val.length) (do
      modify fun B : Books => { B with notes := { B.notes with kept := (b64Bytes sid, p) :: B.notes.kept } }
      match keep (b64Bytes sid) plan ((← get).notes.party p) with
      | .ok n => do note p fun _ => n; pure out.1
      | .error e => do Batch.refuse e; pure out.1) (Fit n 0) := by
    refine Tri.bind (S := Fit n _) (fun _ i => i) (fun _ => Fit.less) fun _ => Tri.read fun B₀ => ?_
    split
    swap; exact fun _ i => i.2.less
    next n' h =>
    refine Tri.bind (S := Fit n 0) (fun B i => ?_) (fun _ => id) fun _ => Tri.ret _
    obtain ⟨rfl, i⟩ := i
    have a := sum_update B.notes.party (fun m : Note => m.attempts.countP (!·.used)) p n'
    have b := Code.keep_count h
    show Fit n 0 _
    unfold Fit ahead unused at *
    dsimp only at a ⊢
    omega
  split
  · refine Tri.read fun B₀ => Tri.weaken (P := Fit n plan.attempts.val.length) ?_ fun _ i => i.2
    split
    · refine (Tri.asks _).bind (fun _ => Fit.less) fun _ => (Tri.given _).bind (fun _ => Fit.less) fun _ => ?_
      refine Tri.bind (tri_same fun _ => ?_) (fun _ => Fit.less) fun _ => last
      rfl
    · exact last
  · refine (tri_come _ ?_).bind (fun _ => id) fun _ => Tri.ret _
    exact le_rfl
theorem tri_exchange (x) : Tri (Fit n 0) (Batch.exchange p x) (Fit n 0) := by
  unfold Batch.exchange
  dsimp only
  have ends {B₀ : Books} {s} (hs : B₀.stage p = some s) (w) (hw : weight (some s) = w) {drop : Note → Note}
      (hd : ∀ m, (drop m).attempts.countP (!·.used) ≤ m.attempts.countP (!·.used) + 0) {body : Act (Option Bytes)}
      (h : Tri (Fit n w) body (Fit n 0)) : Tri (fun B => B = B₀ ∧ Fit n 0 B) (do
      enter p none
      let r ← tryCatch body fun e => do note p (Note.forget ∘ drop); throw e
      note p Note.forget
      pure r) (Fit n 0) := by
    refine (tri_leave hs w hw).bind (fun _ => Fit.less) fun _ => Tri.bind (S := Fit n 0) (fun B i => ?_) (fun _ => id) fun _ =>
      (tri_note (d := 0) forget_count).bind (fun _ => id) fun _ => Tri.ret _
    show Leaves _ ((body.run.run B) >>= _)
    refine leaves_bind (h B i) fun r j => ?_
    rcases r with ⟨e | r, B'⟩
    · exact (tri_note (d := 0) (e := 0) (p := p) (f := Note.forget ∘ drop) fun m => (forget_count _).trans (hd m)) B' j
    · exact j
  refine Tri.read fun B₀ => ?_
  split
  · next _ plan _ hs =>
    refine ends hs plan.attempts.val.length rfl (fun _ => le_rfl) ((Tri.unseen _).bind (fun _ => Fit.less) fun _ => (Tri.holdsOld _).bind (fun _ => Fit.less) fun _ => ?_)
    split
    swap; exact fun _ i => i.less
    split
    · exact fun _ i => i.less
    exact (Tri.asks _).bind (fun _ => Fit.less) fun _ => (Tri.given _).bind (fun _ => Fit.less) fun _ =>
      (Tri.asks _).bind (fun _ => Fit.less) fun _ => (Tri.given _).bind (fun _ => Fit.less) fun _ =>
      (tri_see _).bind (fun _ => Fit.less) fun _ => tri_after _ _ _ _ _
  · next _ plan _ _ hs =>
    exact ends hs plan.attempts.val.length rfl (drop_count _) ((Tri.asks _).bind (fun _ => Fit.less) fun _ => (Tri.given _).bind (fun _ => Fit.less) fun _ =>
      tri_after _ _ _ _ _)
  · exact tri_out.weaken fun _ i => i.2
end Tri
theorem free : Marks request 0 0 0 0 0 0 0 0 := ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => le_rfl,
  fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
variable (c : Corruption) (mac : Mac) (k : Key)
theorem fit_play {γ : Type} {prog : Act α} {P Q : Books → Prop} (h : Tri P prog Q) (l : ∀ B, P B → Q B) (p len) {B} (i : P B)
    (f : Option (Except (Option Abort) α) × Books → γ × Books) (hf : ∀ r, (f r).2 = r.2) :
    Leaves (fun r : γ × Books => Q r.2) (f <$> play c k p len B prog) := by
  refine leaves_map ?_
  simp only [hf]
  unfold play; split; exacts [leaves_map (h B i), l B i]
theorem fit_spare {Q : Books → Prop} (B) (r : α × Books) (i : Q r.2) : Leaves (fun r : α × Books => Q r.2) (spare B r) := by
  unfold spare; split; exacts [fun _ => i, i]
theorem leaves_batch (m : Move) (hs : ∀ s, m ≠ .step s) {n B} (i : Fit n (64 * m.starts.toNat) B) :
    Leaves (fun r : m.Reply × Books => Fit n 0 r.2) (relay c mac k m B) := by
  cases m <;> simp only [relay]
  case begin p plan =>
    exact leaves_bind (fit_play c k (tri_begin plan) (fun _ => Fit.less) _ _ i shown fun _ => rfl) fun r j => fit_spare B r j
  case ask p x => exact fit_play c k (tri_ask _ _) (fun _ => id) _ _ i shown fun _ => rfl
  case deal p roles x => exact fit_play c k (tri_deal _ _ _) (fun _ => id) _ _ i shown fun _ => rfl
  case dealt p x => exact fit_play c k (tri_dealt _) (fun _ => id) _ _ i hide fun _ => rfl
  case join p roles x =>
    exact leaves_bind (fit_play c k (tri_join _ _) (fun _ => Fit.less) _ _ i shown fun _ => rfl) fun r j => fit_spare B r j
  case exchange p x => exact fit_play c k (tri_exchange _) (fun _ => id) _ _ i hide fun _ => rfl
  case step s => exact absurd rfl (hs s)
  case oracle z => exact fun _ => i
  case hash y => exact fun _ => i
def Paid (S : ℕ) (N : Notes) (n : ℕ) : Prop := unused N + S ≤ n
theorem unused_upd (N : Notes) (p) (f : Note → Note) :
    unused (N.upd p f) + (N.party p).attempts.countP (!·.used) = unused N + (f (N.party p)).attempts.countP (!·.used) :=
  sum_update N.party (fun m : Note => m.attempts.countP fun x : AttemptNote => !x.used) p (f (N.party p))
theorem paid_step (s : Code.Step) {S N n} (i : Paid S N n) :
    Code.Spends true (Code.relayStep mac c k.1.1 s N) n fun r m => Paid S r.2 m := by
  refine Code.spends_step mac c _ (I := Paid S) (fun w => ⟨fun N N' n a i => ?_, fun N n m x i => i.trans x⟩) ?_ ?_
    (fun _ _ _ i => i) s i
  · unfold Paid unused at *; simp only [(a.party _).1]; exact i
  · intro N n p t u i
    have a := count_use u.1 u.2
    have b := List.length_eq_countP_add_countP (l := (N.party p).attempts) (·.used)
    have d := List.length_eq_countP_add_countP (l := ((N.party p).use t).attempts) (·.used)
    simp only [use_length, decide_not, Bool.decide_eq_true] at b d
    have : ((N.party p).use t).attempts.countP (·.used) = _ := a
    have e := unused_upd N p (·.use t)
    unfold Paid at i
    exact ⟨by simp; omega, by unfold Paid; simp; omega⟩
  · intro N n p i
    have a := unused_upd N p Note.forget
    have b := forget_count (N.party p)
    unfold Paid at *
    omega
theorem sp_move (m : Move) {n S B} (i : ahead B + 64 * m.starts.toNat + S ≤ n) :
    Sp (relay c mac k m B) n fun r j => ahead r.2 + S ≤ j := by
  by_cases hs : ∀ s, m ≠ .step s
  · have a := (cost_batch free c mac k m B fun s e => absurd e (hs s)).mono
      (show price request 0 0 0 0 0 0 0 0 m ≤ 0 by cases m <;> exact le_rfl)
    have b := leaves_batch c mac k m hs (n := n - S) (B := B) (by unfold Fit; omega)
    simpa using (sp_free a b n).bind (f := pure) (Q := fun r j => ahead r.2 + S ≤ j) fun r j x => by
      obtain ⟨rfl, x⟩ := x
      unfold Fit at x
      show ahead r.2 + S ≤ j
      omega
  obtain ⟨s, rfl⟩ : ∃ s, m = .step s := by simpa using hs
  simp only [relay]
  cases long s
  swap; exact (by simpa [Move.starts] using i : ahead B + S ≤ n)
  refine (sp_signing (paid_step c mac k s (S := ∑ p, weight (B.stage p) + S) ?_)).bind fun r j x => ?_
  · unfold ahead at i; unfold Paid; omega
  · have : ∑ p, weight (if (r.2.party p).working.isSome then B.stage p else none) ≤ ∑ p, weight (B.stage p) :=
      sum_le_sum fun p _ => by split; exacts [le_rfl, Nat.zero_le _]
    unfold Paid at x
    show unused r.2 + _ + S ≤ j
    dsimp only
    omega
theorem sp_run (A : Prog Move Move.Reply α) {m n B} (hA : A.Calls Move.starts m) (i : ahead B + 64 * m ≤ n) :
    Sp (A.serve (relay c mac k) B) n fun _ _ => True := by
  induction A generalizing m n B with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hA b) i
  | ask x f ih =>
    have := hA.1
    exact (sp_move c mac k x (S := 64 * (m - x.starts.toNat)) (by omega)).bind fun r j y => ih _ (hA.2 r.1) y

theorem counts : Counted := by
  intro c mac A m d o h
  have hm x := (h x).1
  have hd x := (h x).2.1
  have ho x := (h x).2.2
  refine ⟨fun x => ?_, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine Prog.Calls.of_le (o₂ := request) (fun y e => ?_)
      ((sp_run c mac x.2 (A.rest x.1) (B := noBooks) (n := 64 * m) (hm _) (by simp [ahead, unused, noBooks, Code.noNotes, weight])).calls).map
    split at e
    exacts [e, absurd e (by decide)]
  · exact counts_of (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 1) (k₆ := 1) (k₇ := 0) (k₈ := 0) (by constructor <;> intros <;> exact le_rfl)
      c mac (fun _ => rfl) 2 (fun m => by cases m <;> simp [price, Move.batch]) A hd x
  · refine (counts_of (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 0) ?_
      c mac ?_ 1 (fun m => by cases m <;> simp [price, Move.calls, Bool.toNat_le]) A ho x).mono (Nat.one_mul _).le
    · constructor <;> intros <;> exact le_rfl
    · exact fun _ => rfl
  all_goals simp only [budget]
  · simpa using counts_of (k₁ := 1) (k₂ := 1) (k₃ := 0) (k₄ := 0) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isRun) (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isRun])
      c mac (fun _ => rfl) 1 (fun | .hash y => by cases y <;> exact le_rfl | .oracle _ => le_rfl | .step _ => le_rfl | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => le_rfl) A hm x
  · simpa using counts_of (k₁ := 1) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isStart) (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isStart])
      c mac (fun _ => rfl) 1 (fun | .hash y => by cases y <;> exact le_rfl | .oracle _ => le_rfl | .step _ => le_rfl | .join .. => Nat.zero_le _ | .begin .. | .ask .. | .deal .. | .dealt .. | .exchange .. => le_rfl) A hm x
  · simpa using counts_of (k₁ := 0) (k₂ := 1) (k₃ := 1) (k₄ := 1) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 1)
      (o := Nunatak.Engine.Wire.back FAsk.isName) (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isName])
      c mac (fun _ => rfl) 1 (fun m => by cases m <;> simp [price, Move.batch, Move.calls, Bool.toNat_le]) A
      (fun x => (hd x).or (ho x)) x
  · simpa using counts_of (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isKey) (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isKey])
      c mac (fun _ => rfl) 1 (fun m => by cases m <;> simp [price, Move.calls, Bool.toNat_le]) A ho x
  · exact counts_of (k₁ := 0) (k₂ := 1) (k₃ := 1) (k₄ := 1) (k₅ := 1) (k₆ := 1) (k₇ := 1) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isRead) (by constructor <;> intros <;> first | exact Bool.toNat_le _ | exact le_rfl)
      c mac (fun _ => rfl) 3 (fun | .hash y => by cases y <;> exact le_rfl | .oracle _ => le_rfl | .step _ => le_rfl | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => by simp [price, Move.batch]) A hd x
  · simpa using counts_of (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 1) (k₆ := 0) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isPart) (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isPart])
      c mac (fun _ => rfl) 1 (fun | .hash y => by cases y <;> exact le_rfl | .oracle _ => le_rfl | .step _ => le_rfl | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => by simp [price, Move.batch]) A hd x
  · simpa using counts_of (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 0) (k₆ := 1) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isBody) (by constructor <;> intros <;> first | exact Bool.toNat_le _ | exact le_rfl)
      c mac (fun _ => rfl) 1 (fun | .hash y => by cases y <;> exact le_rfl | .oracle _ => le_rfl | .step _ => le_rfl | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => by simp [price, Move.batch]) A hd x
  · simpa using counts_of (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isWeights) (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isWeights])
      c mac (fun _ => rfl) 1 (fun m => by cases m <;> simp [price, Move.calls, Bool.toNat_le]) A ho x
  · simpa using counts_of (k₁ := 0) (k₂ := 0) (k₃ := 0) (k₄ := 0) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isChain) (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isChain])
      c mac (fun _ => rfl) 1 (fun m => by cases m <;> simp [price, Move.calls, Bool.toNat_le]) A ho x
  · simpa using counts_of (k₁ := 0) (k₂ := 1) (k₃ := 1) (k₄ := 1) (k₅ := 0) (k₆ := 0) (k₇ := 0) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isRequest)
      (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isRequest]) c mac (fun _ => rfl) 1
      (fun | .hash y => by cases y <;> exact le_rfl | .oracle _ => le_rfl | .step _ => le_rfl | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => by simp [price, Move.batch]) A hd x

end Refine.Nunatak.Whole
