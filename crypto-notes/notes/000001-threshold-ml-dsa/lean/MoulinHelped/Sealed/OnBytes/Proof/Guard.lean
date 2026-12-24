import MoulinHelped.Sealed.OnBytes.Proof.GuardInner
import MoulinHelped.Sealed.OnBytes.Proof.GuardChain
import MoulinHelped.Sealed.Proof.Inner.Fill
/-! # With no collision the guard never acts on the machines -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Guard
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type} [Naming G]

/-- Each seal was made on the hash of a node among its taggers, or on an identifier among its parties. -/
def Sealing (s : Mid G) : Prop := ∀ y ∈ s.formed,
  (y.1.1 = .view ∧ ∃ t rid d, Rung s.seen t rid d y.1.2.1 ∧ y.2 = taggers t (d + 1)) ∨
  (y.1.1 = .failed ∧ ∃ t, Named s.seen t y.1.2.1 ∧ y.2 = t.parties)
def sizeAt (t : Task G) (ts : List ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1536 * ts.length) | 1, n => (n, 8 * n) | 2, n => (4 * n, 8 * #t.signers * n) | 3, n => (1280 * n, 0) | _, _ => 0
omit [Naming G] in
theorem size_at (t : Task G) (ts : List ℕ) (f : Step) : sizeAt t ts (stageOf f) (liveOf ts f) = sizeOf t ts f := by cases f <;> rfl
theorem own_at (f : Step) : decide (stageOf f = 2) = (f matches .accept _) := by cases f <;> rfl
/-- The use x of the context v is the one that its record names. -/
def Proper (l : Log' G) (v : Dig) (x : Dig ⊕ Finset (Party G) × (ℕ × ℕ) × Bool) : Prop := (∃ rid m, x = .inl rid ∧ (.inl (.deposit rid m), v) ∈ l) ∨
  ∃ t rid p th ts d n, Rung l t rid p th ∧ Ring l th ts d n v ∧ x = .inr (t.signers, sizeAt t ts d n, decide (d = 2))
theorem Proper.mono {l l' : Log' G} {v x} (h : Proper l v x) (u : l ⊆ l') : Proper l' v x :=
  h.imp (fun ⟨r, m, e, a⟩ => ⟨r, m, e, u a⟩) fun ⟨t, r, p, th, ts, d, n, a, b, e⟩ => ⟨t, r, p, th, ts, d, n, a.mono u, b.mono u, e⟩
theorem Proper.eq {l : Log' G} {v x x'} (A : RawApart l) (h : Proper l v x) (h' : Proper l v x') : x = x' := by
  obtain ⟨r, m, rfl, a⟩ | ⟨t, r, p, th, ts, d, n, a, b, rfl⟩ := h <;>
    obtain ⟨r', m', rfl, a'⟩ | ⟨t', r', p', th', ts', d', n', a', b', rfl⟩ := h'
  · rw [(Raw.deposit.inj (raw_eq A a a')).1]
  · exact (b'.ne_deposit A a).elim
  · exact (b.ne_deposit A a').elim
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := b.unique A b'
    obtain ⟨rfl, -⟩ := a.unique A a'; rfl
structure Fair (s : Mid G) : Prop where (seals : Sealing s) (uses : ∀ y ∈ s.uses, Proper s.seen y.1 y.2)
structure Ext (s s' : Mid G) : Prop where
  (seen : s.seen ⊆ s'.seen) (gave : ∀ l v j, s.Gave l v j → s'.Gave l v j) (fair : Fair s → Fair s')
  (spoke : ∀ k, (s.spoke.lookup k).isSome → (s'.spoke.lookup k).isSome)
variable {s s' s'' : Mid G}
theorem Ext.rfl : Ext s s := ⟨List.Subset.refl _, fun _ _ _ u => u, id, fun _ u => u⟩
theorem Ext.trans (h : Ext s s') (h' : Ext s' s'') : Ext s s'' :=
  ⟨List.Subset.trans h.seen h'.seen, fun l v j u => h'.gave l v j (h.gave l v j u), fun u => h'.fair (h.fair u), fun k u => h'.spoke k (h.spoke k u)⟩
theorem Ext.of (a : s.seen ⊆ s'.seen) (b : s'.formed = s.formed) (c : s'.uses = s.uses := by rfl) (d : s'.spoke = s.spoke := by rfl) : Ext s s' :=
  ⟨a, fun l v j u => by unfold Mid.Gave at u ⊢; rwa [b], fun u => ⟨fun y m => (u.seals y (b ▸ m)).imp
    (fun ⟨e, t, r, p, c, e'⟩ => ⟨e, t, r, p, c.mono a, e'⟩) fun ⟨e, t, c, e'⟩ => ⟨e, t, c.mono a, e'⟩,
    fun y m => (u.uses y (c ▸ m)).mono a⟩, fun _ u => d ▸ u⟩
theorem Fair.serves (f : Fair s) (A : s.Apart) {v x} (h : Proper s.seen v x) : s.Serves v x := fun y m e => (f.uses y m).eq A (e ▸ h)
variable (g : Tbl G) (i : Party G)
/-- The run without the guard meets Q, and the guard does not change it if it ends with no collision. -/
def Fine (p : Steps G α) (s : Mid G) (Q : α → Mid G → Prop) : Prop := let r := runs g false false false i p s
  Ext s r.2 ∧ Q r.1 r.2 ∧ (r.2.Apart → runs g true false false i p s = r)
variable {g i} {Q : α → Mid G → Prop} {Q' : β → Mid G → Prop}
theorem Fine.ret {a : α} (h : Q a s) : Fine g i (pure a) s Q := ⟨.rfl, h, fun _ => rfl⟩
theorem Fine.bind {p : Steps G α} {f : α → Steps G β} (h : Fine g i p s Q) (h' : ∀ a s', Ext s s' → Q a s' → Fine g i (f a) s' Q') :
    Fine g i (p >>= f) s Q' := by
  obtain ⟨a, b, c⟩ := h' _ _ h.1 h.2.1
  unfold Fine; simp only [runs_bind]
  exact ⟨h.1.trans a, b, fun A => by rw [h.2.2 (raw_mono A a.seen)]; exact c A⟩
theorem fine_want {x : Want G} {Q : x.Ans → Mid G → Prop} (h : Ext s (does g false false false i x s).2 ∧ Q (does g false false false i x s).1 (does g false false false i x s).2 ∧
    ((does g false false false i x s).2.Apart → does g true false false i x s = does g false false false i x s)) : Fine g i (want x) s Q := by
  have e (b) : runs g b false false i (want x) s = does g b false false i x s := runs_want ..
  unfold Fine; rw [e, e]; exact h
def guards : Want G → Bool | .close .. | .due .. | .expects .. | .deposit .. | .padded .. | .verdict .. => true | _ => false
theorem Fine.calm {p : Steps G α} {P : α → Prop} (h : Law.Calls guards p 0) (n : NoDraw p) (l : Leaves P p) : Fine g i p s fun a _ => P a := by
  induction p generalizing s with
  | ret a => exact .ret l
  | draw q k ih => exact n.elim
  | ask x k ih =>
    have c : guards x = false := by simpa using h.1
    refine Fine.bind (p := want x) (Q := fun _ _ => True) ?_ fun y s' _ _ => ih y (by simpa [c] using h.2 y) (n y) (l y)
    refine fine_want ?_
    cases x with
    | close | due | expects | deposit | padded | verdict => cases c
    | hash | nonce => exact ⟨.of (List.subset_cons_self ..) rfl, trivial, fun _ => rfl⟩
    | check => simp only [does_check]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | tag => simp only [does_tag]; exact ⟨.of (List.Subset.refl _) rfl, trivial, fun _ => trivial⟩
    | pub => simp only [does_pub]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | runKey => simp only [does_runKey]; exact ⟨.rfl, trivial, fun _ => trivial⟩
    | _ => exact ⟨.rfl, trivial, fun _ => rfl⟩
theorem fine_hash (x : Hashed G) : Fine g i (want (.hash x)) s fun y s' => (.inl x, y) ∈ s'.seen :=
  ⟨.of (List.subset_cons_self ..) rfl, .head _, fun _ => rfl⟩
theorem fine_close {l v S last m} (f : Fair s)
    (h : (l = .view ∧ ∃ t rid d, Rung s.seen t rid d v ∧ S = taggers t (d + 1)) ∨ (l = .failed ∧ ∃ t, Named s.seen t v ∧ S = t.parties)) :
    Fine g i (want (.close l v S last m)) s fun _ s' => s'.Gave l v i := by
  refine fine_want ?_; simp only [does_close, Bool.false_eq_true, false_and, if_false, true_and]
  have seen : (s.closed g false i l v S m).seen = s.seen := by unfold Mid.closed; split <;> rfl
  refine ⟨?_, ?_, fun A => if_neg (not_not.2 fun y my e => ?_)⟩
  · unfold Mid.closed; split
    · exact .rfl
    · refine ⟨List.Subset.refl _, fun l' v' j u => ?_, fun u => ⟨fun y m => (List.mem_cons.1 m).elim (fun e => by subst e; exact h) (u.seals y), u.uses⟩, fun _ u => u⟩
      unfold Mid.Gave at u ⊢; simp only [List.lookup_cons]; split
      exacts [rfl, u]
  · unfold Mid.closed; split
    · assumption
    · simp [Mid.Gave]
  · replace A : RawApart s.seen := seen ▸ A
    clear seen
    obtain ⟨e₁, t, r, p, c, e₂⟩ | ⟨e₁, t, c, e₂⟩ := f.seals y my <;> rw [e] at c <;>
      obtain ⟨rfl, t', r', p', c', rfl⟩ | ⟨rfl, t', c', rfl⟩ := h
    · obtain ⟨rfl, rfl⟩ := c.unique A c'; exact ⟨e₁, e₂⟩
    · exact (c.ne_rid A c').elim
    · exact (c'.ne_rid A c).elim
    · obtain rfl := c.eq A c'; exact ⟨e₁, e₂⟩
theorem formed_eq (f : Fair s) (A : s.Apart) {t r p v} (c : Rung s.seen t r p v) (u : s.Gave .view v i) :
    s.formed.lookup (.view, v, i) = some (taggers t (p + 1)) := by
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨-, t', r', p', c', e₂⟩ | ⟨e₁, -⟩ := f.seals ((.view, v, i), S) (by rw [e']; simp)
  · obtain ⟨rfl, rfl⟩ := c.unique A c'; rw [e]; exact congrArg some e₂
  · cases e₁
theorem fine_due {t r p v y} (f : Fair s) (c : Rung s.seen t r p v) (u : s.Gave .view v i) :
    Fine g i (want (.due v (taggers t (p + 1)) y)) s fun _ _ => True := by
  refine fine_want ?_; simp only [does_due]
  exact ⟨.rfl, trivial, fun A => by simp [formed_eq f A c u]⟩
theorem fine_expects {t r p v} (y : Party G → Mark) (f : Fair s) (c : Rung s.seen t r p v) (u : s.Gave .view v i) (l : List (Party G))
    (h : ∀ j ∈ l, j ∈ (taggers t (p + 1)).erase i) :
    Fine g i (l.mapM fun j => (want (.expects v j (y j)) : Steps G Bool)) s fun _ _ => True := by
  induction l generalizing s with
  | nil => exact .ret trivial
  | cons j l ih =>
    rw [List.mapM_cons]
    refine Fine.bind (Q := fun _ _ => True) ?_ fun _ s' e _ => (ih (e.fair f) (c.mono e.seen) (e.gave _ _ _ u) fun j m => h j (.tail _ m)).bind
      fun _ _ _ _ => .ret trivial
    show Fine g i (want (.expects v j (y j))) s _
    refine fine_want ?_; simp only [does_expects]
    exact ⟨.rfl, trivial, fun A => by have := h j (.head _); simp only [formed_eq f A c u]; simp [mem_erase.1 this]⟩
theorem fine_deposit {rid v S m} (f : Fair s) (h : (.inl (.deposit rid m), v) ∈ s.seen) : Fine g i (want (.deposit rid v S)) s fun _ _ => True := by
  refine fine_want ?_; simp only [does_deposit, Bool.false_eq_true, false_and, if_false, true_and]
  have p : Proper s.seen v (.inl rid) := .inl ⟨_, _, rfl, h⟩
  exact ⟨⟨List.Subset.refl _, fun _ _ _ u => u, fun u => ⟨u.seals, fun y m => (List.mem_cons.1 m).elim (fun e => by subst e; exact p) (u.uses y)⟩,
    fun _ u => u⟩, fun A => if_neg (not_not.2 (f.serves A p))⟩
theorem fine_padded {v S n own m} (f : Fair s) (p : Proper s.seen v (.inr (S, n, own))) :
    Fine g i (want (.padded v S n own m)) s fun _ s' => (s'.spoke.lookup (v, i)).isSome := by
  refine fine_want ?_; simp only [does_padded, Bool.false_eq_true, false_and, if_false, true_and]
  have seen : (s.paddedAt g false i v S n own m).2.seen = s.seen := by unfold Mid.paddedAt; dsimp only; split <;> rfl
  refine ⟨?_, ?_, fun A => if_neg (not_not.2 (f.serves (show RawApart s.seen from seen ▸ A) p))⟩
  · unfold Mid.paddedAt; dsimp only; split
    all_goals refine ⟨List.Subset.refl _, fun _ _ _ u => u, fun u => ⟨u.seals, fun y m => (List.mem_cons.1 m).elim (fun e => by subst e; exact p) (u.uses y)⟩, fun k u => ?_⟩
    · exact u
    · simp only [List.lookup_cons]; split
      exacts [rfl, u]
  · unfold Mid.paddedAt; dsimp only; split
    · rename_i e; exact e ▸ rfl
    · simp
theorem fine_verdict {v S n m y} (f : Fair s) (p : Proper s.seen v (.inr (S, n, true))) (u : (s.spoke.lookup (v, i)).isSome) :
    Fine g i (want (.verdict v S n m y)) s fun _ _ => True := by
  refine fine_want ?_; simp only [does_verdict]
  exact ⟨.rfl, trivial, fun A => by simp [f.serves A p, u]⟩

structure Calm (p : Steps G α) : Prop where out : Law.Calls guards p 0
theorem Calm.bind {p : Steps G α} {f : α → Steps G β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) := ⟨calls_add (m := 0) h.1 fun a => (h' a).1⟩
theorem calm_want {x : Want G} (h : guards x = false) : Calm (want x) := ⟨by simp [h], fun _ => trivial⟩
theorem calm_mapM {f : α → Steps G β} (h : ∀ a, Calm (f a)) (l : List α) : Calm (l.mapM f) := by
  induction l with
  | nil => exact ⟨trivial⟩
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => ⟨trivial⟩
theorem calm_each {n} {f : Fin n → Steps G β} (h : ∀ a, Calm (f a)) : Calm (each n f) := by
  induction n with
  | zero => exact ⟨trivial⟩
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => ⟨trivial⟩
theorem fine_one {x : Want G} (h : guards x = false) : Fine g i (want x) s fun _ _ => True := .calm (calm_want h).1 (still_want x).1 (Rule.leaves_true _)
theorem fine_any {p : Steps G α} (h : Calm p) (n : Still p) : Fine g i p s fun _ _ => True := .calm h.1 n.1 (Rule.leaves_true _)
theorem leaves_via {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {P : α → Prop} {p : Prog Z W α} (h : Leaves P p) (r : (z : Z) → Prog Z' W' (W z)) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact Rule.leaves_bind (Rule.leaves_true (r z)) fun v _ => ih v (h v)
variable {D : Form G V} {l : Shares G} {a : Proc G}
theorem fine_inner {c old new k x} {P : Out G × Memory G → Prop} (h : Leaves P (Sessions.step D.level i l c a.memory k x))
    (hP : ∀ y tags, P y → P ((y.1.1, tags), y.2) := by exact fun _ _ u => u) : Fine g i (a.inner i D l c old new k x) s fun y _ => P y := by
  refine .calm (Calm.out (Calm.bind ⟨?_⟩ fun y => ?_)) (still_inner ..).1 (Rule.leaves_bind (leaves_via h _) fun y u => ?_)
  · refine calls_via (k := 0) (Sessions.calls_none _) fun x => Calm.out ?_
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
    exacts [calm_want rfl, (calm_want rfl).bind fun _ => calm_want rfl, (calm_want rfl).bind fun _ => calm_want rfl, ⟨trivial⟩, calm_want rfl]
  · dsimp only; split
    · split_ifs
      exacts [Calm.bind (calm_each fun _ => by exact calm_want (x := .tag ..) rfl) fun _ => ⟨trivial⟩, ⟨trivial⟩]
    · exact ⟨trivial⟩
  · dsimp only; split
    · split_ifs
      exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => hP y _ u, hP y _ u]
    · exact hP y _ u

theorem fine_asked {n} {p : PostCommit G β} (h : Staged n p) : Fine g i ((asked p).via (want <| .ora ·)) s fun q _ => Staged n q :=
  .calm (calls_via (k := 0) (Sessions.calls_none _) fun z => (calm_want (x := .ora z) rfl).1) (still_ora p).1 (leaves_via h.asked _)
/-- The run b of a four-round phase waits on the context v, where its party has sent. -/
def Hangs (s : Mid G) (i : Party G) (t : Task G) (b : Phase G) (v : Dig) : Prop := ∀ next ∈ b.wait, ∃ f y l n, b.log = (f, y) :: l ∧ Staged n (.send f next) ∧
  (s.spoke.lookup (v, i)).isSome ∧ ∃ rid p th, Rung s.seen t rid p th ∧ Ring s.seen th (attemptsOf b) n (liveOf (attemptsOf b) f.step) v
theorem Hangs.mono {t b v} (h : Hangs s i t b v) (e : Ext s s') : Hangs s' i t b v := fun k m =>
  let ⟨f, y, l, n, a₁, a₂, a₃, r, p, th, b₁, b₂⟩ := h k m
  ⟨f, y, l, n, a₁, a₂, e.spoke _ a₃, r, p, th, b₁.mono e.seen, b₂.mono e.seen⟩
theorem proper_at {t : Task G} {ts v n rid p th} {o : Outgoing G OutputShares} {next : Broadcast G → (Party G → Vals) → PostCommit G β} (st : Staged n (.send o next))
    (c₁ : Rung s.seen t rid p th) (c₂ : Ring s.seen th ts n (liveOf ts o.step) v) : Proper s.seen v (.inr (t.signers, sizeOf t ts o.step, o.step matches .accept _)) := by
  obtain rfl : stageOf o.step = n := st.1
  exact .inr ⟨_, _, _, _, _, _, _, c₁, c₂, by rw [size_at, own_at]⟩
/-- The hash of a process has a chain of records, and a process that waits has sealed on it. -/
structure Placed (s : Mid G) (i : Party G) (a : Proc G) : Prop where
  (sane : Sane a.memory) (none : a.memory.batch = none → a.past = [])
  chain : a.memory.batch.isSome → Rung s.seen a.t a.rid a.past.length a.th
  gave : a.live → a.waits → 2 ≤ a.depth → s.Gave .view a.th i
  quick : ∀ k, (a.quick k).isSome → ∃ b, a.memory.phases (k + 1) = some b ∧ Hangs s i a.t b (a.phase k).2
  named : Naming.task a.parts = some a.t
theorem Placed.mono (h : Placed s i a) (e : Ext s s') : Placed s' i a :=
  ⟨h.sane, h.none, fun u => (h.chain u).mono e.seen, fun x y z => e.gave _ _ _ (h.gave x y z),
    fun k u => let ⟨b, x, y⟩ := h.quick k u; ⟨b, x, y.mono e⟩, h.named⟩
theorem Placed.drop (h : Placed s i a) (w) : Fine g i (a.drop w) s fun y s' => ∀ b ∈ y, Placed s' i b.2 :=
  .ret fun _ e => by cases e; exact ⟨h.sane, h.none, h.chain, nofun, h.quick, h.named⟩
theorem depth_eq (h : a.memory.batch.isSome) : a.depth = a.past.length + 1 := if_pos h
theorem pool_some {m : Memory G} {b p} (e : pool m = some (b, p)) : m.phases 0 = some b := by
  unfold pool at e
  rcases c : m.phases 0 with _ | b' <;> rw [c] at e
  · cases e
  · obtain ⟨_, -, u⟩ := Option.map_eq_some_iff.1 e; cases u; rfl
/-- A change of run k + 1, and of its context and kept message. -/
theorem Placed.set (h : Placed s i a) (bt : a.memory.batch.isSome) (k) {b : Phase G} (w : b.wait.isSome → b.log ≠ []) {v : Dig × Dig} {q}
    (u : ∀ j ≠ k, q j = a.quick j) (x : Hangs s i a.t b v.2) :
    Placed s i { a with memory.phases := update a.memory.phases (k + 1) (some b), phase := update a.phase k v, quick := q } := by
  refine ⟨h.sane.setPhase bt _ w, h.none, h.chain, fun x y z => h.gave x (by simpa [Proc.waits] using y) z, fun j m => ?_, h.named⟩
  by_cases c : j = k
  · subst c; exact ⟨b, update_self .., by simpa using x⟩
  · dsimp only at m ⊢; rw [update_of_ne (by omega), update_of_ne c]; exact h.quick j (u j c ▸ m)
/-- A change of the ready run that keeps its steps. -/
theorem Placed.zero (h : Placed s i a) {b b' : Phase G} (e : a.memory.phases 0 = some b) (w : b'.wait = b.wait) (w' : b'.log = b.log) :
    Placed s i { a with memory.phases := update a.memory.phases 0 (some b') } :=
  ⟨h.sane.setPhase (h.sane.after 0 (by rw [e]; rfl)) 0 (by rw [w, w']; exact h.sane.phase 0 b e), h.none, h.chain,
    fun x y z => h.gave x (by simpa [Proc.waits, e, w] using y) z, fun j m => (by dsimp only; rw [update_of_ne j.succ_ne_zero]; exact h.quick j m), h.named⟩
theorem fine_send (f : Fair s) (h : Placed s i a) (bt : a.memory.batch.isSome) (k) (b : Phase G) {v o next n rid p th}
    (st : Staged n (.send o next)) (c₁ : Rung s.seen a.t rid p th) (c₂ : Ring s.seen th (attemptsOf b) n (liveOf (attemptsOf b) o.step) v) :
    Fine g i (a.padded i k b v o next) s fun y s' => ∀ b ∈ y, Placed s' i b.2 :=
  (fine_padded f (proper_at st c₁ c₂)).bind fun _ _ e u => .ret fun _ m => by
    cases m
    exact (h.mono e).set bt k (fun _ => List.cons_ne_nil _ _) (fun j c => update_of_ne c ..) fun _ m => by
      cases m; exact ⟨_, _, _, n, rfl, st, u, _, _, _, c₁.mono e.seen, c₂.mono e.seen⟩
theorem fine_fast (f : Fair s) (h : Placed s i a) (k r) : Fine g i (a.fast i D l k r) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := by
  have no {s} : Fine g i (pure none : Steps G (Option (Word G × Proc G))) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := .ret nofun
  unfold Proc.fast; split
  swap; · exact no
  rename_i ts b p e
  have e₀ := pool_some (Prod.mk.inj e).2
  have bt := h.sane.after 0 (by rw [e₀]; rfl)
  have c := h.chain bt
  split
  · exact no
  rename_i fr
  have ne : ts ≠ [] := (not_not.1 fr).2.2.2.1
  refine (fine_hash _).bind fun v _ e₁ u₁ => Fine.bind (fine_asked (staged_fast i b.transcript.task p ts r.msg)) fun o _ e₂ u₂ => ?_
  split
  swap; · exact no
  rename_i o next
  have x := e₁.trans e₂
  have at' (y : List (Broadcast G)) (o) : attemptsOf (⟨i, ⟨b.transcript.task, { request := (ts, r.msg), fast := true } :: y⟩, o, [], none, none⟩ : Phase G) = ts := by
    simp [attemptsOf, ne]
  have hz := (h.mono x).zero (b' := { b with result := some (some { p with image := fun τ => if τ ∈ ts then none else p.image τ }) }) e₀ rfl rfl
  have w : ∃ A im, o.step = .w A im := by have := u₂.1; cases e : o.step <;> simp_all [stageOf]
  obtain ⟨A, im, w⟩ := w
  refine fine_send (a := { a with memory.phases := _, phase := update a.phase k (v, v) }) (x.fair f)
    ⟨hz.sane, hz.none, hz.chain, hz.gave, fun j m => ?_, hz.named⟩ bt k _ u₂ (c.mono x.seen) (by rw [at', w]; exact .first (e₂.seen u₁))
  obtain ⟨b', y, z⟩ := hz.quick j m
  have : j ≠ k := fun c => by
    subst c
    have := (not_not.1 fr).1
    dsimp only at y; rw [update_of_ne j.succ_ne_zero, this] at y; cases y
  exact ⟨b', y, by dsimp only; rw [update_of_ne this]; exact z⟩
theorem fine_sum (f : Fair s) (h : Placed s i a) (k y) : Fine g i (a.sum i D k y) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := by
  have no {s} : Fine g i (pure none : Steps G (Option (Word G × Proc G))) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := .ret nofun
  unfold Proc.sum; split
  swap; · exact no
  rename_i b m _ p e
  obtain ⟨e₁, e₂, -⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  split
  swap; · exact no
  rename_i next o _ e'
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj e'
  obtain ⟨b', x, hg⟩ := h.quick k (by rw [e₂]; rfl)
  cases e₁.symm.trans x
  obtain ⟨o', _, _, n, lg, st, sp, rid, q, th, c₁, c₂⟩ := hg next e₃
  rw [lg] at e₄; cases e₄
  have bt := h.sane.after _ (by rw [e₁]; rfl)
  have at' (y : Vals) : attemptsOf { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none } = attemptsOf b := by
    simp [attemptsOf]
  have ends {s'} (e : Ext s s') (w : Word G) (y : Vals) : Fine g i (pure (some (w, { a with memory.phases := (update a.memory.phases (k + 1)
      (some { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none })) })) : Steps G (Option (Word G × Proc G))) s'
      fun y s' => ∀ b ∈ y, Placed s' i b.2 := .ret fun _ m => by
    cases m
    have := (h.mono e).set bt k (b := { b with transcript := ⟨b.transcript.task, { sum := y } :: b.transcript.past⟩, wait := none }) nofun
      (v := a.phase k) (q := a.quick) (fun _ _ => rfl) nofun
    rwa [update_eq_self] at this
  refine (fine_asked (st.2 _ _)).bind fun o₂ s₁ x₁ u₁ => ?_
  split
  swap; · exact ends x₁ _ _
  rename_i o₂ next₂
  have rest (ok : Bool) (s₂) (x₂ : Ext s₁ s₂) : Fine g i (if ¬ ok then pure (some (.summed 0, { a with memory.phases := (update a.memory.phases (k + 1)
      (some { b with transcript := ⟨b.transcript.task, { sum := cut (sizeOf a.t (attemptsOf b) o.step) y } :: b.transcript.past⟩, wait := none })) })) else do
      a.padded i k { b with transcript := ⟨b.transcript.task, { sum := cut (sizeOf a.t (attemptsOf b) o.step) y } :: b.transcript.past⟩, wait := none }
        (← want (.hash (.context (a.phase k).2 o₂.step p.maskedKey (cut (sizeOf a.t (attemptsOf b) o.step) y)
          (toldOf D a.t (attemptsOf { b with transcript := ⟨b.transcript.task, { sum := cut (sizeOf a.t (attemptsOf b) o.step) y } :: b.transcript.past⟩, wait := none })
            (sizeOf a.t (attemptsOf b) o.step) o₂.step p.maskedKey (cut (sizeOf a.t (attemptsOf b) o.step) y))))) o₂ next₂) s₂
      fun y s' => ∀ b ∈ y, Placed s' i b.2 := by
    have x := x₁.trans x₂
    split
    · exact ends x _ _
    refine (fine_hash _).bind fun v _ x₃ u₃ => ?_
    have x := x.trans x₃
    exact fine_send (x.fair f) (h.mono x) bt k _ u₁ (c₁.mono x.seen) (by rw [at'] at u₃ ⊢; exact .next (c₂.mono x.seen) u₃)
  dsimp only
  split
  · rename_i rel
    have acc : (o.step matches .accept _) = true := by
      have a₁ : stageOf o.step = n := st.1; have a₂ : stageOf o₂.step = n + 1 := u₁.1
      rw [rel] at a₂
      cases e : o.step <;> simp_all [stageOf] <;> omega
    exact (fine_verdict (x₁.fair f) (acc ▸ proper_at st (c₁.mono x₁.seen) (c₂.mono x₁.seen)) (x₁.spoke _ sp)).bind
      fun ok s₂ x₂ _ => rest ok s₂ x₂
  · exact (Fine.ret (Q := fun _ _ => True) (a := true) trivial).bind fun ok s₂ x₂ _ => rest ok s₂ x₂
theorem fine_take (f : Fair s) (h : Placed s i a) (armed x) : Fine g i (a.take i D l armed x) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := by
  have no {s} : Fine g i (pure none : Steps G (Option (Word G × Proc G))) s fun y s' => ∀ b ∈ y, Placed s' i b.2 := .ret nofun
  unfold Proc.take
  split
  · exact no
  rename_i live
  have live : a.live := by simpa using live
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    rename_i d
    have past : a.past = [] := h.none (by by_contra c; rw [depth_eq (by simpa [Option.isSome_iff_ne_none] using c)] at d; cases d)
    refine (fine_one rfl).bind fun _ _ e₀ _ => ?_
    split
    · exact (h.mono e₀).drop _
    refine (fine_hash _).bind fun rid _ e₁ u₁ => (fine_hash _).bind fun th _ e₂ u₂ => ?_
    refine Fine.bind (Q := fun y _ => Sane y.2 ∧ y.2.phases = a.memory.phases) (fine_inner ?_) fun y _ e₃ u₃ => ?_
    · exact leaves_begin _ _ _ _ h.sane _
    refine (fine_one rfl).bind fun _ _ e₄ _ => ?_
    refine Fine.bind (fine_any (calm_mapM (fun _ => ?_) _) (still_mapM (fun _ => ?_) _)) fun _ _ e₅ _ => ?_
    · exact calm_want (x := .pub _) rfl
    · exact still_want (.pub _)
    refine Fine.bind (fine_any (calm_mapM (fun _ => ?_) _) (still_mapM (fun _ => ?_) _)) fun _ _ e₆ _ => .ret fun b e => ?_
    · exact (calm_want (x := .runKey ..) rfl).bind fun _ => calm_want (x := .pub _) rfl
    · exact (still_want (.runKey ..)).bind fun _ => still_want (.pub _)
    cases e
    have x := ((e₃.trans e₄).trans e₅).trans e₆
    exact ⟨u₃.1, fun _ => past, fun _ => by rw [past]; exact .first ⟨_, x.seen (e₂.seen u₁), h.named⟩ (x.seen u₂), fun _ _ c => (by
      simp only [Proc.depth, past] at c; split at c <;> simp at c), fun k m => (by
        dsimp only; rw [u₃.2]; exact (h.mono (((e₀.trans e₁).trans e₂).trans x)).quick k m), h.named⟩
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.sane.waits w
    have c := h.chain b
    refine (fine_one rfl).bind fun _ s₀ e₀ _ => ?_
    split
    · exact (h.mono e₀).drop _
    have rest (ok : Bool) (s₁) (e₁ : Ext s₀ s₁) : Fine g i (if ¬ ok ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.holders ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => a.deposit i D) s₁ fun y s' => ∀ b ∈ y, Placed s' i b.2 := by
      have e₁ := e₀.trans e₁
      split
      · exact (h.mono e₁).drop _
      rename_i q
      have q : r.request.1 = [] := by by_contra c; exact q (.inr c)
      refine (fine_hash _).bind fun th _ e₂ u₂ => (fine_any ⟨?_⟩ (still_coins ..)).bind fun _ _ e₃ _ =>
        (fine_inner (leaves_reply _ _ _ _ h.sane w q handed tags)).bind fun y s₄ e₄ u₄ => ?_
      · unfold Proc.coins; split
        exacts [((calm_want rfl).bind fun _ => Calm.bind (calm_each fun _ => by exact (calm_want (x := .pub _) rfl).bind fun _ => ⟨trivial⟩) fun _ => by exact ⟨trivial⟩).1, trivial]
      have c' := (c.mono (e₁.trans e₂).seen).next u₂ |>.mono (e₃.trans e₄).seen
      have e := ((e₁.trans e₂).trans e₃).trans e₄
      have off (u : isSent y.1 = false) : Placed s₄ i { a with th := th, past := r :: a.past, memory := y.2 } :=
        ⟨u₄.1, fun c => (by have := u₄.2.1; rw [show y.2.batch = none from c] at this; cases this), fun _ => c',
          fun _ c _ => (by have := u₄.2.2.1 c; rw [u] at this; cases this), fun k m => (by dsimp only; rw [u₄.2.2.2]; exact (h.mono e).quick k m), h.named⟩
      dsimp only
      split
      · refine (fine_one rfl).bind fun _ _ e₅ _ => (fine_close ((e.trans e₅).fair f) (.inl ⟨rfl, _, _, _, c'.mono e₅.seen, ?_⟩)).bind
          fun _ _ e₆ u₆ => .ret fun b e => ?_
        · simp only [Proc.depth, u₄.2.1, if_true, List.length_cons]
        · cases e
          exact ⟨u₄.1, fun c => (by have := u₄.2.1; rw [show y.2.batch = none from c] at this; cases this),
            fun _ => c'.mono (e₅.trans e₆).seen, fun _ _ _ => u₆,
            fun k m => (by dsimp only; rw [u₄.2.2.2]; exact (h.mono ((e.trans e₅).trans e₆)).quick k m), h.named⟩
      · rename_i e'; exact (off (by simp [isSent, e'])).drop _
      · rename_i e' _
        have u : isSent y.1 = false := by unfold isSent; split; exacts [(e' _ ‹_›).elim, rfl]
        unfold Proc.deposit; split
        swap; · exact (off u).drop _
        rename_i e₇
        refine (fine_hash _).bind fun _ _ x₁ u₁ => (fine_deposit ((e.trans x₁).fair f) u₁).bind fun _ _ x₂ _ =>
          (fine_close (((e.trans x₁).trans x₂).fair f) (.inl ⟨rfl, _, _, _, c'.mono (x₁.trans x₂).seen, ?_⟩)).bind fun _ _ x₃ _ => .ret fun _ m => ?_
        · simp only [Proc.depth, u₄.2.1, if_true, List.length_cons]
        · cases m; exact ((off u).mono ((x₁.trans x₂).trans x₃)).zero (pool_some e₇) rfl rfl
    dsimp only
    split
    · exact (Fine.ret (Q := fun _ _ => True) trivial).bind fun ok s₁ e₁ _ => rest ok s₁ e₁
    · rename_i d
      cases sum
      · exact (Fine.ret (Q := fun _ _ => True) (a := false) trivial).bind fun ok s₁ e₁ _ => rest ok s₁ e₁
      refine Fine.bind (Q := fun _ _ => True) ?_ fun ok s₁ e₁ _ => rest ok s₁ e₁
      rw [depth_eq b]
      exact fine_due (e₀.fair f) (c.mono e₀.seen) (e₀.gave _ _ _ (h.gave live w (by rw [depth_eq b] at d ⊢; omega)))
  | handed marks =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.sane.waits w.1
    have c := h.chain b
    exact Fine.bind (fine_expects marks f c (h.gave live w.1 w.2) _ fun j m => by rw [← depth_eq b]; simpa [others] using m)
      fun _ _ e _ => (h.mono e).drop _
  | stop =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have c := h.chain (h.sane.waits w)
    unfold Proc.stop; split
    · exact no
    exact (fine_one rfl).bind fun _ _ e₁ _ => Fine.bind (fine_any (calm_mapM (fun _ => by exact calm_want (x := .runKey ..) rfl) _)
      (still_mapM (fun _ => by exact still_want (.runKey ..)) _)) fun _ _ e₂ _ =>
      (fine_close ((e₁.trans e₂).fair f) (.inr ⟨rfl, _, c.named.mono (e₁.trans e₂).seen, rfl⟩)).bind fun _ _ e₃ _ => (h.mono ((e₁.trans e₂).trans e₃)).drop _
  | sign k r =>
    dsimp only; split
    swap; · exact no
    unfold Proc.sign; split
    swap; · exact no
    refine (fine_one rfl).bind fun _ _ e₁ _ => (fine_inner (leaves_phase _ _ _ _ h.sane k _)).bind fun y _ e₂ u => .ret fun b e => ?_
    have h := h.mono (e₁.trans e₂)
    split at e <;> cases e
    rename_i sent
    refine ⟨u.1, fun c => h.none (u.2.1 ▸ c), fun c => h.chain (u.2.1 ▸ c), fun x y z => h.gave x (u.2.2.1.symm.trans y) (by simpa only [Proc.depth, u.2.1] using z),
      fun j m => ?_, h.named⟩
    obtain ⟨b, x, z⟩ := h.quick j m
    have : j ≠ k := fun c => by
      subst c
      have := u.2.2.2.2 rfl (by rw [x]; rfl)
      simp [isSent, sent] at this
    exact ⟨b, (u.2.2.2.1 j this).trans x, by dsimp only; rw [update_of_ne this]; exact z⟩
  | online k x tags =>
    dsimp only; split
    swap; · exact no
    rename_i qk
    unfold Proc.online; split
    swap; · exact no
    split
    swap; · exact no
    refine (fine_one rfl).bind fun _ _ e₁ _ => (fine_inner (leaves_phase _ _ _ _ h.sane k _)).bind fun y _ e₂ u => .ret fun b e => ?_
    have h := h.mono (e₁.trans e₂)
    cases e
    refine ⟨u.1, fun c => h.none (u.2.1 ▸ c), fun c => h.chain (u.2.1 ▸ c), fun x y z => h.gave x (u.2.2.1.symm.trans y) (by simpa only [Proc.depth, u.2.1] using z),
      fun j m => ?_, h.named⟩
    obtain ⟨b, x, z⟩ := h.quick j m
    have : j ≠ k := fun c => by subst c; dsimp only at m; rw [Option.isNone_iff_eq_none.1 qk] at m; cases m
    exact ⟨b, (u.2.2.2.1 j this).trans x, by dsimp only; rw [update_of_ne this]; exact z⟩
  | fast k r => dsimp only; split; exacts [fine_fast f h k r, no]
  | sum k y => exact fine_sum f h k y
  | drop =>
    dsimp only; split
    exacts [h.drop _, no]
  | spoil k =>
    refine .ret fun b e => ?_
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h.sane, h.none, h.chain, nofun, h.quick, h.named⟩
  | pass => exact no
theorem fine_reads (y) : Fine g i (a.reads i D l y) s fun _ _ => True := by
  refine fine_any ?_ (still_reads ..)
  cases y with
  | reply y =>
    rw [Proc.reads]; dsimp only; split_ifs
    all_goals first | exact (calm_want (x := .pub _) rfl).bind fun _ => ⟨True.intro⟩ | exact ⟨True.intro⟩
  | _ => exact ⟨trivial⟩
def AllPlaced (d : Desk G V) (s : Mid G) (i : Party G) : Prop := ∀ p, ∀ a ∈ d.procs p, Placed s i a
theorem fine_desk {d : Desk G V} (f : Fair s) (h : AllPlaced d s i) (hN : ∀ y, D.wire.task (l.map (·.2.1)) y = Naming.task y) (x) :
    Fine g i (d.step i D l x) s fun y s' => AllPlaced y.2 s' i := by
  have put {s'} (e : Ext s s') (p) (o : Option (Proc G)) (u : ∀ a ∈ o, Placed s' i a) : AllPlaced { d with procs := update d.procs p o } s' i := fun p' a m => by
    by_cases c : p' = p
    · subst c; simp only [update_self] at m; exact u a m
    · simp only [update_of_ne c] at m; exact (h p' a m).mono e
  have give {s₀} (e₀ : Ext s s₀) (p x) : Fine g i (d.give i D l p x) s₀ fun y s' => AllPlaced y.2 s' i := by
    unfold Desk.give; split
    swap; · exact .ret fun p a m => (h p a m).mono e₀
    rename_i e
    refine (fine_take (e₀.fair f) ((h _ _ e).mono e₀) _ _).bind fun y s' e' u => ?_
    split
    · exact .ret (put (e₀.trans e') _ _ fun _ m => by cases m; exact let v := u _ rfl; ⟨v.sane, v.none, v.chain, v.gave, v.quick, v.named⟩)
    · exact .ret fun p a m => (h p a m).mono (e₀.trans e')
  unfold Desk.step
  split
  · exact .ret h
  · exact .ret h
  · split
    · rename_i c
      exact (fine_one rfl).bind fun _ _ e _ => .ret (put e _ _ fun _ m => by cases m; exact ⟨sane_fresh, fun _ => rfl, nofun, fun _ => nofun, nofun, (hN _).symm.trans c.2.2⟩)
    · exact .ret h
  · refine .ret ?_
    dsimp only; split
    exacts [put .rfl _ _ (h _), h]
  · exact give .rfl _ _
  · rename_i p y
    refine Fine.bind (Q := fun _ _ => True) ?_ fun x s₀ e₀ _ => (give e₀ p x).bind fun z _ _ u => .ret ?_
    · cases d.procs p
      exacts [.ret trivial, fine_reads _]
    dsimp only; split
    swap; · exact u
    intro p' b m
    by_cases c : p' = p
    · subst c; simp only [Desk.erase, update_self] at m
      obtain ⟨b', m', rfl⟩ := Option.mem_map.1 m
      exact let v := u _ _ m'; ⟨v.sane, v.none, v.chain, nofun, v.quick, v.named⟩
    · simp only [Desk.erase, update_of_ne c] at m; exact u _ _ m

/-- Two hosts that agree on states that meet Inv, until the left one loses. -/
theorem val_until' {Q σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (Inv bad : σ → Prop)
    (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0)
    (same : ∀ x s, Inv s → ∃ r, h x s = .pure r ∧ Inv r.2 ∧ (¬ bad r.2 → h' x s = .pure r)) (p : Prog Q R α) (s : σ) (i : Inv s) :
    val h fin p s ≤ val h' fin p s := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s i
  | ask x k ih =>
    obtain ⟨r, e, i', u⟩ := same x s i
    rw [val_ask, val_ask, e, avg_pure]
    by_cases b : bad r.2
    · rw [zero _ _ b]; exact zero_le
    · rw [u b, avg_pure]; exact ih _ _ i'
end MoulinHelped.Sealed.OnBytes.Guard
