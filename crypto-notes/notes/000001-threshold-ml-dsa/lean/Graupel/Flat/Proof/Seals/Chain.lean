import Graupel.Flat.Proof.Plan.Order
/-! # Flat Graupel: the chains of hashes behind each request -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
open Graupel.Proof.Hops.Core (muOf)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (g : (z : Top) → z.Ans) (table : Table)

/-- The digest of a task. -/
abbrev taskId (t : Task) : Digest := F.hash (.task (sharing F T N table) t)
namespace Record
/-- The lists of the record grow, and so does the next free number. -/
structure Grows (s s' : Record E) : Prop where
  (listed : s.listed ⊆ s'.listed) (passed : s.passed ⊆ s'.passed) (next : s.next ≤ s'.next) (named : s.named ⊆ s'.named)
variable (s : Record E)
/-- The commitment number n belongs to the honest signer j of the task t. -/
structure Begun (n : ℕ) (j : Party) (t : Task) : Prop where
  (mem : j ∈ t.signers \ C) (enough : T ≤ #t.signers) (below : n + t.extra < s.next) (cap : n + t.extra < 2 ^ 64)
  (task : s.Has F (.task (sharing F T N table) t) (taskId F T N table t))
/-- The place x of party j comes from the task t and the list L, through the chain of hashes that gives its name. -/
structure Born (j : Party) (t : Task) (L : ByParty Digest) (x : Place E) : Prop where
  (mem : j ∈ t.signers \ C) (enough : T ≤ #t.signers) (full : On (· ∈ t.signers) L)
  (task : s.Has F (.task (sharing F T N table) t) (taskId F T N table t))
  (signers : x.signers = t.signers) (has : t.Has x.name.2) (streams : x.streams = g (.label (.streams x.id)))
  (block : x.block = E.eval j table.toTable x.streams) (passes : E.passes x.block)
  chain : ∃ (y : Party → Digest) (sid : Digest) (hs : List Digest),
    (∀ k ∈ t.signers, ((taskId F T N table t, k), (L k).getD 0, y k) ∈ s.passed) ∧
    let coin := g (.label (.coin (taskId F T N table t) L (t.signers.sort.map y)))
    x.id = g (.label (.blockId coin (.ofNat 8 (x.name.2 / 7)))) ∧ s.Has F (.batch (taskId F T N table t) L coin) sid ∧
    s.Has F (.blocks sid hs) x.name.1 ∧ ∃ h ∈ hs[x.name.2.val / 7]?, s.Has F (.block x.block) h
/-- The view of R1 was hashed from the batch's sums, with W at this attempt, and from μ. -/
def First (x : Place E) (first : Digest) (μ : Bytes) (W : Rounded) : Prop :=
  ∃ I Ws v, Ws x.name.2 = W ∧ (∃ t, s.Has F (.sums x.name.1 t Ws) v) ∧ s.Has F (.request v I μ) first
/-- The view of R2 was hashed from that of R1 and from the reports, with r at this attempt, and o is the pick. -/
def Second (x : Place E) (first second : Digest) (μ : Bytes) (W : Rounded) (r : Report) (o : Pick) : Prop :=
  ∃ rs, rs x.name.2 = some r ∧ r.Formed ∧ s.Has F (.keys first rs) second ∧
    pickAt g table μ (unmasked table.wMatrix W r.key) = some o
/-- The view of R3 was hashed from that of R2 and from the values, with v at this attempt. -/
def Third (x : Place E) (second third : Digest) (v : Fin P4) : Prop :=
  ∃ vs, vs x.name.2 = some v ∧ s.Has F (.values second vs) third
/-- Both earlier views of an attempt that has sent R2. -/
def Told (x : Place E) (first second : Digest) (μ : Bytes) (r : Report) (o : Pick) : Prop :=
  ∃ W, s.First F x first μ W ∧ s.Second F g table x first second μ W r o
/-- The context c of a pad on the value m leads down to the name of the place x. -/
def Pinned (m : Masked) (c : Context) (x : Place E) : Prop := c.attempt = x.name.2 ∧ match m with
  | .w => c.view = x.name.1
  | .key => ∃ μ W, s.First F x c.view μ W
  | .value => ∃ first μ r o, s.Told F g table x first c.view μ r o
  | .lock | .response => ∃ first second μ r o v, s.Told F g table x first second μ r o ∧ s.Third F x second c.view v
/-- The place x is a place of party j. -/
def Placed (j : Party) (x : Place E) : Prop := ∃ t L, s.Born F T N C g table j t L x
def LotSound (n : ℕ) : Lot → Prop
  | .free => True
  | .sealed j t _ => s.Begun F T N C table n j t
  | .shown j t L | .bound j t L _ => s.Begun F T N C table n j t ∧ On (· ∈ t.signers) L
def PhaseSound (j : Party) (τ : Name) : Phase E → Prop
  | .new | .over => True
  | .fixed x => x.name = τ ∧ s.Placed F T N C g table j x
  | .opened x first μ W => x.name = τ ∧ s.Placed F T N C g table j x ∧ s.First F x first μ W
  | .told x first second μ r o => x.name = τ ∧ s.Placed F T N C g table j x ∧ s.Told F g table x first second μ r o
/-- The invariant of the record. -/
structure Sound : Prop where
  (lots : ∀ n, s.LotSound F T N C table n (s.lot n)) (phases : ∀ j τ, s.PhaseSound F T N C g table j τ (s.phase j τ))

variable {F T N C g table s} {s' s'' : Record E} {n : ℕ} {j k : Party} {t t' : Task} {L L' : ByParty Digest} {x x' : Place E}
  {first first' second second' third : Digest} {μ μ' : Bytes} {W W' : Rounded} {r r' : Report} {o o' : Pick} {v v' : Fin P4}
  {m : Masked} {c : Context}

/-! ## These facts last -/
theorem Grows.rfl : Grows s s := ⟨fun _ => id, fun _ => id, le_rfl, fun _ => id⟩
theorem Grows.trans (a : Grows s s') (b : Grows s' s'') : Grows s s'' :=
  ⟨List.Subset.trans a.listed b.listed, List.Subset.trans a.passed b.passed, a.next.trans b.next, a.named.trans b.named⟩
section
variable (u : Grows s s')
include u
theorem Has.mono {y d} (h : s.Has F y d) : s'.Has F y d := ⟨u.listed h.1, h.2⟩
theorem Begun.mono (h : s.Begun F T N C table n j t) : s'.Begun F T N C table n j t :=
  ⟨h.mem, h.enough, h.below.trans_le u.next, h.cap, h.task.mono u⟩
theorem Born.mono (h : s.Born F T N C g table j t L x) : s'.Born F T N C g table j t L x := by
  obtain ⟨y, sid, hs, a, b, c, d, e, f, i⟩ := h.chain
  exact ⟨h.mem, h.enough, h.full, h.task.mono u, h.signers, h.has, h.streams, h.block, h.passes,
    y, sid, hs, fun k hk => u.passed (a k hk), b, c.mono u, d.mono u, e, f, i.mono u⟩
theorem Placed.mono (h : s.Placed F T N C g table j x) : s'.Placed F T N C g table j x :=
  let ⟨t, L, h⟩ := h; ⟨t, L, h.mono u⟩
theorem First.mono (h : s.First F x first μ W) : s'.First F x first μ W :=
  let ⟨I, Ws, v, a, b, c⟩ := h; ⟨I, Ws, v, a, b.imp fun _ b => b.mono u, c.mono u⟩
theorem Second.mono (h : s.Second F g table x first second μ W r o) : s'.Second F g table x first second μ W r o :=
  let ⟨rs, a, b, c, d⟩ := h; ⟨rs, a, b, c.mono u, d⟩
theorem Third.mono (h : s.Third F x second third v) : s'.Third F x second third v := let ⟨vs, a, b⟩ := h; ⟨vs, a, b.mono u⟩
theorem Told.mono (h : s.Told F g table x first second μ r o) : s'.Told F g table x first second μ r o :=
  let ⟨W, a, b⟩ := h; ⟨W, a.mono u, b.mono u⟩
theorem Pinned.mono (h : s.Pinned F g table m c x) : s'.Pinned F g table m c x := by
  refine ⟨h.1, ?_⟩
  have h := h.2
  cases m
  · exact h
  · exact let ⟨μ, W, a⟩ := h; ⟨μ, W, a.mono u⟩
  · exact let ⟨_, _, _, _, a⟩ := h; ⟨_, _, _, _, a.mono u⟩
  all_goals exact let ⟨_, _, _, _, _, _, a, b⟩ := h; ⟨_, _, _, _, _, _, a.mono u, b.mono u⟩
theorem LotSound.mono {l : Lot} (h : s.LotSound F T N C table n l) : s'.LotSound F T N C table n l := by
  cases l
  exacts [trivial, Begun.mono u h, ⟨h.1.mono u, h.2⟩, ⟨h.1.mono u, h.2⟩]
theorem PhaseSound.mono {τ} {p : Phase E} (h : s.PhaseSound F T N C g table j τ p) : s'.PhaseSound F T N C g table j τ p := by
  cases p
  exacts [trivial, ⟨h.1, h.2.mono u⟩, ⟨h.1, h.2.1.mono u, h.2.2.mono u⟩, ⟨h.1, h.2.1.mono u, h.2.2.mono u⟩, trivial]
end
theorem grows_note {y : Op E} (a : s.Allows F T N C g table y) (r : y.Reply) : Grows s (s.note g table y r) := by
  cases y
  case hash => exact ⟨fun _ => .tail _, fun _ => id, le_rfl, fun _ => id⟩
  case coin n j t tid => exact ⟨fun _ => id, fun _ => id, a.2.2.1.trans (by show n ≤ n + t.extra + 1; omega), fun _ => id⟩
  case test => exact ⟨fun _ => id, List.subset_append_right .., le_rfl, fun _ => id⟩
  case fix => exact ⟨fun _ => id, fun _ => id, le_rfl, subset_insert ..⟩
  case tell => simp only [note]; split <;> exact ⟨fun _ => id, fun _ => id, le_rfl, fun _ => id⟩
  all_goals exact ⟨fun _ => id, fun _ => id, le_rfl, fun _ => id⟩

/-! ## What each allowed request carries -/
section
variable (h : s.Sound F T N C g table)
include h
theorem Sound.begun {tid} (a : s.Allows F T N C g table (.reveal n j t tid L)) : s.Begun F T N C table n j t := by
  obtain ⟨⟨c, e, -⟩, -⟩ := a
  have := h.lots n; rwa [e] at this
theorem Sound.lot_fix (a : s.Allows F T N C g table (.fix n j t L x)) :
    s.Begun F T N C table n j t ∧ On (· ∈ t.signers) L := by
  have := h.lots n
  rcases a.1 with e | e <;> rwa [e] at this
theorem Sound.born (a : s.Allows F T N C g table (.fix n j t L x)) : s.Born F T N C g table j t L x :=
  have b := h.lot_fix a
  ⟨b.1.mem, b.1.enough, b.2, b.1.task, a.2.1, a.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2⟩
theorem Sound.opens {msg} (a : s.Allows F T N C g table (.opens j x c msg W)) :
    s.Placed F T N C g table j x ∧ s.First F x c.view (muOf (shakeAt g) table.pk msg) W := by
  have := h.phases j x.name
  rw [a.1] at this
  exact ⟨this.2, a.2.2.2⟩
theorem Sound.tell (a : s.Allows F T N C g table (.tell j x c r o)) : s.Placed F T N C g table j x ∧
    ∃ first μ W, s.phase j x.name = .opened x first μ W ∧ s.First F x first μ W ∧ s.Second F g table x first c.view μ W r o := by
  obtain ⟨first, μ, W, rs, e, a1, a2, a3, -, -, a4⟩ := a
  have := h.phases j x.name
  rw [e] at this
  exact ⟨this.2.1, first, μ, W, e, this.2.2, rs, a1, a2, a3, a4⟩
theorem Sound.close {y : Mark} (a : s.Allows F T N C g table (.close j x y)) : s.Placed F T N C g table j x ∧
    ∃ first second, s.phase j x.name = .told x first second y.μ y.report y.pick ∧
      s.Told F g table x first second y.μ y.report y.pick ∧ s.Third F x second y.lock.view y.value := by
  obtain ⟨first, second, v, vs, _, e, -, -, -, a1, a2, -⟩ := a
  have := h.phases j x.name
  rw [e] at this
  exact ⟨this.2.1, first, second, e, this.2.2, vs, a1, a2⟩
omit h in
theorem pinned_fix : s.Pinned F g table .w x.first x := ⟨rfl, rfl⟩
theorem Sound.pinned_opens {msg} (a : s.Allows F T N C g table (.opens j x c msg W)) : s.Pinned F g table .key c x :=
  ⟨a.2.1, _, _, (h.opens a).2⟩
theorem Sound.pinned_tell (a : s.Allows F T N C g table (.tell j x c r o)) : s.Pinned F g table .value c x := by
  obtain ⟨-, first, μ, W, -, b, d⟩ := h.tell a
  obtain ⟨_, _, _, _, -, -, -, -, e, -⟩ := a
  exact ⟨e, first, μ, r, o, W, b, d⟩
theorem Sound.pinned_close {y : Mark} (a : s.Allows F T N C g table (.close j x y)) :
    s.Pinned F g table .lock y.lock x ∧ s.Pinned F g table .response y.response x := by
  obtain ⟨-, first, second, -, b, d⟩ := h.close a
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, e1, e2, e3, -⟩ := a
  exact ⟨⟨e2, _, _, _, _, _, _, b, d⟩, e3, _, _, _, _, _, _, b, e1 ▸ d⟩
end

/-! ## The invariant -/
theorem Sound.start : (Record.start : Record E).Sound F T N C g table := ⟨fun _ => trivial, fun _ _ => trivial⟩
theorem Sound.of (h : s.Sound F T N C g table) (u : Grows s s')
    (a : ∀ n, s'.lot n = s.lot n ∨ s'.LotSound F T N C table n (s'.lot n))
    (b : ∀ j τ, s'.phase j τ = s.phase j τ ∨ s'.PhaseSound F T N C g table j τ (s'.phase j τ)) : s'.Sound F T N C g table :=
  ⟨fun n => (a n).elim (fun e => e ▸ (h.lots n).mono u) id, fun j τ => (b j τ).elim (fun e => e ▸ (h.phases j τ).mono u) id⟩
theorem update_cases {α β : Type} {i : DecidableEq α} {P : α → β → Prop} (f : α → β) {a : α} {b : β} (h : P a b) (a' : α) :
    @update _ _ i f a b a' = f a' ∨ P a' (@update _ _ i f a b a') := by
  by_cases e : a' = a
  · subst e; exact .inr (by rwa [update_self])
  · exact .inl (update_of_ne e ..)
theorem put_cases {P : Party → Name → Phase E → Prop} {τ p} (h : P j τ p) (k τ') :
    (s.put j τ p).phase k τ' = s.phase k τ' ∨ P k τ' ((s.put j τ p).phase k τ') := by
  by_cases e : k = j
  · subst e; simp only [put, update_self]; exact update_cases _ h τ'
  · exact .inl (by simp only [put, update_of_ne e])
theorem Sound.note (h : s.Sound F T N C g table) {y : Op E} (a : s.Allows F T N C g table y) (r : y.Reply) :
    (s.note g table y r).Sound F T N C g table := by
  have u := grows_note a r
  refine h.of u ?_ ?_
  · cases y
    case coin n j t tid =>
      exact update_cases (P := fun n l => LotSound F T N C table _ n l) _
        ⟨a.1, a.2.1, Nat.lt_succ_self _, a.2.2.2.1, (a.2.2.2.2.2 ▸ a.2.2.2.2).mono u⟩
    case reveal => exact update_cases (P := fun n l => LotSound F T N C table _ n l) _ ⟨(h.begun a).mono u, a.2.1⟩
    case fix => exact update_cases (P := fun n l => LotSound F T N C table _ n l) _ ⟨(h.lot_fix a).1.mono u, (h.lot_fix a).2⟩
    case tell => intro n; simp only [Record.note]; split <;> exact .inl rfl
    all_goals exact fun _ => .inl rfl
  · cases y
    case fix => exact put_cases (P := PhaseSound F T N C g table _) ⟨rfl, _, _, (h.born a).mono u⟩
    case opens => exact put_cases (P := PhaseSound F T N C g table _) ⟨rfl, (h.opens a).1.mono u, (h.opens a).2.mono u⟩
    case tell =>
      obtain ⟨p, first, μ, W, e, b, d⟩ := h.tell a
      simp only [Record.note, e] at u ⊢
      exact put_cases (P := PhaseSound F T N C g table _) ⟨rfl, p.mono u, W, b.mono u, d.mono u⟩
    case close => exact put_cases (P := PhaseSound F T N C g table _) trivial
    all_goals exact fun _ _ => .inl rfl

/-! ## Equal digests give equal data -/
theorem _root_.Graupel.Flat.Apart.mono {l l' : List (HashInput E)} (h : Apart F l') (u : l ⊆ l') : Apart F l :=
  fun x a y b => h x (u a) y (u b)
variable (p : Apart F s.listed)
include p
theorem Has.inj {y y' d} (a : s.Has F y d) (b : s.Has F y' d) : y = y' := p y a.1 y' b.1 (a.2.symm.trans b.2)
/-- Two places of one batch have one task and one list. -/
theorem Born.batch (a : s.Born F T N C g table j t L x) (b : s.Born F T N C g table k t' L' x') (e : x.name.1 = x'.name.1) :
    t = t' ∧ L = L' := by
  obtain ⟨y, sid, hs, -, -, a1, a2, -⟩ := a.chain
  obtain ⟨y', sid', hs', -, -, b1, b2, -⟩ := b.chain
  obtain ⟨rfl, -⟩ := HashInput.blocks.inj (Has.inj p a2 (e ▸ b2))
  obtain ⟨e1, e2, -⟩ := HashInput.batch.inj (Has.inj p a1 b1)
  exact ⟨(HashInput.task.inj (Has.inj p a.task (e1 ▸ b.task))).2, e2⟩
/-- Two places with one name differ in the string at most. -/
theorem Born.same (a : s.Born F T N C g table j t L x) (b : s.Born F T N C g table k t' L' x') (e : x.name = x'.name) :
    t = t' ∧ L = L' ∧ x.signers = x'.signers ∧ x.id = x'.id ∧ x.streams = x'.streams ∧ x.block = x'.block := by
  obtain ⟨rfl, rfl⟩ := Born.batch p a b (congrArg Prod.fst e)
  obtain ⟨y, sid, hs, -, a0, a1, a2, h, a3, a4⟩ := a.chain
  obtain ⟨y', sid', hs', -, b0, b1, b2, h', b3, b4⟩ := b.chain
  rw [← e] at b0 b2 b3
  obtain ⟨rfl, rfl⟩ := HashInput.blocks.inj (Has.inj p a2 b2)
  obtain ⟨-, -, e3⟩ := HashInput.batch.inj (Has.inj p a1 b1)
  obtain rfl : h = h' := Option.some.inj (a3.symm.trans b3)
  have i : x.id = x'.id := by rw [a0, b0, e3]
  exact ⟨rfl, rfl, a.signers.trans b.signers.symm, i, by rw [a.streams, b.streams, i], HashInput.block.inj (Has.inj p a4 b4)⟩
theorem Placed.signers (a : s.Placed F T N C g table j x) (b : s.Placed F T N C g table k x') (e : x.name.1 = x'.name.1) :
    x.signers = x'.signers := by
  obtain ⟨t, L, a⟩ := a; obtain ⟨t', L', b⟩ := b
  obtain ⟨rfl, -⟩ := Born.batch p a b e
  exact a.signers.trans b.signers.symm
theorem First.same (a : s.First F x first μ W) (b : s.First F x' first μ' W') :
    x.name.1 = x'.name.1 ∧ μ = μ' ∧ (x.name.2 = x'.name.2 → W = W') := by
  obtain ⟨I, Ws, v, rfl, ⟨_, a1⟩, a2⟩ := a; obtain ⟨I', Ws', v', rfl, ⟨_, b1⟩, b2⟩ := b
  obtain ⟨rfl, -, rfl⟩ := HashInput.request.inj (Has.inj p a2 b2)
  obtain ⟨e, -, rfl⟩ := HashInput.sums.inj (Has.inj p a1 b1)
  exact ⟨e, rfl, congrArg Ws⟩
theorem Second.same (a : s.Second F g table x first second μ W r o) (b : s.Second F g table x' first' second μ' W' r' o') :
    first = first' ∧ (x.name.2 = x'.name.2 → r = r') := by
  obtain ⟨rs, a1, -, a2, -⟩ := a; obtain ⟨rs', b1, -, b2, -⟩ := b
  obtain ⟨rfl, rfl⟩ := HashInput.keys.inj (Has.inj p a2 b2)
  exact ⟨rfl, fun e => Option.some.inj (a1.symm.trans (e ▸ b1))⟩
theorem Told.same (a : s.Told F g table x first second μ r o) (b : s.Told F g table x' first' second μ' r' o') :
    x.name.1 = x'.name.1 ∧ first = first' ∧ μ = μ' ∧ (x.name.2 = x'.name.2 → r = r' ∧ o = o') := by
  obtain ⟨W, a1, a2⟩ := a; obtain ⟨W', b1, b2⟩ := b
  obtain ⟨rfl, e1⟩ := Second.same p a2 b2
  obtain ⟨e2, rfl, e3⟩ := First.same p a1 b1
  refine ⟨e2, rfl, rfl, fun e => ?_⟩
  obtain rfl := e1 e; obtain rfl := e3 e
  obtain ⟨_, -, -, -, a3⟩ := a2; obtain ⟨_, -, -, -, b3⟩ := b2
  exact ⟨rfl, Option.some.inj (a3.symm.trans b3)⟩
theorem Third.same (a : s.Third F x second third v) (b : s.Third F x' second' third v') :
    second = second' ∧ (x.name.2 = x'.name.2 → v = v') := by
  obtain ⟨vs, a1, a2⟩ := a; obtain ⟨vs', b1, b2⟩ := b
  obtain ⟨rfl, rfl⟩ := HashInput.values.inj (Has.inj p a2 b2)
  exact ⟨rfl, fun e => Option.some.inj (a1.symm.trans (e ▸ b1))⟩
/-- The input of a pad fixes the name of the attempt. -/
theorem Pinned.same (a : s.Pinned F g table m c x) (b : s.Pinned F g table m c x') : x.name = x'.name := by
  refine Prod.ext ?_ (a.1.symm.trans b.1)
  have a := a.2; have b := b.2
  cases m
  · exact a.symm.trans b
  · obtain ⟨_, _, a⟩ := a; obtain ⟨_, _, b⟩ := b; exact (First.same p a b).1
  · obtain ⟨_, _, _, _, a⟩ := a; obtain ⟨_, _, _, _, b⟩ := b; exact (Told.same p a b).1
  all_goals
    obtain ⟨_, _, _, _, _, _, a, a'⟩ := a; obtain ⟨_, _, _, _, _, _, b, b'⟩ := b
    obtain ⟨rfl, -⟩ := Third.same p a' b'
    exact (Told.same p a b).1
end Record
end Graupel.Flat
