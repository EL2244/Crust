import Sylvanite.Proof.Impl.Tokens.DeskRealDrive
/-! The relation between desk.rs over the store and `hall` over the clients. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Impl.Tok.Shape

variable {T K St Sk E : Type} (D P : ℕ) (k : Kind) (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : U8)

def blankClerk (op : U8) : desk.Clerk := ⟨op, false, 0#u8, 0#u64, 0#u64, 0#u8, false, .new _, 0#u64⟩

theorem made_facts {c key c₀} (h : made I code k c key = some c₀) : c₀.config = completed c ∧ New c₀ ∧
    accept.config_ok (completed c) = .ok true ∧ (completed c).period = c.period ∧ ∀ key', (made I code k c key').isSome := by
  simp only [made, engine.new, lift, bind_tc_ok, Impl.Tok.Engine.val_bind, memory, completed] at h ⊢
  rcases e : val (kind.kind c.kind.value) with _ | _ | x <;> simp [e, Impl.Tok.Engine.val_ok, Impl.Tok.Engine.val_bind] at h ⊢
  rcases e₃ : val (accept.config_ok { c with kind := x }) with _ | _ | _ <;> simp [e₃, Impl.Tok.Engine.val_ok] at h ⊢
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨rfl, ⟨rfl, rfl, rfl⟩, Impl.Tok.Engine.val_some.1 e₃, p, q⟩

theorem sound_of {c : accept.Config} (h : accept.config_ok (completed c) = .ok true) (p : (completed c).period = c.period)
    (r : val (desk.roomy c) = some true) : Sound (completed c) := by
  have o := config_ok_spec (completed c)
  have r' := roomy_spec c
  rw [h, WP.spec_ok] at o
  rw [Impl.Tok.Engine.val_some.1 r, WP.spec_ok] at r'
  have o := o rfl
  refine ⟨by simpa [cfgV] using o.issuer, by simpa [cfgV] using o.cells.1, fun x hx => ?_, p ▸ ⟨(r'.1 rfl).1, (r'.1 rfl).2.1⟩⟩
  have := o.cells.2 (cellV x) (List.mem_map_of_mem hx)
  refine ⟨by have := this.1; simp [cellV] at this; scalar_tac, ?_⟩
  have y := this.2
  split at y
  · obtain ⟨_, -, -, -, this⟩ := y; simp [cellV] at this; scalar_tac
  · simp [cellV, bytesV] at y; simp [y]

variable [Secrets]

theorem opened_eq (c : accept.Config) (no op site) : opened k I code c no op site =
    if val (desk.roomy c) = some true ∧ op ∈ [0#u8, 1#u8, 3#u8] then
      (made I code k c (secret c no)).map fun x => ⟨x, site, blankClerk op, .List⟩ else none := by
  obtain ⟨b, e, -⟩ := WP.spec_imp_exists (roomy_spec c)
  simp only [opened, desk.open, made, e, bind_tc_ok, recs, nums, Impl.Tok.Engine.val_ok]
  cases b
  · simp [Impl.Tok.Engine.val_ok]
  rw [if_pos rfl]
  by_cases o : op = 0#u8 <;> by_cases o' : op = 1#u8 <;> by_cases o'' : op = 3#u8 <;>
    rcases z : val (engine.new I c (secret c no)) with _ | _ | _ <;>
    simp [*, Impl.Tok.Engine.val_ok, Impl.Tok.Engine.val_bind, core.result.Result.Insts.CoreOpsTry.branch, blankClerk,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

structure Born (c : accept.Config) (lead no : ℕ) (c₀ : engine.Client K St) : Prop where
  made : made I code k c (secret c no) = some c₀
  roomy : val (desk.roomy c) = some true
  sound : Sound (completed c)
  period : (completed c).period.val = P
  lead : lead ≤ D

structure Stock (N : ℕ) (c : accept.Config) (s : Bytes → Bytes) (g : Shelf) (u : Ind.User K St) : Prop where
  recs : ∀ r : U8, r.val < 4 → r ≠ 2#u8 → s (nameB c r 0#u8) = u.records r
  shelf : ∀ x : U8, x.val < 3 → s (nameB c 2#u8 x) = u.shelves x.val
  lease : s (nameB c 4#u8 0#u8) = enc g.lease
  small : g.lease.1 ≤ N ∧ g.lease.2 < 2 ^ 64 ∧ (g.lease.1 = 0 → g.lease.2 = 0)
  bar : s (nameB c 5#u8 0#u8) = if g.bar then [1] else []

def URel (N : ℕ) (w : User) (g : Shelf) (u : Ind.User K St) : Prop := w.key = g.key ∧
  (w.cfg = none ∧ g.cfg = none ∧ u.cfg = none ∧ (∀ r, u.records r = []) ∧ (∀ x, u.shelves x = []) ∨
    ∃ c lead no c₀, w.cfg = some (c, lead, no) ∧ g.cfg = some (c, lead) ∧ u.cfg = some (c, lead.val) ∧ u.no = no ∧
      Born D P k I code c lead no c₀ ∧ Stock N (completed c) w.store g u)

/-- The action that belongs to a stage. -/
def Suits : Stage → Action → Prop
  | .pass, .Read _ | .pass, .Swap .. | .pass, .Get .. | .pass, .Post .. | .list, .List => True
  | .barring, a => a = .Read 2#u8
  | .peek, .Swap r .. | .take, .Swap r .. | .unbar, .Swap r .. => r = 0#u8
  | .barred, .Swap r .. => r = 2#u8
  | .release, a => ended a
  | _, _ => False

/-- `tb` has the three objects of the clients that stand for this one. -/
structure Still (N : ℕ) (s : accept.Config) (c₀ : engine.Client K St) (d : desk.Desk K St) (c : Clerk) (tb : ℕ → Option (Ind.Tab K St)) : Prop where
  kept : d.site = c.site ∧ d.client.config = completed s
  same : Same d.clerk c
  small : c.shelf < 3 ∧ c.began < 2 ^ 63 ∧ c.version ≤ N
  others : ∀ x < 3, x ≠ c.shelf → ∀ y ∈ tb x, Base c₀ y.now
  cur : (tb c.shelf).elim (Base c₀ d.client) (·.now = d.client)
  fresh : (c.op = 0#u8 → d.client.memory.shown ∨ Base c₀ d.client) ∧ (c.started = false → Base c₀ d.client)

structure Act (s : accept.Config) (d : desk.Desk K St) (c : Clerk) (tab : Option (Ind.Tab K St)) (io : desk.Io) (a : Action) : Prop where
  io : io = ioOf (completed s) d.clerk a c.stage
  todo : c.todo = Ind.shown a ∧ (c.stage ≠ .pass → d.todo = a)
  stage : d.clerk.stage = stg c.stage ∧ d.clerk.last.val = c.last
  pair : Pair d.client.at a
  shape : Suits c.stage a
  started : c.started = true ∧ (c.op = 0#u8 → d.client.memory.shown ∨ c.stage = .release)
  tab : c.stage ≠ .release → d.clerk.shelf.val = c.shelf ∧ ∃ x ∈ tab, x.todo = some a ∧ x.drawn = d.client.engine.drawn ∧
    (counts a → x.drawn = false → c.last ≤ x.asked + 300)
  take : c.stage = .take → vV d.clerk.lease = enc (c.version, c.till) ∧ c.till < 2 ^ 64 ∧ (c.version = 0 → c.till = 0)

def seats (u : Ind.User K St) (h x : ℕ) := u.tabs true (3 * h + x % 3)

def TRel (N : ℕ) (cf : Option (accept.Config × Fin 3001 × ℕ)) (tb : ℕ → Option (Ind.Tab K St)) (t : Tab K St) (c : Clerk) : Prop :=
  t.owner = c.owner ∧ t.dead = c.dead ∧ (c.stage = .idle → t.todo = none) ∧ (c.dead → c.stage = .idle) ∧ ∃ s lead no c₀, cf = some (s, lead, no) ∧
    made I code k s (secret s no) = some c₀ ∧ (c.dead = false → Still N s c₀ t.d c tb ∧
      (c.stage ≠ .idle → ∃ io a, t.todo = some io ∧ Act s t.d c (tb c.shelf) io a))

variable {Λ : Keys.Lists}

structure Bound (N : ℕ) (w : World Λ K St) (g : Hall Λ) (s : Below K St) : Prop where
  now : w.now = g.now ∧ s.2.time = w.now.1 ∧ w.now.1 < 2 ^ 62
  count : w.count = g.count ∧ s.2.users = w.count
  keys : w.issued = g.issued ∧ w.newest = g.newest
  user : ∀ n, URel D P k I code N (w.users n) (g.users n) (s.1 n)
  free : ∀ h, w.tabs h = none → g.clerks h = none ∧ ∀ n x, seats (s.1 n) h x = none
  tab : ∀ h, ∀ t ∈ w.tabs h, ∃ c ∈ g.clerks h, TRel k I code N (w.users t.owner).cfg (seats (s.1 t.owner) h) t c

variable {D P k I code} {N N' : ℕ}

theorem URel.more {w g} {u : Ind.User K St} (h : URel D P k I code N w g u) (e : N ≤ N') : URel D P k I code N' w g u :=
  ⟨h.1, h.2.imp_right fun ⟨c, a, b, d, p, q, r, s, t, y⟩ =>
    ⟨c, a, b, d, p, q, r, s, t, { y with small := ⟨y.small.1.trans e, y.small.2⟩ }⟩⟩

theorem URel.alone {w g i} {u u' : Ind.User K St} (h : URel D P k I code N w g u) (e : Alone u u' i) : URel D P k I code N w g u' := by
  refine ⟨h.1, ?_⟩
  rw [e.cfg, e.no, e.records, e.shelves]
  exact h.2.imp_right fun ⟨c, a, b, d, p, q, r, s, t, y⟩ =>
    ⟨c, a, b, d, p, q, r, s, t, e.records ▸ y.recs, e.shelves ▸ y.shelf, y.lease, y.small, y.bar⟩

theorem TRel.more {cf tb c} {t : Tab K St} (h : TRel k I code N cf tb t c) (e : N ≤ N') : TRel k I code N' cf tb t c :=
  let ⟨a, b, c, d, s, lead, no, c₀, p, q, r⟩ := h
  ⟨a, b, c, d, s, lead, no, c₀, p, q, fun x => ⟨{ (r x).1 with small := ⟨(r x).1.small.1, (r x).1.small.2.1, (r x).1.small.2.2.trans e⟩ }, (r x).2⟩⟩

variable {w w' : World Λ K St} {g g' : Hall Λ} {s s' : Below K St}

theorem Bound.more (r : Bound D P k I code N w g s) (e : N ≤ N') : Bound D P k I code N' w g s :=
  { r with user := fun n => (r.user n).more e, tab := fun h t x => let ⟨c, a, b⟩ := r.tab h t x; ⟨c, a, b.more e⟩ }

/-- A step of object `h` of client `n`. -/
theorem Bound.put (r : Bound D P k I code N w g s) (e : N ≤ N') {n h t c} (ht : w'.tabs = Function.update w.tabs h (some t))
    (hc : g'.clerks = Function.update g.clerks h (some c)) (o : t.owner = n)
    (us : ∀ j ≠ n, w'.users j = w.users j ∧ g'.users j = g.users j ∧ s'.1 j = s.1 j) (cf : (w'.users n).cfg = (w.users n).cfg)
    (tb : ∀ j, j / 3 ≠ h → (s'.1 n).tabs true j = (s.1 n).tabs true j)
    (a : w'.now = w.now ∧ g'.now = g.now ∧ s'.2.time = s.2.time) (b : w'.count = w.count ∧ g'.count = g.count ∧ s'.2.users = s.2.users)
    (ks : w'.issued = g'.issued ∧ w'.newest = g'.newest) (U : URel D P k I code N' (w'.users n) (g'.users n) (s'.1 n))
    (Tb : TRel k I code N' (w.users n).cfg (seats (s'.1 n) h) t c) : Bound D P k I code N' w' g' s' := by
  have se : ∀ j, j ≠ h → ∀ m, seats (s'.1 m) j = seats (s.1 m) j := fun j ne m => funext fun x => by
    by_cases q : m = n
    · exact q ▸ tb _ (by omega)
    · rw [(us m q).2.2]
  have cf' : ∀ m, (w'.users m).cfg = (w.users m).cfg := fun m => by
    by_cases q : m = n
    · exact q ▸ cf
    · rw [(us m q).1]
  refine ⟨by rw [a.1, a.2.1, a.2.2]; exact r.now, by rw [b.1, b.2.1, b.2.2]; exact r.count, ks, fun m => ?_, fun j x => ?_, fun j y x => ?_⟩
  · by_cases q : m = n
    · exact q ▸ U
    · rw [(us m q).1, (us m q).2.1, (us m q).2.2]; exact (r.user m).more e
  · by_cases q : j = h
    · simp [ht, q] at x
    · simp only [ht, hc, Function.update_of_ne q, se j q] at x ⊢; exact r.free j x
  · by_cases q : j = h
    · subst q
      simp only [ht, hc, Function.update_self, Option.mem_def, Option.some.injEq] at x ⊢
      subst x
      exact ⟨c, rfl, by rw [o, cf]; exact Tb⟩
    · simp only [ht, hc, Function.update_of_ne q, se j q, cf'] at x ⊢
      obtain ⟨c, p, z⟩ := r.tab j y x
      exact ⟨c, p, z.more e⟩

end Sylvanite.Tok.Desk
