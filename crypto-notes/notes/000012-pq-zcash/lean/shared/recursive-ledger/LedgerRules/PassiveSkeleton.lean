import LedgerRules.RunFamilyWorld
import LedgerRules.CoreLeak
/-! The names of a passive run, read off the recursive design's ledger (CoreLeakView.S): skeleton of the world, and a pure invariant. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PassiveNames
open LedgerRules.AllowedLeakage LedgerRules.CoreLeakView LedgerRules.Priv.PlanLayout
theorem cp_inj {a b c d : Nat} (h : cp a b = cp c d) : a = c ∧ b = d := by
  have k : ∀ a b c d : Nat, a + b < c + d → cp a b < cp c d := fun a b c d l => by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt l) (Nat.succ_le_succ (Nat.succ_le_of_lt l))
    have e : (a + b).succ * (a + b).succ.succ = (a + b) * (a + b + 1) + 2 * (a + b + 1) := by simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add]; omega
    unfold cp; simp only [Nat.succ_eq_add_one] at this e; omega
  rcases Nat.lt_trichotomy (a + b) (c + d) with l | l | l
  · have := k _ _ _ _ l; omega
  · unfold cp at h; rw [l] at h; omega
  · have := k _ _ _ _ l; omega
variable (s : CoreLeakView.S)
abbrev ax (k : Nat) : Aux := s.aux.getD k default
def runK (r : Nat) : Prop := r % 2 = 0 ∧ (s.t.plan (r / 2)).no = 0
instance (r) : Decidable (runK s r) := by unfold runK; infer_instance
def ordK (k : Nat) : List Nat := let x := s.t.plan k; if x.closed then x.q.ord else List.range x.q.acts.length
def wireK (r : Nat) : List Act := if runK s r then (ordK s (r / 2)).filterMap ((s.t.plan (r / 2)).q.acts[·]?) else []
def plK (r : Nat) : Plan := { (s.t.plan (r / 2)).q with acts := (wireK s r).map fun a => { a with r := cp a.r a.i, i := 0 } }
def cfK (r f : Nat) : Note := chgAt (s.t.plan (r / 2)).q f
def ixK (r t : Nat) : Nat := ((wireK s r).getD t default).i
def scK (m : Note) : Prop := (∃ i, ref s i = (m, true)) ∨ ∃ r f, runK s r ∧ m = cfK s r f
def OutAt (c : Nat) (x : Nat × Nat) : Prop := ∃ a, (wireK s x.1)[x.2]? = some a ∧ a.spend = false ∧ a.n.cls = c
open Classical in
noncomputable def srcK (c : Nat) : PlanLayout.Src :=
  if h : ∃ x, OutAt s c x then .out h.choose.1 h.choose.2 else if c % 4 = 2 ∧ runK s (c / 4) then .fee (c / 4) else .adv
/-- names only; world_of fills in coins, grounds and sums -/
noncomputable def baseK (C : Nat) (psi rcm hk : Nat → Term) : Base where
  C := C; pl := plK s; kc r := (ax s (r / 2)).cap; cf := cfK s; own r := (s.t.plan (r / 2)).p; src := srcK s
  psi := psi; rcm := rcm; hk := hk; gnd _ := none; sc := scK s; run := runK s; pre r := [.num r]
  inj r t e := by simpa [Int.natCast_inj] using e
  od _ := .nil; tf _ := false; hf _ := true; rs := some; lo _ := 0; rh _ := .nil; ix _ _ := 0; st _ := default
/-- the last index at which plan k may be proved -/
def x1K (win k : Nat) : UInt64 := if win = 0 ∨ (ax s k).pub then 0 - 1 else uu (ax s k).xp + uu win
structure POk (k : Nat) (x : PlanR) (a : Aux) : Prop where
  q : x.q = { x.part with ord := x.q.ord }
  f : x.q.f = 2 * k ∧ x.q.me = 2 * k
  chg : ∃ key hk, x.q.chg = mkNote key x.q.cap (4 * (2 * k) + 2) (4 * (2 * k) + 2) 1 hk
  cap : a.cap = x.q.cap ∧ x.q.cap < 2 ^ 64
  slot : a.slot = (List.range x.q.acts.length).map some ∧ a.ins ≤ x.q.acts.length ∧ 0 < x.q.acts.length
  act : ∀ i y, x.q.acts[i]? = some y → y.r = 2 * k ∧ y.i = i ∧ y.spend = decide (i < a.ins) ∧ (i < a.ins → scK s y.n ∧ y.n.key.isSome) ∧
    (a.ins ≤ i → ∃ key v hk, y.n = mkNote key v (4 * cp (2 * k) (i - a.ins) + 1) (4 * cp (2 * k) (i - a.ins) + 1) 0 hk ∧ v < 2 ^ 64)
  ord : if x.closed then x.q.ord.Perm (List.range x.q.acts.length) else x.q.ord = []
def sl (a : Aux) (i : Nat) : Option Nat := (a.slot[i]?).join
/-- any layout: slot maps a requested action to its place, none if folded into the fee note -/
structure POkO (k : Nat) (x : PlanR) (a : Aux) : Prop where
  q : x.q = { x.part with ord := x.q.ord }
  f : x.q.f = 2 * k ∧ x.q.me = 2 * k
  chg : ∃ key hk, x.q.chg = mkNote key x.q.cap (4 * (2 * k) + 2) (4 * (2 * k) + 2) 1 hk
  cap : a.cap ≤ x.q.cap ∧ x.q.cap < 2 ^ 64
  slot : (a.slot.filterMap id = List.range x.q.acts.length ∧ ∀ i, i < a.ins → sl a i = some i) ∧ a.ins ≤ x.q.acts.length ∧ 0 < x.q.acts.length
  act : ∀ i y, x.q.acts[i]? = some y → y.r = 2 * k ∧ y.i = i ∧ y.spend = decide (i < a.ins) ∧ (i < a.ins → scK s y.n ∧ y.n.key.isSome) ∧
    (a.ins ≤ i → ∃ j key v hk, sl a (a.ins + j) = some i ∧ y.n = mkNote key v (4 * cp (2 * k) j + 1) (4 * cp (2 * k) j + 1) 0 hk ∧ v < 2 ^ 64)
  ord : if x.closed then x.q.ord.Perm (List.range x.q.acts.length) else x.q.ord = []
theorem cmp_get {α : Type} : ∀ (S : List (Option Nat)) (A : List (Option α)) (k m : Nat), (∀ i : Nat, (S[i]?.join).isSome = (A[i]?.join).isSome) →
    S.filterMap id = List.range' k m → ∀ (i j : Nat), S[i]?.join = some j → k ≤ j ∧ (A.filterMap id)[j - k]? = A[i]?.join
  | [], _, _, _, _, _, _, _, e => by simp at e
  | _ :: _, [], _, _, a, _, i, _, e => by have := a i; simp [e] at this
  | none :: S, x :: A, k, m, a, r, i, j, e => by
    obtain rfl : x = none := by simpa using a 0
    cases i with | zero => simp at e | succ i => exact cmp_get S A k m (fun i => a (i + 1)) r i j e
  | some t :: S, x :: A, k, m, a, r, i, j, e => by
    obtain ⟨y, rfl⟩ : ∃ y, x = some y := Option.isSome_iff_exists.1 (by simpa using a 0)
    cases m with
    | zero => cases r
    | succ m =>
      injection r with r1 r2; cases i with
      | zero => cases e; cases r1; simp
      | succ i =>
        have := cmp_get S A (k + 1) m (fun i => a (i + 1)) r2 i j e
        exact ⟨by omega, by rw [show j - k = j - (k + 1) + 1 by omega]; exact this.2⟩
theorem sl_inj {a : Aux} {n i i' j} (r : a.slot.filterMap id = List.range n) (p : sl a i = some j) (q : sl a i' = some j) : i = i' := by
  have g : ∀ i : Nat, (a.slot.mapIdx fun i o => o.map fun _ => i)[i]?.join = (sl a i).map fun _ => i := fun i => by
    rw [List.getElem?_mapIdx, sl]; cases a.slot[i]? <;> rfl
  have := cmp_get a.slot _ 0 n (fun i => by rw [g, Option.isSome_map]; rfl) (List.range_eq_range' ▸ r)
  have e := (this i j p).2.symm.trans (this i' j q).2; rw [g, g, p, q] at e; exact Option.some.inj e
theorem sl_range (a : Aux) : (List.range a.slot.length).filterMap (sl a) = a.slot.filterMap id := by
  conv => rhs; rw [show a.slot = (List.range a.slot.length).map (sl a) from List.ext_getElem (by simp) fun i l _ => by simp [sl, l]]
  rw [List.filterMap_map]; rfl
theorem POkO.ge {s k x a i j} (p : POkO s k x a) (e : sl a (a.ins + i) = some j) : a.ins ≤ j :=
  Nat.le_of_not_lt fun l => by have := sl_inj p.slot.1.1 e (p.slot.1.2 j l); omega
theorem POkO.T {s k x a} (p : POkO s k x a) (e : a.slot = (List.range x.q.acts.length).map some) (c : a.cap = x.q.cap) : POk s k x a :=
  ⟨p.q, p.f, p.chg, ⟨c, p.cap.2⟩, ⟨e, p.slot.2⟩, fun i y z => let ⟨b1, b2, b3, b4, b5⟩ := p.act i y z; ⟨b1, b2, b3, b4, fun l => by
    obtain ⟨j, key, v, hk, w, u⟩ := b5 l
    have : a.ins + j = i := sl_inj p.slot.1.1 w (by simp [sl, e, (List.getElem?_eq_some_iff.1 z).1])
    exact ⟨key, v, hk, by rwa [show i - a.ins = j by omega]⟩⟩, p.ord⟩
def tapeOf : Option Ev → Nat | some (.plan (tape := k) ..) => k | _ => 0
/-- names of delivered notes -/
def GotN : Prop := ∀ y ∈ s.t.got, (∃ a v c i, y.2 = { mkNote (some a) v c c 0 with id := 2 * i + 1 } ∧ c % 4 = 3 ∧ v < 2 ^ 64) ∧
  ∀ z ∈ s.t.got, (y.2.id = z.2.id ↔ y.2 = z.2) ∧ (y.2.cls = z.2.cls → y.2.key = z.2.key ∧ (y.2.v = z.2.v → y.2 = z.2))
structure SOk : Prop where
  len : s.aux.length = s.t.plans.length
  got : GotN s
  src : ∀ x ∈ s.t.plans, tapeOf x.src < s.t.out.length + 2
  plan : ∀ k, (s.t.plan k).no = 0 → POkO s k (s.t.plan k) (ax s k)
  cred : ∀ y ∈ s.t.credits, ∃ m, scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1
variable {s} (h : SOk s)
theorem no_lt {k} (n : (s.t.plan k).no = 0) : k < s.t.plans.length := by
  refine Nat.lt_of_not_le fun l => ?_; simp [Tab.plan, List.getElem?_eq_none l] at n
include h
theorem ref_outO {k i m} : ref s (.out k i) = (m, true) ↔ (s.t.plan k).no = 0 ∧
    ∃ j y, sl (ax s k) ((ax s k).ins + i) = some j ∧ (s.t.plan k).q.acts[j]? = some y ∧ y.n = m := by
  by_cases n : (s.t.plan k).no = 0
  · have e : (s.t.plan k).part.acts = (s.t.plan k).q.acts := by rw [(h.plan k n).q]
    show ((((sl (ax s k) ((ax s k).ins + i)).bind _).map _).getD _, _ && ((sl (ax s k) ((ax s k).ins + i)).bind _).isSome) = _ ↔ _
    rw [e]; cases sl (ax s k) ((ax s k).ins + i) with
    | none => simp
    | some j => cases c : (s.t.plan k).q.acts[j]? <;> simp [n, c]
  · simp [ref, n]
theorem ref_outU {k i m} (T : (s.t.plan k).no = 0 → POk s k (s.t.plan k) (ax s k)) :
    ref s (.out k i) = (m, true) ↔ (s.t.plan k).no = 0 ∧ ∃ y, (s.t.plan k).q.acts[(ax s k).ins + i]? = some y ∧ y.n = m := by
  rw [ref_outO h]; refine and_congr_right fun n => ?_
  rw [sl, (T n).slot.1]; generalize (ax s k).ins + i = j; by_cases l : j < (s.t.plan k).q.acts.length <;> simp [l]
theorem ref_sc {i m} (e : ref s i = (m, true)) : scK s m := .inl ⟨i, e⟩
omit h in
theorem ref_got {k m} : ref s (.got k) = (m, true) ↔ ∃ y, s.t.got[k]? = some y ∧ y.2 = m := by
  by_cases l : k < s.t.got.length <;> simp [ref, Tab.ref, l]
omit h in
theorem sc_got {y} (m : y ∈ s.t.got) : scK s y.2 := let ⟨k, e⟩ := List.getElem?_of_mem m; .inl ⟨.got k, ref_got.2 ⟨y, e, rfl⟩⟩
theorem ord_perm {k} (n : (s.t.plan k).no = 0) : (ordK s k).Perm (List.range (s.t.plan k).q.acts.length) := by
  have := (h.plan k n).ord; unfold ordK; dsimp only; split <;> simp_all
/-- the action at a wire place -/
theorem wire_get {r t : Nat} (u : runK s r) : (wireK s r)[t]? = ((ordK s (r / 2))[t]?).bind ((s.t.plan (r / 2)).q.acts[·]?) := by
  have p := ord_perm h u.2
  have : ∀ l : List Nat, (∀ i ∈ l, i < (s.t.plan (r / 2)).q.acts.length) → ∀ t : Nat,
      (l.filterMap ((s.t.plan (r / 2)).q.acts[·]?))[t]? = (l[t]?).bind ((s.t.plan (r / 2)).q.acts[·]?) := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => intro b t; have := b a (by simp); cases t <;> simp [this, ih fun i m => b i (by simp [m])]
  rw [wireK, if_pos u]; exact this _ (fun i m => List.mem_range.1 (p.mem_iff.1 m)) t
theorem wire_inv {r t : Nat} {a} (e : (wireK s r)[t]? = some a) : runK s r ∧ (ordK s (r / 2))[t]? = some a.i ∧ (s.t.plan (r / 2)).q.acts[a.i]? = some a := by
  have u : runK s r := Decidable.byContradiction fun u => by simp [wireK, u] at e
  rw [wire_get h u] at e; obtain ⟨i, p, q⟩ := Option.bind_eq_some_iff.1 e
  rw [((h.plan _ u.2).act i a q).2.1]; exact ⟨u, p, q⟩
theorem wire_has {k i : Nat} {y} (n : (s.t.plan k).no = 0) (e : (s.t.plan k).q.acts[i]? = some y) : ∃ t : Nat, (wireK s (2 * k))[t]? = some y := by
  obtain ⟨t, l, q⟩ := List.getElem_of_mem ((ord_perm h n).mem_iff.2 (List.mem_range.2 (List.getElem?_eq_some_iff.1 e).1))
  have z : 2 * k / 2 = k := by omega
  exact ⟨t, by rw [wire_get h ⟨by omega, z.symm ▸ n⟩, z, List.getElem?_eq_getElem l, q]; exact e⟩
theorem place_inj {r t u : Nat} {a b} (x : (wireK s r)[t]? = some a) (y : (wireK s r)[u]? = some b) (e : a.i = b.i) : t = u := by
  obtain ⟨n, p, _⟩ := wire_inv h x; obtain ⟨_, q, _⟩ := wire_inv h y
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 p).1 ((ord_perm h n.2).nodup_iff.2 List.nodup_range)).1 (by rw [p, q, e])
theorem out_cls {r t : Nat} {a} (x : (wireK s r)[t]? = some a) (o : a.spend = false) : (ax s (r / 2)).ins ≤ a.i ∧
    ∃ j key v hk, sl (ax s (r / 2)) ((ax s (r / 2)).ins + j) = some a.i ∧ a.n = mkNote key v (4 * cp r j + 1) (4 * cp r j + 1) 0 hk ∧ v < 2 ^ 64 := by
  obtain ⟨n, _, q⟩ := wire_inv h x; obtain ⟨_, _, c, _, d⟩ := (h.plan _ n.2).act _ _ q
  have l : (ax s (r / 2)).ins ≤ a.i := by simpa [o] using c
  have := d l; rw [show 2 * (r / 2) = r by have := n.1; omega] at this; exact ⟨l, this⟩
theorem out_uniq {c x y} (a : OutAt s c x) (b : OutAt s c y) : x = y ∧ c % 4 = 1 := by
  obtain ⟨r, t⟩ := x; obtain ⟨r', u⟩ := y; obtain ⟨a, p, o, rfl⟩ := a; obtain ⟨b, q, o', e⟩ := b; dsimp only at p q
  obtain ⟨_, _, _, _, _, l, k, _⟩ := out_cls h p o; obtain ⟨_, _, _, _, _, l', k', _⟩ := out_cls h q o'
  rw [k, k'] at e; rw [k]; simp only [mkNote] at e ⊢
  obtain ⟨rfl, rfl⟩ := cp_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (Nat.succ.inj e))
  exact ⟨by rw [place_inj h p q (Option.some.inj (l.symm.trans l'))], by omega⟩
theorem src_out {c r t} : srcK s c = .out r t ↔ OutAt s c (r, t) := by
  unfold srcK; split <;> rename_i e
  · exact ⟨fun k => by injection k with a b; rw [← a, ← b]; exact e.choose_spec, fun k => by rw [(out_uniq h e.choose_spec k).1]⟩
  · exact ⟨fun k => (by split at k <;> cases k), fun k => absurd ⟨_, k⟩ e⟩
theorem src_fee {c r} : srcK s c = .fee r ↔ runK s r ∧ c = 4 * r + 2 := by
  unfold srcK; split <;> rename_i e
  · have := (out_uniq h e.choose_spec e.choose_spec).2; exact ⟨nofun, fun k => by omega⟩
  · split <;> rename_i f
    · exact ⟨fun k => by injection k with k; subst k; exact ⟨f.2, by omega⟩, fun k => by rw [show c / 4 = r by omega]⟩
    · exact ⟨nofun, fun k => absurd ⟨by omega, by rw [show c / 4 = r by omega]; exact k.1⟩ f⟩
theorem src_adv {c} (e : c % 4 = 3) : srcK s c = .adv := by
  cases z : srcK s c with
  | adv => rfl
  | out => have := (out_uniq h ((src_out h).1 z) ((src_out h).1 z)).2; omega
  | fee => have := ((src_fee h).1 z).2; omega
theorem got_cls {y} (m : y ∈ s.t.got) : y.2.cls % 4 = 3 := by obtain ⟨_, _, _, _, e, c, _⟩ := (h.got y m).1; rw [e]; exact c
theorem cf_eq {r} (u : runK s r) : ∃ key hk, (plK s r).cap < 2 ^ 64 ∧ (plK s r).chg = cfK s r 0 ∧
    ∀ f, cfK s r f = mkNote key ((plK s r).cap - f) (4 * r + 2) (4 * r + 2) 1 hk := by
  have p := h.plan _ u.2; obtain ⟨key, hk, e⟩ := p.chg
  rw [show 2 * (r / 2) = r by have := u.1; omega] at e
  exact ⟨key, hk, p.cap.2, by simp only [plK, cfK, chgAt, AllowedLeakage.atFee, e]; rfl, fun f => by simp only [plK, cfK, chgAt, AllowedLeakage.atFee, e]; rfl⟩
/-- a note in scope is an output at its place, a change at some fee, or a delivered note -/
theorem sc_cases {m} (c : scK s m) : (∃ r t : Nat, ∃ a, (wireK s r)[t]? = some a ∧ a.spend = false ∧ a.n = m) ∨ (∃ r f, runK s r ∧ m = cfK s r f) ∨ ∃ y ∈ s.t.got, y.2 = m := by
  rcases c with ⟨⟨k, i⟩ | ⟨k, f⟩ | k, e⟩ | c
  case inr => exact .inr (.inl c)
  case chg => simp [ref] at e; exact .inr (.inl ⟨2 * k, f, ⟨by omega, by simpa using e.2.1⟩, by simp [cfK, e.1]⟩)
  case got => obtain ⟨y, a, b⟩ := ref_got.1 e; exact .inr (.inr ⟨y, List.mem_of_getElem? a, b⟩)
  left
  obtain ⟨n, j, y, z, p, q⟩ := (ref_outO h).1 e; obtain ⟨t, w⟩ := wire_has h n p
  exact ⟨_, t, y, w, by rw [((h.plan k n).act _ _ p).2.2.1]; exact decide_eq_false (Nat.not_lt.2 ((h.plan k n).ge z)), q⟩
theorem sc_mk {m} (c : scK s m) (n : m.cls % 4 ≠ 3) : ∃ kd, m = mkNote m.key m.v m.cls m.cls kd m.hk ∧ m.v < 2 ^ 64 := by
  rcases sc_cases h c with ⟨r, t, a, p, o, rfl⟩ | ⟨r, f, u, rfl⟩ | ⟨y, a, rfl⟩
  · obtain ⟨_, _, _, _, _, _, e, b⟩ := out_cls h p o; rw [e]; exact ⟨0, rfl, b⟩
  · obtain ⟨_, _, l, _, e⟩ := cf_eq h u; rw [e]; exact ⟨1, rfl, by simp only [mkNote]; omega⟩
  · exact absurd (got_cls h a) n
theorem sc_adv {m} (c : scK s m) (n : m.cls % 4 = 3) : ∃ y ∈ s.t.got, y.2 = m := by
  rcases sc_cases h c with ⟨r, t, a, p, o, rfl⟩ | ⟨r, f, u, rfl⟩ | z
  · have := (out_uniq h (x := (r, t)) (y := (r, t)) ⟨a, p, o, rfl⟩ ⟨a, p, o, rfl⟩).2; omega
  · obtain ⟨_, _, _, _, e⟩ := cf_eq h u; rw [e] at n; simp only [mkNote] at n; omega
  · exact z
theorem sc_v {m} (c : scK s m) : m.v < 2 ^ 64 ∧ m.grp = m.cls ∧ (m.id % 2 = 1 ↔ m.cls % 4 = 3) := by
  by_cases n : m.cls % 4 = 3
  · obtain ⟨y, a, rfl⟩ := sc_adv h c n; obtain ⟨_, _, _, _, e, _, v⟩ := (h.got y a).1
    exact ⟨by rw [e]; exact v, by rw [e]; rfl, iff_of_true (by rw [e]; dsimp only; omega) n⟩
  · obtain ⟨_, e, v⟩ := sc_mk h c n
    exact ⟨v, congrArg Note.grp e, iff_of_false (by have := congrArg Note.id e; simp only [mkNote] at this; omega) n⟩
theorem id_key {m d} (a : scK s m) (b : scK s d) (e : m.id = d.id) : m.cls = d.cls ∧ m.v = d.v ∧ m.key = d.key ∧ (m.key = none → m.hk = d.hk) := by
  have i := (sc_v h a).2.2.symm.trans (e ▸ (sc_v h b).2.2)
  by_cases n : m.cls % 4 = 3
  · obtain ⟨y, p, rfl⟩ := sc_adv h a n; obtain ⟨z, q, rfl⟩ := sc_adv h b (i.1 n); rw [((h.got y p).2 z q).1.1 e]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨_, p, _⟩ := sc_mk h a n; obtain ⟨_, q, _⟩ := sc_mk h b (mt i.2 n)
  have p := congrArg Note.id p; have q := congrArg Note.id q; simp only [mkNote] at p q
  obtain ⟨x, y⟩ := cp_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (p.symm.trans (e.trans q))); obtain ⟨v, z⟩ := cp_inj y
  refine ⟨(cp_inj x).1, v, ?_⟩
  rcases k : m.key with _ | ⟨_, _⟩ <;> rcases k' : d.key with _ | ⟨_, _⟩ <;> simp only [k, k'] at z <;> try omega
  · exact ⟨rfl, fun _ => by omega⟩
  · obtain ⟨rfl, rfl⟩ := cp_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj z)); exact ⟨rfl, nofun⟩
omit h in
theorem base_n (C psi rcm hk r) : (baseK s C psi rcm hk).tw.n r = (wireK s r).length := List.length_map _
omit h in
theorem base_at {C psi rcm hk} {r t : Nat} {a} (e : (wireK s r)[t]? = some a) : (baseK s C psi rcm hk).tw.at_ r t = { a with r := cp a.r a.i, i := 0 } := by
  show ((wireK s r).map _).getD t default = _; simp [e]
theorem wire_r {r t : Nat} {a} (e : (wireK s r)[t]? = some a) : a.r = r ∧ scK s a.n ∧ (a.spend = true → a.n.key.isSome) := by
  obtain ⟨n, _, q⟩ := wire_inv h e; obtain ⟨z, _, c, d, o⟩ := (h.plan _ n.2).act _ _ q
  refine ⟨by have := n.1; omega, ?_, fun k => (d (by simpa [k] using c)).2⟩
  by_cases l : a.i < (ax s (r / 2)).ins
  · exact (d l).1
  · obtain ⟨j, _, _, _, w, _⟩ := o (Nat.le_of_not_lt l); exact .inl ⟨.out (r / 2) j, (ref_outO h).2 ⟨n.2, _, a, w, q, rfl⟩⟩
theorem sc_src {m} (c : scK s m) : (∃ r t : Nat, ∃ a, (wireK s r)[t]? = some a ∧ a.spend = false ∧ a.n = m ∧ srcK s m.cls = .out r t) ∨
    (∃ r f, runK s r ∧ m = cfK s r f ∧ m.cls = 4 * r + 2 ∧ srcK s m.cls = .fee r) ∨ ∃ y ∈ s.t.got, y.2 = m ∧ srcK s m.cls = .adv :=
  (sc_cases h c).imp (fun ⟨r, t, a, p, o, e⟩ => ⟨r, t, a, p, o, e, (src_out h).2 ⟨a, p, o, by rw [e]⟩⟩) (Or.imp (fun ⟨r, f, u, e⟩ => by
    obtain ⟨_, _, _, _, k⟩ := cf_eq h u
    have : m.cls = 4 * r + 2 := by rw [e, k]; rfl
    exact ⟨r, f, u, e, this, (src_fee h).2 ⟨u, this⟩⟩) fun ⟨y, a, e⟩ => ⟨y, a, e, src_adv h (e ▸ got_cls h a)⟩)
/-- the names of a passive run are faithful -/
theorem names (C psi rcm hk) (cl : ∀ m m', scK s m → scK s m' → srcK s m.cls = .adv ∨ srcK s m'.cls = .adv → m.key = m'.key →
    rcm m.cls = rcm m'.cls → psi m.cls = psi m'.cls → m.cls = m'.cls) : (baseK s C psi rcm hk).Names := by
  have get : ∀ {r t}, t < (baseK s C psi rcm hk).tw.n r → ∃ a, (wireK s r)[t]? = some a := fun l => ⟨_, List.getElem?_eq_getElem (base_n .. ▸ l)⟩
  have cc : ∀ {r}, runK s r → (plK s r).chg.cls = 4 * r + 2 := fun u => by obtain ⟨_, _, _, a, b⟩ := cf_eq h u; rw [a, b]; rfl
  refine ⟨fun r t r' u _ _ l l' e => ?_, fun _ _ _ => rfl, fun r t _ l o => ?_, fun r u => (src_fee h).2 ⟨u, cc u⟩, fun _ _ => rfl, fun k r t e => ?_,
    fun k r e => ?_, fun m r t c e => ?_, fun m r c e => ?_, cl, fun r t _ l => ?_,
    fun r f u _ => ⟨.inr ⟨r, 0, u, (cf_eq h u).choose_spec.choose_spec.2.1⟩, .inr ⟨r, f, u, rfl⟩⟩, fun m c => (sc_v h c).1⟩
  · obtain ⟨a, p⟩ := get l; obtain ⟨b, q⟩ := get l'
    simp only [base_at p, base_at q, SymbolicName.pw, Term.coin.injEq, (wire_r h p).1, (wire_r h q).1] at e
    obtain ⟨rfl, z⟩ := cp_inj (show cp r a.i = cp r' b.i by omega); exact ⟨rfl, place_inj h p q z⟩
  · obtain ⟨a, p⟩ := get l; rw [base_at p] at o ⊢; exact (src_out h).2 ⟨a, p, o, rfl⟩
  · obtain ⟨a, p, o, z⟩ := (src_out h).1 e
    exact ⟨(wire_inv h p).1, ⟨base_n .. ▸ (List.getElem?_eq_some_iff.1 p).1, by rw [base_at p]; exact o⟩, by rw [base_at p]; exact z.symm⟩
  · have := (src_fee h).1 e; exact ⟨this.1, this.2.trans (cc this.1).symm⟩
  · rcases sc_src h c with ⟨_, _, a, p, _, rfl, z⟩ | ⟨_, _, _, _, _, z⟩ | ⟨_, _, _, z⟩ <;> cases z.symm.trans e
    rw [base_at p]; exact ⟨rfl, rfl⟩
  · rcases sc_src h c with ⟨_, _, _, _, _, _, z⟩ | ⟨_, _, _, rfl, _, z⟩ | ⟨_, _, _, z⟩ <;> cases z.symm.trans e
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, p⟩ := get l; rw [base_at p]; exact (wire_r h p).2
end LedgerRules.Priv.PassiveNames
