import NistP.Small.Check.Taint
import NistP.Edge.Memory
import NistP.Edge.Sim
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Notation
import Batteries.Tactic.SeqFocus
import Batteries.Tactic.Init
/-! # Two runs that differ in secrets show the same (the statement; the check is Check/Step) -/
namespace NistP.Small.Taint
open NistP.Edge

def Inside (p : Option Ptr) (b o : ℕ) : Prop := ∃ q, p = some q ∧ q.blk = b ∧ q.lo ≤ o ∧ o < q.hi

/-- The machine writes to its memory and its output only, and what it writes depends on the objects of its arguments only.  Its status is taken to be known,
and with opens its output too: they are the same for the same arguments. -/
structure Machine (X : Outside) (f : String) (opens : Bool) : Prop where
  frame : ∀ args m v m', X f args m = some (v, m') → m'.size = m.size ∧ (∀ b, m.opened b = false → m'[b]? = m[b]?) ∧
    ∀ b o, ¬ Inside (memory args) b o → ¬ Inside (output args) b o → m'.cell b o = m.cell b o
  same : ∀ args m v m' k w k', X f args m = some (v, m') → X f args k = some (w, k') → v = w ∧
    ((∀ p ∈ places args, ∀ o, p.lo ≤ o → o < p.hi → m.cell p.blk o = k.cell p.blk o) → ∀ b o, Inside (memory args) b o ∨ Inside (output args) b o → m'.cell b o = k'.cell b o) ∧
    (opens = true → ∀ b o, Inside (output args) b o → m'.cell b o = k'.cell b o)

/-- Two calls of f that end, on inputs that agree in the bytes seen, show the same branches, places, counts of shifts, comparisons, divisions and calls, and leave
the same bytes in the output from first on. -/
def Alike (P : Program) (X : Outside) (f : String) (nIn nOut first : ℕ) (seen : ℕ → Bool) : Prop :=
  ∀ m k v w m' k' s t, P.Loaded m → P.Loaded k → m.size = P.data.length + 2 → k.size = P.data.length + 2 →
    (∀ o < nIn, seen o = true → m.cell P.data.length o = k.cell P.data.length o) →
    Runs P X f (arguments P nIn nOut) m v m' s → Runs P X f (arguments P nIn nOut) k w k' t →
    s = t ∧ ∀ o, first ≤ o → o < nOut → m'.cell (P.data.length + 1) o = k'.cell (P.data.length + 1) o

def A.R {α : Type} : A α → α → α → Prop
  | .known a, x, y => x = a ∧ y = a
  | .pub, x, y => x = y
  | .sec, _, _ => True

variable {α β γ δ : Type} {nD : ℕ}

theorem A.R.eq {a : A α} {x y} (h : a.R x y) (o : a.open = true) : x = y := by cases a <;> simp_all [A.R, A.open]
theorem A.R.of {a : A α} {x y v} (h : a.R x y) (o : a.get = some v) : x = v ∧ y = v := by cases a <;> simp_all [A.R, A.get]
theorem level_R {c : Bool} {x y : α} (h : c = true → x = y) : (level c).R x y := by cases c <;> simp_all [level, A.R]
theorem nat_R {a x y n} (h : a.R x y) (e : nat a = some n) : x.nat = some n ∧ y.nat = some n := by
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨rfl, rfl⟩ := h.of e1; exact ⟨e2, e2⟩
theorem place_R {a x y n} (h : a.R x y) (e : place a = some n) : x.place = some n ∧ y.place = some n := by
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨rfl, rfl⟩ := h.of e1; exact ⟨e2, e2⟩

def Lists (d : α) (a : List (A α)) (x y : List α) : Prop := a.length = x.length ∧ a.length = y.length ∧ ∀ i, (a.getD i .sec).R (x.getD i d) (y.getD i d)

theorem shrunk (xs : Array α) (k i : ℕ) : (xs.shrink k)[i]? = if i < k then xs[i]? else none := by
  rw [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
  split <;> split <;> simp_all <;> omega
theorem outlive_R {b a x y} (h : a.R x y) : (outlive b a).R (x.outlive b) (y.outlive b) := by cases a <;> simp_all [outlive, A.R]

theorem binary_sound {o t a b x y x' y' u r r'} (ha : a.R x x') (hb : b.R y y') {i j i' j'} (e1 : x.nat = some i) (e2 : y.nat = some j) (e3 : x'.nat = some i') (e4 : y'.nat = some j')
    (f : binary o t a b = some u) (g : o.eval t i j = some r) (g' : o.eval t i' j' = some r') : o.shows i j r = o.shows i' j' r' ∧ u.R (.int r) (.int r') := by
  have A (h : a.open = true) : i = i' := by have := ha.eq h; simp_all
  have B (h : b.open = true) : j = j' := by have := hb.eq h; simp_all
  have C (h : (a.open && b.open) = true) : r = r' := by simp only [Bool.and_eq_true] at h; have := A h.1; have := B h.2; simp_all
  unfold binary at f
  split at f
  · rename_i p q ep eq
    have := nat_R ha ep; have := nat_R hb eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = p ∧ j = q ∧ i' = p ∧ j' = q := by simp_all
    rw [g] at f g'; cases f; cases g'; exact ⟨rfl, rfl, rfl⟩
  · split at f <;> cases f
    rename_i h
    refine ⟨?_, level_R fun k => by rw [C k]⟩
    cases o <;> simp only [hides] at h <;> simp only [Op.shows] <;> first | rfl | rw [C h] | rw [B h] | rw [A h] | (simp only [Bool.and_eq_true] at h; rw [A h.1, B h.2])

theorem lists_known {d : α} : ∀ {a : List (A α)} {k x y}, Lists d a x y → a.mapM A.get = some k → x = k ∧ y = k
  | [], _, [], [], _, e => by cases e; exact ⟨rfl, rfl⟩
  | u :: a, _, v :: x, w :: y, h, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨p, e1, k, e2, rfl⟩ := e
    have := (h.2.2 0).of e1
    have := lists_known (d := d) ⟨Nat.succ.inj h.1, Nat.succ.inj h.2.1, fun i => h.2.2 (i + 1)⟩ e2
    simp_all
  | [], _, _ :: _, _, h, _ | [], _, _, _ :: _, h, _ | _ :: _, _, [], _, h, _ | _ :: _, _, _, [], h, _ => by simp [Lists] at h
theorem lists_open {d : α} {a : List (A α)} {x y} (h : Lists d a x y) (o : a.all A.open = true) : x = y :=
  List.ext_getElem (h.1 ▸ h.2.1) fun i h1 h2 => by
    have k : i < a.length := h.1 ▸ h1
    simpa [h1, h2] using (h.2.2 i).eq (by simpa [k] using List.all_eq_true.1 o _ (List.getElem_mem k))
theorem length_encode {n v l} (h : encode n v = some l) : l.length = n := by
  cases v <;> simp only [encode] at h <;> (try split at h) <;> cases h <;> simp_all
open Classical in
/-- The calls of X that end with the status τ and, with opens, the output σ. -/
noncomputable def only (X : Outside) (opens : Bool) (τ : List Val → Val) (σ : List Val → ℕ → ℕ → Cell) : Outside := fun f args m =>
  (X f args m).filter fun r => decide (r.1 = τ args ∧ (opens = true → ∀ b o, Inside (output args) b o → r.2.cell b o = σ args b o))

/-- STATUS: a machine whose status and output depend on secrets satisfies `Machine` when restricted to the calls with a given status and output.  So Alike compares calls in which these agree. -/
theorem declassified {X f} (opens τ σ) (frame : ∀ args m v m', X f args m = some (v, m') → m'.size = m.size ∧ (∀ b, m.opened b = false → m'[b]? = m[b]?) ∧
      ∀ b o, ¬ Inside (memory args) b o → ¬ Inside (output args) b o → m'.cell b o = m.cell b o)
    (same : ∀ args m v m' k w k', X f args m = some (v, m') → X f args k = some (w, k') → (∀ p ∈ places args, ∀ o, p.lo ≤ o → o < p.hi → m.cell p.blk o = k.cell p.blk o) →
      ∀ b o, Inside (memory args) b o ∨ Inside (output args) b o → m'.cell b o = k'.cell b o) : Machine (only X opens τ σ) f opens := by
  have key {args m v m'} (e : only X opens τ σ f args m = some (v, m')) : X f args m = some (v, m') ∧ v = τ args ∧ (opens = true → ∀ b o, Inside (output args) b o → m'.cell b o = σ args b o) := by
    simpa only [only, Option.filter_eq_some_iff, decide_eq_true_eq] using e
  exact ⟨fun _ _ _ _ e => frame _ _ _ _ (key e).1, fun _ _ _ _ _ _ _ a b => ⟨(key a).2.1.trans (key b).2.1.symm, same _ _ _ _ _ _ _ (key a).1 (key b).1,
    fun h c o i => ((key a).2.2 h c o i).trans ((key b).2.2 h c o i).symm⟩⟩

theorem zero_key {p m m'} (e : zero p m = some m') : m'.size = m.size ∧ (∀ b, m'.opened b = m.opened b) ∧ (∀ b, m.opened b = false → m'[b]? = m[b]?) ∧
    ∀ b o, (Inside p b o → m'.cell b o = .byte 0) ∧ (¬ Inside p b o → m'.cell b o = m.cell b o) := by
  cases p <;> simp only [zero] at e
  · cases e; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨by simp [Inside], fun _ => rfl⟩⟩
  split at e <;> cases e
  rename_i p r
  simp only [Mem.room_iff, Mem.ok_iff] at r
  refine ⟨by simp, by simp, fun b c => by rw [Mem.getElem?_write]; simp [show b ≠ p.blk from fun e => by simp_all], fun b o => ?_⟩
  simp only [Inside, Option.some.injEq, exists_eq_left', Mem.cell_write, List.length_replicate]
  refine ⟨fun ⟨a, c, d⟩ => ?_, fun c => if_neg (by omega)⟩
  subst a; rw [if_pos (by omega)]; simp [show o - p.lo < p.hi - p.lo by omega]

theorem wider {P : Program} {X Y : Outside} (h : ∀ f a m r, X f a m = some r → Y f a m = some r) {f a m v m' s} (r : Runs P X f a m v m' s) : Runs P Y f a m v m' s := by
  have sim : ∀ n f a, Sim [] (run P X n f a) (run P Y n f a) := fun n => by
    induction n <;> intro f a <;> [exact Sim.stuck_left _; rename_i n ih]
    simp only [run]
    split
    · refine Sim.bind' (Sim.see' _) fun _ v m s r v' m' s' e => ?_
      simp only [act_run, Option.map_eq_some_iff] at e ⊢
      obtain ⟨_, ⟨x, e, rfl⟩, k⟩ := e
      exact ⟨_, ⟨x, h _ _ _ _ e, rfl⟩, by simpa using k⟩
    · exact Sim.bind' (Sim.see' _) fun _ => Sim.bind' (Sim.need' _) fun _ => Sim.bind' (Sim.act' fun _ _ _ => rfl) fun _ =>
        Sim.closing' (Sim.tryCatch' (Sim.bind' (Sim.eval' ih (Nat.le_refl _) _) fun _ => Sim.pure' _) fun j => by cases j <;> first | exact Sim.pure' _ | exact Sim.stuck')
  obtain ⟨n, r⟩ := runs_iff.1 r
  exact runs_iff.2 ⟨n, by simpa using sim n f a _ _ _ _ _ _ _ r⟩

open Classical in
/-- X, but that it is made to give the status τ and, with opens, the output σ. -/
noncomputable def forced (X : Outside) (opens : Bool) (τ : List Val → Val) (σ : List Val → ℕ → ℕ → Cell) : Outside := fun f args m => (X f args m).bind fun r =>
  if opens = true → ∀ b o, Inside (output args) b o → r.2.cell b o = σ args b o then some (τ args, r.2) else (output args).bind fun p =>
    if r.2.room { p with off := p.lo } (p.hi - p.lo) 1 then some (τ args, r.2.write { p with off := p.lo } ((List.range' p.lo (p.hi - p.lo)).map (σ args p.blk))) else none

/-- STATUS: what a call shows follows from the bytes seen and from the statuses and open outputs of its runs: a call on any other secrets, under the machine that is made to give these, shows the same if it ends. -/
theorem erased {P X far f nIn nOut first seen opens} (τ σ) (A : ∀ Y, Machine Y far opens → Alike P Y f nIn nOut first seen)
    (frame : ∀ args m v m', X far args m = some (v, m') → m'.size = m.size ∧ (∀ b, m.opened b = false → m'[b]? = m[b]?) ∧ (∀ b, m'.opened b = m.opened b) ∧
      ∀ b o, ¬ Inside (memory args) b o → ¬ Inside (output args) b o → m'.cell b o = m.cell b o)
    (same : ∀ args m v m' k w k', X far args m = some (v, m') → X far args k = some (w, k') → (∀ p ∈ places args, ∀ o, p.lo ≤ o → o < p.hi → m.cell p.blk o = k.cell p.blk o) →
      ∀ b o, Inside (memory args) b o ∨ Inside (output args) b o → m'.cell b o = k'.cell b o) {m k v w m' k' s t} (lm : P.Loaded m) (lk : P.Loaded k)
    (sm : m.size = P.data.length + 2) (sk : k.size = P.data.length + 2) (agree : ∀ o < nIn, seen o = true → m.cell P.data.length o = k.cell P.data.length o)
    (real : Runs P (only X opens τ σ) f (arguments P nIn nOut) m v m' s) (made : Runs P (forced X opens τ σ) f (arguments P nIn nOut) k w k' t) : s = t := by
  have key {args m v m'} (e : forced X opens τ σ far args m = some (v, m')) : v = τ args ∧ ∃ u x, X far args m = some (u, x) ∧ m'.size = x.size ∧ (∀ b, x.opened b = false → m'[b]? = x[b]?) ∧
      ∀ b o, (opens = true → Inside (output args) b o → m'.cell b o = σ args b o) ∧ (opens = false ∨ ¬ Inside (output args) b o → m'.cell b o = x.cell b o) := by
    obtain ⟨⟨u, x⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e
    · rename_i y; cases e; exact ⟨rfl, u, _, e1, rfl, fun _ _ => rfl, fun b o => ⟨fun h => y h b o, fun _ => rfl⟩⟩
    rename_i no
    obtain ⟨p, ep, e⟩ := Option.bind_eq_some_iff.1 e
    split at e <;> cases e
    rename_i r _
    simp only [Mem.room_iff, Mem.ok_iff] at r
    refine ⟨rfl, u, x, e1, by simp, fun b c => by rw [Mem.getElem?_write]; simp [show b ≠ p.blk from fun e => by rw [e, r.2] at c; cases c], fun b o => ?_⟩
    simp only [Inside, ep, Option.some.injEq, exists_eq_left', Mem.cell_write, List.length_map, List.length_range']
    refine ⟨fun _ ⟨a, c, d⟩ => ?_, fun c => if_neg (c.elim (fun c => absurd (by simp [c]) no) (by omega))⟩
    subst a; rw [if_pos (by omega)]; simp [show o - p.lo < p.hi - p.lo by omega, c]
  refine (A (forced X opens τ σ) ⟨fun _ _ _ _ e => ?_, fun args _ _ _ _ _ _ e1 e2 => ?_⟩ _ _ _ _ _ _ _ _ lm lk sm sk agree (wider (fun g a m r e => ?_) real) made).1
  · obtain ⟨-, _, _, e, a, b, c⟩ := key e
    obtain ⟨a', b', o', c'⟩ := frame _ _ _ _ e
    exact ⟨a.trans a', fun i h => (b i ((o' i).trans h)).trans (b' i h), fun i o h1 h2 => ((c i o).2 (.inr h2)).trans (c' i o h1 h2)⟩
  · obtain ⟨rfl, _, _, x1, -, -, c1⟩ := key e1
    obtain ⟨rfl, _, _, x2, -, -, c2⟩ := key e2
    have out (h : opens = true) b o i := ((c1 b o).1 h i).trans ((c2 b o).1 h i).symm
    refine ⟨rfl, fun h b o i => ?_, out⟩
    by_cases c : opens = false ∨ ¬ Inside (output args) b o
    · rw [(c1 b o).2 c, (c2 b o).2 c]; exact same _ _ _ _ _ _ _ x1 x2 h b o i
    · exact out (by simpa using (not_or.1 c).1) b o (by simpa using (not_or.1 c).2)
  · simp only [only, Option.filter_eq_some_iff, decide_eq_true_eq] at e
    simp only [forced, e.1, Option.bind_some, if_pos e.2.2, ← e.2.1]

/-- STATUS: `Machine` is satisfiable: `blank`, which zeroes its memory and output and returns 0, is one. -/
theorem blank_machine (f opens) : Machine blank f opens := by
  have key {args m v m'} (e : blank f args m = some (v, m')) : v = .int 0 ∧ m'.size = m.size ∧ (∀ b, m.opened b = false → m'[b]? = m[b]?) ∧
      ∀ b o, (Inside (memory args) b o ∨ Inside (output args) b o → m'.cell b o = .byte 0) ∧ (¬ Inside (memory args) b o → ¬ Inside (output args) b o → m'.cell b o = m.cell b o) := by
    simp only [blank, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, ⟨k, e1, e2⟩, rfl, rfl⟩ := e
    obtain ⟨a1, a2, a3, a4⟩ := zero_key e1
    obtain ⟨b1, -, b3, b4⟩ := zero_key e2
    refine ⟨rfl, b1.trans a1, fun b c => (b3 b ((a2 b).trans c)).trans (a3 b c), fun b o => ⟨fun h => ?_, fun h1 h2 => ((b4 b o).2 h2).trans ((a4 b o).2 h1)⟩⟩
    by_cases c : Inside (output args) b o
    · exact (b4 b o).1 c
    · exact ((b4 b o).2 c).trans ((a4 b o).1 (h.resolve_right c))
  refine ⟨fun _ _ _ _ e => ⟨(key e).2.1, (key e).2.2.1, fun b o => ((key e).2.2.2 b o).2⟩, fun args m _ _ k _ _ e1 e2 => ?_⟩
  have out b o h := (((key e1).2.2.2 b o).1 h).trans (((key e2).2.2.2 b o).1 h).symm
  exact ⟨(key e1).1.trans (key e2).1.symm, fun _ => out, fun _ b o h => out b o (.inr h)⟩

/-- STATUS: `failing`, which acts as `blank` and returns 1 if there is an output, satisfies `Machine`. -/
theorem failing_machine (f opens) : Machine failing f opens := by
  have key {args m v m'} (e : failing f args m = some (v, m')) : v = .int (output args).isSome.toNat ∧ ∃ w, blank f args m = some (w, m') := by
    simp only [failing, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨r, e, rfl, rfl⟩ := e; exact ⟨rfl, r.1, e⟩
  refine ⟨fun _ _ _ _ e => let ⟨_, z⟩ := (key e).2; (blank_machine f opens).frame _ _ _ _ z, fun args m _ _ k _ _ e1 e2 => ?_⟩
  obtain ⟨_, z1⟩ := (key e1).2
  obtain ⟨_, z2⟩ := (key e2).2
  exact ⟨(key e1).1.trans (key e2).1.symm, ((blank_machine f opens).same _ _ _ _ _ _ _ z1 z2).2⟩

/-- STATUS: `idle`, which zeroes its output only and returns 1 if there is none, satisfies `Machine`. -/
theorem idle_machine (f opens) : Machine idle f opens := by
  have key {args m v m'} (e : idle f args m = some (v, m')) : v = .int (output args).isNone.toNat ∧ zero (output args) m = some m' := by
    simp only [idle, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, e, rfl, rfl⟩ := e; exact ⟨rfl, e⟩
  refine ⟨fun _ _ _ _ e => let z := zero_key (key e).2; ⟨z.1, z.2.2.1, fun b o _ => (z.2.2.2 b o).2⟩, fun args m _ _ k _ _ e1 e2 => ?_⟩
  have z1 := (zero_key (key e1).2).2.2.2
  have z2 := (zero_key (key e2).2).2.2.2
  have out b o (h : Inside (output args) b o) := ((z1 b o).1 h).trans ((z2 b o).1 h).symm
  refine ⟨(key e1).1.trans (key e2).1.symm, fun A b o h => ?_, fun _ => out⟩
  by_cases c : Inside (output args) b o
  · exact out b o c
  obtain ⟨p, e, rfl, h'⟩ := h.resolve_right c
  rw [(z1 _ o).2 c, (z2 _ o).2 c]
  obtain ⟨v, e3, e4⟩ := Option.bind_eq_some_iff.1 e
  exact A p (List.mem_filterMap.2 ⟨v, List.mem_of_getElem? e3, e4⟩) o h'.1 h'.2

end NistP.Small.Taint
