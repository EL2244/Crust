import NistP.Kernel.Loops
import NistP.Models.Link.Defs
import NistP.OverScript.Check
/-! # The checkers on field elements, points and schedules, in pieces for the kernel -/
namespace NistP.Kernel
open Isa.Kernel
open NistP.Link NistP.Sched NistP.FPoly NistP.Arith.Net

@[kernel_rule] theorem bind_rule {α β : Type} {x : Option α} {f : α → Option β} {y r} (a : x = some y) (b : f y = r) :
    Option.bind x f = r := by subst a; exact b

/-! ## From steps on field elements to a schedule -/

def linkAfter (r : List FStep) (i : Nat) (s : Link.St) : Option Link.St → Option (List FStep × Nat × Link.St)
  | some s => some (r, i + 1, s)
  | none => some (r, i + 1, { s with log := i :: s.log })

def linkStep (c : Cfg) (sc : Script) : List FStep × Nat × Link.St → Option (List FStep × Nat × Link.St)
  | ([], _) => none
  | (f :: r, i, s) => linkAfter r i s
      ((s.bump (f.base - 1)).plans c (some f) (f.args.map (linP c.m) ++ outP f.base f.n) (sc i f))

theorem iter_link {c sc} : ∀ {l i s t}, iter (linkStep c sc) l.length (l, i, s) = some t → Link.St.run c sc l i s = t.2.2
  | [], _, _, _, h => by cases h; rfl
  | f :: r, i, s, t, h => by
    simp only [List.length_cons, iter, linkStep, Link.St.run] at h ⊢
    split <;> rename_i e <;> rw [e] at h <;> exact iter_link h

@[kernel_rule] theorem linkRun_rule {c sc l i s t r} (h : iter (linkStep c sc) l.length (l, i, s) = some t)
    (e : t.2.2 = r) : Link.St.run c sc l i s = r := e ▸ iter_link h

@[kernel_rule] theorem linkStep_rule {c sc} {x : List FStep × Nat × Link.St} {f s loc p o r} (a : x.1.head? = some f)
    (b : x.2.2.bump (f.base - 1) = s) (d : f.args.map (linP c.m) ++ outP f.base f.n = loc) (g : sc x.2.1 f = p)
    (h : s.plans c (some f) loc p = o) (e : linkAfter x.1.tail x.2.1 x.2.2 o = r) : linkStep c sc x = r := by
  obtain ⟨_ | ⟨f', l⟩, i, t⟩ := x
  · cases a
  · cases a; subst b d g h; exact e

abbrev ActSt := List Act × Option (Link.St × List Terms)

def actStep (c : Cfg) (cur : Option FStep) : ActSt → Option ActSt
  | ([], _) => none
  | (_ :: r, none) => some (r, none)
  | (a :: r, some x) => some (r, x.1.act c cur a x.2)

theorem iter_none {c cur} : ∀ {l : List Act} {t}, iter (actStep c cur) l.length (l, none) = some t → t.2 = none
  | [], _, h => by cases h; rfl
  | _ :: r, _, h => iter_none (l := r) h

theorem iter_acts {c cur} : ∀ {l s loc t}, iter (actStep c cur) l.length (l, some (s, loc)) = some t →
    Link.St.acts c cur l s loc = t.2.map (·.1)
  | [], _, _, _, h => by cases h; rfl
  | a :: r, s, loc, t, h => by
    simp only [List.length_cons, iter, actStep, Link.St.acts] at h ⊢
    cases e : s.act c cur a loc with
    | none => rw [e] at h; rw [iter_none h]; rfl
    | some x => rw [e] at h; exact iter_acts h

/-- `acts` from a state that has been evaluated. -/
def actsFrom := Link.St.acts

@[kernel_rule] theorem acts_rule {c cur l s s' loc r} (a : s = s') (e : actsFrom c cur l s' loc = r) :
    Link.St.acts c cur l s loc = r := a ▸ e

@[kernel_rule] theorem actsFrom_rule {c cur l s loc t r} (h : iter (actStep c cur) l.length (l, some (s, loc)) = some t)
    (e : t.2.map (·.1) = r) : actsFrom c cur l s loc = r := e ▸ iter_acts h

@[kernel_rule] theorem plans_rule {c cur s loc} {l : List (List Act)} {p o l' r} (a : l.head? = some p)
    (h : Link.St.acts c cur p s loc = o) (b : l.tail = l')
    (e : (bif o.isSome then o else Link.St.plans c cur s loc l') = r) : Link.St.plans c cur s loc l = r := by
  cases l with
  | nil => cases a
  | cons q l => cases a; subst h b e; rw [Link.St.plans]; cases Link.St.acts c cur p s loc <;> rfl

@[kernel_rule] theorem actStep_rule {c cur} {x : ActSt} {a y o r} (h : x.1.head? = some a) (k : x.2 = some y)
    (d : y.1.act c cur a y.2 = o) (e : some (x.1.tail, o) = r) : actStep c cur x = r := by
  obtain ⟨_ | ⟨a', l⟩, z⟩ := x
  · cases h
  · cases h; cases k; subst d; exact e

def tryStep (c : Cfg) : List (List Use) × Link.St → Option (List (List Use) × Link.St)
  | ([], _) => none
  | (us :: r, s) => some (r, Link.St.tryAll c [us] s)

theorem iter_try {c} : ∀ {l s t}, iter (tryStep c) l.length (l, s) = some t → Link.St.tryAll c l s = t.2
  | [], _, _, h => by cases h; rfl
  | us :: r, s, t, h => by
    simp only [List.length_cons, iter, tryStep, Link.St.tryAll] at h ⊢
    split <;> rename_i e <;> simp only [e] at h <;> exact iter_try h

@[kernel_rule] theorem tryAll_rule {c l l' s t r} (a : l = l') (h : iter (tryStep c) l'.length (l', s) = some t)
    (e : t.2 = r) : Link.St.tryAll c l s = r := a ▸ e ▸ iter_try h

@[kernel_rule] theorem auto_rule {c a a' n k s s₁ s₂ b r} (ha : a = a') (hk : n - 1 = k) (hn : Nat.beq n (k + 1) = true)
    (h₁ : Link.St.tryAll c (a'.lifts c.m s) s = s₁) (h₂ : Link.St.tryAll c (a'.search c.m s₁) s₁ = s₂)
    (hb : Nat.beq (s₂.bucket a'.over).length (s.bucket a'.over).length = b)
    (e : (bif b then s₂ else Link.St.auto c a' k s₂) = r) : Link.St.auto c a n s = r := by
  obtain rfl := Nat.eq_of_beq_eq_true hn
  subst ha h₁ h₂ hb; exact e

abbrev LineSt := List Expr × Option (Alg × List Terms)

def lineStep (m : Nat) : LineSt → Option LineSt
  | ([], _) => none
  | (_ :: r, none) => some (r, none)
  | (e :: r, some x) => some (r, (x.1.evalE m x.2 e).map fun y => (y.1, x.2 ++ [y.2]))

theorem iter_noLine {m} : ∀ {l : List Expr} {t}, iter (lineStep m) l.length (l, none) = some t → t.2 = none
  | [], _, h => by cases h; rfl
  | _ :: r, _, h => iter_noLine (l := r) h

theorem iter_lines {m} : ∀ {l env s t}, iter (lineStep m) l.length (l, some (s, env)) = some t →
    Alg.evalLines m l env s = t.2
  | [], _, _, _, h => by cases h; rfl
  | a :: r, env, s, t, h => by
    simp only [List.length_cons, iter, lineStep, Alg.evalLines] at h ⊢
    cases e : s.evalE m env a with
    | none => rw [e] at h; rw [iter_noLine h]; rfl
    | some x => rw [e] at h; exact iter_lines h

@[kernel_rule] theorem lines_rule {m l env s t r} (h : iter (lineStep m) l.length (l, some (s, env)) = some t)
    (e : t.2 = r) : Alg.evalLines m l env s = r := e ▸ iter_lines h

/-! ## Schedules -/

theorem groups_force {α : Type} : ∀ (l : Groups) (k : Groups → α), l.force k = k l
  | [], _ => rfl
  | ⟨c, _, _⟩ :: l, k => by cases c <;> exact groups_force l _

theorem form_force {α : Type} (f : Form) (k : Form → α) : f.force k = k f := by
  obtain ⟨c, g⟩ := f
  cases c <;> exact groups_force g _

theorem nat_force {α : Type} (n : Nat) (k : Nat → α) : Sched.forceNat n k = k n := rfl

@[kernel_rule] theorem forceNat_rule {α : Type} {n m : Nat} {k : Nat → α} {r} (a : n + 0 = m) (e : k m = r) :
    Sched.forceNat n k = r := by subst a; exact e

abbrev SchedSt := List Sched.Step × List (Form × Bool) × Nat × List Nat

def schedStep (R : Range) (n : Nat) (tables : List Table) : SchedSt → Option SchedSt
  | ([], _) => none
  | (s :: ss, env, len, exc) => checkSteps R n tables (fun env len exc => some (ss, env, len, exc)) [s] env len exc

theorem iter_sched {α : Type} {R n tables} {k : List (Form × Bool) → Nat → List Nat → Option α} :
    ∀ {l env len exc t}, iter (schedStep R n tables) l.length (l, env, len, exc) = some t →
      checkSteps R n tables k l env len exc = k t.2.1 t.2.2.1 t.2.2.2
  | [], _, _, _, _, h => by cases h; rfl
  | s :: r, env, len, exc, t, h => by
    simp only [List.length_cons, iter, schedStep, checkSteps, form_force, nat_force] at h ⊢
    split
    · rename_i e f h1 h2
      simp only [h1, h2] at h
      cases c : s.mayVanish <;> simp only [c, Bool.cond_true, Bool.cond_false] at h ⊢
      · split <;> rename_i z <;> simp only [z] at h
        · exact iter_sched h
        · cases h
      · exact iter_sched h
    · rename_i z
      split at h
      · rename_i y
        split at y
        · exact (z _ _ ‹_› ‹_›).elim
        · cases y
      · cases h

@[kernel_rule] theorem checkSteps_rule {α : Type} {R n tables} {k : List (Form × Bool) → Nat → List Nat → Option α}
    {l env len exc t r} (h : iter (schedStep R n tables) l.length (l, env, len, exc) = some t)
    (e : k t.2.1 t.2.2.1 t.2.2.2 = r) : checkSteps R n tables k l env len exc = r := e ▸ iter_sched h

/-! ## Scripts of chords and tangents -/

def overStep {m : Nat} (cx : OverScript.Ctx m) :
    List OverScript.Cmd × List OverScript.Fact × Nat → Option (List OverScript.Cmd × List OverScript.Fact × Nat)
  | ([], _) => none
  | (c :: r, fs, len) =>
    match OverScript.step cx fs len c with
    | some new => some (r, new ++ fs, len + new.length)
    | none => none

theorem iter_over {m} {cx : OverScript.Ctx m} : ∀ {l fs len t}, iter (overStep cx) l.length (l, fs, len) = some t →
    OverScript.run cx l fs len = some t.2.1
  | [], _, _, _, h => by cases h; rfl
  | c :: r, fs, len, t, h => by
    simp only [List.length_cons, iter, overStep, OverScript.run] at h ⊢
    split <;> rename_i e <;> rw [e] at h
    · exact iter_over h
    · cases h

@[kernel_rule] theorem overRun_rule {m} {cx : OverScript.Ctx m} {l fs len t r}
    (h : iter (overStep cx) l.length (l, fs, len) = some t) (e : some t.2.1 = r) : OverScript.run cx l fs len = r :=
  e ▸ iter_over h

def substStep {m : Nat} (defs : List (FPoly m)) (lo hi : Nat) : Terms × Terms → Option (Terms × Terms)
  | ([], _) => none
  | ((a, c) :: r, acc) => some (r, add m (substMon defs lo hi c a) acc)

theorem iter_subst {m} {defs : List (FPoly m)} {lo hi} : ∀ {l q t},
    iter (substStep defs lo hi) l.length (l, subst defs lo hi q) = some t → subst defs lo hi (l.reverse ++ q) = t.2
  | [], _, _, h => by cases h; rfl
  | (a, c) :: r, q, t, h => by
    rw [List.reverse_cons, List.append_assoc]
    exact iter_subst (q := (a, c) :: q) h

@[kernel_rule] theorem subst_rule {m} {defs : List (FPoly m)} {lo hi p l t r} (a : p.reverse = l)
    (h : iter (substStep defs lo hi) l.length (l, []) = some t) (e : t.2 = r) : subst defs lo hi p = r := by
  subst a e
  simpa using iter_subst (q := []) h

open NistP.OverScript in
@[kernel_rule] theorem overCheck_rule {m m' n a b} {s : Slp} {ghost more given claims script ds fs} (h : m + 0 = m')
    (d : (s.lines ++ ghost).map (poly (m := m')) = ds)
    (w : (Nat.blt 0 m' && triangular s.nIn ds && s.outs.all (fun i => Nat.blt i (s.nIn + s.lines.length))) = true)
    (r : OverScript.run ⟨n, a, b, vars m' 0 s.nIn ++ ds⟩ script
      (given.reverse.map (·.rename fun i => bif Nat.blt i s.nIn then .var i else .const 0)) given.length = some fs)
    (c : (claims.all fun c => fs.any (Fact.follows n
      (c.rename fun i => match (s.outs ++ more)[i]? with | some v => .var v | none => .const 0))) = true) :
    OverScript.check m n a b s ghost more given claims script = true := by
  obtain rfl : m = m' := h
  subst d
  simp only [OverScript.check, w, r, Bool.true_and]
  exact c

-- not unfolded where they are used: their loops start from numerals
open Lean in
run_cmd for c in [``Link.inv, ``Link.monic, ``Link.Alg.reduce, ``Link.key, ``Link.hashP, ``Link.hashF, ``Link.Alg.find,
    ``Link.Alg.prodOf, ``Link.sub, ``Link.lead, ``Link.Alg.findOne, ``Link.Alg.findTwo, ``Link.splits,
    ``Link.lookMon, ``Link.Alg.redMon, ``Link.Alg.pass] do
  Isa.Kernelize.smallCache.modify (·.insert c false)

kernelize Link.key
kernelize Link.lookMon

noncomputable def _root_.NistP.Link.Alg.find.k (s : Alg) (a : Mon) : Option Terms :=
  Arith.lit (Nat.succ (key.k a)) fun k => Option.rec none (fun l => lookMon.k a l) (Isa.Sym.Trie.getR s.rels k)

theorem _root_.NistP.Link.Alg.find.k_eq : Alg.find.k = Alg.find := by
  funext s a
  rw [Alg.find.k, Arith.lit_eq, key.k_eq, lookMon.k_eq, Alg.find]
  show _ = match Isa.Sym.Trie.getR s.rels (key a + 1) with | none => none | some l => lookMon a l
  cases Isa.Sym.Trie.getR s.rels (key a + 1) <;> rfl

kernelize linkStep
kernelize actStep
kernelize actsFrom
kernelize lineStep
kernelize tryStep
kernelize Link.Job.check
kernelize Link.Spec.state
kernelize Sched.Schedule.accepts
kernelize schedStep
kernelize overStep
kernelize substStep
kernelize OverScript.checkChain

end NistP.Kernel
