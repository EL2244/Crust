import NistP.Kernel.Twins
import NistP.Entries.Compose
import NistP.Cores.Glue.Check
import NistP.Word.Subst
import NistP.Word.Agree
import Isa.Sym.OpLemmas
/-! # Loops whose state holds a program under construction, in pieces for the kernel -/
namespace NistP.Kernel
open Isa.Kernel
open Isa Isa.Sym NistP.Word Isa.Word NistP.Entries

@[kernel_rule] theorem symBody_rule {kb call l d i e b s r}
    (h : iter (symStep kb call) l.length ⟨l, d, i, e, b⟩ = some s) (k : (s.e, s.b) = r) :
    symBody kb call l d i e b = r := (iter_sym h).trans k

def maskStep : SymSt → Option SymSt
  | ⟨[], _, _, _, _⟩ => none
  | ⟨s :: r, d, i, e, b⟩ => let t := mStmt s i e b; some ⟨r, d, i + s.width, t.1, t.2⟩

theorem iter_mask : ∀ {l d i e b} {s : SymSt},
    iter maskStep l.length ⟨l, d, i, e, b⟩ = some s → mBody l i e b = (s.e, s.b)
  | [], _, _, _, _, _, h => by cases h; rfl
  | _ :: _, _, _, _, _, _, h => by simp only [mBody]; exact iter_mask h

@[kernel_rule] theorem mBody_rule {l i e b s r} (h : iter maskStep l.length ⟨l, [], i, e, b⟩ = some s)
    (k : (s.e, s.b) = r) : mBody l i e b = r := (iter_mask h).trans k

/-! ## Occurrences, with a quicker test for equal statements -/

def isStmt (a : Option Stmt) (s : Stmt) : Bool :=
  match a with
  | some t => bif t.same s then true else a == some s
  | none => false

theorem isStmt_eq (a : Option Stmt) (s : Stmt) : isStmt a s = (a == some s) := by
  cases a with
  | none => rfl
  | some t =>
    simp only [isStmt]
    cases h : t.same s
    · rfl
    · simp [Stmt.eq_of_same h]

def runFast (ρ : Sym.Trie Atom) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | i, x, k + 1 => (match ren ρ (.n i) with | .n y => Nat.beq y x | .c _ => false) && runFast ρ (i + 1) (x + 1) k

theorem runFast_eq (ρ : Sym.Trie Atom) : ∀ k i x, runFast ρ i x k = runIs ρ i x k
  | 0, _, _ => rfl
  | k + 1, i, x => by
    simp only [runFast, runIs, runFast_eq ρ k]
    cases ren ρ (.n i) <;> simp [nbeq, BEq.beq]

def occursFast (g : Sym.Trie Stmt) (ρ : Sym.Trie Atom) : Nat → List Stmt → List Nat → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | i, s :: r, x :: p => isStmt (g.get x) (renStmt ρ s) && runFast ρ i x s.width && occursFast g ρ (i + s.width) r p

theorem occursFast_eq (g ρ) : ∀ l i p, occursFast g ρ i l p = occurs g ρ i l p
  | [], _, _ => by simp [occursFast, occurs]
  | _ :: _, _, [] => rfl
  | s :: r, i, x :: p => by simp only [occursFast, occurs, isStmt_eq, runFast_eq, occursFast_eq g ρ r]

def siteFast (g : Sym.Trie Stmt) (stages : List Fn) (o : Occ) : Option (Nat × List Atom × List Atom) :=
  match stages[o.id]? with
  | none => none
  | some u =>
    let ρ := mkRen (setAtoms .nil 0 o.ins) u.nIn u.body o.pos
    bif occursFast g ρ u.nIn u.body o.pos then
      some (o.id, (List.range u.nIn).map (fun j => ren ρ (.n j)), u.outs.map (ren ρ))
    else none

theorem siteFast_eq : siteFast = siteOf := by funext g s o; simp only [siteFast, siteOf, occursFast_eq]; rfl

kernelize siteFast
noncomputable def _root_.NistP.Word.siteOf.k := siteFast.k
theorem _root_.NistP.Word.siteOf.k_eq : siteOf.k = siteOf := siteFast.k_eq.trans siteFast_eq

/-! ## Words of a side by a table instead of a search -/
section
open NistP.Arith NistP.Arith.Glue NistP.Arith.Net

theorem get_closed {α : Type} (x : α) (k j : Nat) : ∀ d lo : Nat,
    (Arith.Trie.closedC x k d lo).getC j = if j = k then some x else none
  | 0, _ => by simp only [Arith.Trie.closedC, Arith.Trie.getC, eq_comm]
  | d + 1, lo => by
    simp only [Arith.Trie.closedC]
    split <;> simp only [Arith.Trie.getC, get_closed x k j d] <;> grind

theorem get_open {α : Type} (x : α) (k j : Nat) : ∀ f lo d : Nat,
    (Arith.Trie.openC x k f lo d).getC j = if j = k then some x else none
  | 0, _, _ => by simp only [Arith.Trie.openC, Arith.Trie.getC, eq_comm]
  | f + 1, lo, d => by
    simp only [Arith.Trie.openC]
    split <;> simp only [Arith.Trie.getC, get_closed, get_open x k j f] <;> grind

theorem get_set {α : Type} (t : Arith.Trie α) (x : α) (k j : Nat) :
    (t.set x k).get j = if j = k then some x else t.get j := by
  rw [Arith.Trie.set_eq, Arith.Trie.get_eq]
  induction t with
  | gap lo d g => simp only [Arith.Trie.setC]; split <;> simp only [get_open, get_closed, Arith.Trie.getC]
  | val i v => simp only [Arith.Trie.setC]; grind [Arith.Trie.getC]
  | node p l r ihl ihr => simp only [Arith.Trie.setC]; split <;> simp only [Arith.Trie.getC, ihl, ihr] <;> grind

def atomTable : Nat → List Atom → Arith.Trie Atom → Arith.Trie Atom
  | _, [], t => t
  | k, a :: as, t => atomTable (k + 1) as (t.set a k)

def rangeTable : Ranges → Arith.Trie Rng
  | [] => .leaf
  | (j, r) :: rs => (rangeTable rs).set r j

def wordAt (a : Arith.Trie Atom) (r : Arith.Trie Rng) (j : Nat) : Option Atom × Rng :=
  (vAtom j ((a.get (j % vbase)).getD (.c 0)), (r.get j).getD Rng.full)

theorem atomTable_get (j : Nat) : ∀ as k t, (atomTable k as t).get j =
    if k ≤ j ∧ j < k + as.length then as[j - k]? else t.get j
  | [], _, _ => by simp [atomTable]; omega
  | a :: as, k, t => by
    rw [atomTable, atomTable_get j as, get_set]
    by_cases h : j = k
    · subst h; simp; omega
    · by_cases g : k + 1 ≤ j
      · rw [show j - k = (j - (k + 1)) + 1 by omega]
        simp only [List.length_cons, List.getElem?_cons_succ, h, ite_false]
        congr 1; apply propext; omega
      · simp only [h, ite_false]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rangeTable_get (j : Nat) : ∀ rs : Ranges, (rangeTable rs).get j = rs.lookup j
  | [] => rfl
  | (i, r) :: rs => by
    rw [rangeTable, get_set, rangeTable_get j rs, List.lookup_cons]
    by_cases h : j = i
    · simp [h]
    · simp [h, beq_false_of_ne h]

theorem wordAt_eq (at' : List Atom) (rs : Ranges) :
    wordAt (atomTable 0 at' .leaf) (rangeTable rs) = fun j => (listAt at' j, rs.get j) := by
  funext j
  simp only [wordAt, atomTable_get, rangeTable_get, listAt, Ranges.get, List.getD_eq_getElem?_getD]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

def viewBy (t : Sym.Trie Form) (a : Nat → Option Atom × Rng) (j : Nat) : Option Form :=
  match a j with
  | (x, r) => x.bind (view t r.lo)

def feBy (t : Sym.Trie Form) (a : Nat → Option Atom × Rng) : Fe → Option Form
  | [] => some (.const 0)
  | (j, w) :: r => (viewBy t a j).bind fun f => (feBy t a r).map fun g => g.addMul w f

def fesBy (t : Sym.Trie Form) (a : Nat → Option Atom × Rng) : List Fe → Option (List NF)
  | [] => some []
  | e :: r => (feBy t a e).bind fun f => (fesBy t a r).map (f.a :: ·)

def wordsBy (a : Nat → Option Atom × Rng) : Ranges → Sym.Trie Form → Sym.Trie Form
  | [], t => t
  | (j, _) :: r, t =>
    match a j with
    | (some (.n k), g) => wordsBy a r (t.set k (.atom k g))
    | _ => wordsBy a r t

def sumsBy (t : Sym.Trie Form) (a : Nat → Option Atom × Rng) : List (Fe × Rng) → List (NF × Rng)
  | [] => []
  | (e, r) :: l =>
    match feBy t a e with
    | some f => (f.a, r) :: sumsBy t a l
    | none => sumsBy t a l

variable (t : Sym.Trie Form) (at' : List Atom) (rs : Ranges)
theorem feBy_eq : ∀ e, feBy t (fun j => (listAt at' j, rs.get j)) e = feForm t at' rs e
  | [] => rfl
  | (_, _) :: r => by simp only [feBy, feForm, feBy_eq r]; rfl
theorem fesBy_eq : ∀ l, fesBy t (fun j => (listAt at' j, rs.get j)) l = feForms t at' rs l
  | [] => rfl
  | _ :: r => by simp only [fesBy, feForms, feBy_eq, fesBy_eq r]
theorem sumsBy_eq : ∀ l, sumsBy t (fun j => (listAt at' j, rs.get j)) l = Glue.learnSums t at' rs l
  | [] => rfl
  | (_, _) :: r => by simp only [sumsBy, Glue.learnSums, feBy_eq, sumsBy_eq r]; rfl
theorem wordsBy_eq : ∀ l t, wordsBy (fun j => (listAt at' j, rs.get j)) l t = Glue.learnWords at' rs l t
  | [], _ => rfl
  | (j, _) :: r, t => by
    simp only [wordsBy, Glue.learnWords]
    rcases listAt at' j with _ | _ | _ <;> exact wordsBy_eq r _

noncomputable def _root_.NistP.Arith.Net.addTerm.k (k : Nat) (lo w : Int) (l : List (Nat × Int × Int)) :
    List (Nat × Int × Int) :=
  List.rec [(k, lo, w)] (fun e r ih => Prod.rec (fun k' p => Bool.rec (e :: ih)
    (Prod.rec (fun lo' w' => Bool.rec (e :: ih) ((k', lo', iadd w' w) :: r) (izero (isub lo lo'))) p) (Nat.beq k k')) e) l
theorem _root_.NistP.Arith.Net.addTerm.k_eq : addTerm.k = addTerm := by
  funext k lo w l
  induction l with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨k', lo', w'⟩ := e
    rw [addTerm, ← ih]
    simp only [addTerm.k, rec_cond, Nat.beq_eq, izero_eq, isub_eq, iadd_eq, decide_eq_true_eq, Int.sub_eq_zero]
    by_cases h : k = k' <;> by_cases g : lo = lo' <;> simp [h, g]

def weight (k : Nat) (lo : Int) : List (Nat × Int × Int) → Int
  | [] => 0
  | e :: r => (if e.1 = k ∧ e.2.1 = lo then e.2.2 else 0) + weight k lo r

def Apart (l : List (Nat × Int × Int)) : Prop := l.Pairwise fun a b => ¬(a.1 = b.1 ∧ a.2.1 = b.2.1)

theorem weight_addTerm (k k' : Nat) (lo lo' w : Int) : ∀ l,
    weight k lo (addTerm k' lo' w l) = weight k lo l + if k' = k ∧ lo' = lo then w else 0
  | [] => by simp [addTerm, weight]
  | (a, b, c) :: r => by
    simp only [addTerm]
    split <;> simp only [weight, weight_addTerm k k' lo lo' w r] <;> grind

theorem mem_addTerm {k : Nat} {lo w : Int} {e} : ∀ {l}, e ∈ addTerm k lo w l →
    (e.1 = k ∧ e.2.1 = lo) ∨ ∃ x ∈ l, x.1 = e.1 ∧ x.2.1 = e.2.1
  | [], h => by simp [addTerm] at h; simp [h]
  | (a, b, c) :: r, h => by
    simp only [addTerm] at h
    split at h <;> rcases List.mem_cons.1 h with h | h
    · grind
    · exact .inr ⟨e, List.mem_cons_of_mem _ h, rfl, rfl⟩
    · grind
    · rcases mem_addTerm h with h | ⟨x, hx, h⟩
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem apart_addTerm {k : Nat} {lo w : Int} : ∀ {l}, Apart l → Apart (addTerm k lo w l)
  | [], _ => by simp [addTerm, Apart]
  | (a, b, c) :: r, h => by
    simp only [addTerm, Apart, List.pairwise_cons] at h ⊢
    split <;> rw [List.pairwise_cons]
    · exact h
    · refine ⟨fun e he => ?_, apart_addTerm h.2⟩
      rcases mem_addTerm he with g | ⟨x, hx, g⟩
      · grind
      · have := h.1 x hx; grind

theorem addTerms_facts (c : Int) : ∀ l acc, Apart acc → Apart (addTerms c l acc) ∧
    ∀ k lo, weight k lo (addTerms c l acc) = weight k lo acc + c * weight k lo l
  | [], _, h => ⟨h, by simp [addTerms, weight]⟩
  | (a, b, w) :: r, acc, h => by
    obtain ⟨h1, h2⟩ := addTerms_facts c r _ (apart_addTerm (k := a) (lo := b) (w := c * w) h)
    refine ⟨h1, fun k lo => ?_⟩
    simp only [addTerms, h2, weight_addTerm, weight]
    split <;> simp [Int.mul_add, Int.add_assoc]

theorem weight_none {k lo} : ∀ {l}, (∀ x ∈ l, ¬(k = x.1 ∧ lo = x.2.1)) → weight k lo l = 0
  | [], _ => rfl
  | e :: r, h => by
    have := h e (by simp)
    have := weight_none fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [weight]; grind

theorem weight_mem {e} : ∀ {l}, Apart l → e ∈ l → weight e.1 e.2.1 l = e.2.2
  | x :: r, h, m => by
    simp only [Apart, List.pairwise_cons] at h
    rcases List.mem_cons.1 m with rfl | m
    · simp [weight, weight_none h.1]
    · have := h.1 e m
      simp only [weight, weight_mem h.2 m]; grind

noncomputable def sameTerms (a : List (Nat × Int × Int)) : List (Nat × Int × Int) → Bool :=
  List.rec (fun b => b.isEmpty) (fun x _ ih b => List.rec false (fun y r _ =>
    Bool.rec false (Bool.rec false (Bool.rec false (ih r) (izero (isub x.2.2 y.2.2))) (izero (isub x.2.1 y.2.1)))
      (Nat.beq x.1 y.1)) b) a

theorem sameTerms_eq : ∀ {a b}, sameTerms a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (x, y, z) :: a, (x', y', z') :: b, h => by
    change (Bool.rec false (Bool.rec false (Bool.rec false (sameTerms a b) (izero (isub z z'))) (izero (isub y y')))
      (Nat.beq x x') : Bool) = true at h
    simp only [and_rec, Bool.and_eq_true, Nat.beq_eq, izero_eq, isub_eq, decide_eq_true_eq, Int.sub_eq_zero] at h
    rw [h.1, h.2.1, h.2.2.1, sameTerms_eq h.2.2.2]

def isLinSlow (m : Nat) (vars : Sym.Trie NF) (a : NF) (l : Net.Lin) : Bool :=
  match Glue.subLin vars l.terms ⟨addTerms 1 a.terms [], a.c - l.c⟩ with
  | none => false
  | some d => d.c % m == 0 && d.terms.all (·.2.2 % m == 0)

kernelize isLinSlow

/-- The form is that of a variable as it stands. -/
noncomputable def isVar (vars : Sym.Trie NF) (a : NF) (l : Net.Lin) : Bool :=
  List.rec false (fun e r _ => List.rec (Option.rec false (fun b => Bool.rec false (Bool.rec false
    (Bool.rec false (sameTerms a.terms b.terms) (izero (isub a.c b.c))) (izero l.c)) (izero (isub e.2 1)))
      (vars.get e.1)) (fun _ _ _ => false) r) l.terms

noncomputable def _root_.NistP.Arith.Glue.isLin.k (m : Nat) (vars : Sym.Trie NF) (a : NF) (l : Net.Lin) : Bool :=
  Bool.rec (isLinSlow.k m vars a l) true (isVar vars a l)

theorem _root_.NistP.Arith.Glue.isLin.k_eq : Glue.isLin.k = Glue.isLin := by
  funext m vars ⟨ts, c⟩ ⟨l, lc⟩
  rw [Glue.isLin.k, isLinSlow.k_eq]
  cases h : isVar vars ⟨ts, c⟩ ⟨l, lc⟩
  · rfl
  · match l, h with
    | [(i, w)], h =>
      simp only [isVar] at h
      cases e : vars.get i with
      | none => rw [e] at h; cases h
      | some b =>
        rw [e] at h
        simp only [and_rec, Bool.and_eq_true, izero_eq, isub_eq, decide_eq_true_eq, Int.sub_eq_zero] at h
        obtain ⟨rfl, rfl, h3, h4⟩ := h
        obtain ⟨a1, a2⟩ := addTerms_facts 1 ts [] .nil
        obtain ⟨b1, b2⟩ := addTerms_facts (-1) ts _ a1
        simp only [Glue.isLin, Glue.subLin, e, Option.bind_some, Glue.NF.addMul, ← sameTerms_eq h4, ← h3]
        symm
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
        refine ⟨by simp [Int.add_right_neg], fun x hx => ?_⟩
        rw [← weight_mem b1 hx, b2, a2]; simp [weight, Int.add_right_neg]

/-- Low zero bits, 64 at a time. -/
def zerosBy : Nat → Nat → Nat → Nat
  | 0, f, x => lowZeros f x
  | n + 1, f, x => bif Nat.ble 64 f && Nat.beq (x % 2 ^ 64) 0 then zerosBy n (f - 64) (x / 2 ^ 64) + 64 else lowZeros f x

theorem lowZeros_pow : ∀ k f x, x % 2 ^ k = 0 → lowZeros (f + k) x = lowZeros f (x / 2 ^ k) + k
  | 0, _, _, _ => by simp
  | k + 1, f, x, h => by
    have h2 : x % 2 = 0 := by rw [Nat.pow_succ', Nat.mod_mul] at h; omega
    have h3 : x / 2 % 2 ^ k = 0 := by rw [Nat.pow_succ', Nat.mod_mul] at h; omega
    rw [← Nat.add_assoc, lowZeros, if_pos h2, lowZeros_pow k f _ h3, Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.add_assoc]

theorem zerosBy_eq : ∀ n f x, zerosBy n f x = lowZeros f x
  | 0, _, _ => rfl
  | n + 1, f, x => by
    unfold zerosBy
    cases c : Nat.ble 64 f && Nat.beq (x % 2 ^ 64) 0
    · rfl
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at c
      rw [cond_true, zerosBy_eq n, ← lowZeros_pow 64 _ _ c.2, Nat.sub_add_cancel c.1]

def fastZeros (f x : Nat) : Nat := zerosBy 40 f x
kernelize fastZeros
noncomputable def _root_.NistP.Arith.Glue.lowZeros.k2 := fastZeros.k
theorem _root_.NistP.Arith.Glue.lowZeros.k2_eq : lowZeros.k2 = lowZeros := fastZeros.k_eq.trans (funext fun f => funext (zerosBy_eq 40 f))

def walkFast : Nat → Glue.St → Glue.St
  | 0, s => s
  | n + 1, ⟨cur, body, form, idx, rev, sel, sums, dvds, rels, vars, nV, grids⟩ =>
    match body with
    | [] => ⟨cur, [], form, idx, rev, sel, sums, dvds, rels, vars, nV, grids⟩
    | t :: r =>
      match note ⟨cur, t :: r, form, idx, rev, sel, sums, dvds, rels, vars, nV, grids⟩ t with
      | ⟨c, b, form', idx', rev, sel, sums, dvds, rels, vars, nV, grids'⟩ =>
        match noteViews t grids (bif (form.get cur).isSome then ⟨c, b, form, idx, rev, sel, sums, dvds, rels, vars, nV, grids'⟩
          else ⟨c, b, form', idx', rev, sel, sums, dvds, rels, vars, nV, grids'⟩) with
        | ⟨_, _, form, idx, rev, sel, sums, dvds, rels, vars, nV, grids⟩ =>
          walkFast n ⟨cur + t.width, r, form, idx, rev, sel, sums, dvds, rels, vars, nV, grids⟩

theorem walkFast_eq : ∀ n s, walkFast n s = walk n s
  | 0, _ => rfl
  | n + 1, ⟨cur, [], _, _, _, _, _, _, _, _, _, _⟩ => rfl
  | n + 1, ⟨cur, t :: r, form, _, _, _, _, _, _, _, _, _⟩ => by
    simp only [walkFast, walk, walkFast_eq n]
    cases (form.get cur).isSome <;> rfl

@[kernel_rule] theorem walk_rule {n s r} (h : walkFast n s = r) : walk n s = r := walkFast_eq n s ▸ h

def pickFast (m : Nat) (s : Glue.St) (f : FStep) (nodes : List (Nat × Int)) : Option Glue.St :=
  match nodes, f.args with
  | (k, _) :: _, x :: alts =>
    match s.sel.get k with
    | none => none
    | some (i, _) =>
      match gather s i alts.length nodes, idxForm m s i with
      | some (a, as), some g =>
        bif Nat.beq f.id (pickId i.lo i.len) && Nat.blt i.len 128 && Nat.beq f.base s.nV && Nat.beq f.n 1 &&
            Glue.isLin m s.vars g x && Glue.areLin m s.vars as alts then
          some { s with vars := s.vars.setList s.nV [a], nV := s.nV + 1 } else none
      | _, _ => none
  | _, _ => none

def stepFast (m : Nat) (gs : List Stage) (fn : Sym.Trie Stmt) (s : Glue.St) : Glue.Cmd → Option Glue.St
  | .walk n => some (walkFast n s)
  | .call f =>
    match s.body, gs[f.id]? with
    | .app c args k :: r, some g =>
      match g.src with
      | .call c' =>
        bif Nat.beq c c' && sideBelow k g.o then
          (stage m s g f args ((List.range k).map fun j => .n (s.cur + j))).map fun s' =>
            { s' with cur := s.cur + k, body := r }
        else none
      | _ => none
    | _, _ => none
  | .part f p =>
    match gs[f.id]? with
    | some g =>
      match g.src with
      | .part h => if h.wf then (siteOf fn [h] p).bind fun x => stage m s g f x.2.1 x.2.2 else none
      | _ => none
    | none => none
  | .pick f nodes => pickFast m s f nodes

theorem stepFast_eq : stepFast = Glue.step := by
  funext m gs fn s c
  cases c with
  | walk n => simp only [stepFast, Glue.step, walkFast_eq]
  | call f => simp only [stepFast, Glue.step, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq]; rfl
  | part f p => rfl
  | pick f nodes =>
    simp only [stepFast, pickFast, Glue.step, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, and_assoc]; rfl

def needBy (m : Nat) (s : Glue.St) (d : Side) (at' : List Atom) (args : List Net.Lin) (a : Nat → Option Atom × Rng) : Bool :=
  d.words.all (fun e => match viewBy s.form a e.1 with
    | some f => f.r.hi ≤ (a e.1).2.hi
    | none => false) &&
  d.sums.all (fun e => match feBy s.form a e.1 with
    | some f => (e.2.lo ≤ f.r.lo && f.r.hi ≤ e.2.hi) ||
        ((⟨[], 0⟩, ⟨0, 0⟩) :: s.sums).any (fun x => Glue.NF.same x.1 f.a && e.2.lo ≤ x.2.lo && x.2.hi ≤ e.2.hi)
    | none => false) &&
  d.rels.all (fun e => match exprRE s.form at' d.words e.1 with
    | some a => s.rels.any fun x => x.1 == a && e.2.lo ≤ x.2.lo && x.2.hi ≤ e.2.hi
    | none => false) &&
  d.dvds.all (fun e => match exprNF s.form at' d.words e.1 with
    | some a => Glue.NF.dvd e.2 (Glue.NF.addMul ⟨[], 0⟩ 1 a) ||
        s.dvds.any fun x => x.2 % e.2 == 0 && Glue.NF.dvd e.2 (Glue.NF.addMul (Glue.NF.addMul ⟨[], 0⟩ 1 a) (-1) x.1)
    | none => false) &&
  match fesBy s.form a d.elems with
  | some l => Glue.areLin m s.vars l args
  | none => false

def learnBy (s : Glue.St) (d : Side) (at' : List Atom) (a : Nat → Option Atom × Rng) : Option Glue.St :=
  let t := wordsBy a d.words s.form
  (fesBy t a d.elems).map fun l =>
    { s with form := t, sums := sumsBy t a d.sums ++ s.sums,
             dvds := Glue.learnDvds t at' d.words d.dvds ++ s.dvds,
             rels := Glue.learnRels t at' d.words d.rels ++ s.rels, vars := s.vars.setList s.nV l, nV := s.nV + l.length }

def needFast (m : Nat) (s : Glue.St) (d : Side) (at' : List Atom) (args : List Net.Lin) : Bool :=
  needBy m s d at' args (wordAt (atomTable 0 at' .leaf) (rangeTable d.words))
def learnFast (s : Glue.St) (d : Side) (at' : List Atom) : Option Glue.St :=
  learnBy s d at' (wordAt (atomTable 0 at' .leaf) (rangeTable d.words))

theorem needFast_eq : needFast = Glue.need := by
  funext m s d at' args
  simp only [needFast, needBy, wordAt_eq, feBy_eq, fesBy_eq]; rfl
theorem learnFast_eq : learnFast = Glue.learn := by
  funext s d at'
  simp only [learnFast, learnBy, wordAt_eq, wordsBy_eq, sumsBy_eq, fesBy_eq]; rfl

kernelize needFast
kernelize learnFast
noncomputable def _root_.NistP.Arith.Glue.need.k := needFast.k
theorem _root_.NistP.Arith.Glue.need.k_eq : Glue.need.k = Glue.need := needFast.k_eq.trans needFast_eq
noncomputable def _root_.NistP.Arith.Glue.learn.k := learnFast.k
theorem _root_.NistP.Arith.Glue.learn.k_eq : Glue.learn.k = Glue.learn := learnFast.k_eq.trans learnFast_eq
kernelize stepFast
noncomputable def _root_.NistP.Arith.Glue.step.k := stepFast.k
theorem _root_.NistP.Arith.Glue.step.k_eq : Glue.step.k = Glue.step := stepFast.k_eq.trans stepFast_eq
end

/-! ## The same tables for the checker of nets -/
section
open NistP.Arith NistP.Arith.Net

def nfBy (t : Sym.Trie Rng) (a : Nat → Option Atom × Rng) : Fe → Option NF
  | [] => some ⟨[], 0⟩
  | (j, w) :: r =>
    match nfBy t a r with
    | none => none
    | some x =>
      match a j with
      | (none, _) => none
      | (some (.c v), g) => some ⟨x.terms, x.c + w * dec g.lo v⟩
      | (some (.n k), g) =>
        if g.lo ≤ (rngOf t k).lo ∧ (rngOf t k).hi < g.lo + 2 ^ 64 then some ⟨(k, (rngOf t k).lo, w) :: x.terms, x.c⟩ else none

def nfsBy (t : Sym.Trie Rng) (a : Nat → Option Atom × Rng) : List Fe → Option (List NF)
  | [] => some []
  | e :: r =>
    match nfBy t a e, nfsBy t a r with
    | some x, some l => some (x :: l)
    | _, _ => none

def wordOkBy (t : Sym.Trie Rng) : Option Atom × Rng → Bool
  | (none, _) => false
  | (some (.c v), g) => dec g.lo v ≤ g.hi
  | (some (.n k), g) => g.lo ≤ (rngOf t k).lo && (rngOf t k).hi ≤ g.hi && (rngOf t k).hi < g.lo + 2 ^ 64

def rangesBy (a : Nat → Option Atom × Rng) : Ranges → Sym.Trie Rng → Sym.Trie Rng
  | [], t => t
  | (j, _) :: r, t =>
    match a j with
    | (some (.n k), g) => rangesBy a r (if (t.get k).isNone then t.set k g else t)
    | _ => rangesBy a r t

def boundsBy (t : Sym.Trie Rng) (a : Nat → Option Atom × Rng) : List (Fe × Rng) → List (NF × Rng)
  | [] => []
  | (e, r) :: l =>
    match nfBy t a e with
    | some x => (x, r) :: boundsBy t a l
    | none => boundsBy t a l

variable {t : Sym.Trie Rng} {at' : List Atom} {rs : Ranges}

theorem nfBy_eq : ∀ e, nfBy t (fun j => (listAt at' j, rs.get j)) e = toNF t at' rs e
  | [] => rfl
  | (j, _) :: r => by
    simp only [nfBy, toNF, nfBy_eq r]
    cases toNF t at' rs r with
    | none => rfl
    | some x => rcases listAt at' j with _ | _ | _ <;> rfl
theorem nfsBy_eq : ∀ l, nfsBy t (fun j => (listAt at' j, rs.get j)) l = toNFs t at' rs l
  | [] => rfl
  | _ :: r => by simp only [nfsBy, toNFs, nfBy_eq, nfsBy_eq r]; rfl
theorem wordOkBy_eq (j : Nat) : wordOkBy t (listAt at' j, rs.get j) = wordOk t at' rs j := by
  unfold wordOk; rcases listAt at' j with _ | _ | _ <;> rfl
theorem rangesBy_eq : ∀ l t, rangesBy (fun j => (listAt at' j, rs.get j)) l t = Net.learnWords at' rs l t
  | [], _ => rfl
  | (j, _) :: r, t => by
    simp only [rangesBy, Net.learnWords]
    rcases listAt at' j with _ | _ | _ <;> exact rangesBy_eq r _
theorem boundsBy_eq : ∀ l, boundsBy t (fun j => (listAt at' j, rs.get j)) l = Net.learnSums t at' rs l
  | [] => rfl
  | (_, _) :: r => by simp only [boundsBy, Net.learnSums, nfBy_eq, boundsBy_eq r]; rfl

def netNeedBy (m : Nat) (s : Net.St) (d : Side) (at' : List Atom) (args : List Net.Lin) (a : Nat → Option Atom × Rng) : Bool :=
  d.words.all (fun e => wordOkBy s.rng (a e.1)) &&
  d.sums.all (fun e => match nfBy s.rng a e.1 with
    | some x => sumOk s x e.2
    | none => false) &&
  d.rels.all (fun e => match toRE s.rng at' d.words e.1 with
    | some a => s.rels.any (fun x => x.1 == a && e.2.lo ≤ x.2.lo && x.2.hi ≤ e.2.hi)
    | none => false) &&
  d.dvds.all (fun e => match toRE s.rng at' d.words e.1 with
    | some a => dvdOk s a e.2
    | none => false) &&
  match nfsBy s.rng a d.elems with
  | some l => Net.areLin m s.vars l args
  | none => false

def netLearnBy (s : Net.St) (d : Side) (at' : List Atom) (a : Nat → Option Atom × Rng) : Option Net.St :=
  let t := rangesBy a d.words s.rng
  match nfsBy t a d.elems with
  | some l => some ⟨t, Net.learnRels t at' d.words d.rels ++ s.rels, Net.learnDvds t at' d.words d.dvds ++ s.dvds,
      boundsBy t a d.sums ++ s.sums, s.vars ++ l⟩
  | none => none

def netNeed (m : Nat) (s : Net.St) (d : Side) (at' : List Atom) (args : List Net.Lin) : Bool :=
  netNeedBy m s d at' args (wordAt (atomTable 0 at' .leaf) (rangeTable d.words))
def netLearn (s : Net.St) (d : Side) (at' : List Atom) : Option Net.St :=
  netLearnBy s d at' (wordAt (atomTable 0 at' .leaf) (rangeTable d.words))

theorem netNeed_eq : netNeed = Net.need := by
  funext m s d at' args
  simp only [netNeed, netNeedBy, wordAt_eq, nfBy_eq, nfsBy_eq, wordOkBy_eq]; rfl
theorem netLearn_eq : netLearn = Net.learn := by
  funext s d at'
  simp only [netLearn, netLearnBy, wordAt_eq, rangesBy_eq, boundsBy_eq, nfsBy_eq]; rfl

kernelize netNeed
kernelize netLearn
noncomputable def _root_.NistP.Arith.Net.need.k := netNeed.k
theorem _root_.NistP.Arith.Net.need.k_eq : Net.need.k = Net.need := netNeed.k_eq.trans netNeed_eq
noncomputable def _root_.NistP.Arith.Net.learn.k := netLearn.k
theorem _root_.NistP.Arith.Net.learn.k_eq : Net.learn.k = Net.learn := netLearn.k_eq.trans netLearn_eq
@[kernel_rule] theorem netNeed_rule {m s d a l r} (h : netNeed m s d a l = r) : Net.need m s d a l = r := netNeed_eq ▸ h
@[kernel_rule] theorem netLearn_rule {s d a r} (h : netLearn s d a = r) : Net.learn s d a = r := netLearn_eq ▸ h

def netStep (m : Nat) (sides : List (Side × Side)) : List Net.Step × Net.St → Option (List Net.Step × Net.St)
  | ([], _) => none
  | (x :: r, s) =>
    match sides[x.f.id]? with
    | none => none
    | some (i, o) =>
      if Net.need m s i x.ins x.f.args && x.f.base == s.vars.length && x.f.n == o.elems.length then
        match Net.learn s o x.outs with
        | some s => some (r, s)
        | none => none
      else none

theorem iter_net {m sides} : ∀ {l s x}, iter (netStep m sides) l.length (l, s) = some x → Net.run m sides l s = some x.2
  | [], _, _, h => by cases h; rfl
  | y :: r, s, x, h => by
    simp only [List.length_cons, iter, netStep, Net.run] at h ⊢
    cases a : sides[y.f.id]? with
    | none => rw [a] at h; cases h
    | some io =>
      obtain ⟨i, o⟩ := io
      rw [a] at h
      simp only [] at h ⊢
      split
      · rename_i c
        rw [if_pos c] at h
        cases b : Net.learn s o y.outs <;> rw [b] at h
        · cases h
        · exact iter_net h
      · rename_i c; rw [if_neg c] at h; cases h

@[kernel_rule] theorem netRun_rule {m sides l s x r} (h : iter (netStep m sides) l.length (l, s) = some x) (k : some x.2 = r) :
    Net.run m sides l s = r := k ▸ iter_net h

kernelize netStep
kernelize Net.toNFs
kernelize Net.wordOk
kernelize Net.learnWords
kernelize Net.learnSums
end

kernelize maskStep
kernelize entryOk
kernelize sameM
kernelize plainOf
kernelize narrow
kernelize agree
kernelize sitesOf
kernelize Arith.Glue.check
kernelize Arith.Net.checkFn
kernelize slpEquiv

end NistP.Kernel
