import LedgerRules.WitnessBodyForm
/-! Join to the code: the real documents of two aligned worlds have one shape and related words. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
/-- equal shape and numbers, words related by R -/
inductive DR (R : Term → Term → Prop) : Doc Term → Doc Term → Prop
  | w {a b} : R a b → DR R (.w a) (.w b) | n (k) : DR R (.n k) (.n k) | nil : DR R .nil .nil
  | cons {a b c d} : DR R a b → DR R c d → DR R (.cons a c) (.cons b d) | set {a b} : DR R a b → DR R (.set a) (.set b)
section
variable {R : Term → Term → Prop}
theorem dr_list {l m} (h : All2 (DR R) l m) : DR R (.list l) (.list m) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem dr_dl {S : α → α → Prop} {f : α → Doc Term} (k : ∀ a b, S a b → DR R (f a) (f b)) {l m} (h : All2 S l m) : DR R (dl f l) (dl f m) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons (k _ _ p) ih
theorem dr_ws {l m} (h : All2 R l m) : DR R (.ws l) (.ws m) := dr_dl (f := .w) (fun _ _ => .w) h
theorem dr_map {f : α → Doc Term} {F G : β → α} {l : List β} (h : ∀ x ∈ l, DR R (f (F x)) (f (G x))) : DR R (dl f (l.map F)) (dl f (l.map G)) :=
  dr_dl (fun _ _ => id) (all2_map h)
theorem dr_dn (l : List U) : DR R (dl dn l) (dl dn l) := by induction l with | nil => exact .nil | cons _ _ ih => exact .cons (.n _) ih
theorem dr_db (l : List Bool) : DR R (dl db l) (dl db l) := by induction l with | nil => exact .nil | cons _ _ ih => exact .cons (.n _) ih
theorem all2_getD {l m : List Term} (h : All2 R l m) {a b} (z : R a b) (i) : R (l.getD i a) (m.getD i b) := by
  induction h generalizing i with | nil => exact z | cons p _ ih => cases i; exact p; exact ih _
theorem all2_len {S : α → β → Prop} {l m} (h : All2 S l m) : l.length = m.length := by induction h <;> simp [*]
theorem all2_take {S : α → β → Prop} {l m} (h : All2 S l m) : ∀ k, All2 S (l.take k) (m.take k) ∧ All2 S (l.drop k) (m.drop k) := by
  induction h with
  | nil => intro k; simp; exact .nil
  | cons p q ih => intro k; cases k with
    | zero => exact ⟨.nil, .cons p q⟩
    | succ k => exact ⟨.cons p (ih k).1, (ih k).2⟩
theorem all2_rep {S : α → β → Prop} {a b} (h : S a b) : ∀ k, All2 S (.replicate k a) (.replicate k b)
  | 0 => .nil | k + 1 => .cons h (all2_rep h k)
end
macro "a2" : tactic => `(tactic| repeat (first | exact All2.nil | apply All2.cons))

variable {X Y : LeakWd} {A : Al}
/-- s and owed are functions of kinds, values, ground, w and the start -/
theorem run_eq {r r'} (C : X.C = Y.C) (n : X.n r = Y.n r') (g : X.gnd r = Y.gnd r') (v : (X.feo r).map (·.2.2.1) = (Y.feo r').map (·.2.2.1))
    (k : ∀ t, t < X.n r → (X.at_ r t).spend = (Y.at_ r' t).spend ∧ (X.at_ r t).n.v = (Y.at_ r' t).n.v) : X.run_ r = Y.run_ r' := by
  funext s ow j
  simp only [LeakWd.run_, LeakWd.c, LeakWd.idx, ← C, ← n, ← v]
  congr 1
  refine List.map_congr_left fun j _ => List.map_congr_left fun t m => ?_
  have := k t (by simp at m; omega)
  simp only [shade, LeakWd.itm, LeakWd.kn, this, g]
theorem nums_eq {P lt lt' r r' x1 s ow p p'} (a : Laid P lt X r x1 s ow p) (b : Laid P lt' Y r' x1 s ow p')
    (e : X.run_ r = Y.run_ r') : X.nums r = Y.nums r' := by funext j; rw [a.nums, b.nums, e]
def NR (X Y : LeakWd) (A : Al) (a b : Note Term) : Prop := a.v = b.v ∧ RK X Y A a.pk b.pk ∧ RK X Y A a.psi b.psi ∧ RK X Y A a.rcm b.rcm
theorem dr_note {a b} (k : NR X Y A a b) : DR (RK X Y A) (dNote a) (dNote b) := by
  unfold dNote; rw [k.1]; exact .cons (.n _) (dr_ws (.cons k.2.1 (.cons k.2.2.1 (.cons k.2.2.2 .nil))))
/-- heads less the memo -/
structure HR (X Y : LeakWd) (A : Al) (a b : Hd Term) : Prop where
  n : a.n = b.n
  vbal : a.vbal = b.vbal
  coin : a.coin = b.coin
  As : All2 (RK X Y A) a.As b.As
structure CR (X Y : LeakWd) (A : Al) (a b : Hd Term) : Prop where
  branch : a.branch = b.branch
  till : a.till = b.till
  memo : All2 (RK X Y A) a.memo b.memo
  lane : RK X Y A a.lane b.lane
structure BR (X Y : LeakWd) (A : Al) (a b : Body Term) : Prop where
  hd : HR X Y A a.toHd b.toHd
  x : a.x = b.x
  fee : a.fee = b.fee
  cmF : RK X Y A a.cmF b.cmF
  pairs : All2 (fun g g' => RK X Y A g.1 g'.1 ∧ RK X Y A g.2 g'.2) a.pairs b.pairs
theorem dr_hd {a b} (k : HR X Y A a b) (c : CR X Y A a b) : DR (RK X Y A) (dHd a) (dHd b) := by
  unfold dHd; rw [k.n, k.vbal, k.coin, c.branch, c.till]
  exact dr_list (.cons (dr_dn _) (.cons (.n _) (.cons (.w c.lane) (.cons (dr_ws k.As) (.cons (dr_ws c.memo) .nil)))))
theorem dr_body {a b} (k : BR X Y A a b) (c : CR X Y A a.toHd b.toHd) : DR (RK X Y A) (dBody a) (dBody b) := by
  unfold dBody; rw [k.x, k.fee]
  exact dr_list (.cons (dr_hd k.hd c) (.cons (.n _) (.cons (.n _) (.cons (.w k.cmF)
    (.cons (dr_dl (fun _ _ p => dr_ws (.cons p.1 (.cons p.2 .nil))) k.pairs) .nil)))))
theorem rk_root {lt lt'} (t d) : ∀ {l m}, All2 (RK X Y A) l m → RK X Y A (root (symOps lt) t d l) (root (symOps lt') t d m) := by
  induction d with
  | zero => intro l m h; cases h with | nil => exact rkn 0 0 | cons p _ => exact p
  | succ d ih =>
    intro l m h; have := all2_take h (2 ^ d)
    cases h with | nil => exact rkn 0 0 | cons p _ => exact rkH _ (.cons (ih this.1) (.cons (ih this.2) .nil))
theorem rk_tree {lt lt'} (t) {l m} (h : All2 (RK X Y A) l m) : RK X Y A (tree (symOps lt) t l) (tree (symOps lt') t m) := by
  unfold tree; rw [all2_len h]; exact rk_root _ _ h
theorem rk_chunks (t k c) : ∀ {l m}, All2 (RK X Y A) l m → All2 (RK X Y A) ((chunks k c l).map (H t)) ((chunks k c m).map (H t)) := by
  induction c with
  | zero => intros; exact .nil
  | succ c ih => intro l m h; exact .cons (rkH _ (all2_take h k).1) (ih (all2_take h k).2)
theorem rk_m {P lt lt'} (hP : Par.Ok P) {a b} (k : HR X Y A a b) (c : CR X Y A a b) : RK X Y A (a.m (symOps lt) P) (b.m (symOps lt') P) := by
  simp only [Hd.m, memoRoot, u, uN, hP.on, k.n, k.vbal, k.coin, c.branch, c.till, all2_len k.As, all2_len c.memo]
  exact rkH _ (.cons (rel_num _) (.cons (rel_num _) (.cons (rel_num _) (.cons c.lane
    (.cons (rk_tree _ (rk_chunks _ _ _ c.memo)) (.cons (rk_tree _ k.As) .nil))))))
theorem dr_nrow (P) : DR (RK X Y A) (dRow (nrow P)) (dRow (nrow P)) :=
  dr_list (.cons (dr_ws (all2_rep (rkn 0 0) _)) (.cons (dr_dn _) (.cons (dr_db _)
    (.cons (dr_dl (fun _ _ => id) (all2_rep (.cons (.n _) (.w (rkn 0 0))) _)) .nil))))
theorem dr_vpub {P lt lt' a b an an'} (k : BR X Y A a b) (j) : DR (RK X Y A) (dFact (.v { a.vpub (symOps lt) P an j with anc := n2 0 0 }))
    (dFact (.v { b.vpub (symOps lt') P an' j with anc := n2 0 0 })) := by
  have z : RK X Y A (zero (symOps lt)) (zero (symOps lt')) := rkn 0 0
  simp only [dFact, Body.vpub, Hd.prev, Hd.u, all2_len k.hd.As, k.hd.coin, k.hd.vbal, k.x, k.fee]
  refine .cons (.n _) (dr_list (.cons (dr_ws (.cons (rkn _ _) (.cons (all2_getD k.hd.As z _) (.cons (all2_getD k.hd.As z _) (.cons ?_ (.cons ?_ .nil))))))
    (.cons (dr_db _) (.cons (dr_dn _) (.cons (dr_map fun i _ => ?_) .nil)))))
  · split
    · exact z
    · exact rkH _ (.cons (rel_num _) .nil)
  · split
    · exact k.cmF
    · exact z
  · generalize j * P.C + i = t
    have := k.pairs; generalize a.pairs = l at this; generalize b.pairs = m at this
    induction this generalizing t with
    | nil => exact .cons (.n _) (dr_ws (.cons z (.cons z .nil)))
    | cons p _ ih => cases t with
      | zero => exact .cons (.n _) (dr_ws (.cons p.1 (.cons p.2 .nil)))
      | succ t => exact ih t
variable (h : Hy X Y A)
include h
/-- All words derived by one recipe on both sides are equivalent. -/
theorem se_RK : SE (fun x : Pairs (RK X Y A) => x.1.1) (fun x => x.1.2) := (simK h).mono fun x => x.2
theorem nr_nt {m m'} (a : A.nt m m') : NR X Y A (X.kn m) (Y.kn m') :=
  have := nt_rel h a; ⟨congrArg uu (h.g.nt _ _ a).2.1, this.2.2.1, this.1, this.2.1⟩
/-- forms of r and r' at index e and fee f are shown at equal places -/
def Frm (X Y : LeakWd) (A : Al) (r r' e f : Nat) : Prop :=
  X.n r = Y.n r' ∧ (∀ t, t < X.n r → A.pr r t r' t e) ∧ X.hf r = Y.hf r' ∧ (X.hf r = true → A.ff r r' f)
theorem rk_As {r r'} (n : X.n r = Y.n r') (f : ∀ j, j < X.c r → A.cl r j r' j) : All2 (RK X Y A)
    ((List.range (X.c r)).map fun j => X.val (.A r (X.ci r (.z j)))) ((List.range (Y.c r')).map fun j => Y.val (.A r' (Y.ci r' (.z j)))) := by
  rw [show Y.c r' = X.c r by simp [LeakWd.c, h.g.C, n]]; exact all2_map fun j m => rk_M (.A (f j (List.mem_range.1 m)))
theorem br_frm {r r' e f hd hd'} (k : Frm X Y A r r' e f) (c : HR X Y A hd hd') : BR X Y A (X.bodyOf r hd e f) (Y.bodyOf r' hd' e f) := by
  refine ⟨c, rfl, rfl, ?_, ?_⟩ <;> simp only [LeakWd.bodyOf, LeakWd.prs, LeakWd.cmF, ← k.1, ← k.2.2.1]
  · split
    · exact rk_M (.cmF (k.2.2.2 ‹_›))
    · exact rkn _ _
  · exact all2_map fun t m => ⟨rk_M (.g0 (k.2.1 t (List.mem_range.1 m))), rk_M (.g1 (k.2.1 t (List.mem_range.1 m)))⟩
omit h in
theorem dr_keys {P lt lt'} (hP : Par.Ok P) {a a' : Acct} : let k := pak (symOps lt) box (.seed a.1) a.2; let k' := pak (symOps lt') box (.seed a'.1) a'.2
    (A.ky 0 a a' → RK X Y A (k.pk (symOps lt) P) (k'.pk (symOps lt') P)) ∧
    (A.ky 1 a a' → A.ky 2 a a' → DR (RK X Y A) (.ws [k.hd (symOps lt), k.nk]) (.ws [k'.hd (symOps lt'), k'.nk])) ∧
    (A.ac a.1 a'.1 → A.ky 3 a a' → A.ky 2 a a' → DR (RK X Y A) (.ws [k.au, k.bl, k.nk, k.hk]) (.ws [k'.au, k'.bl, k'.nk, k'.hk])) := by
  refine ⟨fun p => ?_, fun p q => dr_ws (.cons (rk_M (.ky p)) (.cons (rk_M (.ky q)) .nil)),
    fun p q s => dr_ws (.cons (rk_M (.ac p)) (.cons (rk_M (.ky q)) (.cons (rk_M (.ky s)) (.cons (rk_M (.hk p)) .nil))))⟩
  simp only [PK.pk, u, hP.on]; exact rk_M (.ky p)
end LedgerRules.Priv.PlanLayout
