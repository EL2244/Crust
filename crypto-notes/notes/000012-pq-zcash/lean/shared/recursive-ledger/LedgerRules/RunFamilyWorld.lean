import LedgerRules.EmittedDocuments
/-! Join to the code: the world of a family of runs. Its words are defined from names, coins and request indices. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
structure Base where
  C : Nat
  pl : Nat → AllowedLeakage.Plan
  kc : Nat → Nat
  cf : Nat → Nat → Nt
  own : Nat → Nat
  src : Nat → Src
  (psi rcm hk : Nat → Term)
  gnd : Nat → Option Nat
  sc : Nt → Prop
  run : Nat → Prop
  pre : Nat → List Term
  inj : ∀ r s, pre r = pre s → r = s
  od : Nat → Term                    -- digest of the shuffle
  (tf hf : Nat → Bool)
  rs : Nat → Option Nat
  lo : Nat → Nat
  rh : Nat → Term                    -- rho handed in by the coalition
  ix : Nat → Nat → Nat               -- request index of the action at a wire position
  st : Nat → U × Bool × U            -- s and owed before the first cell, window
def sdOf : Term → Nat × Nat | .h _ (.cons (.coin a b) _) => (a, b) | _ => (0, 0)
namespace Base
variable (B : Base)
/-- 2 i: coin i of the draft; 2 i + 1: coin i of close -/
def cn (r : Nat) : Role → Nat
  | .th t => if ((B.pl r).acts.getD t default).spend then 2 * (4 * B.ix r t + 4) else 2 * (4 * B.ix r t + 1)
  | .s t => 2 * (4 * B.ix r t + 2)
  | .bo t => if t < (B.pl r).acts.length then 2 * (4 * B.ix r t + 3) else 2 * (8 * (t - (B.pl r).acts.length) + 6) + 1
  | .z j => 2 * (8 * j + 5) + 1 | .tr => 0 | .rf => 1 | .tm => 5
def arg (r : Nat) (i : U) : List Term := if i.toNat % 2 = 0 then [n2 (uu (i.toNat / 2)) 0] else [B.od r, n2 (uu (i.toNat / 2)) 0]
theorem ainj (r i j) (e : B.arg r i = B.arg r j) : i = j := by
  have := i.toNat_lt; have := j.toNat_lt
  unfold arg at e; split at e <;> split at e <;> simp [n2_inj] at e <;>
    (have := uu_inj (by omega) (by omega) e; exact UInt64.toNat_inj.1 (by omega))
def w0 : LeakWd :=
  { B with act := fun _ _ => default, rho := fun _ => .nil, gr := fun _ => .nil, cell := fun _ _ => default, arg := B.arg, ainj := B.ainj
           au := fun r => if B.tf r then H 0 [H DomainTagNumber.key [H DomainTagNumber.co (H DomainTagNumber.ck (B.pre r) :: B.arg r (uu (B.cn r .tm)))]] else auT (B.own r)
           fee := fun _ _ => default, rng := fun _ => 0, ci := fun r q => uu (B.cn r q)
           sd := fun k => sdOf (B.rcm k), nums := fun _ _ => 0 }
def grOf (r : Nat) : Term := match B.gnd r with
  | some g => B.w0.val (B.w0.cmN (B.w0.at_ r g).n) | none => H DomainTagNumber.u [.num (B.pl r).ext.coin]
def w1 : LeakWd := let X := B.w0
  { X with act := fun r i => let t := ((List.range (X.n r)).find? fun t => X.ci r (.th t) == i).getD 0
             ((X.at_ r t).spend, X.val (X.cmN (X.at_ r t).n))
           gr := B.grOf, rho := fun r => match B.rs r with | some s => H DomainTagNumber.r [X.co s (uu 0), B.grOf s] | none => B.rh r
           fee := fun r _ => (X.pkw (X.pl r).chg, n2 (uu (X.pl r).cap) (uu (X.kc r)))
           rng := fun r => limbs (uu (B.lo r)) (uu (B.lo r + X.c r)) 0 0
           nums := fun r j => let y := X.run_ r (B.st r).1 (B.st r).2.1 j; limbs y.1 (uu y.2.toNat) (B.st r).2.2 0 }
noncomputable def tw : LeakWd := let X := B.w1
  { X with cell := fun r i => let j := (i.toNat - 11) / 16; (.num (X.rng r), (X.slots j).map (X.hdl r),
      H DomainTagNumber.L [H DomainTagNumber.B ((X.slots j).map (X.aw r) ++ [if j + 1 = X.c r ∧ X.hf r = true then X.val (.aF r (X.ci r .rf)) else n2 0 0]), X.rho r, .num (X.nums r j)]) }
/-- sizes, and one request index an action -/
structure Ok (r : Nat) : Prop where
  C : 0 < B.C ∧ B.C ≤ 60
  n : B.tw.n r < 2 ^ 16
  ix : ∀ t, t < B.tw.n r → B.ix r t < 2 ^ 16 ∧ ∀ u, u < B.tw.n r → (B.tw.at_ r t).spend = (B.tw.at_ r u).spend → B.ix r t = B.ix r u → t = u
  gnd : ∀ g, B.gnd r = some g → g < B.tw.n r
variable {B} {r : Nat} (k : B.Ok r)
include k
theorem c_le : B.tw.c r ≤ B.tw.n r ∧ B.tw.c r * B.tw.C < B.tw.n r + 60 := by
  have c := k.C; have e : B.tw.C = B.C := rfl
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (B.tw.c r) with z | z
    · omega
    · have := B.tw.lt_n (r := r) (j := B.tw.c r - 1) (by omega); have := Nat.le_mul_of_pos_right (B.tw.c r - 1) (e ▸ c.1 : 0 < B.tw.C); omega
  · have := Nat.div_mul_le_self (B.tw.n r + B.tw.C - 1) B.tw.C; unfold LeakWd.c; omega
theorem ci_inj (a b) (oa : B.tw.ok r a) (ob : B.tw.ok r b) (e : B.tw.ci r a = B.tw.ci r b) : a = b := by
  have n := k.n; have c := c_le k
  have en : (B.pl r).acts.length = B.tw.n r := rfl
  have bd : ∀ a, B.tw.ok r a → B.cn r a < 2 ^ 64 := fun a o => by
    cases a <;> simp only [cn, LeakWd.ok, en] at o ⊢
    · have := (k.ix _ o).1; split <;> omega
    · have := (k.ix _ o.1).1; omega
    · split
      · have := (k.ix _ ‹_›).1; omega
      · omega
    all_goals omega
  have e := uu_inj (bd a oa) (bd b ob) e
  have ea : ∀ t, (B.pl r).acts.getD t default = B.tw.at_ r t := fun _ => rfl
  cases a <;> cases b <;> simp only [cn, LeakWd.ok, LeakWd.sp, en, ea] at oa ob e ⊢ <;> (try split at e) <;> (try split at e) <;> (try omega) <;> (try rfl)
  all_goals (congr 1; first | omega | (apply (k.ix _ (by omega)).2 _ (by omega) _ (by omega); simp_all))
theorem act_ok (t) (l : t < B.tw.n r) : B.tw.act r (B.tw.ci r (.th t)) = ((B.tw.at_ r t).spend, B.tw.val (B.tw.cmN (B.tw.at_ r t).n)) := by
  have : (List.range (B.w0.n r)).find? (fun u => B.w0.ci r (.th u) == B.tw.ci r (.th t)) = some t := by
    rw [List.find?_range_eq_some]
    refine ⟨beq_self_eq_true _, List.mem_range.2 l, fun j lj => ?_⟩
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro e; have := ci_inj k (.th j) (.th t) (Nat.lt_trans lj l) l e; injection this; omega
  exact congrArg (fun o : Option Nat => ((B.w0.at_ r (o.getD 0)).spend, B.w0.val (B.w0.cmN (B.w0.at_ r (o.getD 0)).n))) this
theorem cell_ok (j) (l : j < B.tw.c r) : B.tw.cell r (B.tw.ci r (.z j)) = (.num (B.tw.rng r), (B.tw.slots j).map (B.tw.hdl r),
    H DomainTagNumber.L [H DomainTagNumber.B ((B.tw.slots j).map (B.tw.aw r) ++ [if j + 1 = B.tw.c r ∧ B.tw.hf r = true then B.tw.val (.aF r (B.tw.ci r .rf)) else n2 0 0]),
      B.tw.rho r, .num (B.tw.nums r j)]) := by
  have : ((B.tw.ci r (.z j)).toNat - 11) / 16 = j := by
    have := k.n; have := c_le k
    show ((uu (2 * (8 * j + 5) + 1)).toNat - 11) / 16 = j
    simp only [uu, UInt64.toNat_ofNat']; omega
  exact congrArg (fun j => let X := B.w1; (Term.num (X.rng r), (X.slots j).map (X.hdl r),
    H DomainTagNumber.L [H DomainTagNumber.B ((X.slots j).map (X.aw r) ++ [if j + 1 = X.c r ∧ X.hf r = true then X.val (.aF r (X.ci r .rf)) else n2 0 0]), X.rho r, .num (X.nums r j)])) this
omit k in
theorem au_ok (r) : B.tw.au r = if B.tw.tf r then B.tw.val (.tau r (B.tw.ci r .tm)) else auT (B.tw.own r) := by
  simp only [tw, w1, w0, Wd.val, Wd.co, Wd.ck]; rfl
theorem loc : B.tw.Loc r := ⟨au_ok r, act_ok k, cell_ok k, rfl⟩
omit k
theorem rho_ok {s} (e : B.rs r = some s) : B.tw.rho r = H DomainTagNumber.r [B.tw.cw s .tr, B.tw.gr s] := by
  show (match B.rs r with | some s => H DomainTagNumber.r [B.w0.co s (uu 0), B.grOf s] | none => B.rh r) = _
  rw [e]; rfl
/-- names are those of one execution -/
structure Names (B : Base) : Prop where
  desc : ∀ r t s u, B.run r → B.run s → t < B.tw.n r → u < B.tw.n s → AllowedLeakage.SymbolicName.pw (B.tw.at_ r t) = AllowedLeakage.SymbolicName.pw (B.tw.at_ s u) → r = s ∧ t = u
  rs : ∀ r s, B.rs r = some s → B.rs s = some s
  out : ∀ r t, B.run r → t < B.tw.n r → (B.tw.at_ r t).spend = false → B.src (B.tw.at_ r t).n.cls = .out r t
  chg : ∀ r, B.run r → B.src (B.pl r).chg.cls = .fee r
  cf : ∀ r f, (B.cf r f).cls = (B.pl r).chg.cls
  ontoO : ∀ k r t, B.src k = .out r t → B.run r ∧ B.tw.ok r (.s t) ∧ k = (B.tw.at_ r t).n.cls
  ontoF : ∀ k r, B.src k = .fee r → B.run r ∧ k = (B.pl r).chg.cls
  srcO : ∀ m r t, B.sc m → B.src m.cls = .out r t → AllowedLeakage.SymbolicName.pkn m = AllowedLeakage.SymbolicName.pkn (B.tw.at_ r t).n ∧ m.grp = (B.tw.at_ r t).n.grp
  srcF : ∀ m r, B.sc m → B.src m.cls = .fee r → AllowedLeakage.SymbolicName.pkn m = AllowedLeakage.SymbolicName.pkn (B.pl r).chg ∧ m.grp = (B.pl r).chg.grp ∧ B.hf r = true
  cls : ∀ m m', B.sc m → B.sc m' → B.src m.cls = .adv ∨ B.src m'.cls = .adv → m.key = m'.key → B.rcm m.cls = B.rcm m'.cls → B.psi m.cls = B.psi m'.cls → m.cls = m'.cls
  scA : ∀ r t, B.run r → t < B.tw.n r → B.sc (B.tw.at_ r t).n ∧ ((B.tw.at_ r t).spend = true → (B.tw.at_ r t).n.key.isSome)
  scF : ∀ r f, B.run r → B.hf r = true → B.sc (B.pl r).chg ∧ B.sc (B.cf r f)
  bnd : ∀ m, B.sc m → m.v < 2 ^ 64
/-- the notes a run makes carry its words -/
structure Made (B : Base) (r : Nat) : Prop where
  pos : 0 < B.tw.c r
  out : ∀ t, B.tw.ok r (.s t) → let k := (B.tw.at_ r t).n.cls
    B.psi k = B.tw.val (.pad r (B.tw.ci r (.s t))) ∧ ∃ a b, B.rcm k = H DomainTagNumber.rcm [.coin a b, B.psi k]
  fee : B.psi (B.pl r).chg.cls = B.tw.val (.A r (B.tw.ci r (.z (B.tw.c r - 1)))) ∧ B.rcm (B.pl r).chg.cls = B.tw.cw r .rf
theorem hon_ok (N : B.Names) (m : ∀ r, B.run r → B.Made r) (c) (s : B.tw.src c ≠ .adv) :
    B.tw.psi c = B.tw.val (B.tw.psiN (B.tw.src c)) ∧ B.tw.rcm c = B.tw.val (B.tw.rcmN c) := by
    show B.psi c = B.tw.val (B.tw.psiN (B.src c)) ∧ B.rcm c = B.tw.val (match B.src c with
      | .out .. => .rcm (.coin (sdOf (B.rcm c)).1 (sdOf (B.rcm c)).2) (B.psi c) | .fee r => .co r (B.tw.ci r .rf) | .adv => .seed 0)
    cases e : B.src c with
    | adv => exact absurd e s
    | out r t =>
      obtain ⟨u, o, rfl⟩ := N.ontoO c r t e; obtain ⟨p, a, b, q⟩ := (m r u).out t o
      exact ⟨p, by rw [q]; rfl⟩
    | fee r => obtain ⟨u, rfl⟩ := N.ontoF c r e; exact (m r u).fee
theorem wf (k : ∀ r, B.Ok r) (N : B.Names) (m : ∀ r, B.run r → B.Made r) : B.tw.WF where
  ci r := ci_inj (k r)
  pos r u := (m r u).pos
  au := au_ok
  act r := act_ok (k r)
  C := (k 0).C.1
  desc := N.desc
  rho r s e := ⟨N.rs r s e, rho_ok e⟩
  gr r _ := by
    have := (k r).gnd
    show match B.gnd r with | some g => g < B.tw.n r ∧ B.grOf r = _ | none => B.grOf r = _
    unfold grOf; cases e : B.gnd r
    · rfl
    · exact ⟨this _ e, rfl⟩
  cell r := cell_ok (k r)
  fee _ := rfl
  out := N.out
  chg := N.chg
  cf := N.cf
  srcO n r t s e := have := N.ontoO _ r t e; ⟨this.1, this.2.1, this.2.2, N.srcO n r t s e⟩
  srcF n r s e := have := N.ontoF _ r e; ⟨this.1, this.2, N.srcF n r s e⟩
  hon := hon_ok N m
  cls n d a b e p q := by
    by_cases s : B.src n.cls = .adv ∨ B.src d.cls = .adv
    · exact N.cls n d a b s e p q
    have q := val_inj _ (((hon_ok N m _ fun x => s (.inl x)).1.symm.trans q).trans (hon_ok N m _ fun x => s (.inr x)).1)
    have z : B.tw.src = B.src := rfl
    cases x : B.src n.cls <;> cases y : B.src d.cls <;> simp [x, y, z, LeakWd.psiN] at q s
    · obtain ⟨rfl, q⟩ := q; have u := N.ontoO _ _ _ x; have v := N.ontoO _ _ _ y
      have := ci_inj (k _) _ _ u.2.1 v.2.1 q; injection this with this; rw [u.2.2, v.2.2, this]
    · rw [(N.ontoF _ _ x).2, (N.ontoF _ _ y).2, q.1]
  scA := N.scA
  scF := N.scF
  bnd := N.bnd
end Base
/-- Fresh holds when the fresh coin of every run is an atom that is never shown. -/
theorem fresh_of {X Y : LeakWd} {A : Al} (z : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ X.pre r ∧ ∀ x', ¬A.atm x x') : Fresh X.toWd (fK X Y A) :=
  fun r => let ⟨_, m, n⟩ := z r; ⟨_, m, hid_sec (y := .atom _ _) opq_coin (hid_atom n)⟩
end LedgerRules.Priv.PlanLayout
