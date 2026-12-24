import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
/-! A device approves ranges of a transaction's parts. If no two hash calls of the run collide and no signature is forged, an account loses at most what the approvals showed.
Policies, accounts, keys, assets (0 = the native asset) are naturals; digests are arbitrary types. In names and comments, X stands for the transparent pool: an X input is a transparent input, and likewise for outputs and keys. -/
set_option linter.deprecated false
namespace ApprovalLoss
open Finset

/-- Opening of a pinned leaf: policy, asset, effective value, everything else (position included). -/
structure InN where
  pol : ℕ
  a : ℕ
  v : ℕ
  rest : ℕ
deriving DecidableEq
/-- Opening of an output string. A ck output is an opening of value 0. -/
structure OutN where
  a : ℕ
  v : ℕ
  rest : ℕ
deriving DecidableEq
/-- Opening of a part. ins: some = spend slot (pin, kind 1), none = checkpoint or dummy. -/
structure Open where
  lo : ℕ
  hi : ℕ
  pol : ℕ
  k : ℕ
  theta : ℕ
  ins : List (Option InN)
  out0 : OutN
  outs : List OutN
  base : ℕ
deriving DecidableEq
structure XIn where
  prev : ℕ
  key : ℕ
  v : ℕ
  payer : ℕ
deriving DecidableEq
structure XOut where
  dest : ℕ
  v : ℕ
  payer : ℕ
deriving DecidableEq

abbrev EPre (Lam : Type) := ℕ × ℕ × ℕ × ℕ × ℕ × List (Option Lam)
abbrev Eff (W C : Type) := W × C × List C × ℕ
structure Body (W C : Type) where
  effs : List (Eff W C)
  xin : List XIn
  xout : List XOut
  pub : List ℤ
  lk : List (Option W)       -- link out of part i
deriving DecidableEq

structure Env (Lam W C S M : Type) where
  lam : InN → Lam
  w0 : EPre Lam → W          -- E and the ladder down to w_0
  cm : OutN → C
  sh : Body W C → S          -- sighash
  msg : S × ℕ × ℕ → M
  T : ℕ → ℕ                  -- f(j) = base * T j
  polOf : ℕ → ℕ              -- account -> pol
  own : ℕ → OutN → Bool      -- recomputed from the account
  leaf : ℕ → ℕ → ℕ → Prop    -- (pol, leafKey1, leafKey2): live leaf; in chain mode leafKey1 = leafKey2 = the certified sub-key
  Vf : ℕ → M → Prop          -- a signature shown in the run verifies

variable {Lam W C S M : Type}

variable (E : Env Lam W C S M)

def epre (o : Open) : EPre Lam := (o.lo, o.hi, o.pol, o.k, o.theta, o.ins.map (Option.map E.lam))
def eff (o : Open) : Eff W C := (E.w0 (epre E o), E.cm o.out0, o.outs.map E.cm, o.base)

/-- A transaction as mined: body, extracted witnesses, levels, leaf keys. -/
structure Tx (W C : Type) where
  body : Body W C
  wit : ℕ → Open
  lvl : ℕ → ℕ
  leafKey1 : ℕ → ℕ
  leafKey2 : ℕ → ℕ
def Tx.m (t : Tx W C) : ℕ := t.body.effs.length
def Tx.rng (t : Tx W C) (i : ℕ) : ℕ × ℕ := ((t.wit i).lo, (t.wit i).hi)
def pmsg (t : Tx W C) (i : ℕ) : M := E.msg (E.sh t.body, t.rng i)

structure Accepted (t : Tx W C) : Prop where
  opens : ∀ i < t.m, t.body.effs[i]? = some (eff E (t.wit i))
  L : ∀ i < t.m, (t.wit i).lo ≤ i ∧ i ≤ (t.wit i).hi
  ins_pol_eq : ∀ i < t.m, ∀ n ∈ (t.wit i).ins.filterMap id, n.pol = (t.wit i).pol
  O : ∀ i < t.m, (t.wit i).out0.a = 0 ∧ (t.wit i).base * E.T (t.wit i).k ≤ (t.wit i).out0.v
  lad : ∀ i < t.m, t.lvl i ≤ (t.wit i).k      -- the level is capped by the ladder
  A : ∀ i < t.m, E.leaf (t.wit i).pol (t.leafKey1 i) (t.leafKey2 i) ∧
        E.Vf (t.leafKey1 i) (pmsg E t i) ∧ E.Vf (t.leafKey2 i) (pmsg E t i)

/-- One run of a device. keys: shielded keys that sign msg; xkeys: the keys that sign the sighash. -/
structure Ap (W C : Type) where
  body : Body W C
  lo : ℕ
  hi : ℕ
  op : ℕ → Open
  acct : ℕ → ℕ
  keys : List ℕ
  xkeys : List ℕ
def amsg (p : Ap W C) : M := E.msg (E.sh p.body, p.lo, p.hi)

/-- ApprovalOK: the approval check. Either the range lies past the end of the body, or every part in it opens to the body under this range and under the account's pol. -/
def ApprovalOK (p : Ap W C) : Prop :=
  p.body.effs.length ≤ p.lo ∨
  (p.lo ≤ p.hi ∧ p.hi < p.body.effs.length ∧ ∀ i ∈ Icc p.lo p.hi,
    p.body.effs[i]? = some (eff E (p.op i)) ∧ (p.op i).lo = p.lo ∧ (p.op i).hi = p.hi ∧
    (p.op i).pol = E.polOf (p.acct i))

/-- A finite list of inputs for each hash: the calls that a run records. -/
structure Calls (Lam W C S : Type) where
  lam : List InN
  w0 : List (EPre Lam)
  cm : List OutN
  sh : List (Body W C)
  msg : List (S × ℕ × ℕ)
def NoColl {α β : Type} (h : α → β) (l : List α) : Prop := ∀ x ∈ l, ∀ y ∈ l, h x = h y → x = y
/-- No two recorded calls of one hash collide, and fees grow with the level. -/
structure Binding (D : Calls Lam W C S) : Prop where
  lam : NoColl E.lam D.lam
  w0 : NoColl E.w0 D.w0
  cm : NoColl E.cm D.cm
  sh : NoColl E.sh D.sh
  msg : NoColl E.msg D.msg
  T : Monotone E.T
def Open.In (D : Calls Lam W C S) (o : Open) : Prop :=
  (∀ n ∈ o.ins.filterMap id, n ∈ D.lam) ∧ epre E o ∈ D.w0 ∧ ∀ n ∈ o.out0 :: o.outs, n ∈ D.cm
/-- An accepted transaction whose calls are recorded. -/
structure Acc (D : Calls Lam W C S) (t : Tx W C) : Prop extends Accepted E t where
  body : t.body ∈ D.sh
  part : ∀ i < t.m, (t.wit i).In E D ∧ (E.sh t.body, t.rng i) ∈ D.msg
/-- An approval that passes the check and whose calls are recorded. -/
structure OK (D : Calls Lam W C S) (p : Ap W C) : Prop where
  ok : ApprovalOK E p
  body : p.body ∈ D.sh
  msg : (E.sh p.body, p.lo, p.hi) ∈ D.msg
  part : ∀ i ∈ Icc p.lo p.hi, i < p.body.effs.length → (p.op i).In E D

def insV (a : ℕ) (l : List InN) : ℤ := (l.map fun n => if n.a = a then (n.v : ℤ) else 0).sum
def ownV (A a : ℕ) (l : List OutN) : ℤ :=
  (l.map fun n => if E.own A n = true ∧ n.a = a then (n.v : ℤ) else 0).sum

/-- Loss shown for one part: inputs - own outputs + cap. -/
def shownP (A a : ℕ) (o : Open) : ℤ :=
  insV a (o.ins.filterMap id) - ownV E A a (o.out0 :: o.outs)
    + (if a = 0 then ((o.base * E.T o.k : ℕ) : ℤ) else 0)
/-- Loss shown for account A and asset a. -/
def shown (p : Ap W C) (A a : ℕ) : ℤ :=
  if p.body.effs.length ≤ p.lo then 0
  else ∑ i ∈ Icc p.lo p.hi, if p.acct i = A then shownP E A a (p.op i) else 0

/-- Actual change in part with level j: notes under A's pol spent, minus effective values of the
notes created for A (in any part, whoever approved it). -/
def lossP (A a : ℕ) (o : Open) (j : ℕ) : ℤ :=
  insV a ((o.ins.filterMap id).filter (·.pol = E.polOf A)) - ownV E A a o.outs
    - (if E.own A o.out0 = true ∧ o.out0.a = a then (o.out0.v : ℤ) - ((o.base * E.T j : ℕ) : ℤ) else 0)
def loss (t : Tx W C) (A a : ℕ) : ℤ := ∑ i ∈ range t.m, lossP E A a (t.wit i) (t.lvl i)

variable {E} {D : Calls Lam W C S}

theorem map_inj {α β : Type} {f : α → β} : ∀ {l l' : List α}, (∀ x ∈ l, ∀ y ∈ l', f x = f y → x = y) → l.map f = l'.map f → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | x :: l, y :: l', c, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [c x (by simp) y (by simp) h.1, map_inj (fun a ha b hb => c a (by simp [ha]) b (by simp [hb])) h.2]

theorem eff_inj (b : Binding E D) {o o' : Open} (m : o.In E D) (m' : o'.In E D) (h : eff E o = eff E o') : o = o' := by
  simp only [eff, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 := b.w0 _ m.2.1 _ m'.2.1 h1
  simp only [epre, Prod.mk.injEq] at h1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  have a6 := map_inj (fun x hx y hy e => by
    cases x <;> cases y <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at e ⊢
    exact b.lam _ (m.1 _ (by simpa using hx)) _ (m'.1 _ (by simpa using hy)) e) a6
  have h3 := map_inj (fun x hx y hy => b.cm _ (m.2.2 _ (by simp [hx])) _ (m'.2.2 _ (by simp [hy]))) h3
  have h2 := b.cm _ (m.2.2 _ (by simp)) _ (m'.2.2 _ (by simp)) h2
  cases o; cases o'; simp only [Open.mk.injEq]
  exact ⟨a1, a2, a3, a4, a5, a6, h2, h3, h4⟩

/-- Two approvals of one sighash that share an existing part have the same range and openings. -/
theorem overlap_eq (b : Binding E D) {p q : Ap W C} (hp : OK E D p) (hq : OK E D q)
    (hs : E.sh p.body = E.sh q.body) {i} (hi : i < p.body.effs.length)
    (h1 : i ∈ Icc p.lo p.hi) (h2 : i ∈ Icc q.lo q.hi) :
    p.lo = q.lo ∧ p.hi = q.hi ∧ ∀ n ∈ Icc p.lo p.hi, p.op n = q.op n := by
  have e := b.sh _ hp.body _ hq.body hs
  have l1 := (mem_Icc.1 h1).1
  have l2 := (mem_Icc.1 h2).1
  have ip := hp.part
  have iq := hq.part
  rcases hp.ok with hp | ⟨-, lp, hp⟩
  · omega
  rcases hq.ok with hq | ⟨-, lq, hq⟩
  · rw [← e] at hq; omega
  have key : ∀ n, n ∈ Icc p.lo p.hi → n ∈ Icc q.lo q.hi → p.op n = q.op n := fun n a c => by
    have u := (hp n a).1
    rw [e, (hq n c).1] at u
    exact (eff_inj b (iq n c (by have := mem_Icc.1 c; omega)) (ip n a (by have := mem_Icc.1 a; omega)) (Option.some.inj u)).symm
  have k := key i h1 h2
  have a : p.lo = q.lo := by rw [← (hp i h1).2.1, k, (hq i h2).2.1]
  have c : p.hi = q.hi := by rw [← (hp i h1).2.2.1, k, (hq i h2).2.2.1]
  exact ⟨a, c, fun n hn => key n hn (a ▸ c ▸ hn)⟩

/-- Equal or disjoint. -/
theorem eq_or_disjoint (b : Binding E D) {p q : Ap W C} (hp : OK E D p) (hq : OK E D q)
    (hs : E.sh p.body = E.sh q.body) (hm : p.lo < p.body.effs.length) :
    (p.lo = q.lo ∧ p.hi = q.hi) ∨ Disjoint (Icc p.lo p.hi) (Icc q.lo q.hi) := by
  by_cases h : Disjoint (Icc p.lo p.hi) (Icc q.lo q.hi)
  · exact Or.inr h
  · obtain ⟨i, h1, h2⟩ := not_disjoint_iff.1 h
    have hi : i < p.body.effs.length := by
      have := (mem_Icc.1 h1).2
      rcases hp.ok with hp | ⟨-, hp, -⟩ <;> omega
    have := overlap_eq b hp hq hs hi h1 h2
    exact Or.inl ⟨this.1, this.2.1⟩

/-- An approval whose msg is that of accepted part i opened i and its whole range truthfully. -/
theorem opened (b : Binding E D) {t : Tx W C} (ht : Acc E D t) {p : Ap W C} (hp : OK E D p) {i}
    (hi : i < t.m) (h : amsg E p = pmsg E t i) :
    p.body = t.body ∧ (p.lo, p.hi) = t.rng i ∧ i ∈ Icc p.lo p.hi ∧ p.hi < t.m ∧
    ∀ n ∈ Icc p.lo p.hi, p.op n = t.wit n ∧ t.rng n = (p.lo, p.hi) ∧
      (t.wit n).pol = E.polOf (p.acct n) := by
  have h := b.msg _ hp.msg _ (ht.part i hi).2 h
  simp only [Prod.mk.injEq, Tx.rng] at h
  obtain ⟨h0, h1, h2⟩ := h
  have e := b.sh _ hp.body _ ht.body h0
  have l := ht.L i hi
  unfold Tx.m at hi
  have ip := hp.part
  rcases hp.ok with hp | ⟨-, hm, hp⟩
  · rw [e] at hp; omega
  rw [e] at hm
  refine ⟨e, by simp [Tx.rng, h1, h2], mem_Icc.2 (by omega), hm, fun n hn => ?_⟩
  obtain ⟨u, u1, u2, u3⟩ := hp n hn
  have ln : n < t.m := by have := (mem_Icc.1 hn).2; unfold Tx.m; omega
  rw [e, ht.opens n ln] at u
  have u := (eff_inj b (ht.part n ln).1 (ip n hn (e ▸ ln)) (Option.some.inj u)).symm
  exact ⟨u, by simp [Tx.rng, ← u, u1, u2], u ▸ u3⟩

section log
variable {κ ι : Type} (L : Finset κ) (ap : κ → Ap W C)

/-- SIG, no forgery: a signature shown in the run that verifies under a key of H was issued in a logged approval. -/
def SIG (E : Env Lam W C S M) (L : Finset κ) (ap : κ → Ap W C) (H : ℕ → Prop) : Prop :=
  ∀ k, H k → ∀ x, E.Vf k x → ∃ n ∈ L, k ∈ (ap n).keys ∧ amsg E (ap n) = x

/-- Every honest key of the leaf used approved this body and this opening of part i. -/
theorem authority (b : Binding E D) {H} (sig : SIG E L ap H) (d1 : ∀ n ∈ L, OK E D (ap n))
    {t : Tx W C} (ht : Acc E D t) {i} (hi : i < t.m) {k} (hk : k = t.leafKey1 i ∨ k = t.leafKey2 i)
    (hh : H k) : ∃ n ∈ L, k ∈ (ap n).keys ∧ (ap n).body = t.body ∧
      i ∈ Icc (ap n).lo (ap n).hi ∧ (ap n).op i = t.wit i := by
  have v : E.Vf k (pmsg E t i) := by
    rcases hk with rfl | rfl
    · exact (ht.A i hi).2.1
    · exact (ht.A i hi).2.2
  obtain ⟨n, hn, a, c⟩ := sig k hh _ v
  obtain ⟨o1, -, o3, -, o5⟩ := opened b ht (d1 n hn) hi c
  exact ⟨n, hn, a, o1, o3, (o5 i o3).1⟩

/-- Every approval of this sighash whose range holds part i has the range recorded in part i's opening. -/
theorem unique_range (b : Binding E D) {t : Tx W C} (ht : Acc E D t) {p : Ap W C} (hp : OK E D p)
    (hs : E.sh p.body = E.sh t.body) {i} (hi : i < t.m) (h : i ∈ Icc p.lo p.hi) :
    (p.lo, p.hi) = t.rng i := by
  have e := b.sh _ hp.body _ ht.body hs
  have := (mem_Icc.1 h).1
  have ip := hp.part i h (e ▸ hi)
  rcases hp.ok with hp | ⟨-, -, hp⟩
  · rw [e] at hp; unfold Tx.m at hi; omega
  obtain ⟨u, u1, u2, -⟩ := hp i h
  rw [e, ht.opens i hi] at u
  have u := eff_inj b (ht.part i hi).1 ip (Option.some.inj u)
  simp [Tx.rng, u, u1, u2]

theorem ownV_nonneg (A a l) : 0 ≤ ownV E A a l :=
  List.sum_nonneg (by
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp)

theorem fee_le (b : Binding E D) {t : Tx W C} (ht : Acc E D t) {i} (hi : i < t.m) :
    (t.wit i).base * E.T (t.lvl i) ≤ (t.wit i).base * E.T (t.wit i).k :=
  Nat.mul_le_mul_left _ (b.T (ht.lad i hi))

theorem lossP_nonpos (b : Binding E D) {t : Tx W C} (ht : Acc E D t) {i} (hi : i < t.m) (A a)
    (h : ∀ n ∈ (t.wit i).ins.filterMap id, n.pol ≠ E.polOf A) :
    lossP E A a (t.wit i) (t.lvl i) ≤ 0 := by
  have f := fee_le b ht hi
  have o := (ht.O i hi).2
  have z := ownV_nonneg (E := E) A a (t.wit i).outs
  have e : ((t.wit i).ins.filterMap id).filter (·.pol = E.polOf A) = [] :=
    List.filter_eq_nil_iff.2 (fun n hn => by simpa using h n hn)
  unfold lossP
  rw [e]
  simp only [insV, List.map_nil, List.sum_nil]
  split_ifs <;> omega

def capP (E : Env Lam W C S M) (t : Tx W C) (A a i : ℕ) : ℤ :=
  if (t.wit i).pol = E.polOf A then shownP E A a (t.wit i) else 0

theorem lossP_le (b : Binding E D) {t : Tx W C} (ht : Acc E D t) {i} (hi : i < t.m) (A a) :
    lossP E A a (t.wit i) (t.lvl i) ≤ capP E t A a i := by
  unfold capP
  split_ifs with h
  · have f := fee_le b ht hi
    have o := (ht.O i hi).1
    have e : ((t.wit i).ins.filterMap id).filter (·.pol = E.polOf A) = (t.wit i).ins.filterMap id :=
      List.filter_eq_self.2 (fun n hn => by simpa using (ht.ins_pol_eq i hi n hn).trans h)
    unfold lossP shownP
    rw [e]
    simp only [ownV, List.map_cons, List.sum_cons]
    split_ifs <;> omega
  · exact lossP_nonpos b ht hi A a (fun n hn => by rw [ht.ins_pol_eq i hi n hn]; exact h)

/-- The distinct ranges of the parts of t under A's pol. -/
def ranges (E : Env Lam W C S M) (t : Tx W C) (A : ℕ) : Finset (ℕ × ℕ) :=
  ((range t.m).filter fun i => (t.wit i).pol = E.polOf A).image t.rng
def rangeLoss (E : Env Lam W C S M) (t : Tx W C) (A a : ℕ) (r : ℕ × ℕ) : ℤ :=
  ∑ i ∈ Icc r.1 r.2, capP E t A a i

/-- L covers t for A: each part under A's pol has a logged approval of its msg. -/
def Covers (E : Env Lam W C S M) (L : Finset κ) (ap : κ → Ap W C) (t : Tx W C) (A : ℕ) : Prop :=
  ∀ i < t.m, (t.wit i).pol = E.polOf A → ∃ n ∈ L, amsg E (ap n) = pmsg E t i

/-- Every approval of the msg of an accepted part shows the same, true, figure for A. -/
theorem shown_eq (b : Binding E D) {A} (uniq : ∀ B, E.polOf B = E.polOf A → B = A) {t : Tx W C}
    (ht : Acc E D t) {p : Ap W C} (hp : OK E D p) {i} (hi : i < t.m)
    (h : amsg E p = pmsg E t i) (a) : shown E p A a = rangeLoss E t A a (t.rng i) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := opened b ht hp hi h
  have := mem_Icc.1 o3
  unfold shown rangeLoss
  rw [if_neg (by rw [o1]; unfold Tx.m at o4; omega), ← o2]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨u1, -, u3⟩ := o5 n hn
  unfold capP
  rw [u1, u3]
  by_cases c : p.acct n = A
  · simp [c]
  · rw [if_neg c, if_neg (fun x => c (uniq _ x))]

/-- Per transaction: the loss is at most the signed sum over the distinct executed ranges. -/
theorem tx_loss (b : Binding E D) (d1 : ∀ n ∈ L, OK E D (ap n)) {t : Tx W C} (ht : Acc E D t) {A}
    (cov : Covers E L ap t A) (a) :
    loss E t A a ≤ ∑ r ∈ ranges E t A, rangeLoss E t A a r := by
  have s1 : loss E t A a ≤ ∑ i ∈ range t.m, capP E t A a i :=
    sum_le_sum fun i hi => lossP_le b ht (mem_range.1 hi) A a
  refine s1.trans (le_of_eq ?_)
  unfold capP
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := ranges E t A) (g := t.rng)
    (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hr
  obtain ⟨hi, hpol⟩ := mem_filter.1 hi
  have hi := mem_range.1 hi
  obtain ⟨n, hn, hm⟩ := cov i hi hpol
  obtain ⟨-, o2, -, o4, o5⟩ := opened b ht (d1 n hn) hi hm
  unfold rangeLoss capP
  rw [← sum_filter, ← o2]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have := ht.L x h1
    simp only [Tx.rng, Prod.mk.injEq] at h3
    exact ⟨mem_Icc.2 (by omega), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by have := (mem_Icc.1 h1).2; omega, h2⟩, (o5 x h1).2.1⟩

/-- Counting: items with distinct keys, each matched by a log entry with that key. -/
theorem count {σ K : Type} (I : Finset σ) (key : σ → K) (g : σ → ℤ) (lk : κ → K) (s : κ → ℤ)
    (inj : ∀ x ∈ I, ∀ y ∈ I, key x = key y → x = y)
    (h : ∀ x ∈ I, ∃ n ∈ L, lk n = key x ∧ g x ≤ s n) :
    ∑ x ∈ I, g x ≤ ∑ n ∈ L, max 0 (s n) := by
  classical
  calc ∑ x ∈ I, g x ≤ ∑ x ∈ I, ∑ n ∈ L, if lk n = key x then max 0 (s n) else 0 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨n, hn, h1, h2⟩ := h x hx
        refine le_trans ?_ (single_le_sum (f := fun n => if lk n = key x then max 0 (s n) else 0)
          (fun j _ => by split_ifs <;> simp) hn)
        simp only [h1, if_true]; exact h2.trans (le_max_right _ _)
    _ = ∑ n ∈ L, ∑ x ∈ I, if lk n = key x then max 0 (s n) else 0 := sum_comm
    _ ≤ _ := by
        refine sum_le_sum fun n _ => ?_
        by_cases c : ∃ x ∈ I, lk n = key x
        · obtain ⟨x, hx, e⟩ := c
          rw [sum_eq_single_of_mem x hx (fun y hy ne =>
            if_neg fun e' => ne (inj y hy x hx (e'.symm.trans e))), if_pos e]
        · rw [sum_eq_zero fun x hx => if_neg fun e => c ⟨x, hx, e⟩]; exact le_max_left _ _

variable (Ch : Finset ι) (tx : ι → Tx W C)

/-- LeafSpentOnce: no leaf is spent at two chain positions. -/
def LeafSpentOnce (E : Env Lam W C S M) (Ch : Finset ι) (tx : ι → Tx W C) : Prop :=
  ∀ x ∈ Ch, ∀ y ∈ Ch, ∀ i < (tx x).m, ∀ j < (tx y).m, ∀ n ∈ ((tx x).wit i).ins.filterMap id,
    ∀ n' ∈ ((tx y).wit j).ins.filterMap id, E.lam n = E.lam n' → x = y
def XPrevOnce (Ch : Finset ι) (tx : ι → Tx W C) : Prop :=
  ∀ x ∈ Ch, ∀ y ∈ Ch, ∀ u ∈ (tx x).body.xin, ∀ u' ∈ (tx y).body.xin, u.prev = u'.prev → x = y

theorem once_spend (b : Binding E D) (acc : ∀ x ∈ Ch, Acc E D (tx x)) (n2 : LeafSpentOnce E Ch tx)
    {x y} (hx : x ∈ Ch) (hy : y ∈ Ch) (hs : E.sh (tx x).body = E.sh (tx y).body)
    {i} (hi : i < (tx x).m) {n} (hn : n ∈ ((tx x).wit i).ins.filterMap id) : x = y := by
  have e := b.sh _ (acc x hx).body _ (acc y hy).body hs
  have hj : i < (tx y).m := by unfold Tx.m at *; rw [← e]; exact hi
  have u := (acc x hx).opens i hi
  rw [e, (acc y hy).opens i hj] at u
  have u := eff_inj b ((acc y hy).part i hj).1 ((acc x hx).part i hi).1 (Option.some.inj u)
  exact n2 x hx y hy i hi i hj n hn n (u ▸ hn) rfl

/-- A tx with an X input or a real spend is accepted at most once, in any of its forms. -/
theorem once (b : Binding E D) (acc : ∀ x ∈ Ch, Acc E D (tx x)) (n2 : LeafSpentOnce E Ch tx) (x1 : XPrevOnce Ch tx)
    {x y} (hx : x ∈ Ch) (hy : y ∈ Ch) (hs : E.sh (tx x).body = E.sh (tx y).body)
    (src : (∃ u, u ∈ (tx x).body.xin) ∨ ∃ i < (tx x).m, ∃ n, n ∈ ((tx x).wit i).ins.filterMap id) :
    x = y := by
  rcases src with ⟨u, hu⟩ | ⟨i, hi, n, hn⟩
  · exact x1 x hx y hy u hu u (b.sh _ (acc x hx).body _ (acc y hy).body hs ▸ hu) rfl
  · exact once_spend Ch tx b acc n2 hx hy hs hi hn

/-- For ANY covering set L of approvals (so repeats and co-signers may be dropped,
and approvals never executed may be dropped). Uses LeafSpentOnce only, not XPrevOnce. -/
theorem chain_loss (b : Binding E D) {A} (uniq : ∀ B, E.polOf B = E.polOf A → B = A)
    (d1 : ∀ n ∈ L, OK E D (ap n)) (acc : ∀ x ∈ Ch, Acc E D (tx x)) (n2 : LeafSpentOnce E Ch tx)
    (cov : ∀ x ∈ Ch, Covers E L ap (tx x) A) (a) :
    ∑ x ∈ Ch, loss E (tx x) A a ≤ ∑ n ∈ L, max 0 (shown E (ap n) A a) := by
  classical
  let sp : ι → Prop := fun x => ∃ i < (tx x).m, ∃ n, n ∈ ((tx x).wit i).ins.filterMap id
  rw [← sum_filter_add_sum_filter_not Ch sp]
  have z : ∑ x ∈ Ch.filter (fun x => ¬ sp x), loss E (tx x) A a ≤ 0 :=
    sum_nonpos fun x hx => sum_nonpos fun i hi =>
      lossP_nonpos b (acc x (mem_filter.1 hx).1) (mem_range.1 hi) A a
        fun n hn _ => (mem_filter.1 hx).2 ⟨i, mem_range.1 hi, n, hn⟩
  have s : ∑ x ∈ Ch.filter sp, loss E (tx x) A a ≤
      ∑ x ∈ Ch.filter sp, ∑ r ∈ ranges E (tx x) A, rangeLoss E (tx x) A a r :=
    sum_le_sum fun x hx => tx_loss L ap b d1 (acc x (mem_filter.1 hx).1)
      (cov x (mem_filter.1 hx).1) a
  rw [sum_sigma'] at s
  have c := count L ((Ch.filter sp).sigma fun x => ranges E (tx x) A)
    (fun y => E.msg (E.sh (tx y.1).body, y.2)) (fun y => rangeLoss E (tx y.1) A a y.2)
    (fun n => amsg E (ap n)) (fun n => shown E (ap n) A a) ?_ ?_
  · linarith
  · rintro ⟨x, r⟩ hx ⟨y, r'⟩ hy h
    have mm : ∀ z r, (⟨z, r⟩ : Σ _ : ι, ℕ × ℕ) ∈ (Ch.filter sp).sigma (fun x => ranges E (tx x) A) →
        (E.sh (tx z).body, r) ∈ D.msg := fun z r hz => by
      obtain ⟨j, hj, e⟩ := mem_image.1 (mem_sigma.1 hz).2
      have e : (tx z).rng j = r := e
      exact e ▸ ((acc z (mem_filter.1 (mem_sigma.1 hz).1).1).part j (mem_range.1 (mem_filter.1 hj).1)).2
    have h := b.msg _ (mm _ _ hx) _ (mm _ _ hy) h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, i, hi, n, hn⟩ := mem_filter.1 (mem_sigma.1 hx).1
    have e : x = y := once_spend Ch tx b acc n2 hx (mem_filter.1 (mem_sigma.1 hy).1).1 h.1 hi hn
    subst e; rw [h.2]
  · rintro ⟨x, r⟩ h0
    obtain ⟨h1, hr⟩ := mem_sigma.1 h0
    have hx : x ∈ Ch := (mem_filter.1 h1).1
    dsimp only at hr ⊢
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hr
    obtain ⟨hi, hpol⟩ := mem_filter.1 hi
    obtain ⟨n, hn, hm⟩ := cov x hx i (mem_range.1 hi) hpol
    exact ⟨n, hn, hm, (shown_eq b uniq (acc x hx) (d1 n hn) (mem_range.1 hi) hm a).ge⟩

/-- Key form: if the honest key set H meets every leaf of A used on the chain, the approvals signed by keys of H
alone bound the loss. H = {k} for a single signer or 2-of-2; N-1 keys for 2-of-N. -/
theorem key_loss (b : Binding E D) {A} (uniq : ∀ B, E.polOf B = E.polOf A → B = A)
    (H : ℕ → Prop) [DecidablePred H] (sig : SIG E L ap H)
    (hit : ∀ x ∈ Ch, ∀ i < (tx x).m, E.leaf (E.polOf A) ((tx x).leafKey1 i) ((tx x).leafKey2 i) →
      H ((tx x).leafKey1 i) ∨ H ((tx x).leafKey2 i))
    (d1 : ∀ n ∈ L, (∃ k ∈ (ap n).keys, H k) → OK E D (ap n))
    (acc : ∀ x ∈ Ch, Acc E D (tx x)) (n2 : LeafSpentOnce E Ch tx) (a) :
    ∑ x ∈ Ch, loss E (tx x) A a ≤
      ∑ n ∈ L.filter (fun n => ∃ k ∈ (ap n).keys, H k), max 0 (shown E (ap n) A a) := by
  refine chain_loss _ ap Ch tx b uniq (fun n hn => d1 n (mem_filter.1 hn).1 (mem_filter.1 hn).2)
    acc n2 (fun x hx i hi hp => ?_) a
  obtain ⟨l, v1, v2⟩ := (acc x hx).A i hi
  rcases hit x hx i hi (hp ▸ l) with h | h
  · obtain ⟨n, hn, k, e⟩ := sig _ h _ v1
    exact ⟨n, mem_filter.2 ⟨hn, _, k, h⟩, e⟩
  · obtain ⟨n, hn, k, e⟩ := sig _ h _ v2
    exact ⟨n, mem_filter.2 ⟨hn, _, k, h⟩, e⟩

/-! The X account of one device. mine: its X keys; mo: destinations it recognises as its own.
An X signature is modelled in the weakest form: it binds (key, sighash), not the input. -/
def xshownB (mo : ℕ → Bool) (B : Body W C) (q : ℕ) : ℤ :=
  (B.xin.map fun u => if u.payer = q then (u.v : ℤ) else 0).sum
    - (B.xout.map fun u => if u.payer = q ∧ mo u.dest = true then (u.v : ℤ) else 0).sum
def xloss (mine mo : ℕ → Bool) (B : Body W C) : ℤ :=
  (B.xin.map fun u => if mine u.key = true then (u.v : ℤ) else 0).sum
    - (B.xout.map fun u => if mo u.dest = true then (u.v : ℤ) else 0).sum

theorem xin_le (mine : ℕ → Bool) (P : Finset ℕ) : ∀ l : List XIn,
    (∀ u ∈ l, mine u.key = true → u.payer ∈ P) →
    (l.map fun u => if mine u.key = true then (u.v : ℤ) else 0).sum ≤
      ∑ q ∈ P, (l.map fun u => if u.payer = q then (u.v : ℤ) else 0).sum
  | [], _ => by simp
  | u :: l, h => by
      have ih := xin_le mine P l fun w hw => h w (List.mem_cons_of_mem _ hw)
      have := h u List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, sum_ite_eq]
      split_ifs <;> first | omega | simp_all

theorem xout_le (mo : ℕ → Bool) (P : Finset ℕ) : ∀ l : List XOut,
    ∑ q ∈ P, (l.map fun u => if u.payer = q ∧ mo u.dest = true then (u.v : ℤ) else 0).sum ≤
      (l.map fun u => if mo u.dest = true then (u.v : ℤ) else 0).sum
  | [] => by simp
  | u :: l => by
      have ih := xout_le mo P l
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, ite_and, sum_ite_eq] at ih ⊢
      split_ifs <;> omega

end log

/-! Examples. Identity hashes; an output belongs to account rest; key = pol; a signature verifies
iff it is in the log, so SIG holds by construction. -/
set_option synthInstance.maxSize 4096
set_option maxRecDepth 100000
abbrev B0 := Body (EPre InN) OutN
abbrev A0 := Ap (EPre InN) OutN
instance : DecidableEq (EPre InN) := by unfold EPre; infer_instance
instance : DecidableEq (Eff (EPre InN) OutN) := by unfold Eff; infer_instance
def E0 (lg : List A0) : Env InN (EPre InN) OutN B0 (B0 × ℕ × ℕ) :=
  { lam := id, w0 := id, cm := id, sh := id, msg := id, T := fun j => j + 2, polOf := id,
    own := fun A n => n.rest == A, leaf := fun p a b => a = p ∧ b = p,
    Vf := fun k x => ∃ p ∈ lg, k ∈ p.keys ∧ (p.body, p.lo, p.hi) = x }
instance (lg p a b) : Decidable ((E0 lg).leaf p a b) := by unfold E0; infer_instance
instance (lg k x) : Decidable ((E0 lg).Vf k x) :=
  inferInstanceAs (Decidable (∃ p ∈ lg, k ∈ p.keys ∧ (p.body, p.lo, p.hi) = x))
instance (E : Env InN (EPre InN) OutN B0 (B0 × ℕ × ℕ)) (p : A0) : Decidable (ApprovalOK E p) := by
  unfold ApprovalOK; infer_instance
def nil : Open := ⟨0, 0, 0, 0, 0, [], ⟨0, 0, 0⟩, [], 0⟩
def mkT (l : List Open) : Tx (EPre InN) OutN :=
  ⟨⟨l.map (eff (E0 [])), [], [], [], []⟩, fun i => l.getD i nil, fun _ => 0,
   fun i => (l.getD i nil).pol, fun i => (l.getD i nil).pol⟩
def mkA (l : List Open) (lo hi : ℕ) : A0 :=
  ⟨(mkT l).body, lo, hi, (mkT l).wit, fun i => (l.getD i nil).pol, [1, 2], []⟩
macro "acc" : tactic => `(tactic| (constructor <;> decide))

/-- Accepted: two accounts in one range; account 1 pays 4 and fee 2 of cap 3. -/
def good : List Open :=
  [⟨0, 1, 1, 1, 0, [some ⟨1, 0, 10, 0⟩, none], ⟨0, 6, 1⟩, [⟨0, 4, 9⟩], 1⟩,
   ⟨0, 1, 2, 0, 0, [some ⟨2, 0, 5, 1⟩, none], ⟨0, 5, 2⟩, [⟨0, 0, 9⟩], 0⟩]
example : Accepted (E0 [mkA good 0 1]) (mkT good) := by acc
example : ApprovalOK (E0 []) (mkA good 0 1) ∧ loss (E0 []) (mkT good) 1 0 = 6 ∧
    shown (E0 []) (mkA good 0 1) 1 0 = 7 ∧ shown (E0 []) (mkA good 0 1) 2 0 = 0 := by decide

/-- ApprovalOK checks the range of each opened part: without that check, [0,1] and [1,2] both count the own
output of part 1, each shows 0, the account loses 10. -/
def ov : List Open :=
  [⟨0, 1, 1, 0, 0, [some ⟨1, 0, 10, 0⟩], ⟨0, 0, 1⟩, [], 0⟩,
   ⟨0, 1, 1, 0, 0, [none], ⟨0, 10, 1⟩, [], 0⟩,
   ⟨1, 2, 1, 0, 0, [some ⟨1, 0, 10, 1⟩], ⟨0, 0, 1⟩, [], 0⟩,
   ⟨3, 3, 2, 0, 0, [none], ⟨0, 10, 2⟩, [], 0⟩]
example : Accepted (E0 [mkA ov 0 1, mkA ov 1 2, mkA ov 3 3]) (mkT ov) := by acc
example : ApprovalOK (E0 []) (mkA ov 0 1) ∧ ¬ ApprovalOK (E0 []) (mkA ov 1 2) ∧
    shown (E0 []) (mkA ov 0 1) 1 0 = 0 ∧ shown (E0 []) (mkA ov 1 2) 1 0 = 0 ∧
    loss (E0 []) (mkT ov) 1 0 = 10 := by decide

/-- If own meant any account of the device: account 1 is emptied into account 2, shown 0. -/
def mv : List Open := [⟨0, 0, 1, 0, 0, [some ⟨1, 0, 10, 0⟩], ⟨0, 0, 1⟩, [⟨0, 10, 2⟩], 0⟩]
example : Accepted (E0 [mkA mv 0 0]) (mkT mv) := by acc
example : ApprovalOK (E0 []) (mkA mv 0 0) ∧ shown (E0 []) (mkA mv 0 0) 1 0 = 10 ∧
    shown { E0 [] with own := fun _ n => n.rest == 1 || n.rest == 2 } (mkA mv 0 0) 1 0 = 0 ∧
    loss (E0 []) (mkT mv) 1 0 = 10 := by decide

/-- Two accounts with one pol (pol does not bind the account): ApprovalOK holds under account 2, both show 0. -/
example : let E := { E0 [] with polOf := fun _ => 1 }
    let p := { mkA mv 0 0 with acct := fun _ => 2 }
    ApprovalOK E p ∧ shown E p 1 0 = 0 ∧ shown E p 2 0 = 0 ∧ loss E (mkT mv) 1 0 = 10 := by decide

/-- A part of the range left unopened rides on the same signature. -/
def un : List Open :=
  [⟨0, 1, 1, 0, 0, [some ⟨1, 0, 3, 0⟩], ⟨0, 3, 1⟩, [], 0⟩,
   ⟨0, 1, 1, 0, 0, [some ⟨1, 0, 10, 1⟩], ⟨0, 10, 9⟩, [], 0⟩]
def unA : A0 := { mkA un 0 1 with op := fun i => if i = 0 then (mkT un).wit 0 else nil }
example : Accepted (E0 [unA]) (mkT un) := by acc
example : ¬ ApprovalOK (E0 []) unA ∧ shown (E0 []) unA 1 0 = 0 ∧ loss (E0 []) (mkT un) 1 0 = 10 := by decide

/-! The same rules with hashes that have 65,521 values. -/
@[irreducible] def mix (l : List ℕ) : ℕ := l.foldl (fun h x => (257 * h + x + 1) % 65521) 0
def E1 (lg : List (Ap ℕ ℕ)) : Env ℕ ℕ ℕ ℕ ℕ where
  lam n := mix [n.pol, n.a, n.v, n.rest]
  w0 x := mix ([x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1] ++ x.2.2.2.2.2.map fun o => (o.map (· + 1)).getD 0)
  cm n := mix [n.a, n.v, n.rest]
  sh B := mix (B.effs.flatMap (fun e => e.1 :: e.2.1 :: e.2.2.2 :: e.2.2.1) ++ B.pub.map Int.toNat ++ B.lk.map (·.getD 0))
  msg x := mix [x.1, x.2.1, x.2.2]
  T j := j + 2
  polOf := id
  own A n := n.rest == A
  leaf p a b := a = p ∧ b = p
  Vf k x := ∃ p ∈ lg, k ∈ p.keys ∧ mix [mix (p.body.effs.flatMap (fun e => e.1 :: e.2.1 :: e.2.2.2 :: e.2.2.1) ++
    p.body.pub.map Int.toNat ++ p.body.lk.map (·.getD 0)), p.lo, p.hi] = x
instance (lg p a b) : Decidable ((E1 lg).leaf p a b) := by unfold E1; infer_instance
instance (lg k x) : Decidable ((E1 lg).Vf k x) := by unfold E1; infer_instance
instance (lg) (p : Ap ℕ ℕ) : Decidable (ApprovalOK (E1 lg) p) := by unfold ApprovalOK; infer_instance
instance {α β} [DecidableEq α] [DecidableEq β] (h : α → β) (l) : Decidable (NoColl h l) := by unfold NoColl; infer_instance
instance (lg D) (o : Open) : Decidable (o.In (E1 lg) D) := by unfold Open.In; infer_instance
def t1 (l : List Open) : Tx ℕ ℕ :=
  ⟨⟨l.map (eff (E1 [])), [], [], [], []⟩, fun i => l.getD i nil, fun _ => 0, fun i => (l.getD i nil).pol, fun i => (l.getD i nil).pol⟩
def p1 (l : List Open) : Ap ℕ ℕ := ⟨(t1 l).body, 0, 1, (t1 l).wit, fun i => (l.getD i nil).pol, [1, 2], []⟩
def calls1 (l : List Open) : Calls ℕ ℕ ℕ ℕ :=
  ⟨l.flatMap (·.ins.filterMap id), l.map (epre (E1 [])), l.flatMap fun o => o.out0 :: o.outs, [(t1 good).body],
    [((E1 []).sh (t1 good).body, 0, 1)]⟩
theorem sig1 (p H) : SIG (E1 [p]) {()} (fun _ => p) H := by
  rintro k - x ⟨q, hq, a, b⟩
  obtain rfl := List.mem_singleton.1 hq
  exact ⟨(), mem_singleton_self _, a, b⟩

/-- The hypotheses of key_loss hold on a chain in which account 1 loses 6 and was shown 7. -/
theorem loss_met : let E := E1 [p1 good]
    Binding E (calls1 good) ∧ SIG E {()} (fun _ => p1 good) (fun _ => True) ∧ OK E (calls1 good) (p1 good) ∧
    Acc E (calls1 good) (t1 good) ∧ loss E (t1 good) 1 0 = 6 ∧ shown E (p1 good) 1 0 = 7 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun _ _ h => Nat.add_le_add_right h 2⟩, sig1 _ _,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by constructor <;> decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The change of account 1, opened to another owner under the same commitment. -/
def stolen : List Open := good.modifyHead fun o => { o with out0 := ⟨0, 6, 65522⟩ }
/-- With a collision, the same approval covers a transaction in which account 1 loses 10. -/
theorem collision_wins : let E := E1 [p1 good]
    Accepted E (t1 stolen) ∧ ApprovalOK E (p1 good) ∧ loss E (t1 stolen) 1 0 = 10 ∧ shown E (p1 good) 1 0 = 7 ∧
    ¬ NoColl E.cm (calls1 (good ++ stolen)).cm :=
  ⟨by constructor <;> decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms chain_loss
#print axioms key_loss
#print axioms loss_met
#print axioms collision_wins
end ApprovalLoss
