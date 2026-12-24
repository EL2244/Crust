import ApprovalRanges
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
/-! Extends ApprovalRanges to device calls that approve several ranges, to payers with transparent (X) inputs only,
to a bound on where the value goes (the destination theorem), and to dated leaves and delegates. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace ApprovalLoss
open Finset
variable {Lam W C S M : Type}

/-- Link opening (salt, a*, u0, u1). -/
abbrev LO := ℕ × ℕ × ℕ × ℕ
structure LEnv (W : Type) where
  lkf : LO → W
  off : ℕ
  calls : List LO      -- the recorded calls of the link hash
/-- Carry of a link in asset a (both coordinates are the native asset if a* = 0). -/
def cy (K : LEnv W) (a : ℕ) : Option LO → ℤ
  | none => 0
  | some o => (if a = 0 then (o.2.2.1 : ℤ) - K.off else 0) + (if a = o.2.1 then (o.2.2.2 : ℤ) - K.off else 0)
/-- The link between parts j-1 and j. -/
def lkB (B : Body W C) : ℕ → Option W
  | 0 => none
  | j + 1 => B.lk.getD j none
def pubAt (B : Body W C) (i : ℕ) : ℤ := B.pub.getD i 0

/-- One range of a call. xo: the call also signs for payer m + lo. At m = 0 a range is payer lo. -/
structure Rg where
  lo : ℕ
  hi : ℕ
  op : ℕ → Open
  acct : ℕ → ℕ
  keys : List ℕ
  xo : Bool
  lin : ℕ → Option LO
  lout : ℕ → Option LO
structure Call (W C : Type) where
  body : Body W C
  rs : List Rg
  xkeys : List ℕ
def Call.m (c : Call W C) : ℕ := c.body.effs.length
def toAp (c : Call W C) (r : Rg) : Ap W C := ⟨c.body, r.lo, r.hi, r.op, r.acct, r.keys, c.xkeys⟩
def Q (c : Call W C) (r : Rg) : Finset ℕ := if r.xo then {r.lo, c.m + r.lo} else {r.lo}
def parts (c : Call W C) (r : Rg) : Finset ℕ := if c.m = 0 then ∅ else Icc r.lo r.hi
def opd (c : Call W C) (i : ℕ) : Bool := c.rs.any fun r => decide (i ∈ parts c r)

variable (E : Env Lam W C S M) (D : Calls Lam W C S) (K : LEnv W)
def outV (a : ℕ) (l : List OutN) : ℤ := (l.map fun n => if n.a = a then (n.v : ℤ) else 0).sum
def payV (A a : ℕ) (l : List OutN) : ℤ :=
  (l.map fun n => if E.own A n = false ∧ n.a = a then (n.v : ℤ) else 0).sum
/-- The balance rule summed per asset (implied by the two-coordinate rule). -/
def assetBalance (B : Body W C) (i : ℕ) (o : Open) (li lo : Option LO) (a : ℕ) : Prop :=
  insV a (o.ins.filterMap id) + cy K a li
    = outV a (o.out0 :: o.outs) + cy K a lo + (if a = 0 then pubAt B i else 0)
/-- o opens the link w by a recorded call. -/
def Opens (o : Option LO) (w : Option W) : Prop := o.map K.lkf = w ∧ ∀ x ∈ o, x ∈ K.calls
/-- CallRangeOK: the approval check for one range of a call, with link openings and the per-asset balance in each part. -/
def CallRangeOK (a : ℕ) (c : Call W C) (r : Rg) : Prop :=
  OK E D (toAp c r) ∧ (c.m = 0 ∨ r.lo < c.m) ∧ ∀ i ∈ parts c r,
    Opens K (r.lin i) (lkB c.body i) ∧ Opens K (r.lout i) (lkB c.body (i + 1)) ∧
    assetBalance K c.body i (r.op i) (r.lin i) (r.lout i) a
/-- Weakest XPayerOK: a signed X key occurs only under payers shown in this call. -/
def CallXOK (c : Call W C) : Prop :=
  ∀ u ∈ c.body.xin, u.key ∈ c.xkeys → ∃ r ∈ c.rs, u.payer ∈ Q c r

def xinV (B : Body W C) (q : ℕ) : ℤ := (B.xin.map fun u => if u.payer = q then (u.v : ℤ) else 0).sum
def xoutV (B : Body W C) (q : ℕ) : ℤ := (B.xout.map fun u => if u.payer = q then (u.v : ℤ) else 0).sum
def xforV (mo : ℕ → Bool) (B : Body W C) (q : ℕ) : ℤ :=
  (B.xout.map fun u => if u.payer = q ∧ mo u.dest = false then (u.v : ℤ) else 0).sum
def Pub (c : Call W C) (r : Rg) : ℤ := ∑ i ∈ parts c r, pubAt c.body i
def Res (c : Call W C) (r : Rg) : ℤ := Pub c r + ∑ q ∈ Q c r, (xinV c.body q - xoutV c.body q)
/-- Named: payee outputs, caps, foreign X outputs. -/
def named (mo : ℕ → Bool) (c : Call W C) (r : Rg) (a : ℕ) : ℤ :=
  ∑ i ∈ parts c r, (payV E (r.acct i) a ((r.op i).out0 :: (r.op i).outs)
      + (if a = 0 then (((r.op i).base * E.T (r.op i).k : ℕ) : ℤ) else 0))
    + (if a = 0 then ∑ q ∈ Q c r, xforV mo c.body q else 0)
def unkR (c : Call W C) (r : Rg) (a : ℕ) : ℤ :=
  if c.m = 0 ∨ opd c (r.hi + 1) = true then 0 else max 0 (cy K a (r.lout r.hi))
def unkL (c : Call W C) (r : Rg) (a : ℕ) : ℤ :=
  if c.m = 0 ∨ opd c (r.lo - 1) = true then 0 else max 0 (- cy K a (r.lin r.lo))
/-- All that the screen of range r in call c shows as leaving. -/
def ext (mo : ℕ → Bool) (c : Call W C) (r : Rg) (a : ℕ) : ℤ :=
  named E mo c r a + (if a = 0 then max 0 (Res c r) else 0) + unkR K c r a + unkL K c r a
/-- Net gain shown for accounts outside AA. -/
def og (AA : Finset ℕ) (c : Call W C) (r : Rg) (a : ℕ) : ℤ :=
  - ∑ i ∈ parts c r, if r.acct i ∈ AA then 0 else shownP E (r.acct i) a (r.op i)
def wloss (AA : Finset ℕ) (mine mo : ℕ → Bool) (t : Tx W C) (a : ℕ) : ℤ :=
  ∑ A ∈ AA, loss E t A a + (if a = 0 then xloss mine mo t.body else 0)

variable {E D K}
theorem out_split (A a) : ∀ l, outV a l = ownV E A a l + payV E A a l
  | [] => by simp [outV, ownV, payV]
  | n :: l => by
      have ih := out_split A a l
      simp only [outV, ownV, payV, List.map_cons, List.sum_cons] at ih ⊢
      cases h : E.own A n <;> by_cases g : n.a = a <;> simp [g] <;> omega

theorem x_split (mo) (B : Body W C) (q) :
    xshownB mo B q = (xinV B q - xoutV B q) + xforV mo B q := by
  unfold xshownB xinV xoutV xforV
  generalize B.xout = l
  generalize (B.xin.map fun u => if u.payer = q then (u.v : ℤ) else 0).sum = z
  induction l generalizing z with
  | nil => simp
  | cons u l ih =>
      have ih := ih z
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      cases h : mo u.dest <;> by_cases g : u.payer = q <;> simp [g] <;> omega

/-- The carry fixed by the body. -/
noncomputable def cB (K : LEnv W) (B : Body W C) (a j : ℕ) : ℤ := by
  classical exact if h : ∃ o : Option LO, Opens K o (lkB B j) then cy K a h.choose else 0
theorem cB_eq (inj : NoColl K.lkf K.calls) {B : Body W C} {j o} (h : Opens K o (lkB B j)) (a) :
    cy K a o = cB K B a j := by
  unfold cB
  rw [dif_pos ⟨o, h⟩]
  congr 1
  have g := Exists.choose_spec (⟨o, h⟩ : ∃ o : Option LO, Opens K o (lkB B j))
  generalize Exists.choose _ = o' at g
  have e := h.1.trans g.1.symm
  cases o <;> cases o' <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at e ⊢
  exact inj _ (h.2 _ rfl) _ (g.2 _ rfl) e

theorem tele (f : ℕ → ℤ) {lo hi} (h : lo ≤ hi) : ∑ i ∈ Icc lo hi, (f (i + 1) - f i) = f (hi + 1) - f lo := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Icc_succ_top (by omega), ih]; ring

theorem rng_ok {a c r} (d : CallRangeOK E D K a c r) (hm : c.m ≠ 0) :
    r.lo ≤ r.hi ∧ r.hi < c.m ∧ parts c r = Icc r.lo r.hi := by
  obtain ⟨d1, d2, -⟩ := d
  have : parts c r = Icc r.lo r.hi := if_neg hm
  rcases d1.ok with d1 | ⟨x, y, -⟩
  · simp only [toAp] at d1; unfold Call.m at *; omega
  · exact ⟨x, y, this⟩

/-- What a screen opens is the accepted witness: named payees are real outputs. -/
theorem real (b : Binding E D) {t : Tx W C} (ht : Acc E D t) {a c r} (d : CallRangeOK E D K a c r)
    (e : c.body = t.body) {i} (hi : i ∈ parts c r) :
    i < t.m ∧ r.op i = t.wit i ∧ (t.wit i).pol = E.polOf (r.acct i) := by
  have hm : c.m ≠ 0 := fun h => by simp [parts, h] at hi
  obtain ⟨x, y, z⟩ := rng_ok d hm
  rw [z] at hi
  have l := mem_Icc.1 hi
  have him : i < t.m := by unfold Tx.m; unfold Call.m at y; rw [← e]; omega
  rcases d.1.ok with d1 | ⟨-, -, d1⟩
  · simp only [toAp] at d1; unfold Call.m at *; omega
  obtain ⟨u, -, -, u3⟩ := d1 i hi
  simp only [toAp] at u u3
  rw [e, ht.opens i him] at u
  have u := (eff_inj b (ht.part i him).1 (d.1.part i hi (by simp only [toAp]; rw [e]; exact him)) (Option.some.inj u)).symm
  exact ⟨him, u, u ▸ u3⟩

/-- Screens of one body, in any calls: different lo gives disjoint parts and disjoint payers;
equal lo gives equal parts. So a named output is named under one msg only. -/
theorem named_disjoint (b : Binding E D) {a c r c' r'} (d : CallRangeOK E D K a c r) (d' : CallRangeOK E D K a c' r')
    (e : c.body = c'.body) :
    (r.lo ≠ r'.lo → Disjoint (parts c r) (parts c' r') ∧ Disjoint (Q c r) (Q c' r')) ∧
    (r.lo = r'.lo → parts c r = parts c' r') := by
  have em : c'.m = c.m := by unfold Call.m; rw [e]
  have q : r.lo ≠ r'.lo → Disjoint (Q c r) (Q c' r') := fun h => by
    have h1 := d.2.1
    have h2 := d'.2.1
    rw [disjoint_left]
    intro x hx hy
    unfold Q at hx hy
    split_ifs at hx hy <;> simp only [mem_insert, mem_singleton] at hx hy <;> omega
  by_cases hm : c.m = 0
  · exact ⟨fun h => ⟨by simp [parts, hm], q h⟩, fun _ => by simp [parts, hm, em]⟩
  obtain ⟨x, y, z⟩ := rng_ok d hm
  obtain ⟨x', y', z'⟩ := rng_ok d' (em ▸ hm)
  have k := eq_or_disjoint b d.1 d'.1 (by simp [toAp, e]) (by simp only [toAp]; unfold Call.m at y; omega)
  simp only [toAp] at k
  rw [z, z']
  refine ⟨fun h => ⟨k.resolve_left fun g => h g.1, q h⟩, fun h => ?_⟩
  rcases k with k | k
  · rw [k.1, k.2]
  · exact absurd (mem_Icc.2 ⟨h.ge, by omega⟩) (disjoint_left.1 k (mem_Icc.2 ⟨le_rfl, x⟩))

/-- Conservation on one screen. -/
theorem screen (inj : NoColl K.lkf K.calls) {a c r} (d : CallRangeOK E D K a c r) (AA : Finset ℕ) (mo) :
    ∑ i ∈ parts c r, (if r.acct i ∈ AA then shownP E (r.acct i) a (r.op i) else 0)
      + (if a = 0 then ∑ q ∈ Q c r, xshownB mo c.body q else 0)
    = named E mo c r a + (if a = 0 then Res c r else 0) + og E AA c r a
      + (if c.m = 0 then 0 else cB K c.body a (r.hi + 1) - cB K c.body a r.lo) := by
  have t : (if c.m = 0 then 0 else cB K c.body a (r.hi + 1) - cB K c.body a r.lo)
      = ∑ i ∈ parts c r, (cB K c.body a (i + 1) - cB K c.body a i) := by
    split_ifs with hm
    · simp [parts, hm]
    · obtain ⟨x, -, z⟩ := rng_ok d hm
      rw [z, tele (cB K c.body a) x]
  have s : ∑ i ∈ parts c r, (if r.acct i ∈ AA then shownP E (r.acct i) a (r.op i) else 0)
      = ∑ i ∈ parts c r, ((payV E (r.acct i) a ((r.op i).out0 :: (r.op i).outs)
          + (if a = 0 then (((r.op i).base * E.T (r.op i).k : ℕ) : ℤ) else 0))
        + (if a = 0 then pubAt c.body i else 0)
        - (if r.acct i ∈ AA then 0 else shownP E (r.acct i) a (r.op i))
        + (cB K c.body a (i + 1) - cB K c.body a i)) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨l1, l2, rb⟩ := d.2.2 i hi
    unfold assetBalance at rb
    rw [cB_eq inj l1, cB_eq inj l2, out_split (E := E) (r.acct i)] at rb
    have : shownP E (r.acct i) a (r.op i) = insV a ((r.op i).ins.filterMap id)
      - ownV E (r.acct i) a ((r.op i).out0 :: (r.op i).outs)
      + (if a = 0 then (((r.op i).base * E.T (r.op i).k : ℕ) : ℤ) else 0) := rfl
    by_cases h : r.acct i ∈ AA <;> simp only [h, if_true, if_false] <;> linarith
  rw [t, s]
  unfold named Res Pub og
  simp only [x_split, sum_add_distrib, sum_sub_distrib]
  by_cases h : a = 0 <;> simp only [h, if_true, if_false, sum_const_zero] <;> ring

section sel
variable {κ ι : Type} (L : Finset κ) (cl : κ → Call W C) (rg : κ → Rg)

def Held (B : Body W C) (i : ℕ) : Prop := ∃ n ∈ L, (cl n).body = B ∧ i ∈ parts (cl n) (rg n)
/-- A set L of screens is closed for t: it holds every part under a pol of AA, the payer of
every own X input, and every neighbour that one of its screens names as opened. -/
structure Closed (E : Env Lam W C S M) (AA : Finset ℕ) (mine : ℕ → Bool) (t : Tx W C) : Prop where
  cov : ∀ i < t.m, ∀ A ∈ AA, (t.wit i).pol = E.polOf A → Held L cl rg t.body i
  xcov : ∀ u ∈ t.body.xin, mine u.key = true →
    ∃ n ∈ L, (cl n).body = t.body ∧ u.payer ∈ Q (cl n) (rg n)
  nb : ∀ n ∈ L, (cl n).body = t.body → ∀ j, j = (rg n).hi + 1 ∨ j = (rg n).lo - 1 →
    opd (cl n) j = true → Held L cl rg t.body j

theorem links (lo hi : κ → ℕ) (f : ℕ → ℤ) (uR uL : κ → ℤ) (f0 : f 0 = 0)
    (le : ∀ n ∈ L, lo n ≤ hi n)
    (dj : ∀ n ∈ L, ∀ n' ∈ L, n ≠ n' → hi n < lo n' ∨ hi n' < lo n)
    (hR : ∀ n ∈ L, 0 ≤ uR n ∧ (f (hi n + 1) ≤ uR n ∨ ∃ n' ∈ L, lo n' ≤ hi n + 1 ∧ hi n + 1 ≤ hi n'))
    (hL : ∀ n ∈ L, 0 ≤ uL n ∧ (- f (lo n) ≤ uL n ∨ ∃ n' ∈ L, lo n' ≤ lo n - 1 ∧ lo n - 1 ≤ hi n')) :
    ∑ n ∈ L, (f (hi n + 1) - f (lo n)) ≤ ∑ n ∈ L, (uR n + uL n) := by
  classical
  have i1 : ∀ n ∈ L, ∀ n' ∈ L, hi n + 1 = hi n' + 1 → n = n' := fun n h n' h' e => by
    by_contra c
    have := dj n h n' h' c; have := le n h; have := le n' h'; omega
  have i2 : ∀ n ∈ L, ∀ n' ∈ L, lo n = lo n' → n = n' := fun n h n' h' e => by
    by_contra c
    have := dj n h n' h' c; have := le n h; have := le n' h'; omega
  have e1 : ∑ n ∈ L, (if hi n + 1 ∈ L.image lo then f (hi n + 1) else 0)
      = ∑ n ∈ L, (if lo n ∈ L.image (fun n => hi n + 1) then f (lo n) else 0) := by
    rw [← sum_image (g := fun n => hi n + 1) (f := fun j => if j ∈ L.image lo then f j else 0) i1,
      ← sum_image (g := lo) (f := fun j => if j ∈ L.image (fun n => hi n + 1) then f j else 0) i2,
      sum_ite_mem, sum_ite_mem, inter_comm]
  have s : ∑ n ∈ L, (f (hi n + 1) - f (lo n)) ≤ ∑ n ∈ L, ((uR n + uL n)
      + ((if hi n + 1 ∈ L.image lo then f (hi n + 1) else 0)
        - (if lo n ∈ L.image (fun n => hi n + 1) then f (lo n) else 0))) := by
    refine sum_le_sum fun n h => ?_
    have a : f (hi n + 1) ≤ uR n + (if hi n + 1 ∈ L.image lo then f (hi n + 1) else 0) := by
      obtain ⟨p, q⟩ := hR n h
      split_ifs with g
      · omega
      · rcases q with q | ⟨n', h', q⟩
        · omega
        · exact absurd (mem_image.2 ⟨n', h', by
            have := dj n h n' h' (by rintro rfl; omega); have := le n h; omega⟩) g
    have c : - f (lo n) ≤ uL n - (if lo n ∈ L.image (fun n => hi n + 1) then f (lo n) else 0) := by
      obtain ⟨p, q⟩ := hL n h
      split_ifs with g
      · omega
      · rcases q with q | ⟨n', h', q⟩
        · omega
        · by_cases z : lo n = 0
          · rw [z, f0]; omega
          · exact absurd (mem_image.2 ⟨n', h', by
              have := dj n h n' h' (by rintro rfl; omega); have := le n h; omega⟩) g
    omega
  rw [sum_add_distrib, sum_sub_distrib (f := fun n => if hi n + 1 ∈ L.image lo then f (hi n + 1) else 0), e1] at s
  simpa using s

/-- Destination theorem, one tx, one screen per range: signed. -/
theorem dest_tx (b : Binding E D) (inj : NoColl K.lkf K.calls) {AA : Finset ℕ}
    (uniq : ∀ A ∈ AA, ∀ B, E.polOf B = E.polOf A → B = A) {a} (mine mo)
    (d1 : ∀ n ∈ L, CallRangeOK E D K a (cl n) (rg n)) {t : Tx W C} (ht : Acc E D t)
    (bd : ∀ n ∈ L, (cl n).body = t.body)
    (one : ∀ n ∈ L, ∀ n' ∈ L, (rg n).lo = (rg n').lo → n = n')
    (c : Closed L cl rg E AA mine t) :
    wloss E AA mine mo t a ≤ ∑ n ∈ L, (ext E K mo (cl n) (rg n) a + og E AA (cl n) (rg n) a) := by
  classical
  have dj := fun n (h : n ∈ L) n' (h' : n' ∈ L) (ne : n ≠ n') =>
    (named_disjoint b (d1 n h) (d1 n' h') ((bd n h).trans (bd n' h').symm)).1
      fun e => ne (one n h n' h' e)
  have s1 : ∑ A ∈ AA, loss E t A a ≤ ∑ n ∈ L, ∑ i ∈ parts (cl n) (rg n),
      if (rg n).acct i ∈ AA then shownP E ((rg n).acct i) a ((rg n).op i) else 0 := by
    have x : ∑ A ∈ AA, loss E t A a ≤ ∑ A ∈ AA, ∑ i ∈ range t.m, capP E t A a i :=
      sum_le_sum fun A _ => sum_le_sum fun i hi => lossP_le b ht (mem_range.1 hi) A a
    refine x.trans (le_of_eq ?_)
    rw [sum_comm, ← sum_subset (s₁ := L.biUnion fun n => parts (cl n) (rg n)),
      sum_biUnion (fun n h n' h' ne => (dj n h n' h' ne).1)]
    · refine sum_congr rfl fun n h => sum_congr rfl fun i hi => ?_
      obtain ⟨-, u, v⟩ := real b ht (d1 n h) (bd n h) hi
      rw [← sum_ite_eq AA ((rg n).acct i) fun A => shownP E A a ((rg n).op i)]
      refine sum_congr rfl fun A hA => ?_
      unfold capP
      rw [u, v]
      by_cases g : (rg n).acct i = A
      · simp [g]
      · rw [if_neg g, if_neg fun x => g (uniq A hA _ x)]
    · intro i hi
      obtain ⟨n, h, hi⟩ := mem_biUnion.1 hi
      exact mem_range.2 (real b ht (d1 n h) (bd n h) hi).1
    · intro i hi hn
      refine sum_eq_zero fun A hA => if_neg fun g => hn ?_
      obtain ⟨n, h, -, p⟩ := c.cov i (mem_range.1 hi) A hA g
      exact mem_biUnion.2 ⟨n, h, p⟩
  have s2 : xloss mine mo t.body ≤ ∑ n ∈ L, ∑ q ∈ Q (cl n) (rg n), xshownB mo (cl n).body q := by
    have a1 := xin_le mine (L.biUnion fun n => Q (cl n) (rg n)) t.body.xin fun u hu h => by
      obtain ⟨n, hn, -, p⟩ := c.xcov u hu h
      exact mem_biUnion.2 ⟨n, hn, p⟩
    have a2 := xout_le mo (L.biUnion fun n => Q (cl n) (rg n)) t.body.xout
    rw [sum_congr rfl fun n h => by rw [bd n h],
      ← sum_biUnion (fun n h n' h' ne => (dj n h n' h' ne).2)]
    unfold xloss xshownB
    rw [sum_sub_distrib]; linarith
  have em : ∀ n ∈ L, (cl n).m = t.m := fun n h => by unfold Call.m Tx.m; rw [bd n h]
  have s3 : ∑ n ∈ L, (if (cl n).m = 0 then 0 else
      cB K (cl n).body a ((rg n).hi + 1) - cB K (cl n).body a (rg n).lo)
      ≤ ∑ n ∈ L, (unkR K (cl n) (rg n) a + unkL K (cl n) (rg n) a) := by
    by_cases hm : t.m = 0
    · refine sum_le_sum fun n h => ?_
      simp [unkR, unkL, em n h, hm]
    have ok := fun n (h : n ∈ L) => rng_ok (d1 n h) (em n h ▸ hm)
    have hd : ∀ j, Held L cl rg t.body j → ∃ n' ∈ L, (rg n').lo ≤ j ∧ j ≤ (rg n').hi := by
      rintro j ⟨n, h, -, p⟩
      rw [(ok n h).2.2] at p
      exact ⟨n, h, mem_Icc.1 p⟩
    rw [sum_congr rfl fun n h => by rw [if_neg (em n h ▸ hm), bd n h]]
    refine links L (fun n => (rg n).lo) (fun n => (rg n).hi) (cB K t.body a) _ _
      (cB_eq (o := none) inj ⟨rfl, nofun⟩ a).symm (fun n h => (ok n h).1) (fun n h n' h' ne => ?_)
      (fun n h => ?_) (fun n h => ?_)
    · have k := (dj n h n' h' ne).1
      rw [(ok n h).2.2, (ok n' h').2.2, disjoint_left] at k
      have := (ok n h).1
      have := (ok n' h').1
      by_contra g
      exact k (a := max (rg n).lo (rg n').lo) (mem_Icc.2 (by omega)) (mem_Icc.2 (by omega))
    · unfold unkR
      split_ifs with g
      · exact ⟨le_rfl, Or.inr (hd _ (c.nb n h (bd n h) _ (Or.inl rfl)
          (g.resolve_left (em n h ▸ hm))))⟩
      · have := ((d1 n h).2.2 (rg n).hi (by
          rw [(ok n h).2.2]; exact mem_Icc.2 ⟨(ok n h).1, le_rfl⟩)).2.1
        rw [cB_eq inj this, bd n h]
        exact ⟨le_max_left _ _, Or.inl (le_max_right _ _)⟩
    · unfold unkL
      split_ifs with g
      · exact ⟨le_rfl, Or.inr (hd _ (c.nb n h (bd n h) _ (Or.inr rfl)
          (g.resolve_left (em n h ▸ hm))))⟩
      · have := ((d1 n h).2.2 (rg n).lo (by
          rw [(ok n h).2.2]; exact mem_Icc.2 ⟨le_rfl, (ok n h).1⟩)).1
        rw [cB_eq inj this, bd n h]
        exact ⟨le_max_left _ _, Or.inl (le_max_right _ _)⟩
  have s4 := sum_congr rfl fun n (h : n ∈ L) => screen inj (d1 n h) AA mo
  have s5 : ∑ n ∈ L, (if a = 0 then Res (cl n) (rg n) else 0)
      ≤ ∑ n ∈ L, (if a = 0 then max 0 (Res (cl n) (rg n)) else 0) :=
    sum_le_sum fun n _ => by split_ifs <;> simp
  have s6 : (if a = 0 then xloss mine mo t.body else 0) ≤ ∑ n ∈ L,
      (if a = 0 then ∑ q ∈ Q (cl n) (rg n), xshownB mo (cl n).body q else 0) := by
    split_ifs
    · exact s2
    · simp
  unfold wloss ext
  simp only [sum_add_distrib] at s3 s4 ⊢
  linarith

theorem pick {Ky : Type} (key : κ → Ky) (pr : κ → Prop) :
    ∃ L' ⊆ L, (∀ n ∈ L', ∀ n' ∈ L', key n = key n' → n = n') ∧
      ∀ n ∈ L, ∃ n' ∈ L', key n' = key n ∧ (pr n → pr n') := by
  classical
  have h : ∀ k : L.image key, ∃ n ∈ L, key n = k ∧ ∀ x ∈ L, key x = k → pr x → pr n := by
    rintro ⟨k, hk⟩
    by_cases g : ∃ x ∈ L, key x = k ∧ pr x
    · obtain ⟨x, a, c, d⟩ := g
      exact ⟨x, a, c, fun _ _ _ _ => d⟩
    · obtain ⟨x, a, c⟩ := mem_image.1 hk
      exact ⟨x, a, c, fun y u v w => absurd ⟨y, u, v, w⟩ g⟩
  choose f f1 f2 f3 using h
  refine ⟨(L.image key).attach.image f, fun n hn => ?_, fun n hn n' hn' e => ?_, fun n hn => ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hn; exact f1 k
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hn
    obtain ⟨k', -, rfl⟩ := mem_image.1 hn'
    rw [f2, f2] at e
    rw [Subtype.ext e]
  · exact ⟨f ⟨key n, mem_image_of_mem _ hn⟩, mem_image_of_mem _ (mem_attach _ _), f2 _,
      f3 _ n hn rfl⟩

/-- Any log has a subset with one screen per (body, lo), i.e. per msg, closed wherever the log is;
of two screens of one range the one that signs for m + lo must be kept. -/
theorem select (b : Binding E D) {a} (d1 : ∀ n ∈ L, CallRangeOK E D K a (cl n) (rg n)) :
    ∃ L' ⊆ L, (∀ n ∈ L', ∀ n' ∈ L', (cl n).body = (cl n').body → (rg n).lo = (rg n').lo → n = n') ∧
      ∀ AA mine t, Closed L cl rg E AA mine t → Closed L' cl rg E AA mine t := by
  obtain ⟨L', s, i, r⟩ := pick L (fun n => ((cl n).body, (rg n).lo)) fun n => (rg n).xo = true
  have hd : ∀ B j, Held L cl rg B j → Held L' cl rg B j := by
    rintro B j ⟨n, h, e, p⟩
    obtain ⟨n', h', k, -⟩ := r n h
    simp only [Prod.mk.injEq] at k
    exact ⟨n', h', k.1.trans e, (named_disjoint b (d1 n' (s h')) (d1 n h) k.1).2 k.2 ▸ p⟩
  refine ⟨L', s, fun n h n' h' x y => i n h n' h' (by rw [x, y]), fun AA mine t c =>
    ⟨fun i hi A hA g => hd _ _ (c.cov i hi A hA g), fun u hu g => ?_,
     fun n h e j hj o => hd _ _ (c.nb n (s h) e j hj o)⟩⟩
  obtain ⟨n, h, e, p⟩ := c.xcov u hu g
  obtain ⟨n', h', k, x⟩ := r n h
  simp only [Prod.mk.injEq] at k
  refine ⟨n', h', k.1.trans e, ?_⟩
  unfold Q Call.m at *
  rw [k.1, k.2]
  by_cases z : (rg n).xo = true
  · rw [if_pos (x z)]; rwa [if_pos z] at p
  · rw [if_neg z] at p
    split_ifs
    · exact mem_insert.2 (Or.inl (mem_singleton.1 p))
    · exact p

variable (Ch : Finset ι) (tx : ι → Tx W C)

/-- Destination theorem on a chain, for ANY closed set L of screens. -/
theorem dest_chain (b : Binding E D) (inj : NoColl K.lkf K.calls) {AA : Finset ℕ}
    (uniq : ∀ A ∈ AA, ∀ B, E.polOf B = E.polOf A → B = A) {a} (mine mo)
    (d1 : ∀ n ∈ L, CallRangeOK E D K a (cl n) (rg n)) (acc : ∀ x ∈ Ch, Acc E D (tx x))
    (n2 : LeafSpentOnce E Ch tx) (x1 : XPrevOnce Ch tx) (c : ∀ x ∈ Ch, Closed L cl rg E AA mine (tx x)) :
    ∑ x ∈ Ch, wloss E AA mine mo (tx x) a
      ≤ ∑ n ∈ L, max 0 (ext E K mo (cl n) (rg n) a + og E AA (cl n) (rg n) a) := by
  classical
  obtain ⟨L', s, one, cs⟩ := select L cl rg b d1
  let sp : ι → Prop := fun x => (∃ u, u ∈ (tx x).body.xin) ∨
    ∃ i < (tx x).m, ∃ n, n ∈ ((tx x).wit i).ins.filterMap id
  rw [← sum_filter_add_sum_filter_not Ch sp]
  have z : ∑ x ∈ Ch.filter (fun x => ¬ sp x), wloss E AA mine mo (tx x) a ≤ 0 := by
    refine sum_nonpos fun x hx => ?_
    obtain ⟨hx, ns⟩ := mem_filter.1 hx
    have u : ∑ A ∈ AA, loss E (tx x) A a ≤ 0 := sum_nonpos fun A _ => sum_nonpos fun i hi =>
      lossP_nonpos b (acc x hx) (mem_range.1 hi) A a
        fun n hn _ => ns (Or.inr ⟨i, mem_range.1 hi, n, hn⟩)
    have v : xloss mine mo (tx x).body ≤ 0 := by
      have a1 := xin_le mine ∅ (tx x).body.xin fun u hu _ => absurd (Or.inl ⟨u, hu⟩) ns
      have a2 := xout_le mo ∅ (tx x).body.xout
      unfold xloss
      simp only [sum_empty] at a1 a2
      linarith
    unfold wloss
    split_ifs <;> linarith
  let F : ι → Finset κ := fun x => L'.filter fun n => (cl n).body = (tx x).body
  have y : ∑ x ∈ Ch.filter sp, wloss E AA mine mo (tx x) a ≤ ∑ x ∈ Ch.filter sp, ∑ n ∈ F x,
      max 0 (ext E K mo (cl n) (rg n) a + og E AA (cl n) (rg n) a) := by
    refine sum_le_sum fun x hx => ?_
    have hx := (mem_filter.1 hx).1
    have c := cs _ _ _ (c x hx)
    have hd : ∀ j, Held L' cl rg (tx x).body j → Held (F x) cl rg (tx x).body j :=
      fun j ⟨n, h, e, p⟩ => ⟨n, mem_filter.2 ⟨h, e⟩, e, p⟩
    refine (dest_tx (F x) cl rg b inj uniq mine mo (fun n h => d1 n (s (mem_filter.1 h).1))
      (acc x hx) (fun n h => (mem_filter.1 h).2)
      (fun n h n' h' => one n (mem_filter.1 h).1 n' (mem_filter.1 h').1
        ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm))
      ⟨fun i hi A hA g => hd _ (c.cov i hi A hA g), fun u hu g => ?_,
       fun n h e j hj o => hd _ (c.nb n (mem_filter.1 h).1 e j hj o)⟩).trans
      (sum_le_sum fun n _ => le_max_right _ _)
    obtain ⟨n, h, e, p⟩ := c.xcov u hu g
    exact ⟨n, mem_filter.2 ⟨h, e⟩, e, p⟩
  rw [← sum_biUnion (fun x hx y hy ne => disjoint_left.2 fun n h h' => ne
    (once Ch tx b acc n2 x1 (mem_filter.1 (mem_coe.1 hx)).1 (mem_filter.1 (mem_coe.1 hy)).1
      (by rw [← (mem_filter.1 h).2, (mem_filter.1 h').2]) (mem_filter.1 (mem_coe.1 hx)).2))] at y
  have w := sum_le_sum_of_subset_of_nonneg (s := (Ch.filter sp).biUnion F) (t := L)
    (f := fun n => max 0 (ext E K mo (cl n) (rg n) a + og E AA (cl n) (rg n) a))
    (fun n h => by
      obtain ⟨x, -, h⟩ := mem_biUnion.1 h
      exact s (mem_filter.1 h).1) (fun _ _ _ => le_max_left _ _)
  linarith

/-- L lists all ranges of its calls (one confirmation shows them all). -/
def Whole : Prop := ∀ n ∈ L, ∀ r ∈ (cl n).rs, ∃ n' ∈ L, cl n' = cl n ∧ rg n' = r
/-- XSignedLogged: an own X input was signed in a logged call of this sighash. -/
def XSignedLogged (E : Env Lam W C S M) (mine : ℕ → Bool) (t : Tx W C) : Prop :=
  ∀ u ∈ t.body.xin, mine u.key = true →
    ∃ n ∈ L, u.key ∈ (cl n).xkeys ∧ E.sh (cl n).body = E.sh t.body

theorem xcov (b : Binding E D) (wh : Whole L cl rg) (d2 : ∀ n ∈ L, CallXOK (cl n)) {mine t}
    (bl : ∀ n ∈ L, (cl n).body ∈ D.sh) (bt : t.body ∈ D.sh)
    (x2 : XSignedLogged L cl E mine t) : ∀ u ∈ t.body.xin, mine u.key = true →
    ∃ n ∈ L, (cl n).body = t.body ∧ u.payer ∈ Q (cl n) (rg n) := fun u hu g => by
  obtain ⟨n, h, k, e⟩ := x2 u hu g
  have e := b.sh _ (bl n h) _ bt e
  obtain ⟨r, hr, p⟩ := d2 n h u (e ▸ hu) k
  obtain ⟨n', h', e1, e2⟩ := wh n h r hr
  exact ⟨n', h', by rw [e1, e], by rw [e1, e2]; exact p⟩

/-- The log of honest devices is closed. -/
theorem log_closed (b : Binding E D) {AA : Finset ℕ} {H a mine}
    (sig : SIG E L (fun n => toAp (cl n) (rg n)) H) (wh : Whole L cl rg)
    (d1 : ∀ n ∈ L, CallRangeOK E D K a (cl n) (rg n)) (d2 : ∀ n ∈ L, CallXOK (cl n))
    {t : Tx W C} (ht : Acc E D t) (x2 : XSignedLogged L cl E mine t)
    (hit : ∀ A ∈ AA, ∀ i < t.m, E.leaf (E.polOf A) (t.leafKey1 i) (t.leafKey2 i) →
      H (t.leafKey1 i) ∨ H (t.leafKey2 i)) : Closed L cl rg E AA mine t := by
  refine ⟨fun i hi A hA g => ?_, xcov L cl rg b wh d2 (fun n h => (d1 n h).1.body) ht.body x2, fun n h e j _ o => ?_⟩
  · obtain ⟨k, hk, hh⟩ : ∃ k, (k = t.leafKey1 i ∨ k = t.leafKey2 i) ∧ H k := by
      rcases hit A hA i hi (g ▸ (ht.A i hi).1) with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    obtain ⟨n, h, -, e, p, -⟩ := authority L _ b sig (fun n h => (d1 n h).1) ht hi hk hh
    refine ⟨n, h, e, ?_⟩
    have e : (cl n).body = t.body := e
    rw [(rng_ok (d1 n h) (by unfold Call.m; unfold Tx.m at hi; rw [e]; omega)).2.2]
    exact p
  · obtain ⟨r, hr, p⟩ := List.any_eq_true.1 o
    obtain ⟨n', h', e1, e2⟩ := wh n h r hr
    exact ⟨n', h', by rw [e1, e], by rw [e1, e2]; exact of_decide_eq_true p⟩

/-- End form: one term per distinct msg. -/
theorem dest_log (b : Binding E D) (inj : NoColl K.lkf K.calls) {AA : Finset ℕ}
    (uniq : ∀ A ∈ AA, ∀ B, E.polOf B = E.polOf A → B = A) {H a} (mine mo)
    (sig : SIG E L (fun n => toAp (cl n) (rg n)) H) (wh : Whole L cl rg)
    (d1 : ∀ n ∈ L, CallRangeOK E D K a (cl n) (rg n)) (d2 : ∀ n ∈ L, CallXOK (cl n))
    (acc : ∀ x ∈ Ch, Acc E D (tx x)) (n2 : LeafSpentOnce E Ch tx) (x1 : XPrevOnce Ch tx)
    (x2 : ∀ x ∈ Ch, XSignedLogged L cl E mine (tx x))
    (hit : ∀ x ∈ Ch, ∀ A ∈ AA, ∀ i < (tx x).m,
      E.leaf (E.polOf A) ((tx x).leafKey1 i) ((tx x).leafKey2 i) → H ((tx x).leafKey1 i) ∨ H ((tx x).leafKey2 i)) :
    ∃ L' ⊆ L, (∀ n ∈ L', ∀ n' ∈ L', (cl n).body = (cl n').body → (rg n).lo = (rg n').lo → n = n') ∧
      ∑ x ∈ Ch, wloss E AA mine mo (tx x) a
        ≤ ∑ n ∈ L', max 0 (ext E K mo (cl n) (rg n) a + og E AA (cl n) (rg n) a) := by
  obtain ⟨L', s, one, cs⟩ := select L cl rg b d1
  exact ⟨L', s, one, dest_chain L' cl rg Ch tx b inj uniq mine mo (fun n h => d1 n (s h)) acc n2 x1
    fun x hx => cs _ _ _ (log_closed L cl rg b sig wh d1 d2 (acc x hx) (x2 x hx) (hit x hx))⟩

end sel

/-! Dated leaves and delegates. -/
section Ladder
/-- lf pol from until leafKey1 leafKey2: a leaf under pol. cert (sub, pol, until'). -/
structure PEnv (M : Type) where
  lf : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  cert : ℕ × ℕ × ℕ → M
  calls : List (ℕ × ℕ × ℕ)      -- the recorded calls of cert
/-- LeafAuth for part i: a leaf of its pol, live over [eh, ee], has the keys leafKey1 and leafKey2, or its key certifies leafKey1 as a sub-key. -/
def LeafAuth (E : Env Lam W C S M) (P : PEnv M) (t : Tx W C) (i eh ee : ℕ) : Prop :=
  ∃ f u, f ≤ eh ∧ ee < u ∧ (P.lf (t.wit i).pol f u (t.leafKey1 i) (t.leafKey2 i) ∨
    ∃ k u', P.lf (t.wit i).pol f u k k ∧ ee < u' ∧ (t.leafKey1 i, (t.wit i).pol, u') ∈ P.calls ∧
      E.Vf k (P.cert (t.leafKey1 i, (t.wit i).pol, u')))
variable {κ : Type} (L : Finset κ) (ap : κ → Ap W C) (Ct : ℕ → ℕ × ℕ × ℕ → Prop) (H : ℕ → Prop)
/-- No forgery: a shown signature under an honest key is on a logged msg or a logged certificate. -/
def SIGIdeal (E : Env Lam W C S M) (P : PEnv M) : Prop := ∀ k, H k → ∀ x, E.Vf k x →
  (∃ n ∈ L, k ∈ (ap n).keys ∧ amsg E (ap n) = x) ∨ ∃ y ∈ P.calls, Ct k y ∧ P.cert y = x
def Honest (P : PEnv M) (pol e : ℕ) : Prop :=
  (∀ f u k1 k2, P.lf pol f u k1 k2 → f ≤ e → e < u → H k1 ∨ H k2) ∧
  ∀ k s u', H k → Ct k (s, pol, u') → e < u' → H s
/-- Witness-free: reads the body, the logs and the opened preimage x only. -/
def Approved (E : Env Lam W C S M) (P : PEnv M) (B : Body W C) (i eh ee : ℕ) (x : EPre Lam) : Prop :=
  ∃ f u k1 k2, P.lf x.2.2.1 f u k1 k2 ∧ f ≤ eh ∧ ee < u ∧ (H k1 ∨ H k2) ∧
    ∀ k, k = k1 ∨ k = k2 → H k → ∃ s, (s = k ∨ ∃ u', Ct k (s, x.2.2.1, u') ∧ ee < u') ∧
      ∃ n ∈ L, s ∈ (ap n).keys ∧ (ap n).body = B ∧ i ∈ Icc (ap n).lo (ap n).hi ∧
        epre E ((ap n).op i) = x ∧ E.polOf ((ap n).acct i) = x.2.2.1

/-- Some live leaf of the policy has an honest key, and each of its honest keys, or a certified delegate, approved this body
with this preimage x of w_0. -/
theorem wBinding (b : Binding E D) (P : PEnv M) (ci : NoColl P.cert P.calls)
    (cs : ∀ y ∈ P.calls, ∀ z ∈ D.msg, P.cert y ≠ E.msg z) (sig : SIGIdeal L ap Ct H E P) (d1 : ∀ n ∈ L, OK E D (ap n))
    {t : Tx W C} (ht : Acc E D t) {i} (hi : i < t.m) {eh et ee} (h1 : eh ≤ et) (h2 : et ≤ ee)
    (ra : LeafAuth E P t i eh ee) (x : EPre Lam) (mx : x ∈ D.w0)
    (hx : (t.body.effs[i]?).map (·.1) = some (E.w0 x)) (hon : Honest Ct H P x.2.2.1 et) :
    Approved L ap Ct H E P t.body i eh ee x := by
  rw [ht.opens i hi] at hx
  have e : epre E (t.wit i) = x := b.w0 _ (ht.part i hi).1.2.1 _ mx (Option.some.inj hx)
  have ep : (t.wit i).pol = x.2.2.1 := by rw [← e]; rfl
  have sg : ∀ s, H s → E.Vf s (pmsg E t i) → ∃ n ∈ L, s ∈ (ap n).keys ∧ (ap n).body = t.body ∧
      i ∈ Icc (ap n).lo (ap n).hi ∧ epre E ((ap n).op i) = x ∧
      E.polOf ((ap n).acct i) = x.2.2.1 := fun s hs v => by
    rcases sig s hs _ v with ⟨n, hn, k, m⟩ | ⟨y, hy, -, m⟩
    · obtain ⟨o1, -, o3, -, o5⟩ := opened b ht (d1 n hn) hi m
      exact ⟨n, hn, k, o1, o3, by rw [(o5 i o3).1, e], by rw [← (o5 i o3).2.2, ep]⟩
    · exact absurd m (cs _ hy _ (ht.part i hi).2)
  obtain ⟨-, v1, v2⟩ := ht.A i hi
  obtain ⟨f, u, a1, a2, l | ⟨k, u', l, a3, mc, v⟩⟩ := ra
  · rw [ep] at l
    refine ⟨f, u, _, _, l, a1, a2, hon.1 f u _ _ l (by omega) (by omega), ?_⟩
    rintro k (rfl | rfl) hk
    · exact ⟨_, Or.inl rfl, sg _ hk v1⟩
    · exact ⟨_, Or.inl rfl, sg _ hk v2⟩
  · rw [ep] at l v mc
    refine ⟨f, u, k, k, l, a1, a2, hon.1 f u _ _ l (by omega) (by omega), fun k' e' hk => ?_⟩
    obtain rfl : k' = k := by tauto
    rcases sig _ hk _ v with ⟨n, hn, -, m⟩ | ⟨y, hy, c, m⟩
    · exact absurd m.symm (cs _ mc _ (d1 n hn).msg)
    · rw [ci _ hy _ mc m] at c
      exact ⟨_, Or.inr ⟨u', c, a3⟩, sg _ (hon.2 _ _ _ hk c (by omega)) v1⟩

/-- So with dated leaves and delegates the log covers t: chain_loss applies. -/
theorem covers_cert (b : Binding E D) (P : PEnv M) (ci : NoColl P.cert P.calls)
    (cs : ∀ y ∈ P.calls, ∀ z ∈ D.msg, P.cert y ≠ E.msg z) (sig : SIGIdeal L ap Ct H E P) (d1 : ∀ n ∈ L, OK E D (ap n))
    {t : Tx W C} (ht : Acc E D t) {eh : ℕ → ℕ} {et ee} (h2 : et ≤ ee)
    (ra : ∀ i < t.m, eh i ≤ et ∧ LeafAuth E P t i (eh i) ee) {A}
    (hon : Honest Ct H P (E.polOf A) et) : Covers E L ap t A := fun i hi g => by
  obtain ⟨f, u, k1, k2, -, -, -, o, h⟩ := wBinding L ap Ct H b P ci cs sig d1 ht hi (ra i hi).1 h2
    (ra i hi).2 (epre E (t.wit i)) (ht.part i hi).1.2.1 (by rw [ht.opens i hi]; rfl) (by rw [← g] at hon; exact hon)
  obtain ⟨k, hk, hh⟩ : ∃ k, (k = k1 ∨ k = k2) ∧ H k :=
    o.elim (fun x => ⟨_, Or.inl rfl, x⟩) fun x => ⟨_, Or.inr rfl, x⟩
  obtain ⟨s, -, n, hn, -, e, p, -⟩ := h k hk hh
  refine ⟨n, hn, ?_⟩
  unfold amsg pmsg
  rw [unique_range b ht (d1 n hn) (by rw [e]) hi p, e]

/-- Covering plus whole calls, CallXOK and XSignedLogged is closed: dest_chain applies with delegates too. -/
theorem closed_of_covers (cl : κ → Call W C) (rg : κ → Rg) (b : Binding E D) {AA : Finset ℕ} {a mine}
    (wh : Whole L cl rg) (d1 : ∀ n ∈ L, CallRangeOK E D K a (cl n) (rg n)) (d2 : ∀ n ∈ L, CallXOK (cl n))
    {t : Tx W C} (ht : Acc E D t) (x2 : XSignedLogged L cl E mine t)
    (cov : ∀ A ∈ AA, Covers E L (fun n => toAp (cl n) (rg n)) t A) :
    Closed L cl rg E AA mine t := by
  refine ⟨fun i hi A hA g => ?_, xcov L cl rg b wh d2 (fun n h => (d1 n h).1.body) ht.body x2, fun n h e j _ o => ?_⟩
  · obtain ⟨n, h, m⟩ := cov A hA i hi g
    obtain ⟨e, -, p, -⟩ := opened b ht (d1 n h).1 hi m
    have e : (cl n).body = t.body := e
    refine ⟨n, h, e, ?_⟩
    rw [(rng_ok (d1 n h) (by unfold Call.m; unfold Tx.m at hi; rw [e]; omega)).2.2]
    exact p
  · obtain ⟨r, hr, p⟩ := List.any_eq_true.1 o
    obtain ⟨n', h', e1, e2⟩ := wh n h r hr
    exact ⟨n', h', by rw [e1, e], by rw [e1, e2]; exact of_decide_eq_true p⟩
end Ladder

/-! Examples. Accounts 1, 2 and X keys 7, 8 are the user's; 9 is the host and 5 a merchant. -/
set_option synthInstance.maxSize 4096
set_option maxRecDepth 100000
abbrev C0 := Call (EPre InN) OutN
def K0 : LEnv (EPre InN) := ⟨fun o => (o.1, o.2.1, o.2.2.1, o.2.2.2, 0, []), 100, []⟩
structure Ex where
  l : List Open
  pub : List ℤ
  lk : List (Option LO)
  xi : List XIn
  xo : List XOut
def Ex.t (e : Ex) : Tx (EPre InN) OutN :=
  { mkT e.l with body := ⟨e.l.map (eff (E0 [])), e.xi, e.xo, e.pub, e.lk.map (Option.map K0.lkf)⟩ }
def Ex.r (e : Ex) (lo hi : ℕ) (xo : Bool) : Rg :=
  ⟨lo, hi, e.t.wit, fun i => (e.t.wit i).pol, [1, 2, 9], xo,
   fun i => (none :: e.lk).getD i none, fun i => e.lk.getD i none⟩
def Ex.c (e : Ex) (rs : List (ℕ × ℕ × Bool)) (xk : List ℕ) : C0 :=
  ⟨e.t.body, rs.map fun x => e.r x.1 x.2.1 x.2.2, xk⟩
abbrev Ex.env (e : Ex) := E0 (e.l.map fun o => toAp (e.c [] []) (e.r o.lo o.hi false))
instance (B : B0) (i o x y a) : Decidable (assetBalance K0 B i o x y a) := by unfold assetBalance; infer_instance
/-- CallRangeOK without the record of calls; the hashes of these examples are injective. -/
def RangeOK (c : C0) (r : Rg) : Prop := ApprovalOK (E0 []) (toAp c r) ∧ (c.m = 0 ∨ r.lo < c.m) ∧ ∀ i ∈ parts c r,
  (r.lin i).map K0.lkf = lkB c.body i ∧ (r.lout i).map K0.lkf = lkB c.body (i + 1) ∧
  assetBalance K0 c.body i (r.op i) (r.lin i) (r.lout i) 0
instance (c : C0) (r) : Decidable (RangeOK c r) := by unfold RangeOK; infer_instance
instance (c : C0) : Decidable (CallXOK c) := by unfold CallXOK; infer_instance
def me (k : ℕ) : Bool := k == 7 || k == 8
/-- assetBalance in every part, X balance with excess fee 0 (bases 0; the floor is ignored). -/
def Ex.bal (e : Ex) : Bool :=
  (List.range e.l.length).all (fun i => decide (assetBalance K0 e.t.body i (e.t.wit i)
    ((e.r 0 0 false).lin i) ((e.r 0 0 false).lout i) 0)) &&
  decide (((e.xi.map (·.v)).sum : ℤ) - (e.xo.map (·.v)).sum + e.pub.sum = 0)
def Ex.loss (e : Ex) : ℤ := wloss (E0 []) {1, 2} me me e.t 0
def ok (c : C0) : Bool := c.rs.all (fun r => decide (RangeOK c r)) && decide (CallXOK c)
def scr (f : C0 → Rg → ℤ) (c : C0) : ℤ := (c.rs.map (f c)).sum
def ext0 (c : C0) (r : Rg) : ℤ := ext (E0 []) K0 me c r 0
def sp (lo hi A v n : ℕ) : Open := ⟨lo, hi, A, 0, n, [some ⟨A, 0, v, n⟩], ⟨0, 0, A⟩, [], 0⟩
def gt (lo hi A v n : ℕ) : Open := ⟨lo, hi, A, 0, n, [none], ⟨0, v, A⟩, [], 0⟩

/-- Two accounts: pub netted across the ranges of a call. -/
def twoAcctEx : Ex := ⟨[sp 0 0 1 10 0, sp 1 1 1 10 1, gt 2 2 2 10 2, gt 3 3 9 10 3], [10, 10, -10, -10], [], [], []⟩
example : Accepted twoAcctEx.env twoAcctEx.t := by acc
example : let c := twoAcctEx.c [(0, 0, false), (2, 2, false)] []
    let c' := twoAcctEx.c [(1, 1, false), (2, 2, false)] []
    twoAcctEx.bal ∧ ok c ∧ ok c' ∧ twoAcctEx.loss = 10 ∧ scr Res c = 0 ∧ scr Res c' = 0 ∧
    scr ext0 c = 10 ∧ scr ext0 c' = 10 := by decide
/-- X-only payers m and m + 1, each shown with range 0: residue 0 twice; CallXOK refuses the second. -/
def XO : Ex := ⟨[gt 0 0 1 10 0, gt 1 1 9 10 1], [-10, -10], [], [⟨0, 7, 10, 2⟩, ⟨1, 8, 10, 3⟩], []⟩
example : Accepted XO.env XO.t := by acc
example : let c := XO.c [(0, 0, true)] [7]
    XO.bal ∧ ok c ∧ scr ext0 c = 0 ∧ XO.loss = 10 ∧
    Pub c (XO.r 0 0 true) + xinV c.body 3 - xoutV c.body 3 = 0 ∧
    ¬ ok (XO.c [(0, 0, true)] [8]) := by decide
/-- Honest use: 1 sends 10 by link to 2, which pays 4, withdraws 3 to its own X key, keeps 3. Tight. -/
def honestEx : Ex := ⟨[sp 0 0 1 10 0, ⟨1, 1, 2, 0, 1, [none], ⟨0, 3, 2⟩, [⟨0, 4, 5⟩], 0⟩], [0, 3],
  [some (0, 0, 110, 100)], [], [⟨8, 3, 1⟩]⟩
example : Accepted honestEx.env honestEx.t := by acc
example : let c := honestEx.c [(0, 0, false), (1, 1, false)] []
    honestEx.bal ∧ ok c ∧ honestEx.loss = 4 ∧ scr ext0 c = 4 ∧ scr ext0 (honestEx.c [(0, 0, false)] []) = 10 := by decide
/-- m = 0: payer 0 in 10, out 6 to a merchant, 3 own; 1 unknown goes to payer 1's output. -/
def zeroPartsEx : Ex := ⟨[], [], [], [⟨0, 7, 10, 0⟩], [⟨5, 6, 0⟩, ⟨8, 3, 0⟩, ⟨9, 1, 1⟩]⟩
example : let c := zeroPartsEx.c [(0, 0, true)] [7]
    zeroPartsEx.bal ∧ ok c ∧ zeroPartsEx.loss = 7 ∧ scr ext0 c = 7 := by decide

/-- Approval for some honest account does not give Approved. Part 0 is under pol 1 = leaf (1, 3), part 1
under pol 2 = leaf (2, 2); the device with keys 1, 2 logs [0, 1]; key 3 logs nothing. -/
def P0 : PEnv (B0 × ℕ × ℕ) :=
  ⟨fun p _ _ a b => (p = 1 ∧ a = 1 ∧ b = 3) ∨ (p = 2 ∧ a = 2 ∧ b = 2), fun _ => ((mkT []).body, 1, 0), []⟩
example : let p := mkA good 0 1
    (ApprovalOK (E0 []) p ∧ P0.lf 2 0 9 2 2 ∧ 2 ∈ p.keys ∧ 0 ∈ Icc p.lo p.hi) ∧
    ¬ Approved ({()} : Finset Unit) (fun _ => p) (fun _ _ => False) (fun _ => True) (E0 []) P0
      p.body 0 1 1 (epre (E0 []) (p.op 0)) := by
  refine ⟨⟨by decide, by simp [P0], by decide, by decide⟩, ?_⟩
  rintro ⟨f, u, k1, k2, l, -, -, -, h⟩
  have e : (epre (E0 []) ((mkA good 0 1).op 0)).2.2.1 = 1 := by decide
  rw [e] at l
  have k : k2 = 3 := by simp [P0] at l; exact l.2
  obtain ⟨s, rfl | ⟨_, x, _⟩, n, hn, g, hr⟩ := h k2 (Or.inr rfl) trivial
  · rw [k] at g; simp [mkA] at g
  · exact x

/-! With hashes of 65,521 values: account 1 sends 10 by a link to account 2, which pays 4 and keeps 6. One call shows both ranges. -/
def K1 : LEnv ℕ := ⟨fun o => mix [o.1, o.2.1, o.2.2.1, o.2.2.2], 100, [(0, 0, 110, 100)]⟩
def two : List Open := [sp 0 0 1 10 0, ⟨1, 1, 2, 0, 1, [none], ⟨0, 6, 2⟩, [⟨0, 4, 5⟩], 0⟩]
def t2 : Tx ℕ ℕ := { t1 two with body := { (t1 two).body with pub := [0, 0], lk := [some (K1.lkf (0, 0, 110, 100))] } }
def r2 (i : ℕ) : Rg := ⟨i, i, t2.wit, fun i => (t2.wit i).pol, [1, 2], false,
  fun i => if i = 1 then some (0, 0, 110, 100) else none, fun i => if i = 0 then some (0, 0, 110, 100) else none⟩
def c2 : Call ℕ ℕ := ⟨t2.body, [r2 0, r2 1], []⟩
def E2 := E1 [toAp c2 (r2 0), toAp c2 (r2 1)]
def D2 : Calls ℕ ℕ ℕ ℕ := { calls1 two with sh := [t2.body], msg := [(E2.sh t2.body, 0, 0), (E2.sh t2.body, 1, 1)] }
instance (o w) : Decidable (Opens K1 o w) := by unfold Opens; infer_instance
instance (B : Body ℕ ℕ) (i o x y a) : Decidable (assetBalance K1 B i o x y a) := by unfold assetBalance; infer_instance
/-- The hypotheses of dest_log hold, and the bound is attained: the two accounts lose 4, and the screens show 4. -/
theorem dest_met : Binding E2 D2 ∧ NoColl K1.lkf K1.calls ∧ SIG E2 {0, 1} (fun n => toAp c2 (r2 n)) (fun _ => True) ∧
    Whole {0, 1} (fun _ => c2) r2 ∧ (∀ n ∈ ({0, 1} : Finset ℕ), CallRangeOK E2 D2 K1 0 c2 (r2 n)) ∧ CallXOK c2 ∧ Acc E2 D2 t2 ∧
    wloss E2 {1, 2} me me t2 0 = 4 ∧ ∑ n ∈ {0, 1}, max 0 (ext E2 K1 me c2 (r2 n) 0 + og E2 {1, 2} c2 (r2 n) 0) = 4 := by
  unfold E2
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ _ h => Nat.add_le_add_right h 2⟩, by decide +kernel, ?_, ?_, ?_, nofun,
    ⟨by constructor <;> decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · rintro k - x ⟨q, hq, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [⟨0, by simp, a, b⟩, ⟨1, by simp, a, b⟩]
  · intro n _ r hr
    simp only [c2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [⟨0, by simp, rfl, rfl⟩, ⟨1, by simp, rfl, rfl⟩]
  · intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl <;>
      exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
/-- The remaining hypotheses of dest_chain hold for the same run: the two screens are closed, and neither alone is. -/
theorem closed_met : (∀ A ∈ ({1, 2} : Finset ℕ), ∀ B, E2.polOf B = E2.polOf A → B = A) ∧
    LeafSpentOnce E2 {()} (fun _ => t2) ∧ XPrevOnce {()} (fun _ => t2) ∧ Closed {0, 1} (fun _ => c2) r2 E2 {1, 2} me t2 ∧
    ∀ n, ¬ Closed {n} (fun _ => c2) r2 E2 {1, 2} me t2 := by
  obtain ⟨b, -, s, w, d, x, a, -⟩ := dest_met
  refine ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
    log_closed _ _ _ b s w d (fun _ _ => x) a nofun fun _ _ _ _ _ => .inl trivial, fun n h => ?_⟩
  obtain ⟨_, p, -, u⟩ := h.cov 0 (by decide) 1 (by decide) rfl
  obtain ⟨_, q, -, v⟩ := h.cov 1 (by decide) 2 (by decide) rfl
  rw [mem_singleton] at p q
  rw [parts, if_neg (by decide : c2.m ≠ 0), mem_Icc] at u v
  simp only [r2] at u v
  omega

/-! Key 7 holds the leaf of policy 1 and has certified key 1 until epoch 9. Key 2 holds the leaf of policy 2. -/
def P3 : PEnv ℕ := ⟨fun p f u a b => p = 1 ∧ f = 0 ∧ u = 9 ∧ a = 7 ∧ b = 7 ∨ p = 2 ∧ f = 0 ∧ u = 9 ∧ a = 2 ∧ b = 2, fun y => mix [99, y.1, y.2.1, y.2.2], [(1, 1, 9)]⟩
def E3 : Env ℕ ℕ ℕ ℕ ℕ := { E1 [p1 good] with Vf := fun k x => (E1 [p1 good]).Vf k x ∨ (k = 7 ∧ x = P3.cert (1, 1, 9)) }
/-- The hypotheses of wBinding and covers_cert hold; a certified delegate signed part 0. -/
theorem cert_met : let Ct := fun k y => k = 7 ∧ y = ((1, 1, 9) : ℕ × ℕ × ℕ)
    Binding E3 (calls1 good) ∧ NoColl P3.cert P3.calls ∧ (∀ y ∈ P3.calls, ∀ z ∈ (calls1 good).msg, P3.cert y ≠ E3.msg z) ∧
    SIGIdeal {()} (fun _ => p1 good) Ct (fun _ => True) E3 P3 ∧ OK E3 (calls1 good) (p1 good) ∧ Acc E3 (calls1 good) (t1 good) ∧
    (0 < (t1 good).m ∧ ∀ i < (t1 good).m, LeafAuth E3 P3 (t1 good) i 1 2) ∧ Honest Ct (fun _ => True) P3 (E3.polOf 1) 1 := by
  obtain ⟨b, s, o, a, -⟩ := loss_met
  refine ⟨⟨b.lam, b.w0, b.cm, b.sh, b.msg, b.T⟩, by decide +kernel, by decide +kernel, ?_, ⟨o.ok, o.body, o.msg, o.part⟩,
    ⟨⟨a.opens, a.L, a.ins_pol_eq, a.O, a.lad, fun i hi => ⟨(a.A i hi).1, .inl (a.A i hi).2.1, .inl (a.A i hi).2.2⟩⟩, a.body, a.part⟩,
    ⟨by decide, fun
      | 0, _ => ⟨0, 9, by decide, by decide, .inr ⟨7, 9, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩, by decide, List.mem_cons_self, .inr ⟨rfl, rfl⟩⟩⟩
      | 1, _ => ⟨0, 9, by decide, by decide, .inl (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
      | _ + 2, h => absurd (show _ + 2 < 2 from h) (by omega)⟩,
    fun _ _ _ _ _ _ _ => .inl trivial, fun _ _ _ _ _ _ => trivial⟩
  rintro k - x (v | ⟨rfl, rfl⟩)
  exacts [.inl (s k trivial x v), .inr ⟨_, List.mem_cons_self, ⟨rfl, rfl⟩, rfl⟩]

#print axioms cert_met
#print axioms dest_met
#print axioms closed_met
#print axioms dest_chain
#print axioms dest_log
#print axioms wBinding
#print axioms covers_cert
#print axioms closed_of_covers
end ApprovalLoss
