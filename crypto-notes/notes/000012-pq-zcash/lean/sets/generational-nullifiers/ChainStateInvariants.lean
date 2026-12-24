import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
/-! The ledger invariants of Theorem 2. The hashes are arbitrary functions. As in section 5, a set of hash calls holds those of
the witnesses, and has no collision. -/
namespace LedgerInvariants
open Finset

/-- The binding hashes, on digests K. -/
structure Hashes (K : Type) where
  hnxt : K → K → K
  hid : K → ℕ → ℕ → K        -- H_id(nxt, beta, fl)
  haddr : K → K → K
  hown : K → K → K

inductive Call (K : Type) | nxt (a m : K) | id (n : K) (b f : ℕ) | addr (i r : K) | own (a r : K)
deriving DecidableEq
def Hashes.out {K : Type} (H : Hashes K) : Call K → K
  | .nxt a m => H.hnxt a m | .id n b f => H.hid n b f | .addr i r => H.haddr i r | .own a r => H.hown a r

/-- `made` is the set of calls. ht p is the height of position p, and ep x the first height of the epoch of x. -/
structure Params (K : Type) extends Hashes K where
  made : Call K → Prop
  noColl : ∀ x y, made x → made y → toHashes.out x = toHashes.out y → x = y
  ht : ℕ → ℕ
  ep : ℕ → ℕ
  ep_le : ∀ x, ep x ≤ x

structure St (K : Type) where
  id : K
  nxt : K
  cl : Finset ℕ              -- claim map
  bal : ℕ
  rho : K                    -- the blinder
  ctr : ℕ
  fl : ℕ

inductive Leaf (K : Type) | st (s : St K) | note (k : K) (v : ℕ)

inductive Inst (K : Type) | pos (p : ℕ) | gen (id : K)

structure L (K : Type) where
  e : ℕ
  dom : Finset ℕ
  ct : ℕ → Leaf K
  pool : ℤ
  spent : List (Inst K)      -- ghost: instance consumed by each accepted segment
  claimed : List ℕ           -- ghost: every claim of every accepted segment
  burned : ℕ                 -- ghost: sum of hidden burns

variable {K : Type} (P : Params K)

/-- Running claim map. -/
def Claims : Finset ℕ → List ℕ → Finset ℕ → Prop
  | cl, [], cl' => cl' = cl
  | cl, p :: ps, cl' => p ∉ cl ∧ Claims (insert p cl) ps cl'

/-- Rule R1: an instance opens to a state with birth c. The blinder of a genesis is free. -/
def Opens (s : L K) : Inst K → St K → ℕ → Prop
  | .pos p, st, c => p ∈ s.dom ∧ s.ct p = .st st ∧ c = P.ep (P.ht p)
  | .gen i, st, c => i = st.id ∧ (P.made (.id st.nxt c st.fl) ∧ st.id = P.hid st.nxt c st.fl) ∧ st.cl = ∅ ∧ st.bal = 0 ∧ st.ctr = 0

def Bound (ct : ℕ → Leaf K) (p : ℕ) (i : K) : Prop :=
  ∃ r rcm v, P.made (.addr i r) ∧ P.made (.own (P.haddr i r) rcm) ∧ ct p = .note (P.hown (P.haddr i r) rcm) v

def nval : Leaf K → ℕ | .note _ v => v | .st _ => 0

structure Seg (K : Type) where
  inst : Inst K
  st : St K
  c : ℕ
  pk : K                     -- first input of H_nxt: the public signing key
  mk' : K
  claims : List ℕ
  st' : St K
  ps : ℕ                     -- position of the successor state st'
  Q : Finset ℕ               -- positions given to the outputs
  outk : ℕ → K
  outv : ℕ → ℕ
  vBal : ℤ
  fee : ℕ
  burn : ℕ                   -- hidden, stays in the pool

/-- The checks on a segment other than the nullifier checks. -/
structure VCore (s : L K) (g : Seg K) : Prop where
  opens : Opens P s g.inst g.st g.c
  nxt_eq : P.made (.nxt g.pk g.mk') ∧ g.st.nxt = P.hnxt g.pk g.mk'
  claims_owned : ∀ p ∈ g.claims, p ∈ s.dom ∧ Bound P s.ct p g.st.id
  claims_step : Claims g.st.cl g.claims g.st'.cl
  value_eq : (g.st'.bal : ℤ) = g.st.bal + ((g.claims.map (fun p => (nval (s.ct p) : ℤ))).sum)
        - (∑ p ∈ g.Q, (g.outv p : ℤ)) - g.vBal - g.fee - g.burn
  id_keep : g.st'.id = g.st.id
  ctr_step : g.st'.ctr = g.st.ctr + 1
  pos_fresh : g.ps ∉ s.dom ∧ g.ps ∉ g.Q ∧ ∀ p ∈ g.Q, p ∉ s.dom

def apply (s : L K) (g : Seg K) : L K :=
  { e := s.e
    dom := insert g.ps (g.Q ∪ s.dom)
    ct := fun p => if p = g.ps then .st g.st' else if p ∈ g.Q then .note (g.outk p) (g.outv p) else s.ct p
    pool := s.pool - g.vBal - g.fee
    spent := g.inst :: s.spent
    claimed := g.claims ++ s.claimed
    burned := s.burned + g.burn }

/-- The ledger with one demand on the nullifier checks: the consumed instance is fresh. -/
inductive Core : L K → Prop
  | init (ct) : Core ⟨0, ∅, ct, 0, [], [], 0⟩
  | env {s} (e) : Core s → Core { s with e := e }
  | seg {s} (g) : Core s → VCore P s g → g.inst ∉ s.spent → Core (apply s g)

def Live (s : L K) (p : ℕ) (st : St K) : Prop := p ∈ s.dom ∧ s.ct p = .st st ∧ Inst.pos p ∉ s.spent

open Classical in
/-- Value still held at a position. -/
noncomputable def val (s : L K) (p : ℕ) : ℤ :=
  match s.ct p with
  | .st st => if Inst.pos p ∈ s.spent then 0 else st.bal
  | .note _ v => if p ∈ s.claimed then 0 else v

theorem claims_spec : ∀ (ps : List ℕ) (cl cl' : Finset ℕ), Claims cl ps cl' →
    ps.Nodup ∧ (∀ p ∈ ps, p ∉ cl) ∧ ∀ p, p ∈ cl' ↔ p ∈ cl ∨ p ∈ ps
  | [], cl, cl', h => by simp only [Claims] at h; simp [h]
  | q :: ps, cl, cl', ⟨h1, h2⟩ => by
    obtain ⟨a, b, c⟩ := claims_spec ps _ _ h2
    refine ⟨List.nodup_cons.mpr ⟨fun m => b q m (mem_insert_self _ _), a⟩, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with e | e
      · exact e ▸ h1
      · exact fun m => b p e (mem_insert_of_mem m)
    · intro p; rw [c, mem_insert, List.mem_cons]; tauto

theorem nxt_inj {a m a' m'} (x : P.made (.nxt a m)) (y : P.made (.nxt a' m')) (e : P.hnxt a m = P.hnxt a' m') : a = a' ∧ m = m' :=
  Call.nxt.inj (P.noColl _ _ x y e)
theorem id_inj {n b f n' b' f'} (x : P.made (.id n b f)) (y : P.made (.id n' b' f')) (e : P.hid n b f = P.hid n' b' f') :
    n = n' ∧ b = b' ∧ f = f' := Call.id.inj (P.noColl _ _ x y e)

theorem bound_unique {ct : ℕ → Leaf K} {p : ℕ} {i j : K} (h1 : Bound P ct p i) (h2 : Bound P ct p j) :
    i = j := by
  obtain ⟨r, a, v, x, y, e⟩ := h1
  obtain ⟨r', a', v', x', y', e'⟩ := h2
  rw [e] at e'
  injection e' with e1 _
  exact (Call.addr.inj (P.noColl _ _ x x' (Call.own.inj (P.noColl _ _ y y' e1)).1)).1

/-- Lemma 4: an instance fixes nxt, id, ctr, fl and the birth. -/
theorem opens_unique {s : L K} {i st c st' c'} (h : Opens P s i st c) (h' : Opens P s i st' c') :
    st.nxt = st'.nxt ∧ st.id = st'.id ∧ st.ctr = st'.ctr ∧ st.fl = st'.fl ∧ c = c' := by
  cases i with
  | pos p =>
    obtain ⟨_, a, b⟩ := h; obtain ⟨_, a', b'⟩ := h'
    rw [a] at a'; injection a' with e; subst e; exact ⟨rfl, rfl, rfl, rfl, by rw [b, b']⟩
  | gen i =>
    obtain ⟨a, b, -, -, d⟩ := h; obtain ⟨a', b', -, -, d'⟩ := h'
    have := id_inj P b.1 b'.1 (by rw [← b.2, ← b'.2, ← a, ← a'])
    exact ⟨this.1, by rw [← a, ← a'], by rw [d, d'], this.2.2, this.2.1⟩

theorem ct_old {s : L K} {g : Seg K} (V : VCore P s g) {p : ℕ} (hp : p ∈ s.dom) :
    (apply s g).ct p = s.ct p := by
  have h1 : p ≠ g.ps := fun e => V.pos_fresh.1 (e ▸ hp)
  have h2 : p ∉ g.Q := fun m => V.pos_fresh.2.2 p m hp
  simp [apply, h1, h2]

theorem opens_apply {s : L K} {g : Seg K} (V : VCore P s g) {i st c} (h : Opens P s i st c) :
    Opens P (apply s g) i st c := by
  cases i with
  | pos p => exact ⟨by simp [apply, h.1], by rw [ct_old P V h.1]; exact h.2.1, h.2.2⟩
  | gen i => exact h

/-- Lineage, claims and value. -/
structure LineageInv (s : L K) : Prop where
  opened : ∀ p st, Live s p st → Inst.gen st.id ∈ s.spent
  uniq : ∀ p st q st', Live s p st → Live s q st' → st.id = st'.id → p = q
  ex : ∀ i, Inst.gen i ∈ s.spent → ∃ p st, Live s p st ∧ st.id = i
  cl : ∀ p ∈ s.claimed, p ∈ s.dom ∧ ∃ i, Bound P s.ct p i ∧ Inst.gen i ∈ s.spent ∧
        ∀ q st, Live s q st → st.id = i → p ∈ st.cl
  clc : ∀ q st, Live s q st → ∀ p ∈ st.cl, p ∈ s.claimed
  cnodup : s.claimed.Nodup
  bal : s.pool = (∑ p ∈ s.dom, val s p) + s.burned

structure Fr (s : L K) (g : Seg K) : Prop where
  fresh : g.inst ∉ s.spent
  dom : ∀ p, Inst.pos p ∈ s.spent → p ∈ s.dom

theorem core_spent {s : L K} (h : Core P s) :
    s.spent.Nodup ∧ ∀ p, Inst.pos p ∈ s.spent → p ∈ s.dom := by
  induction h with
  | init => simp
  | env _ _ I => exact I
  | @seg s g _ V f I =>
    refine ⟨List.nodup_cons.mpr ⟨f, I.1⟩, fun p hp => ?_⟩
    have : p ∈ s.dom := by
      rcases List.mem_cons.mp hp with e | e
      · have := V.opens; rw [← e] at this; exact this.1
      · exact I.2 p e
    simp [apply, this]

theorem live_apply {s : L K} {g : Seg K} (I : Fr s g) (V : VCore P s g) (p : ℕ) (st : St K) :
    Live (apply s g) p st ↔ (p = g.ps ∧ st = g.st') ∨ (Live s p st ∧ Inst.pos p ≠ g.inst) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [apply, mem_insert, mem_union, List.mem_cons, not_or] at h1 h3
    by_cases c : p = g.ps
    · left; simp only [apply, c, if_true] at h2; injection h2 with e; exact ⟨c, e.symm⟩
    · right
      by_cases c2 : p ∈ g.Q
      · simp [apply, c, c2] at h2
      · have hd : p ∈ s.dom := by tauto
        rw [ct_old P V hd] at h2
        exact ⟨⟨hd, h2, h3.2⟩, h3.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
    · refine ⟨by simp [apply], by simp [apply], ?_⟩
      simp only [apply, List.mem_cons, not_or]
      refine ⟨fun e => ?_, fun e => V.pos_fresh.1 (I.dom _ e)⟩
      have := V.opens
      rw [← e] at this
      exact V.pos_fresh.1 this.1
    · refine ⟨by simp [apply, h1], by rw [ct_old P V h1]; exact h2, ?_⟩
      simp only [apply, List.mem_cons, not_or]
      exact ⟨h4, h3⟩

/-- The consumed instance is the live state of its lane, or the genesis of an unopened lane. -/
theorem consumed {s : L K} {g : Seg K} (I : Fr s g) (V : VCore P s g) :
    (∃ p, g.inst = .pos p ∧ Live s p g.st) ∨
    (g.inst = .gen g.st.id ∧ Inst.gen g.st.id ∉ s.spent ∧ g.st.cl = ∅ ∧ g.st.bal = 0) := by
  have f := I.fresh
  have o := V.opens
  cases hi : g.inst with
  | pos p => rw [hi] at f o; exact Or.inl ⟨p, rfl, o.1, o.2.1, f⟩
  | gen i => rw [hi] at f o; obtain ⟨a, _, b, c, _⟩ := o; subst a; exact Or.inr ⟨rfl, f, b, c⟩

theorem no_other {s : L K} {g : Seg K} (I : Fr s g) (J : LineageInv P s) (V : VCore P s g)
    {q st} (h : Live s q st) (hne : Inst.pos q ≠ g.inst) : st.id ≠ g.st.id := by
  intro e
  rcases consumed P I V with ⟨p, a, b⟩ | ⟨_, b, _⟩
  · exact hne (by rw [a, J.uniq _ _ _ _ h b e])
  · exact b (e ▸ J.opened _ _ h)

/-- No double claim. -/
theorem claim_fresh {s : L K} {g : Seg K} (I : Fr s g) (J : LineageInv P s) (V : VCore P s g) :
    ∀ p ∈ g.claims, p ∉ s.claimed := by
  intro p hp hc
  obtain ⟨_, i, hb, hg, hl⟩ := J.cl p hc
  have e := bound_unique P hb (V.claims_owned p hp).2
  subst e
  rcases consumed P I V with ⟨q, _, b⟩ | ⟨_, b, _⟩
  · exact (claims_spec _ _ _ V.claims_step).2.1 p hp (hl q _ b rfl)
  · exact b hg

theorem bound_apply {s : L K} {g : Seg K} (V : VCore P s g) {p i} (hp : p ∈ s.dom)
    (h : Bound P s.ct p i) : Bound P (apply s g).ct p i := by
  unfold Bound; rw [ct_old P V hp]; exact h

open Classical in
theorem bal_apply {s : L K} {g : Seg K} (I : Fr s g) (J : LineageInv P s) (V : VCore P s g) :
    (apply s g).pool = (∑ p ∈ (apply s g).dom, val (apply s g) p) + (apply s g).burned := by
  obtain ⟨c1, c2, c3⟩ := V.pos_fresh
  have nd := (claims_spec _ _ _ V.claims_step).1
  have h0 : val (apply s g) g.ps = g.st'.bal := by
    have := ((live_apply P I V g.ps g.st').mpr (Or.inl ⟨rfl, rfl⟩))
    unfold val; rw [this.2.1]; simp [this.2.2]
  have h1 : ∀ p ∈ g.Q, val (apply s g) p = g.outv p := by
    intro p hp
    have a : p ≠ g.ps := fun e => c2 (e ▸ hp)
    have b : p ∉ g.claims := fun m => (c3 p hp) (V.claims_owned p m).1
    have c : p ∉ s.claimed := fun m => (c3 p hp) (J.cl p m).1
    simp [val, apply, a, hp, b, c]
  have h2 : ∀ p ∈ s.dom, val (apply s g) p = val s p
      - (if Inst.pos p = g.inst then (g.st.bal : ℤ) else 0)
      - (if p ∈ g.claims.toFinset then (nval (s.ct p) : ℤ) else 0) := by
    intro p hp
    unfold val
    rw [ct_old P V hp]
    cases hct : s.ct p with
    | st st =>
      by_cases e : Inst.pos p = g.inst
      · have o := V.opens
        have f := I.fresh
        rw [← e] at o f
        have : st = g.st := by have := o.2.1; rw [hct] at this; injection this
        simp [apply, ← e, f, this, nval]
      · simp [apply, e, nval]
    | note k v =>
      have e : Inst.pos p ≠ g.inst := by
        intro e
        have o := V.opens
        rw [← e] at o
        have := o.2.1; rw [hct] at this; cases this
      by_cases m : p ∈ g.claims
      · simp [apply, e, m, claim_fresh P I J V p m, nval]
      · simp [apply, e, m]
  have h3 : ∑ p ∈ s.dom, (if Inst.pos p = g.inst then (g.st.bal : ℤ) else 0) = g.st.bal := by
    rcases consumed P I V with ⟨q, a, b⟩ | ⟨a, _, _, b⟩
    · rw [a]; simp [b.1]
    · simp [b]
  have h4 : ∑ p ∈ s.dom, (if p ∈ g.claims.toFinset then (nval (s.ct p) : ℤ) else 0)
      = (g.claims.map (fun p => (nval (s.ct p) : ℤ))).sum := by
    rw [sum_ite_mem, inter_eq_right.mpr (fun p hp => (V.claims_owned p (List.mem_toFinset.mp hp)).1),
      List.sum_toFinset _ nd]
  have hd : (apply s g).dom = insert g.ps (g.Q ∪ s.dom) := rfl
  have hp : (apply s g).pool = s.pool - g.vBal - g.fee := rfl
  have hb : (apply s g).burned = s.burned + g.burn := rfl
  rw [hd, hp, hb, sum_insert (by simp [c1, c2]), sum_union (disjoint_left.mpr fun p hp => (c3 p hp)),
    h0, sum_congr rfl h1, sum_congr rfl h2, sum_sub_distrib, sum_sub_distrib, h3, h4, J.bal, V.value_eq]
  push_cast
  linarith

theorem lineage_inv {s : L K} (h : Core P s) : LineageInv P s := by
  induction h with
  | init ct => constructor <;> simp [Live]
  | env _ _ J => exact ⟨J.opened, J.uniq, J.ex, J.cl, J.clc, J.cnodup, J.bal⟩
  | @seg s g hs V f J =>
    have I : Fr s g := ⟨f, (core_spent P hs).2⟩
    obtain ⟨k1, k2, k3⟩ := claims_spec _ _ _ V.claims_step
    have hsp : (apply s g).spent = g.inst :: s.spent := rfl
    have hcl : (apply s g).claimed = g.claims ++ s.claimed := rfl
    have hgen : Inst.gen g.st.id ∈ (apply s g).spent := by
      rw [hsp]
      rcases consumed P I V with ⟨p, _, b⟩ | ⟨a, _⟩
      · exact List.mem_cons_of_mem _ (J.opened _ _ b)
      · rw [a]; exact List.mem_cons_self
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, bal_apply P I J V⟩
    · intro p st h
      rcases (live_apply P I V p st).mp h with ⟨_, e⟩ | ⟨a, _⟩
      · rw [e, V.id_keep]; exact hgen
      · exact List.mem_cons_of_mem _ (J.opened _ _ a)
    · intro p st q st' h h' e
      rcases (live_apply P I V p st).mp h with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases (live_apply P I V q st').mp h' with ⟨a', b'⟩ | ⟨a', b'⟩
      · rw [a, a']
      · exact absurd (by rw [← e, b, V.id_keep]) (no_other P I J V a' b')
      · exact absurd (by rw [e, b', V.id_keep]) (no_other P I J V a b)
      · exact J.uniq _ _ _ _ a a' e
    · intro i hi
      by_cases e : i = g.st.id
      · exact ⟨g.ps, g.st', (live_apply P I V _ _).mpr (Or.inl ⟨rfl, rfl⟩), by rw [V.id_keep, e]⟩
      · have : Inst.gen i ∈ s.spent := by
          rcases List.mem_cons.mp (hsp ▸ hi) with m | m
          · have o := V.opens
            rw [← m] at o; exact absurd o.1 e
          · exact m
        obtain ⟨p, st, a, b⟩ := J.ex i this
        refine ⟨p, st, (live_apply P I V _ _).mpr (Or.inr ⟨a, fun m => ?_⟩), b⟩
        have o := V.opens
        rw [← m] at o
        have := o.2.1; rw [a.2.1] at this; injection this with t
        exact e (by rw [← b, t])
    · intro p hp
      rcases List.mem_append.mp (hcl ▸ hp) with m | m
      · obtain ⟨a, b⟩ := V.claims_owned p m
        refine ⟨by simp [apply, a], g.st.id, bound_apply P V a b, hgen, fun q st h e => ?_⟩
        rcases (live_apply P I V q st).mp h with ⟨_, b'⟩ | ⟨a', b'⟩
        · rw [b']; exact (k3 p).mpr (Or.inr m)
        · exact absurd e (no_other P I J V a' b')
      · obtain ⟨a, i, b, c, d⟩ := J.cl p m
        refine ⟨by simp [apply, a], i, bound_apply P V a b, List.mem_cons_of_mem _ c, fun q st h e => ?_⟩
        rcases (live_apply P I V q st).mp h with ⟨_, b'⟩ | ⟨a', _⟩
        · have e' : g.st.id = i := by rw [← e, b', V.id_keep]
          rw [b']
          rcases consumed P I V with ⟨r, _, l⟩ | ⟨_, l, _⟩
          · exact (k3 p).mpr (Or.inl (d r _ l e'))
          · exact absurd (e' ▸ c) l
        · exact d q st a' e
    · intro q st h p hp
      rw [hcl, List.mem_append]
      rcases (live_apply P I V q st).mp h with ⟨_, b'⟩ | ⟨a', _⟩
      · rw [b'] at hp
        rcases (k3 p).mp hp with m | m
        · rcases consumed P I V with ⟨r, _, l⟩ | ⟨_, _, l, _⟩
          · exact Or.inr (J.clc r _ l p m)
          · rw [l] at m; simp at m
        · exact Or.inl m
      · exact Or.inr (J.clc q st a' p hp)
    · rw [hcl, List.nodup_append]
      exact ⟨k1, J.cnodup, fun a ha b hb e => claim_fresh P I J V a ha (e ▸ hb)⟩

theorem val_nonneg (s : L K) (p : ℕ) : 0 ≤ val s p := by
  unfold val; split <;> split_ifs <;> simp

/-- The ledger invariants. -/
def Good (s : L K) : Prop :=
    s.spent.Nodup ∧
    (∀ p st q st', Live s p st → Live s q st' → st.id = st'.id → p = q) ∧
    (∀ i, Inst.gen i ∈ s.spent ↔ ∃ p st, Live s p st ∧ st.id = i) ∧
    s.claimed.Nodup ∧
    (∀ g, VCore P s g → ∀ p ∈ g.claims, ∀ i, Bound P s.ct p i → i = g.st.id) ∧
    (∀ q st, Live s q st → ∀ p, Bound P s.ct p st.id → (p ∈ st.cl ↔ p ∈ s.claimed)) ∧
    s.pool = (∑ p ∈ s.dom, val s p) + s.burned ∧ 0 ≤ s.pool

theorem ledger_core {s : L K} (h : Core P s) : Good P s := by
  have J := lineage_inv P h
  refine ⟨(core_spent P h).1, J.uniq, fun i => ⟨J.ex i, ?_⟩, J.cnodup,
    fun g V p hp i hb => bound_unique P hb (V.claims_owned p hp).2, fun q st l p hb => ⟨J.clc q st l p, fun m => ?_⟩,
    J.bal, J.bal ▸ add_nonneg (sum_nonneg fun p _ => val_nonneg s p) (Int.natCast_nonneg _)⟩
  · rintro ⟨p, st, a, rfl⟩; exact J.opened _ _ a
  · obtain ⟨_, i, b, _, d⟩ := J.cl p m
    exact d q st l (bound_unique P hb b)

#print axioms ledger_core

end LedgerInvariants
