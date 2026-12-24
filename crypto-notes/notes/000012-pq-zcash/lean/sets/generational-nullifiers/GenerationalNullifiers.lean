import ChainStateInvariants
/-! Generational nullifiers: no double spend (Theorem 1) and balance (Theorem 2). L.e is the height of the current block. -/
namespace Generational
open LedgerInvariants
variable {K : Type}

structure GP (K : Type) where
  bnd : ℕ → ℕ → Bool          -- bnd j x: a class-j period starts at height x
  nest : ∀ j x, bnd (j+1) x = true → bnd j x = true
  G : ℕ
  nf : K × K × ℕ → K               -- arbitrary functions, no injectivity
  lab : K × K × ℕ → ℕ → ℕ → K
  key : K → K → K

variable (P : Params K) (Γ : GP K)

def per (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => per j h + if Γ.bnd j (h+1) then 1 else 0

theorem per_mono (j : ℕ) {a b : ℕ} (h : a ≤ b) : per Γ j a ≤ per Γ j b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [per]; omega

theorem bnd_le {k j : ℕ} (h : k ≤ j) (x : ℕ) : Γ.bnd j x = true → Γ.bnd k x = true := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun b => ih (Γ.nest _ _ b)

theorem per_nest {k j : ℕ} (hk : k ≤ j) {a b : ℕ} (h : a ≤ b) :
    per Γ j b + per Γ k a ≤ per Γ k b + per Γ j a := by
  induction h with
  | refl => omega
  | @step b _ ih =>
    simp only [per]
    by_cases c : Γ.bnd j (b+1) = true
    · simp only [c, bnd_le Γ hk _ c, if_true]; omega
    · simp only [c]; split_ifs <;> simp_all <;> omega

structure Entry (K : Type) where
  k : ℕ
  h : ℕ                        -- anchor height; stored under (k, P_k(h))
  nf : K
  lab : K

structure Tab (K : Type) where
  j : ℕ
  Pd : ℕ
  st : ℕ
  en : ℕ
  U : Set K

/-- Retained at height t iff t < end_j(P+1) + G. -/
def Retained (t : ℕ) (x : Entry K) : Prop := per Γ x.k (t - Γ.G) ≤ per Γ x.k x.h + 1

/-- a = start_j(P_j(h) - 1), or 0 if P_j(h) = 0. -/
def IsA (j h a : ℕ) : Prop := ∀ x, a ≤ x ↔ per Γ j h ≤ per Γ j x + 1

/-- [st, en) is period Pd of class j. -/
def Span (j Pd st en : ℕ) : Prop := ∀ x, (st ≤ x ∧ x < en) ↔ per Γ j x = Pd

def kk (mk : K) (st : St K) : K × K × ℕ := (mk, st.id, st.ctr)

def entry (g : Seg K) (k h : ℕ) : Entry K :=
  ⟨k, h, Γ.nf (kk g.mk' g.st), Γ.lab (kk g.mk' g.st) k (per Γ k h)⟩

/-- One slot: on iff cur < a. -/
def Slot (Tb : List (Tab K)) (κ : K × K × ℕ) (j a cur cur' : ℕ) : Prop :=
  (a ≤ cur ∧ cur' = cur) ∨
  (cur < a ∧ ∃ r ∈ Tb, r.j = j ∧ r.st ≤ cur ∧ cur < r.en ∧
    Γ.key (Γ.lab κ j r.Pd) (Γ.nf κ) ∉ r.U ∧ cur' = r.en)

structure GValid (s : L K) (E : List (Entry K)) (Tb : List (Tab K)) (g : Seg K) (k h : ℕ)
    (A : ℕ → ℕ) : Prop extends VCore P s g where
  isA : ∀ j ≤ k, IsA Γ j h (A j)
  inTree : match g.inst with | .pos p => P.ht p ≤ h | .gen _ => g.c ≤ h
  class_ok : A k ≤ g.c ∧ g.st.fl ≤ k
  slots : ∀ j, g.st.fl ≤ j → j < k → ∃ c1 c2,
        Slot Γ Tb (kk g.mk' g.st) j (A j) g.c c1 ∧ Slot Γ Tb (kk g.mk' g.st) j (A j) c1 c2
  anc : s.e ≤ h + Γ.G ∧ h < s.e
  win : ∀ x ∈ E, Retained Γ s.e x → A k ≤ x.h → x.nf ≠ Γ.nf (kk g.mk' g.st)

inductive GReach : L K → List (Entry K) → List (Tab K) → Prop
  | init (ct) : GReach ⟨0, ∅, ct, 0, [], [], 0⟩ [] []
  | tick {s E Tb} : GReach s E Tb → GReach { s with e := s.e + 1 } E Tb
  /-- built from retained entries only, at a height in [end_j(P)+G, end_j(P+1)+G) -/
  | table {s E Tb} (j Pd st en) : GReach s E Tb → per Γ j (s.e - Γ.G) = Pd + 1 → Span Γ j Pd st en →
      GReach s E (⟨j, Pd, st, en,
        {u | ∃ x ∈ E, Retained Γ s.e x ∧ x.k = j ∧ per Γ j x.h = Pd ∧ u = Γ.key x.lab x.nf}⟩ :: Tb)
  | seg {s E Tb} (g k h A) : GReach s E Tb → GValid P Γ s E Tb g k h A →
      GReach (apply s g) (entry Γ g k h :: E) Tb

structure Inv (s : L K) (E : List (Entry K)) (Tb : List (Tab K)) : Prop where
  tab : ∀ r ∈ Tb, r.Pd < per Γ r.j (s.e - Γ.G) ∧ Span Γ r.j r.Pd r.st r.en ∧
        ∀ x ∈ E, x.k = r.j → per Γ r.j x.h = r.Pd → Γ.key x.lab x.nf ∈ r.U
  sp : ∀ i ∈ s.spent, ∃ st c a mk j h, Opens P s i st c ∧ (P.made (.nxt a mk) ∧ st.nxt = P.hnxt a mk) ∧
        st.fl ≤ j ∧ c ≤ h ∧ per Γ j h ≤ per Γ j c + 1 ∧
        (⟨j, h, Γ.nf (kk mk st), Γ.lab (kk mk st) j (per Γ j h)⟩ : Entry K) ∈ E

theorem span_end {j Pd st en c : ℕ} (S : Span Γ j Pd st en) (a : st ≤ c) (b : c < en) :
    per Γ j en = Pd + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, en = m + 1 := ⟨en - 1, by omega⟩
  have h1 := (S m).mp ⟨by omega, by omega⟩
  have h2 : per Γ j (m+1) ≠ Pd := fun e => by have := ((S (m+1)).mpr e).2; omega
  simp only [per] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- The birth is at most the anchor height. -/
theorem GValid.ch {s E Tb} {g : Seg K} {k h A} (V : GValid P Γ s E Tb g k h A) : g.c ≤ h := by
  have a := V.inTree
  have o := V.opens
  cases hi : g.inst with
  | pos p => rw [hi] at a o; exact o.2.2 ▸ (P.ep_le _).trans a
  | gen _ => rw [hi] at a; exact a

/-- Freshness, with floor, cur-slots and restricted lookup. -/
theorem fresh {s E Tb} {g : Seg K} {k h A} (I : Inv P Γ s E Tb) (V : GValid P Γ s E Tb g k h A) :
    g.inst ∉ s.spent := by
  intro hs
  obtain ⟨st, c, a, mk, j, h1, ho, hn, hf, hc, hP, hm⟩ := I.sp _ hs
  obtain ⟨e0, e1, e4, e5, e2⟩ := opens_unique P ho V.opens
  subst e2
  have e3 : mk = g.mk' := (nxt_inj P hn.1 V.nxt_eq.1 (by rw [← hn.2, e0, V.nxt_eq.2])).2
  rw [show kk mk st = kk g.mk' g.st by simp only [kk, e1, e3, e4]] at hm
  rw [e5] at hf
  have m1 := per_mono Γ j hc
  by_cases c1 : per Γ j h1 + 2 ≤ per Γ j h
  · have hj : j < k := by
      by_contra c2
      have := per_nest Γ (not_lt.mp c2) (V.ch P Γ)
      have := (V.isA k le_rfl g.c).mp V.class_ok.1
      omega
    have hA := V.isA j hj.le
    obtain ⟨d1, d2, s1, s2⟩ := V.slots j hf hj
    rcases s1 with ⟨o, _⟩ | ⟨_, r, hr, rj, r1, r2, hq, rfl⟩
    · have := (hA _).mp o; omega
    obtain ⟨_, sp, al⟩ := I.tab r hr
    rw [rj] at sp al
    have p1 := (sp _).mp ⟨r1, r2⟩
    by_cases c3 : per Γ j h1 = r.Pd
    · exact hq (c3 ▸ al _ hm rfl c3)
    have p2 := span_end Γ sp r1 r2
    rcases s2 with ⟨o, _⟩ | ⟨_, r', hr', rj', r1', r2', hq', _⟩
    · have := (hA _).mp o; omega
    obtain ⟨_, sp', al'⟩ := I.tab r' hr'
    rw [rj'] at sp' al'
    have p3 := (sp' _).mp ⟨r1', r2'⟩
    have c4 : per Γ j h1 = r'.Pd := by omega
    exact hq' (c4 ▸ al' _ hm rfl c4)
  · refine V.win _ hm ?_ (le_trans V.class_ok.1 hc) rfl
    have := per_mono Γ j (show s.e - Γ.G ≤ h by have := V.anc.1; omega)
    simp only [Retained]; omega

theorem inv {s E Tb} (h : GReach P Γ s E Tb) : Inv P Γ s E Tb := by
  induction h with
  | init ct => constructor <;> simp
  | @tick s E Tb _ I =>
    refine ⟨fun r hr => ⟨lt_of_lt_of_le (I.tab r hr).1 (per_mono Γ _ (by simp only []; omega)), (I.tab r hr).2⟩, ?_⟩
    exact I.sp
  | @table s E Tb j Pd st en _ hb hs I =>
    refine ⟨fun r hr => ?_, I.sp⟩
    rcases List.mem_cons.mp hr with e | e
    · subst e
      refine ⟨by simp only []; omega, hs, fun x hx a b => ⟨x, hx, ?_, a, b, rfl⟩⟩
      simp only [] at a b
      simp only [Retained, a, b]; omega
    · exact I.tab r e
  | @seg s E Tb g k h A _ V I =>
    refine ⟨fun r hr => ⟨(I.tab r hr).1, (I.tab r hr).2.1, fun x hx a b => ?_⟩, fun i hi => ?_⟩
    · rcases List.mem_cons.mp hx with e | e
      · subst e
        simp only [entry] at a b
        have := (I.tab r hr).1
        have := per_mono Γ r.j (show s.e - Γ.G ≤ h by have := V.anc.1; omega)
        omega
      · exact (I.tab r hr).2.2 x e a b
    · rcases List.mem_cons.mp hi with e | e
      · subst e
        exact ⟨g.st, g.c, g.pk, g.mk', k, h, opens_apply P V.toVCore V.opens, V.nxt_eq, V.class_ok.2, V.ch P Γ,
          (V.isA k le_rfl g.c).mp V.class_ok.1, List.mem_cons_self⟩
      · obtain ⟨st, c, a, mk, j, Pd, ho, hn, h1, h2, h3, hm⟩ := I.sp i e
        exact ⟨st, c, a, mk, j, Pd, opens_apply P V.toVCore ho, hn, h1, h2, h3, List.mem_cons_of_mem _ hm⟩

theorem greach_core {s E Tb} (h : GReach P Γ s E Tb) : Core P s := by
  induction h with
  | init ct => exact .init ct
  | tick _ I => exact .env _ I
  | table _ _ _ _ _ _ _ I => exact I
  | seg g _ _ _ hs V I => exact .seg g I V.toVCore (fresh P Γ (inv P Γ hs) V)

/-- Theorem 1: no instance is consumed twice. -/
theorem no_double_spend {s E Tb} (h : GReach P Γ s E Tb) : s.spent.Nodup := (core_spent P (greach_core P Γ h)).1

/-- Theorem 2. -/
theorem ledger_gn {s E Tb} (h : GReach P Γ s E Tb) : Good P s := ledger_core P (greach_core P Γ h)

/-- Per-lane count. n spends (c i, h i) of one lane, each created before the class-j horizon of its anchor (j = k-1),
each created no earlier (in class-j periods) than the previous one's anchor, anchors in [lo, hi]:
n <= (number of class-j boundaries in (lo, hi]) / 2 + 1. -/
theorem lane_forced_count (j n lo hi : ℕ) (c h : ℕ → ℕ)
    (fail : ∀ i < n, per Γ j (c i) + 1 < per Γ j (h i))
    (next : ∀ i, i + 1 < n → per Γ j (h i) ≤ per Γ j (c (i+1)))
    (span : ∀ i < n, lo ≤ h i ∧ h i ≤ hi) : n ≤ (per Γ j hi - per Γ j lo) / 2 + 1 := by
  have key : ∀ i < n, per Γ j lo + 2 * i ≤ per Γ j (h i) := by
    intro i
    induction i with
    | zero => exact fun hi => per_mono Γ j (span 0 hi).1
    | succ i ih =>
      intro hi
      have := ih (by omega); have := next i hi; have := fail _ hi; omega
  cases n with
  | zero => omega
  | succ n =>
    have := key n (by omega); have := per_mono Γ j (span n (by omega)).2; omega

/-- The regular schedule: classes below J have a boundary every 16^j H0 blocks. -/
def regular (J H0 G : ℕ) (nf : K × K × ℕ → K) (lab : K × K × ℕ → ℕ → ℕ → K) (key : K → K → K) : GP K where
  bnd j x := decide (j < J ∧ 16 ^ j * H0 ∣ x)
  nest j x h := by
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨by omega, (Nat.mul_dvd_mul_right (pow_dvd_pow 16 (Nat.le_succ j)) H0).trans h.2⟩
  G := G
  nf := nf
  lab := lab
  key := key
theorem per_regular {J H0 G nf lab key} (j : ℕ) : ∀ x, per (regular (K := K) J H0 G nf lab key) j x = if j < J then x / (16 ^ j * H0) else 0
  | 0 => by simp [per]
  | x+1 => by
    rw [per, per_regular j x, Nat.succ_div]
    by_cases h : j < J <;> simp [regular, h]

#print axioms no_double_spend
#print axioms ledger_gn
#print axioms lane_forced_count
end Generational
