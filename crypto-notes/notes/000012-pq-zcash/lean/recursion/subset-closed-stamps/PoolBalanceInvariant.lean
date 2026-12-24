import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic
/-! Balance invariant (deterministic core). -/
namespace PoolBalance
open Finset
variable {A : Type} [DecidableEq A]

abbrev Vec (A : Type) := A → ℤ
def amt (a : A) (v : ℕ) : Vec A := Pi.single a (v : ℤ)

structure Part (A : Type) where
  ins : List (Option ℕ)          -- some pos = real slot, none = dummy slot (value 0)
  chgPos : ℕ                     -- output slot 0
  chgVal : ℕ
  fee : ℕ
  outs : List (ℕ × A × ℕ)        -- other outputs: position, asset, value
  pub : Vec A
  port : Vec A                   -- signed sum of port vectors

structure Tx (A : Type) where
  parts : List (Part A)
  mints : List (ℕ × ℕ)           -- public mints and tolls: position, amount

structure State (A : Type) where
  created : Finset ℕ
  spent : Finset ℕ
  pool : Vec A

variable (nativeAsset : A) (val : ℕ → Vec A)  -- val = effective value of the note at a position

def slotVal : Option ℕ → Vec A
  | some p => val p
  | none => 0

def Part.net (P : Part A) : Vec A :=
  (P.ins.map (slotVal val)).sum - (amt nativeAsset P.chgVal + (P.outs.map fun o => amt o.2.1 o.2.2).sum)
    + P.port - P.pub
def Part.real (P : Part A) : List ℕ := P.ins.filterMap id
def Part.new (P : Part A) : List ℕ := P.chgPos :: P.outs.map (·.1)
def Tx.real (t : Tx A) : List ℕ := t.parts.flatMap Part.real
def Tx.new (t : Tx A) : List ℕ := t.parts.flatMap Part.new ++ t.mints.map (·.1)

structure Valid (s : State A) (t : Tx A) : Prop where
  incl : ∀ p ∈ t.real, p ∈ s.created                    -- every real input was created
  unspent : ∀ p ∈ t.real, p ∉ s.spent                   -- no real input is spent
  distinct : t.real.Nodup                               -- no real input repeats inside the transaction
  fresh : ∀ p ∈ t.new, p ∉ s.created                    -- positions never repeat
  freshNodup : t.new.Nodup
  feeCap : ∀ P ∈ t.parts, P.fee ≤ P.chgVal              -- ladder
  chg : ∀ P ∈ t.parts, val P.chgPos = amt nativeAsset P.chgVal - amt nativeAsset P.fee
  out : ∀ P ∈ t.parts, ∀ o ∈ P.outs, val o.1 = amt o.2.1 o.2.2
  mint : ∀ m ∈ t.mints, val m.1 = amt nativeAsset m.2
  zeroSum : (t.parts.map (Part.net nativeAsset val)).sum = 0    -- the net values of the parts sum to zero
  ports : (t.parts.map (·.port)).sum = 0                -- port vectors sum to zero

/-- applying a transaction to a state -/
def apply (s : State A) (t : Tx A) : State A where
  created := s.created ∪ t.new.toFinset
  spent := s.spent ∪ t.real.toFinset
  pool := s.pool - (t.parts.map fun P => P.pub + amt nativeAsset P.fee).sum
            + (t.mints.map fun m => amt nativeAsset m.2).sum

structure Inv (s : State A) : Prop where
  sub : s.spent ⊆ s.created
  nonneg : ∀ p ∈ s.created, 0 ≤ val p
  bal : s.pool = ∑ p ∈ s.created \ s.spent, val p

theorem amt_mono (a : A) {u v : ℕ} (h : u ≤ v) : amt a u ≤ amt a v := by
  intro b; simp only [amt, Pi.single_apply]; split <;> simp [h]

theorem amt_nonneg (a : A) (v : ℕ) : 0 ≤ amt a v := by
  intro b; simp only [amt, Pi.single_apply]; split <;> simp

omit [DecidableEq A] in
theorem slots (l : List (Option ℕ)) :
    ((l.filterMap id).map val).sum = (l.map (slotVal val)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all [slotVal]

theorem parts_eq (l : List (Part A))
    (h1 : ∀ P ∈ l, val P.chgPos = amt nativeAsset P.chgVal - amt nativeAsset P.fee)
    (h2 : ∀ P ∈ l, ∀ o ∈ P.outs, val o.1 = amt o.2.1 o.2.2) :
    ((l.flatMap Part.real).map val).sum - ((l.flatMap Part.new).map val).sum
      = (l.map (Part.net nativeAsset val)).sum - (l.map (·.port)).sum
        + (l.map fun P => P.pub + amt nativeAsset P.fee).sum := by
  induction l with
  | nil => simp
  | cons P l ih =>
    have ih := ih (fun Q h => h1 Q (List.mem_cons_of_mem _ h))
      (fun Q h => h2 Q (List.mem_cons_of_mem _ h))
    have e1 : (P.real.map val).sum = (P.ins.map (slotVal val)).sum := slots val _
    have e2 : (P.new.map val).sum = amt nativeAsset P.chgVal - amt nativeAsset P.fee
        + (P.outs.map fun o => amt o.2.1 o.2.2).sum := by
      simp only [Part.new, List.map_cons, List.sum_cons, List.map_map, h1 P (by simp)]
      congr 2
      exact List.map_congr_left fun o ho => h2 P (by simp) o ho
    have e3 : P.net nativeAsset val = (P.ins.map (slotVal val)).sum
      - (amt nativeAsset P.chgVal + (P.outs.map fun o => amt o.2.1 o.2.2).sum) + P.port - P.pub := rfl
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    linear_combination ih + e1 - e2 - e3

theorem step {s : State A} {t : Tx A} (i : Inv val s) (v : Valid nativeAsset val s t) :
    Inv val (apply nativeAsset s t) := by
  have sub : (apply nativeAsset s t).spent ⊆ (apply nativeAsset s t).created := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · exact mem_union_left _ (i.sub h)
    · exact mem_union_left _ (v.incl p (List.mem_toFinset.1 h))
  refine ⟨sub, ?_, ?_⟩
  · intro p hp
    rcases mem_union.1 hp with h | h
    · exact i.nonneg p h
    · simp only [Tx.new, Part.new, List.mem_toFinset, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_cons] at h
      rcases h with ⟨P, hP, rfl | ⟨o, ho, rfl⟩⟩ | ⟨m, hm, rfl⟩
      · rw [v.chg P hP]; exact sub_nonneg.2 (amt_mono _ (v.feeCap P hP))
      · rw [v.out P hP o ho]; exact amt_nonneg _ _
      · rw [v.mint m hm]; exact amt_nonneg _ _
  · rw [sum_sdiff_eq_sub sub]
    have b := i.bal
    rw [sum_sdiff_eq_sub i.sub] at b
    have d1 : Disjoint s.created t.new.toFinset :=
      disjoint_right.2 fun p h => v.fresh p (List.mem_toFinset.1 h)
    have d2 : Disjoint s.spent t.real.toFinset :=
      disjoint_right.2 fun p h => v.unspent p (List.mem_toFinset.1 h)
    have e := parts_eq nativeAsset val t.parts v.chg v.out
    have m : ((t.mints.map (·.1)).map val).sum = (t.mints.map fun m => amt nativeAsset m.2).sum := by
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun m h => v.mint m h
    simp only [apply]
    rw [sum_union d1, sum_union d2, List.sum_toFinset _ v.freshNodup,
      List.sum_toFinset _ v.distinct]
    simp only [Tx.new, Tx.real, List.map_append, List.sum_append]
    linear_combination b + e - m + v.zeroSum - v.ports

inductive Reach : State A → Prop
  | init : Reach ⟨∅, ∅, 0⟩
  | step {s t} : Reach s → Valid nativeAsset val s t → Reach (apply nativeAsset s t)

theorem invariant {s : State A} (h : Reach nativeAsset val s) : Inv val s := by
  induction h with
  | init => exact ⟨by simp, by simp, by simp⟩
  | step _ v ih => exact step nativeAsset val ih v

/-- Solvency: per asset, the public pool balance covers any set of unspent notes. -/
theorem solvency {s : State A} (h : Reach nativeAsset val s) (U : Finset ℕ)
    (hU : U ⊆ s.created \ s.spent) : ∑ p ∈ U, val p ≤ s.pool := by
  have i := invariant nativeAsset val h
  rw [i.bal]
  exact sum_le_sum_of_subset_of_nonneg hU fun p hp _ => i.nonneg p (mem_sdiff.1 hp).1

/-- If the minted amounts are at most the fees, the unspent value grows by no more than what enters in public. -/
theorem no_inflation {s : State A} {t : Tx A} (h : Reach nativeAsset val s) (v : Valid nativeAsset val s t)
    (paid : (t.mints.map fun m => amt nativeAsset m.2).sum ≤ (t.parts.map fun P => amt nativeAsset P.fee).sum) :
    ∑ p ∈ (apply nativeAsset s t).created \ (apply nativeAsset s t).spent, val p ≤
      ∑ p ∈ s.created \ s.spent, val p - (t.parts.map (·.pub)).sum := by
  rw [← (invariant nativeAsset val (h.step v)).bal, ← (invariant nativeAsset val h).bal]
  simp only [apply, List.sum_map_add]
  intro a
  have := paid a
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

#print axioms no_inflation
#print axioms invariant
#print axioms solvency
end PoolBalance
