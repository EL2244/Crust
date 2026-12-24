import Common.Tools.OracleTable
import Common.Tools.Prog
import Fips204.Statement.Derived
/-! # One oracle with long answers is two oracles

The ideal world answers a point with 256 bytes from one oracle and 768 bytes from another. These are the two parts of one
uniform answer of 1,024 bytes. -/
noncomputable section
namespace Fips204.Derived
open Common Function Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {α : Type}

def head (o : Long) : Out := fun i => o (Fin.castLE (by decide) i)
def tail (o : Long) : Tail := fun i => o (Fin.natAdd 256 i)
theorem append_head_tail (o : Long) : (Fin.append (head o) (tail o) : Long) = o := Fin.append_castAdd_natAdd (m := 256) (n := 768)
theorem head_append (o : Out) (t : Tail) : head (Fin.append o t : Long) = o := funext fun i => Fin.append_left o t i
theorem tail_append (o : Out) (t : Tail) : tail (Fin.append o t : Long) = t := funext fun i => Fin.append_right o t i
theorem mean_long (g : Out → Tail → ℝ≥0∞) :
    mean (unif Long) (fun o => g (head o) (tail o)) = mean (unif Out) fun o => mean (unif Tail) fun t => g o t := by
  rw [← mean_unif_congr (Fin.appendEquiv 256 768), mean_unif_prod]
  refine congrArg _ (funext fun o => congrArg _ (funext fun t => ?_))
  show g (head (Fin.append o t : Long)) (tail (Fin.append o t : Long)) = _
  rw [head_append, tail_append]

/-- The answers of the ideal world's two oracles. -/
abbrev Parts : Bytes ⊕ Bytes → Type := Two (fun _ => Out) fun _ => Tail
/-- The single oracle, and its tables. -/
abbrev longs : (_ : Bytes) → PMF Long := fun _ => unif Long
abbrev Table := Tab fun _ : Bytes => Long
/-- A call of either oracle reads its part of the long answer. -/
def split : (x : Bytes ⊕ Bytes) → Prog Bytes (fun _ => Long) (Parts x)
  | .inl y => head <$> call y
  | .inr y => tail <$> call y
def splitTab (T : Table) : Tab Parts
  | .inl y => (T y).map head
  | .inr y => (T y).map tail
/-- A table with one more value. -/
abbrev upd {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
section
variable {Z : Type} {V : Z → Type} (T : Tab V)
theorem upd_self (z : Z) (v : V z) : upd T z v z = some v := update_self ..
theorem upd_ne {x z : Z} (h : x ≠ z) (v : V z) : upd T z v x = T x := update_of_ne h ..
theorem upd_comm {x z : Z} (h : x ≠ z) (u : V x) (v : V z) : upd (upd T x u) z v = upd (upd T z v) x u := update_comm h ..
end
theorem splitTab_update (T : Table) (y : Bytes) (o : Long) : splitTab (upd T y o) =
    upd (upd (splitTab T) (.inl y) (head o)) (.inr y) (tail o) := by
  funext x
  rcases x with z | z <;> by_cases h : z = y
  · subst h; rw [upd_ne _ (by simp), upd_self, splitTab, upd_self]; rfl
  · rw [upd_ne _ (by simp), upd_ne _ (by simpa using h), splitTab, splitTab, upd_ne _ h]
  · subst h; rw [upd_self, splitTab, upd_self]; rfl
  · rw [upd_ne _ (by simpa using h), upd_ne _ (by simp), splitTab, splitTab, upd_ne _ h]

variable {ν : (x : Bytes ⊕ Bytes) → PMF (Parts x)} (h1 : ∀ y, ν (.inl y) = unif Out) (h2 : ∀ y, ν (.inr y) = unif Tail)
include h1 h2 in
theorem mean_split (p : Prog (Bytes ⊕ Bytes) Parts α) (φ : α → ℝ≥0∞) (T : Table) :
    mean (lawWith (ro longs) (p.via split) T) (fun r => φ r.1) = mean (lawWith (ro ν) p (splitTab T)) fun r => φ r.1 := by
  induction p using Prog.induction_do generalizing T with
  | hp a => simp only [via_pure, mean_lawWith_pure]
  | hs β l k ih => simp only [via_bind, via_sample, mean_lawWith_sample_seq, ih]
  | hc x k ih =>
    rw [via_bind, via_call, mean_lawWith_call_seq]
    rcases x with y | y
    · rw [split, bind_map_left, mean_lawWith_call_seq]
      rcases e : T y with _ | o
      · rw [ro_none _ e, ro_none ν (by simp [splitTab, e]), mean_map, mean_map, h1]
        simp only [ih, splitTab_update]
        rw [mean_long fun o t => mean (lawWith (ro ν) (k o) (upd (upd (splitTab T) (.inl y) o) (.inr y) t)) fun r => φ r.1]
        refine mean_congr _ fun o _ => ?_
        have := ro_early ν (.inr y) (k o) (upd (splitTab T) (.inl y) o) (by rw [upd_ne _ (by simp)]; simp [splitTab, e])
          (φ := fun r => φ r.1) fun _ _ _ => rfl
        rw [h2] at this
        exact this.symm
      · rw [ro_some _ e, ro_some ν (v := head o) (by simp [splitTab, e]), mean_pure, mean_pure, ih]
    · rw [split, bind_map_left, mean_lawWith_call_seq]
      rcases e : T y with _ | o
      · rw [ro_none _ e, ro_none ν (by simp [splitTab, e]), mean_map, mean_map, h2]
        simp only [ih, splitTab_update]
        rw [mean_long fun o t => mean (lawWith (ro ν) (k t) (upd (upd (splitTab T) (.inl y) o) (.inr y) t)) fun r => φ r.1,
          mean_comm]
        refine mean_congr _ fun t _ => ?_
        have := ro_early ν (.inl y) (k t) (upd (splitTab T) (.inr y) t) (by rw [upd_ne _ (by simp)]; simp [splitTab, e])
          (φ := fun r => φ r.1) fun _ _ _ => rfl
        rw [h1] at this
        refine Eq.trans ?_ this.symm
        refine mean_congr _ fun o _ => ?_
        rw [upd_comm _ (by simp)]
      · rw [ro_some _ e, ro_some ν (v := tail o) (by simp [splitTab, e]), mean_pure, mean_pure, ih]
include h1 h2 in
/-- The chance of an event in the ideal world's environment, read on one oracle with long answers. -/
theorem pr_split (p : Prog (Bytes ⊕ Bytes) Parts Prop) : (Env.random ν).Pr p =
    (mean (lawWith (ro longs) (p.via split) fun _ => none) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean, mean_split h1 h2 p ind, show splitTab (fun _ => none) = fun _ => none from funext fun x => by cases x <;> rfl]
  exact congrArg _ (mean_pure _ _)
end Fips204.Derived
