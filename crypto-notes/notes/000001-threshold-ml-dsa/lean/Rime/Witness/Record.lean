import Rime.Proof.Core.Wit.Base
import Rime.Witness.RecordStatement
open Common.Hop
noncomputable section
namespace Rime.Recorded
open Classical Common
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_map_iff path_of_lazy)
open scoped ENNReal
section
variable {Z α : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem path_noted {p : Prog Z V α} {o} (c : Path g (noted p) o) : ∀ x ∈ o.2, g x.1 = x.2 := by
  induction p generalizing o with
  | ret a => cases c; nofun
  | draw q k ih => obtain ⟨b, -, c⟩ := c; exact ih b c
  | ask z k ih =>
    obtain ⟨u, c', rfl⟩ := path_map_iff.1 (show Path g (_ <$> noted (k (g z))) o from c)
    exact List.forall_mem_cons.2 ⟨rfl, ih _ c'⟩
/-- A run is also a run at each table that agrees with its record. -/
theorem path_agree {p : Prog Z V α} {o} (c : Path g (noted p) o) {g' : (z : Z) → V z} (h : ∀ x ∈ o.2, g' x.1 = x.2) : Path g' p o.1 := by
  induction p generalizing o with
  | ret a => cases c; rfl
  | draw q k ih => obtain ⟨b, hb, c⟩ := c; exact ⟨b, hb, ih b c h⟩
  | ask z k ih =>
    obtain ⟨u, c', rfl⟩ := path_map_iff.1 (show Path g (_ <$> noted (k (g z))) o from c)
    obtain ⟨e, h⟩ := List.forall_mem_cons.1 h
    have e : g' z = g z := e
    show Path g' (k (g' z)) u.1
    rw [e]; exact ih _ c' h
theorem fst_noted (p : Prog Z V α) : Prod.fst <$> noted p = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun v => (Functor.map_map (fun o => (o.1, ⟨z, v⟩ :: o.2)) Prod.fst (noted (k v))).trans (ih v))
/-- If each run wins or meets E, the chance of a win is at least 1 less the chance of E. -/
theorem win_or (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (win : α → Bool) (E : α × Record Z V → Prop) [DecidablePred E]
    (h : ∀ g o, Path g (noted p) o → win o.1 = true ∨ E o) :
    1 - (lazy ν ((fun o => decide (E o)) <$> noted p) (fun _ => none) true).toReal ≤ (lazy ν (win <$> p) (fun _ => none) true).toReal := by
  have e : win <$> p = (fun o => win o.1) <$> noted p := by
    conv_lhs => rw [← fst_noted p]
    exact Functor.map_map ..
  have plus (q : PMF (α × Record Z V)) (F F' : α × Record Z V → ℝ≥0∞) : avg q (fun a => F a + F' a) = avg q F + avg q F' := by
    unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
  rw [e, lazy_map, lazy_map, sub_le_iff_le_add, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  rw [map_true, map_true, ← plus, ← avg_const (lazy ν (noted p) fun _ => none) 1]
  refine avg_le_avg fun o m => ?_
  obtain ⟨g, -, c⟩ := path_of_lazy m
  rcases h g o c with w | w
  · exact le_add_right (by rw [w]; rfl)
  · exact le_add_left (by rw [decide_eq_true w]; rfl)
end
variable {G : Setting} {T : Signer G}
/-- The table with 0 at the inputs that give digests to sign, coins and seeds of the KEM. -/
def blank (g : (z : Ora T) → z.Ans) : (z : Ora T) → z.Ans
  | .h (.round ..) | .h (.certify ..) | .h (.draw _ _ .kem) => (0 : Dig)
  | .h (.draw _ _ .sig) | .h (.draw _ _ (.m ..)) => (0 : Key)
  | z => g z
/-- The table g on the calls of the record, and blank off them. -/
def filled (g : (z : Ora T) → z.Ans) (l : Record (Ora T) Ora.Ans) (z : Ora T) : z.Ans := if ⟨z, g z⟩ ∈ l then g z else blank g z
variable {g : (z : Ora T) → z.Ans} {l : Record (Ora T) Ora.Ans}
theorem filled_matrix (r) : filled g l (.a r) = g (.a r) := ite_self _
theorem filled_identity (s) : filled g l (.h (.identity s)) = g (.h (.identity s)) := ite_self _
theorem filled_cases (z : Ora T) : filled g l z = blank g z ∨ ⟨z, filled g l z⟩ ∈ l := by
  unfold filled; split
  exacts [.inr ‹_›, .inl rfl]
theorem works_filled (w : WorksAt l) : WorksOn (T := T) fun z v => filled g l z = v := by
  have d {m} (h : Digest (T := T) (fun z v => filled g l z = v) m) : Digest (T := T) (fun z v => ⟨z, v⟩ ∈ l) m := by
    rcases h with h | ⟨V, k, j, e, rfl⟩ | ⟨gid, j, b, rfl⟩
    · exact .inl h
    · exact (filled_cases _).imp id fun h => .inl ⟨_, _, _, _, h⟩
    · exact (filled_cases _).imp id fun h => .inr ⟨_, _, _, h⟩
  have c {r} (h : Coins (T := T) (fun z v => filled g l z = v) r) : Coins (T := T) (fun z v => ⟨z, v⟩ ∈ l) r := by
    rcases h with h | ⟨σ, V, rfl⟩ | ⟨σ, V, j, ek, rfl⟩
    · exact .inl h
    · exact (filled_cases _).imp id fun h => .inl ⟨_, _, h⟩
    · exact (filled_cases _).imp id fun h => .inr ⟨_, _, _, _, h⟩
  have s {r} (h : KemSeed (T := T) (fun z v => filled g l z = v) r) : KemSeed (T := T) (fun z v => ⟨z, v⟩ ∈ l) r := by
    rcases h with h | ⟨σ, V, rfl⟩
    · exact .inl h
    · exact (filled_cases _).imp id fun h => ⟨_, _, h⟩
  exact ⟨fun y x m r hx hm hr => w.signs y x m r hx (d hm) (c hr), fun x r hx hr => w.opens x r (s hx) (c hr)⟩
/-- A run is also a run at the filled table of its record. -/
theorem path_filled {α : Type} {p : X T α} {o} (c : Path g (noted p) o) : Path (filled g o.2) p o.1 :=
  path_agree c fun x hx => by
    have e := path_noted c x hx
    rw [filled, if_pos (by rw [e]; exact hx), e]
end Rime.Recorded
