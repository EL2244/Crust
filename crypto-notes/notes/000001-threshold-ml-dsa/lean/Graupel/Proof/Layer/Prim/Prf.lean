import Graupel.Proof.Layer.Box.Spec
import Graupel.Proof.Layer.Prim.Law
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Tool.Hyb
open Classical Function Common
open scoped ENNReal
variable {ι : Type} [Fintype ι] (F : Prf)
abbrev Cells (ι : Type) := Tab fun c : ι × Use => c.2.Ans
abbrev cellLaw (c : ι × Use) : PMF c.2.Ans := c.2.law
def hyb (j : ℕ) (K : ι → Key) (c : ι × Use) (T : Cells ι) : PMF (c.2.Ans × Cells ι) :=
  if rank ι c.1 < j then tab cellLaw c T else .pure (F.use (K c.1) c.2, T)
def hybrid (p : Prog (ι × Use) (fun c => c.2.Ans) Bool) (j : ℕ) : ℝ≥0∞ :=
  avg (unif (ι → Key)) fun K => val (hyb F j K) (fun b _ => indB b) p fun _ => none
theorem rank_inj {a b : ι} (h : rank ι a = rank ι b) : a = b := (Fintype.equivFin ι).injective (Fin.ext h)
def keyed (j : ℕ) (c : ι × Use) (s : (ι → Key) × Cells ι) : PMF (c.2.Ans × (ι → Key) × Cells ι) :=
  (hyb F j s.1 c s.2).map fun r => (r.1, s.1, r.2)
variable (i : ι) (p : Prog (ι × Use) (fun c => c.2.Ans) Bool)
theorem keyed_eq (j : ℕ) (K : ι → Key) (T : Cells ι) :
    val (keyed F j) (fun b _ => indB b) p (K, T) = val (hyb F j K) (fun b _ => indB b) p T := by
  induction p generalizing T with
  | ret a => simp
  | draw p k ih => simp [ih]
  | ask c k ih => simp [keyed, avg_map, ih]
def keyHost (c : ι × Use) (K : ι → Key) : Prog (Use ⊕ ι × Use) (Two Use.Ans fun c => c.2.Ans) (c.2.Ans × (ι → Key)) :=
  (toKey F i).host c K
theorem keyHost_eq (c : ι × Use) (K : ι → Key) : keyHost F i c K = if c.1 = i then .ask (.inl c.2) fun y => .ret (y, K)
    else if rank ι c.1 < rank ι i then .ask (.inr c) fun y => .ret (y, K) else .ret (F.use (K c.1) c.2, K) := rfl
theorem key_real (K : ι → Key) (k : Key) (T : Cells ι) :
    val (both (fun u (s : Unit) => .pure (F.use k u, s)) cellLaw) (fun r _ => indB r.1) (p.serve (keyHost F i) K) ((), T) =
    val (hyb F (rank ι i) (update K i k)) (fun b _ => indB b) p T := by
  refine (val_project (h' := keyed F (rank ι i)) (fun K t => (update K i k, t.2)) (fun c K t G => ?_)
    (fun b _ => indB b) p K ((), T)).trans (keyed_eq ..)
  rw [keyHost_eq]
  by_cases e : c.1 = i
  · simp [keyed, hyb, e, both, avg_map, avg_pure]
  · by_cases l : rank ι c.1 < rank ι i <;> simp [keyed, hyb, e, l, both, avg_map, avg_pure]
def merge (U : Tab Use.Ans) (T : Cells ι) : Cells ι := fun c => if c.1 = i then U c.2 else T c
theorem key_ideal (K : ι → Key) (U : Tab Use.Ans) (T : Cells ι) :
    val (both (tab Use.law) cellLaw) (fun r _ => indB r.1) (p.serve (keyHost F i) K) (U, T) =
    val (hyb F (rank ι i + 1) K) (fun b _ => indB b) p (merge i U T) := by
  refine (val_project (h' := keyed F (rank ι i + 1)) (fun K t => (K, merge i t.1 t.2)) (fun c K t G => ?_)
    (fun b _ => indB b) p K (U, T)).trans (keyed_eq ..)
  rw [keyHost_eq]
  obtain ⟨a, u⟩ := c
  obtain ⟨U, T⟩ := t
  by_cases e : a = i
  · subst e
    have up (v : u.Ans) : merge a (update U u (some v)) T = update (merge a U T) (a, u) (some v) := by
      funext ⟨b, w⟩
      by_cases eb : b = a
      · subst eb
        by_cases ew : w = u
        · subst ew; simp [merge]
        · rw [update_of_ne (by simpa using ew)]; simp [merge, update_of_ne ew]
      · rw [update_of_ne (by simp [eb])]; simp [merge, eb]
    have at' : merge a U T (a, u) = U u := by simp [merge]
    simp only [keyed, hyb, both, avg_map, if_true, val_ask, val_ret, Nat.lt_succ_self, tab, at', cellLaw]
    cases U u <;> simp only [Option.elim, avg_pure, avg_map]
    exact congrArg _ (funext fun v => congrArg (fun M => G (v, K, M)) (by convert up v))
  · by_cases l : rank ι a < rank ι i
    · have up (v : u.Ans) : merge i U (update T (a, u) (some v)) = update (merge i U T) (a, u) (some v) := by
        funext c
        by_cases ec : c = (a, u)
        · subst ec; simp [merge, e]
        · rw [update_of_ne ec]; simp [merge, update_of_ne ec]
      have at' : merge i U T (a, u) = T (a, u) := by simp [merge, e]
      simp only [keyed, hyb, both, avg_map, e, l, l.trans (Nat.lt_succ_self _), if_true, if_false, val_ask, val_ret, tab, at']
      cases T (a, u) <;> simp only [Option.elim, avg_pure, avg_map]
      exact congrArg _ (funext fun v => congrArg (fun M => G (v, K, M)) (by convert up v))
    · have l' : ¬ rank ι a < rank ι i + 1 := fun h => e (rank_inj (by omega))
      simp [keyed, hyb, e, l, l', avg_pure, avg_map]
theorem prf_toKey (B : Caller fun c : ι × Use => c.2.Ans) : prf F ((toKey F i).run B ()) =
    |(hybrid F (B ()) (rank ι i)).toReal - (hybrid F (B ()) (rank ι i + 1)).toReal| := by
  have first (τ : Type) (g : (u : Use) → τ → PMF (u.Ans × τ)) (t : τ) : val g (fun b _ => indB b) ((toKey F i).run B ()) t =
      avg (unif (ι → Key)) fun K => val (both g cellLaw) (fun r _ => indB r.1) ((B ()).serve (keyHost F i) K) (t, fun _ => none) :=
    (val_aside ..).trans <| (val_bind ..).trans <| (val_map ..).trans <| (val_sample ..).trans <| congrArg _ <| funext fun K =>
      (val_bind ..).trans (congrArg (val _ · _ _) (funext₂ fun r t => val_pure ..))
  rw [prf, odds_val, ← avg_ind, lazy_val, val_bind, val_sample, first]
  simp only [val_via, first, key_real, key_ideal]
  rw [avg_update i fun K => val (hyb F (rank ι i) K) (fun b _ => indB b) (B ()) fun _ => none]
  have : merge i (fun _ => none) (fun _ => none) = fun _ => none := by funext c; simp [merge]
  rw [this]; rfl
theorem served {β : Type} (d : Closed β) (p : Prog Unit (fun _ => β) Bool) (ν) (T : Tab Nothing) :
    val (tab ν) (fun b _ => indB b) (p.serve (fun _ (u : Unit) => (·, u) <$> d) () >>= fun r => pure r.1) T =
    val nil (fun b _ => indB b) (p.via fun _ => d) () := by
  have one {γ : Type} (d : Closed γ) (φ : γ → ℝ≥0∞) : val (tab ν) (fun a _ => φ a) d T = val nil (fun a _ => φ a) d () := by
    induction d with
    | ret a => simp
    | draw p k ih => simp [ih]
    | ask e => exact e.elim
  rw [one, val_bind]
  induction p with
  | ret a => simp [Prog.serve, Prog.via]
  | draw p k ih => simp only [Prog.serve, Prog.via, val_draw, ih]
  | ask c k ih => simp only [Prog.serve, Prog.via, val_bind', val_map, ih]

theorem prfs (fixes : Fixes) : Prfs := fun F => by
  refine ⟨fun ι _ B => ?_, fun B => ?_⟩
  · have a : (Hops.prfs ι F true).chance B = (hybrid F (B ()) 0).toReal := by
      rw [Hops.prfs, chance_on fixes, play, val_bind, val_map, val_sample]
      refine congrArg _ (congrArg _ (funext fun K => ?_))
      simp only [val_bind, val_pure]
      exact (val_project (h' := keyed F 0) (fun K _ => (K, fun _ => none)) (fun c K t G => by simp [keyed, hyb, avg_map, avg_pure])
        (fun b _ => indB b) _ K _).trans (keyed_eq ..)
    have b : (Hops.prfs ι F false).chance B = (hybrid F (B ()) (Fintype.card ι)).toReal := by
      rw [Hops.prfs, Hop.box, chance_on fixes, play, val_bind, val_pure, hybrid, ← avg_const (unif (ι → Key)) (val _ _ _ _)]
      refine congrArg _ (congrArg _ (funext fun K => ?_))
      simp only [val_bind, val_pure, decide_true, Bool.and_true]
      exact val_project (h' := hyb F _ K) (fun _ T => T) (fun c _ T G => by
        have l : rank ι c.1 < Fintype.card ι := (Fintype.equivFin ι c.1).2
        simp [hyb, l, val_map, call]) (fun b _ => indB b) _ () _
    rw [a, b, ← Finset.sum_range_sub' fun j => (hybrid F (B ()) j).toReal, Finset.sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [← (Fintype.equivFin ι).sum_comp]
    exact Finset.sum_congr rfl fun i _ => (prf_toKey F i B).symm
  · unfold streams
    rw [streaming, streaming, chance_on fixes, chance_on fixes, odds_val, odds_val, play, play, val_bind, val_bind,
      val_pure, val_pure, ← served _ _ (fun e => e.elim) fun _ => none, ← served _ _ (fun e => e.elim) fun _ => none]
    rfl
end Graupel.Proof.Hops.Tool.Hyb
