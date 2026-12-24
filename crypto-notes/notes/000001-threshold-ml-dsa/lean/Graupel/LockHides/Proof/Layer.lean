import Graupel.LockHides.Proof.Box
import Graupel.LockHides.Proof.Serve
import Common.OracleGames.Proof.ReprogramWhole
/-! # The layer into the game of reprogramming -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
open Common.Reprogram (unif_equiv unif_prod unif_update)
variable {Q Z ι X Y α β σ τ E E' : Type} {R : Q → Type} {V : Z → Type} {S : Setting}
theorem write_map [i : DecidableEq X] (y : ι → X) (o : ι → Y) (L : List ι) (T : X → Option Y) :
    Redraw.write T (L.map y) (fun k => o (L[k.val]'(by simpa using k.2))) =
      L.foldl (fun T j => update T (y j) (some (o j))) T := by
  obtain rfl : i = Classical.decEq X := Subsingleton.elim _ _
  induction L generalizing T with
  | nil => rfl
  | cons a L ih => exact ih _
theorem unif_write (T : Written S) (k : Fin 16 → Label S) (F : Written S → α) :
    (unif (Fin ((List.finRange 16).map k).length → Family)).map (fun y => F (Redraw.write T ((List.finRange 16).map k) y)) =
      (unif (Fin 16 → Family)).map fun o => F (T.put k o) := by
  have h : ((List.finRange 16).map k).length = 16 := by simp
  refine (unif_equiv ((finCongr h.symm).arrowCongr (Equiv.refl Family)) _).symm.trans (congrArg _ (funext fun o => ?_))
  refine congrArg (fun T => PMF.pure (F T)) (Eq.trans (congrArg _ (funext fun j => ?_)) (write_map k o _ T))
  exact congrArg o (Fin.ext (by simp))
theorem last_write [DecidableEq X] [DecidableEq ι] (k : ι → X) (T : X → Option Y) {L : List ι} (nd : L.Nodup) {j : ι} (hj : j ∈ L) :
    ∃ i ∈ L, ∀ o v, L.foldl (fun T j => update T (k j) (some (update o i v j))) T =
      update (L.foldl (fun T j => update T (k j) (some (o j))) T) (k j) (some v) := by
  induction L using List.reverseRecOn with
  | nil => cases hj
  | append_singleton L a ih =>
    have fresh : a ∉ L := fun h => (List.nodup_append.1 nd).2.2 a h a (by simp) rfl
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases e : k a = k j
    · refine ⟨a, by simp, fun o v => ?_⟩
      rw [update_self, e, update_idem, List.foldl_ext _ (fun T j => update T (k j) (some (o j))) _ fun T i hi => by
        rw [update_of_ne fun z : i = a => fresh (z ▸ hi)]]
    · obtain ⟨i, hi, h⟩ := ih (List.nodup_append.1 nd).1 ((List.mem_append.1 hj).resolve_right fun m => e (by simp_all))
      refine ⟨i, by simp [hi], fun o v => ?_⟩
      rw [h, update_of_ne fun z : a = i => fresh (z ▸ hi), update_comm e]
theorem put_again (T : Written S) (k : Fin 16 → Label S) (j : Fin 16) (d : Family) (F : Family → Written S → α) :
    ((unif (Fin 16 → Family)).map fun o => F ((T.put k o (k j)).getD d) (T.put k o)) =
      (unif (Fin 16 → Family)).bind fun o => (unif Family).map fun v => F v (update (T.put k o) (k j) (some v)) := by
  obtain ⟨i, -, h⟩ := last_write k T (List.nodup_finRange 16) (List.mem_finRange j)
  refine (unif_update i _).symm.trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun o => congrArg _ (funext fun v => ?_))))
  simp only [comp_def, Written.put, h, update_self, Option.getD_some]
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
variable (h : (x : Q) → σ → PMF (R x × σ))
theorem with_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  show lawWith h (p.bind f) s = _
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem with_map (f : α → β) (p : Prog Q R α) (s : σ) : lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) :=
  with_bind h p _ s
theorem with_pure (a : α) (s : σ) : lawWith h (pure a) s = .pure (a, s) := rfl
theorem with_sample (p : PMF α) (s : σ) : lawWith h (sample p) s = p.map (·, s) := rfl
theorem with_call (x : Q) (s : σ) : lawWith h (call x) s = h x s := PMF.bind_pure _
theorem with_via {r : (z : Z) → Prog Q R (V z)} {g : (z : Z) → V z} {s : σ} (keep : ∀ z, lawWith h (r z) s = .pure (g z, s))
    (p : Prog Z V α) : lawWith h (p.via r) s = (told (fun z => .pure (g z)) p).map (·, s) := by
  induction p with
  | ret c => exact (PMF.pure_map (·, s) c).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    refine (with_bind h (r z) _ s).trans ?_
    rw [keep, PMF.pure_bind]
    exact (ih _).trans (congrArg _ (PMF.pure_bind (g z) fun r => told _ (k r)).symm)
variable (S) in
abbrev Below := Redraw.Call (Label S) (Fin 16 → S.Value) ⊕ S.Other
abbrev Below.Ans : Below S → Type := Two (Redraw.Call.Reply Family) S.Ans
def listed (τ : S.Attempt) : PMF (List (Label S) × (Fin 16 → S.Value)) :=
  (values S).map fun w => ((List.finRange 16).map fun j => (τ, S.hash (w j)), w)
def askKey (k : Label S) : Prog (Below S) Below.Ans Family := call (Sum.inl (Redraw.Call.ask k))
def setKeys (τ : S.Attempt) : Prog (Below S) Below.Ans (Option (List (Label S) × (Fin 16 → S.Value))) :=
  call (Sum.inl (Redraw.Call.set (listed τ)))
def asking (ans : Answer σ) : Rules S (Prog (Below S) Below.Ans) σ Family where
  read _ := fun | .inl z => call (Sum.inr z) | .inr c => (· c.2) <$> askKey c.1
  opens τ s := (fun z => (z.elim (values S).support_nonempty.some Prod.snd, s)) <$> setKeys τ
  select x w := (S.select x w).via fun z => call (Sum.inr z)
  picked k _ s := (·, s) <$> askKey k
  answer _ a F q s := sample (ans a F q s)
def layer (start : PMF σ) (ans : Answer σ) :
    Layer Unit (Call.Reply S) Bool Unit (Redraw.Call.Reply (X := Label S) (S := Fin 16 → S.Value) Family) Bool :=
  ⟨Attempts S Family × σ, S.Other, S.Ans, S.law, fun _ => (fun s => ((), .start, s)) <$> sample start, (asking ans).serve,
    fun b _ => pure b⟩
theorem room (fits : S.Fits) (τ : S.Attempt) (x : Label S) : ((listed τ).map fun z => x ∈ z.1) True ≤ .ofReal mass := by
  have one (j : Fin 16) : mean (values S) (fun w => Common.ind (S.hash (w j) = x.2)) = (2 ^ 384)⁻¹ := by
    rw [values, mean_each_update _ j]
    simp only [update_self, mean_const]
    rw [← mean_map S.fresh S.hash fun c => Common.ind (c = x.2), fits.fresh, ← card_Seed, mean,
      tsum_eq_single x.2 fun c hc => by simp [Common.ind, hc]]
    simp [Common.ind]
  rw [← mean_ind_true, listed, mean_map, mean_map]
  refine (mean_mono _ (g' := fun w => ∑ j, Common.ind (S.hash (w j) = x.2)) fun w _ => ?_).trans (le_of_eq ?_)
  · by_cases m : x ∈ (List.finRange 16).map fun j => (τ, S.hash (w j))
    · obtain ⟨j, -, e⟩ := List.mem_map.1 m
      exact (ind_mono fun _ => congrArg Prod.snd e).trans (Finset.single_le_sum
        (f := fun j => Common.ind (S.hash (w j) = x.2)) (fun _ _ => zero_le) (Finset.mem_univ j))
    · exact (if_neg m).le.trans zero_le
  · rw [mean_sum, mass, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp [one, div_eq_mul_inv]
end Graupel.Lock
