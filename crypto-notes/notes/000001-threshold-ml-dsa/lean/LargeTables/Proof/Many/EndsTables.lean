import LargeTables.Proof.Many.Defs

/-! # The tables of the game of many runs, read from one table -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}
open MoulinTables.Run.Normal (join keeps_inl keeps_inr mean_aside accepts_via)

def aOf (T : Tab (UV F k)) : Tab (Hash.Ans F.setting) := fun z => T (.inl (.inl (.inl (.inl (.inl z)))))
def bOf (T : Tab (UV F k)) : Tab fun _ : Bytes => Out := fun z => T (.inl (.inl (.inl (.inl (.inr z)))))
def merge (T : Tab (UV F k)) : Tab (Tagged.Val (F := F) (k := k))
  | .inl (none, .weights g) => T (.inl (.inl (.inl (.inr (.weights g)))))
  | .inl (some r, .mac l a b y) => if r = i then T (.inl (.inl (.inl (.inr (.mac l a b y))))) else T (.inr (.inl (some r, .mac l a b y)))
  | .inr (r, z) => if r = i then T (.inl (.inl (.inr z))) else T (.inr (.inr (r, z)))
  | z => T (.inr z)
/-- The place of a tagged call. -/
def spot : F.Tagged k → U F k
  | .inl (none, .weights g) => .inl (.inl (.inl (.inr (.weights g))))
  | .inl (some r, .mac l a b y) => if r = i then .inl (.inl (.inl (.inr (.mac l a b y)))) else .inr (.inl (some r, .mac l a b y))
  | .inr (r, z) => if r = i then .inl (.inl (.inr z)) else .inr (.inr (r, z))
  | z => .inr z
theorem merge_apart [DecidableEq (U F k)] (T : Tab (UV F k)) {u : U F k} (v : Option (UV F k u)) {z : F.Tagged k} (h : spot i z ≠ u) : merge i (update T u v) z = merge i T z := by
  rcases z with ⟨_ | r, _ | _⟩ | ⟨r, z⟩ <;> simp only [merge, spot] at h ⊢
  all_goals first | exact update_of_ne h .. | (split_ifs at h ⊢ <;> exact update_of_ne h ..)
theorem spot_inj : Injective (spot (F := F) i) := by
  rintro (⟨_ | r, _ | _⟩ | ⟨r, z⟩) (⟨_ | r', _ | _⟩ | ⟨r', z'⟩) h <;> simp only [spot] at h <;> (try split_ifs at h) <;> simp_all
theorem merge_set [DecidableEq (U F k)] [DecidableEq (F.Tagged k)] (T : Tab (UV F k)) {u : U F k} (v : Option (UV F k u)) (z : F.Tagged k) (w : Option z.Val) (h : spot i z = u)
    (e : merge i (update T u v) z = w) : merge i (update T u v) = update (merge i T) z w := by
  funext y
  by_cases hy : y = z
  · subst hy; rw [update_self, e]
  · rw [update_of_ne hy, merge_apart i T v fun q => hy (spot_inj i (q.trans h.symm))]
section
variable [DecidableEq (U F k)] (T : Tab (UV F k))
theorem aOf_apart {u : U F k} (v) (h : ∀ y, (.inl (.inl (.inl (.inl (.inl y)))) : U F k) ≠ u) : aOf (update T u v) = aOf T :=
  funext fun y => update_of_ne (h y) ..
theorem bOf_apart {u : U F k} (v) (h : ∀ y, (.inl (.inl (.inl (.inl (.inr y)))) : U F k) ≠ u) : bOf (update T u v) = bOf T :=
  funext fun y => update_of_ne (h y) ..
theorem aOf_set [DecidableEq F.setting.Hash] (z v) : aOf (update T (.inl (.inl (.inl (.inl (.inl z))))) v) = update (aOf T) z v := by
  funext y; by_cases hy : y = z
  · subst hy; simp only [aOf, update_self]
  · rw [update_of_ne hy]; exact update_of_ne (by simpa using hy) ..
theorem bOf_set [DecidableEq Bytes] (z v) : bOf (update T (.inl (.inl (.inl (.inl (.inr z))))) v) = update (bOf T) z v := by
  funext y; by_cases hy : y = z
  · subst hy; simp only [bOf, update_self]
  · rw [update_of_ne hy]; exact update_of_ne (by simpa using hy) ..
end
variable {σ : Type}
/-- The tables, around a state. -/
def opened (s : σ × Tab (UV F k)) := (merge i s.2, bOf s.2, s.1, aOf s.2)
theorem ro_tag (T : Tab (UV F k)) (z : F.Tagged k) (f : σ) :
    (lawWith (ro lawU) (route i z) T).map (fun r => (r.1, opened i (f, r.2))) = (ro Tagged.law z (merge i T)).map fun r => (r.1, r.2, bOf T, f, aOf T) := by
  have key (u : U F k) (e : UV F k u = z.Val) (hu : spot i z = u) (l : lawU u ≍ Tagged.law z) (m : ∀ T : Tab (UV F k), merge i T z ≍ T u)
      (na : ∀ y, (.inl (.inl (.inl (.inl y))) : U F k) ≠ u) :
      (ro lawU u T).map (fun r => (cast e r.1, opened i (f, r.2))) = (ro Tagged.law z (merge i T)).map fun r => (r.1, r.2, bOf T, f, aOf T) := by
    have c (o : Option (UV F k u)) (o' : Option z.Val) (h : o' ≍ o) : o' = o.map (cast e) := by
      revert o' o; generalize z.Val = B at e; subst e; intro o o' h; cases h; cases o <;> rfl
    have cl : Tagged.law z = (lawU u).map (cast e) := by
      revert l; generalize Tagged.law z = B; generalize lawU u = A; revert A B; generalize z.Val = B at e; subst e; intro A B l; cases l
      exact (PMF.map_id _).symm
    rcases h : T u with _ | v
    · rw [ro_none _ h, ro_none _ (z := z) (by rw [c _ _ (m T), h]; rfl), cl, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => ?_)
      simp only [comp, opened]
      rw [merge_set i T (some v) z (some (cast e v)) hu (by rw [c _ _ (m _), update_self]; rfl)]
      rw [aOf_apart T _ fun y => na _, bOf_apart T _ fun y => na _]
      congr!
    · rw [ro_some _ h, ro_some _ (z := z) (v := cast e v) (by rw [c _ _ (m T), h]; rfl), PMF.pure_map, PMF.pure_map]; rfl
  rcases z with ⟨_ | r, _ | _⟩ | ⟨r, z⟩
  · exact (congrArg _ (lawWith_call ..)).trans (key (.inr _) rfl rfl .rfl (fun _ => .rfl) nofun)
  · simp only [route, up, onKeys, via_call, lawWith_call]; exact key _ rfl rfl .rfl (fun _ => .rfl) nofun
  · by_cases h : r = i
    · simp only [route, up, onKeys, via_call, lawWith_call, h, if_true]
      exact key (.inl (.inl (.inl (.inr (.mac ..))))) rfl (by simp only [spot, h, if_true]) .rfl (fun _ => by simp only [merge, h, if_true]; rfl) nofun
    · simp only [route, mine, lawWith_call, h, if_false]
      exact key (.inr _) rfl (by simp only [spot, h, if_false]) .rfl (fun _ => by simp only [merge, h, if_false]; rfl) nofun
  · exact (congrArg _ (lawWith_call ..)).trans (key (.inr _) rfl rfl .rfl (fun _ => .rfl) nofun)
  · by_cases h : r = i
    · simp only [route, up, onWire, via_call, lawWith_call, h, if_true]
      exact key (.inl (.inl (.inr z))) rfl (by simp only [spot, h, if_true]) .rfl (fun _ => by simp only [merge, h, if_true]; rfl) nofun
    · simp only [route, mine, lawWith_call, h, if_false]
      exact key (.inr _) rfl (by simp only [spot, h, if_false]) .rfl (fun _ => by simp only [merge, h, if_false]; rfl) nofun
theorem spot_ne (z : F.Tagged k) (y) : spot i z ≠ .inl (.inl (.inl (.inl y))) := by
  rcases z with ⟨_ | r, _ | _⟩ | ⟨r, z⟩ <;> simp only [spot] <;> (try split_ifs) <;> nofun
theorem merge_low [DecidableEq (U F k)] (T : Tab (UV F k)) (y v) : merge i (update T (.inl (.inl (.inl (.inl y)))) v) = merge i T :=
  funext fun z => merge_apart i T _ (spot_ne i z _)
theorem ro_hash (T : Tab (UV F k)) (z : Bytes) (f : σ) : (ro lawU (.inl (.inl (.inl (.inl (.inr z))))) T).map (fun r => (r.1, opened i (f, r.2))) =
    (ro (fun _ => unif Out) z (bOf T)).map fun r => (r.1, merge i T, r.2, f, aOf T) := by
  rcases h : T (.inl (.inl (.inl (.inl (.inr z))))) with _ | v
  · rw [ro_none _ h, ro_none _ (z := z) (T := bOf T) h, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => ?_)
    simp only [comp, opened]
    rw [aOf_apart T _ fun y => by simp, merge_low]
    exact congrArg (fun b => (v, merge i T, b, f, aOf T)) (by convert bOf_set T z (some v))
  · rw [ro_some _ h, ro_some _ (z := z) (T := bOf T) h, PMF.pure_map, PMF.pure_map]; rfl
theorem ro_prime (T : Tab (UV F k)) (z : F.setting.Hash) : (ro lawU (.inl (.inl (.inl (.inl (.inl z))))) T).map (fun r => (r.1, opened i ((), r.2))) =
    (ro (Hash.law _) z (aOf T)).map fun r => (r.1, merge i T, bOf T, (), r.2) := by
  rcases h : T (.inl (.inl (.inl (.inl (.inl z))))) with _ | v
  · rw [ro_none _ h, ro_none _ (z := z) (T := aOf T) h, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => ?_)
    simp only [comp, opened]
    rw [bOf_apart T _ fun y => by simp, merge_low]
    exact congrArg (fun b => (v, merge i T, bOf T, (), b)) (by convert aOf_set T z (some v))
  · rw [ro_some _ h, ro_some _ (z := z) (T := aOf T) h, PMF.pure_map, PMF.pure_map]; rfl
theorem run_prime (x : F.setting.Code α) (T : Tab (UV F k)) : (lawWith (ro lawU) (up (onPrime x)) T).map (fun r => (r.1, opened i ((), r.2))) =
    (lawWith (ro (Hash.law _)) x (aOf T)).map fun r => (r.1, merge i T, bOf T, (), r.2) := by
  rw [up, onPrime, via_via, lawWith_via]
  let h' (z : F.setting.Hash) (s : Tab (Tagged.Val (F := F) (k := k)) × (Tab fun _ : Bytes => Out) × Unit × Tab (Hash.Ans F.setting)) :=
    (ro (Hash.law _) z s.2.2.2).map fun r => (r.1, s.1, s.2.1, (), r.2)
  refine (lawWith_abs (h' := h') (fun T => opened i ((), T)) (fun z T => ?_) x T).trans
    (lawWith_abs (h' := h') (fun a => (merge i T, bOf T, (), a)) (fun _ _ => rfl) x (aOf T)).symm
  rw [via_call, lawWith_call]; exact ro_prime i T z
include i in
theorem run_hash (x : Common.P α) (T : Tab (UV F k)) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro lawU) (up (x.via onHash)) T) (fun r => φ r.1) = mean (lawWith (ro fun _ => unif Out) x (bOf T)) fun r => φ r.1 := by
  rw [up, via_via, lawWith_via]
  have := lawWith_abs (h := fun z s => lawWith (ro lawU) ((onHash (F := F) z).via fun z => call (R := UV F k) (.inl z)) s) (h' := ro fun _ => unif Out) bOf
    (fun z T => by
      have := congrArg (PMF.map fun r => (r.1, r.2.2.1)) (ro_hash i T z ())
      rw [PMF.map_comp, PMF.map_comp] at this
      rw [onHash, via_call, lawWith_call]; exact this.trans (PMF.map_id _)) x T
  rw [← this, mean_map]

end LargeTables.Run.Many
