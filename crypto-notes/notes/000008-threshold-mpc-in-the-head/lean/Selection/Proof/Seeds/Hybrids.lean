import Selection.Proof.Seeds.Mean
/-! The hybrids over the depths of the tree. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {α β : Type} {f : (q : O.Q) → O.R q}
variable (T : Keyed O lam s 2) (Λ : Keyed O lam s m) (salt : BitVec s)

/-- The children of the nodes of depth less than `j` are uniform. -/
def hybrid : Nat → Paths → Prog O (Opening lam m)
  | j + 1, .node _ l r | j + 1, .free l r =>
    (hybrid j l).bind fun a => (hybrid j r).bind fun b => .pure (a ++ b)
  | _, t => (bits lam).bind (walk T Λ salt t)

def fresh {n : Nat} (F : Keyed O lam s n) (v : Nat) : Prog O (Blocks lam n) := (bits lam).bind fun k => F k salt v

theorem resume_split (w : Nat → Prog O (Blocks lam 2)) (j : Nat) (l r : Paths) (g : Opening lam m → Rat) :
    ex f (mapList w (l.level j ++ r.level j)) (fun cs =>
      ex f (resume T Λ salt j l (cs.take (l.level j).length)) fun a =>
        ex f (resume T Λ salt j r (cs.drop (l.level j).length)) fun b => g (a ++ b)) =
    ex f (mapList w (l.level j)) fun cs => ex f (resume T Λ salt j l cs) fun a =>
      ex f (mapList w (r.level j)) fun ds => ex f (resume T Λ salt j r ds) fun b => g (a ++ b) := by
  rw [ex_mapList_append]
  refine ex_congr_on (all_mapList_length _ _) fun cs hc => ?_
  rw [ex_comm]
  simp only [← hc, List.take_left, List.drop_left]

theorem resume_real (j : Nat) (t : Paths) (g : Opening lam m → Rat) :
    ex f (mapList (fresh salt T) (t.level j)) (fun cs => ex f (resume T Λ salt j t cs) g) =
      ex f (hybrid T Λ salt j t) g := by
  induction t generalizing j g with
  | opened v => cases j <;> simp [Paths.level, resume, hybrid]
  | leaf v => cases j <;> simp [Paths.level, resume, hybrid]
  | node v l r il ir =>
    cases j with
    | zero => simp [Paths.level, resume, hybrid, ex_mapList_cons, fresh, walk]
    | succ j =>
      simp only [Paths.level, resume, hybrid, bind_eq, ex_bind, pure_eq, ex_pure]
      rw [resume_split]; simp only [il, ir]
  | free l r il ir =>
    cases j with
    | zero => simp [Paths.level, resume, hybrid]
    | succ j =>
      simp only [Paths.level, resume, hybrid, bind_eq, ex_bind, pure_eq, ex_pure]
      rw [resume_split]; simp only [il, ir]

theorem resume_uniform (j : Nat) (t : Paths) (g : Opening lam m → Rat) :
    ex f (mapList (fresh salt .uniform) (t.level j)) (fun cs => ex f (resume T Λ salt j t cs) g) =
      ex f (hybrid T Λ salt (j + 1) t) g := by
  induction t generalizing j g with
  | opened v => cases j <;> simp [Paths.level, resume, hybrid]
  | leaf v => cases j <;> simp [Paths.level, resume, hybrid]
  | node v l r il ir =>
    cases j with
    | zero =>
      simp [Paths.level, resume, hybrid, ex_mapList_cons, fresh, Keyed.uniform, vec]
      exact ex_congr _ fun a => ex_comm _ _ _
    | succ j =>
      simp only [Paths.level, resume, hybrid, bind_eq, ex_bind, pure_eq, ex_pure]
      rw [resume_split]; simp only [il, ir]
  | free l r il ir =>
    cases j with
    | zero => simp [Paths.level, resume, hybrid, walk]
    | succ j =>
      simp only [Paths.level, resume, hybrid, bind_eq, ex_bind, pure_eq, ex_pure]
      rw [resume_split]; simp only [il, ir]

def tagged (p : Nat → Prog O α) (l : List Nat) : Prog O (List (Nat × α)) :=
  mapList (fun v => (p v).bind fun a => .pure (v, a)) l

theorem ex_tagged (p : Nat → Prog O α) (l : List Nat) (g : List (Nat × α) → Rat) :
    ex f (tagged p l) g = ex f (mapList p l) fun as => g (l.zip as) := by
  unfold tagged
  induction l generalizing g with
  | nil => simp
  | cons v l ih => simp only [ex_mapList_cons, ex_bind, ex_pure, ih, List.zip_cons_cons]

theorem hybrid_last {D : Nat} {t : Paths} (h : t.depth ≤ D) (g : Opening lam m → Rat) :
    ex f (hybrid T Λ salt D t) g = ex f (tagged (fun _ => bits lam) t.cover) fun z =>
      ex f (tagged (fresh salt Λ) t.leaves) fun outs => g ⟨z, outs⟩ := by
  have step (l r : Paths) (D : Nat) (g : Opening lam m → Rat)
      (il : ∀ g, ex f (hybrid T Λ salt D l) g = ex f (tagged (fun _ => bits lam) l.cover) fun z =>
        ex f (tagged (fresh salt Λ) l.leaves) fun outs => g ⟨z, outs⟩)
      (ir : ∀ g, ex f (hybrid T Λ salt D r) g = ex f (tagged (fun _ => bits lam) r.cover) fun z =>
        ex f (tagged (fresh salt Λ) r.leaves) fun outs => g ⟨z, outs⟩) :
      (ex f (hybrid T Λ salt D l) fun a => ex f (hybrid T Λ salt D r) fun b => g (a ++ b)) =
        ex f (tagged (fun _ => bits lam) (l.cover ++ r.cover)) fun z =>
          ex f (tagged (fresh salt Λ) (l.leaves ++ r.leaves)) fun outs => g ⟨z, outs⟩ := by
    simp only [il, ir, tagged, ex_mapList_append]
    exact ex_congr _ fun z => ex_comm _ _ _
  induction t generalizing D g with
  | opened v => cases D <;> simp [hybrid, walk, tagged, Paths.cover, Paths.leaves, ex_mapList_cons]
  | leaf v => cases D <;> simp [hybrid, walk, tagged, Paths.cover, Paths.leaves, ex_mapList_cons, fresh]
  | node v l r il ir =>
    simp only [Paths.depth] at h
    obtain ⟨D, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
    simp only [hybrid, ex_bind, ex_pure, Paths.cover, Paths.leaves]
    exact step l r D g (il (by omega)) (ir (by omega))
  | free l r il ir =>
    simp only [Paths.depth] at h
    obtain ⟨D, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
    simp only [hybrid, ex_bind, ex_pure, Paths.cover, Paths.leaves]
    exact step l r D g (il (by omega)) (ir (by omega))

def hybridWorld (j : Nat) (t : Paths) : Prog O (BitVec s × Opening lam m) :=
  (bits s).bind fun salt => (hybrid T Λ salt j t).bind fun o => .pure (salt, o)

theorem ex_prfWorld {n : Nat} (F : Keyed O lam s n) (l : List Nat) (g : BitVec s × List (Blocks lam n) → Rat) :
    ex f (prfWorld F l) g = ex f (bits s) fun salt => ex f (mapList (fresh salt F) l) fun xs => g (salt, xs) := by
  simp only [prfWorld, bind_eq, ex_bind, pure_eq, ex_pure]; rfl

theorem treeHybrids : TreeHybrids := by
  intro O lam s m f T Λ B q D hB
  let H (j : Nat) := pr f B (hybridWorld T Λ j)
  have h0 : pr f B (treeReal T Λ) = H 0 := pr_congr hB fun t _ g => by
    cases t <;> simp [treeReal, hybridWorld, hybrid]
  have hl (j : Nat) : advPrf f T (levelAdv T Λ B j) = H j - H (j + 1) := by
    rw [advPrf, adv_eq, levelAdv, pr_via, pr_via]
    congr 1
    · refine pr_congr hB fun t _ g => ?_
      simp only [ex_bind, ex_prfWorld, hybridWorld, bind_eq, pure_eq, ex_pure, resume_real]
    · refine pr_congr hB fun t _ g => ?_
      simp only [ex_bind, ex_prfWorld, hybridWorld, bind_eq, pure_eq, ex_pure, resume_uniform]
  have hf : advPrf f Λ (leafAdv B) = H D - pr f B treeIdeal := by
    rw [advPrf, adv_eq, leafAdv, pr_via, pr_via]
    congr 1
    · refine pr_congr hB fun t ht g => ?_
      simp only [ex_bind, ex_prfWorld, hybridWorld, bind_eq, pure_eq, ex_pure, hybrid_last _ _ _ ht]
      refine ex_congr _ fun salt => ?_
      simp only [ex_tagged (fresh salt Λ)]
      exact ex_comm _ _ _
    · refine pr_congr hB fun t _ g => ?_
      simp only [ex_bind, ex_prfWorld, treeIdeal, uniformOpening, bind_eq, pure_eq, ex_pure]
      refine ex_congr _ fun salt => ?_
      rw [ex_comm]
      refine ex_congr _ fun z => ?_
      refine Eq.trans ?_ (ex_tagged (fun _ => vec (bits lam) m) _ _).symm
      exact ex_mapList_congr (fun v _ g => by simp [fresh, Keyed.uniform]) _
  rw [adv_eq, h0, hf, sumTo_congr fun j _ => hl j, sumTo_telescope]
  grind

end Selection.Seeds
