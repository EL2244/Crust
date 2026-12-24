import Faest.Proof.TreeMuDefs
import Faest.Proof.BitsLin
/-! One level of the tree hybrid, real world. -/
namespace Faest
open Prog hiding pure bind

theorem sr_avg_set {α : Type} [Enum α] [Nonempty α] {n : Nat} (a : Nat) (g : Vector α n → Rat) :
    (avg fun v : Vector α n => avg fun k => g (v.setIfInBounds a k)) = avg g := by
  by_cases ha : a < n
  · rw [← avg_prod (fun p : Vector α n × α => g (p.1.setIfInBounds a p.2))]
    have := avg_inj (fun p : Vector α n × α => (p.1.setIfInBounds a p.2, p.1[a])) (fun p q h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only at h1 h2
      refine Prod.ext (Vector.ext fun i hi => ?_) ?_
      · have := congrArg (·[i]) h1
        simp only [Vector.getElem_setIfInBounds] at this
        by_cases e : a = i
        · subst e; exact h2
        · simpa [e] using this
      · simpa using congrArg (·[a]) h1) (fun p => g p.1)
    simp only at this
    rw [this, avg_prod]; simp
  · have : ∀ (v : Vector α n) k, v.setIfInBounds a k = v := fun v k =>
      Vector.ext fun i hi => by rw [Vector.getElem_setIfInBounds_ne]; omega
    simp [this]

theorem sr_fold_proj {F V : Type} (π : F → V) (step : F → Nat → F) (P : Nat → Prop) [DecidablePred P]
    (v : V) (l : List Nat) (h : ∀ f a, a ∈ l → π (step f a) = if P a then v else π f) (f : F) :
    π (l.foldl step f) = if ∃ a ∈ l, P a then v else π f := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun f b hb => h f b (by simp [hb])), h f a (by simp)]
    by_cases h1 : ∃ a ∈ l, P a <;> by_cases h2 : P a <;> simp [h1, h2]

theorem sr_fold_same {F V : Type} (π : F → V) (step : F → Nat → F) (l : List Nat)
    (h : ∀ f a, a ∈ l → π (step f a) = π f) (f : F) : π (l.foldl step f) = π f := by
  rw [sr_fold_proj π step (fun _ => False) (π f) l (by simpa using h)]; simp

theorem sr_exists_fun {β : Type} [Inhabited β] (ps : List (Nat × β)) (h : (ps.map (·.1)).Nodup) :
    ∃ κ : Nat → β, ps = (ps.map (·.1)).map fun a => (a, κ a) := by
  induction ps with
  | nil => exact ⟨fun _ => default, rfl⟩
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨κ, hκ⟩ := ih h.2
    refine ⟨fun x => if x = p.1 then p.2 else κ x, ?_⟩
    rw [List.map_cons, List.map_cons]
    congr 1
    · simp
    · refine hκ.trans (List.map_congr_left fun x hx => ?_)
      have : x ≠ p.1 := fun e => h.1 (e ▸ hx)
      simp [this]

theorem sr_vec_getD_set {α : Type} {n : Nat} (v : Vector α n) (i j : Nat) (x d : α) :
    (v.setIfInBounds i x).getD j d = if i = j ∧ i < n then x else v.getD j d := by
  have := Ctx.getD_setIfInBounds v.toArray i j x d
  simpa [Vector.getD] using this

namespace Ctx
variable {C : Ctx}

theorem sr_depth_parent {β : Nat} (h : 0 < β) : depth β = depth ((β - 1) / 2) + 1 := by
  unfold depth
  rw [Nat.log2_def (β + 1), ite_eq_left (by omega)]
  congr 2; omega

theorem sr_depth_mono {a b : Nat} (h : a ≤ b) : depth a ≤ depth b := by
  unfold depth
  rw [Nat.le_log2 (by omega)]
  exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)

theorem sr_depth_lt {p : Nat} (h : p < C.P.L - 1) : depth p < C.D := by
  have h1 := sr_depth_parent (β := 2 * p + 1) (by omega)
  have h2 : depth (2 * p + 1) ≤ C.D := sr_depth_mono (by omega)
  rw [show (2 * p + 1 - 1) / 2 = p by omega] at h1
  omega

def realBlocks (C : Ctx) (iv : BitVec 128) (k : C.Key) (s : List (Nat × Nat)) : List Block :=
  s.map fun tj => C.E k (ivAdd iv tj.1 tj.2)

theorem sr_join (iv : BitVec 128) (k : C.Key) (s0 s1 : List (Nat × Nat)) (t m o : Nat)
    (ho : o = s0.length) : join m o (C.realBlocks iv k (s0 ++ prgSet t m ++ s1)) = C.prg k iv t m := by
  subst ho
  unfold join prg joinBlocks
  congr 1
  refine xorNat_congr fun j hj => ?_
  have hj' : j < nblk m := hj
  congr 2
  simp [realBlocks, prgSet, List.getD_eq_getElem?_getD, List.getElem?_append, hj', Nat.not_lt.2 (Nat.le_add_right _ _)]

theorem sr_join0 (iv : BitVec 128) (k : C.Key) (s1 : List (Nat × Nat)) (t m : Nat) :
    join m 0 (C.realBlocks iv k (prgSet t m ++ s1)) = C.prg k iv t m :=
  sr_join iv k [] s1 t m 0 rfl
theorem sr_join00 (iv : BitVec 128) (k : C.Key) (t m : Nat) :
    join m 0 (C.realBlocks iv k (prgSet t m)) = C.prg k iv t m := by
  simpa using sr_join0 iv k [] t m
theorem sr_join1 (iv : BitVec 128) (k : C.Key) (t m t' m' : Nat) :
    join m (nblk m') (C.realBlocks iv k (prgSet t' m' ++ prgSet t m)) = C.prg k iv t m := by
  simpa using sr_join iv k (prgSet t' m') [] t m (nblk m') (by simp [prgSet])

/-- Put the key itself in the place where hybrid `h` reads it. -/
def plant (C : Ctx) (h : Nat) (δ : C.Chal) (f : Fresh C) (ak : Nat × C.Key) : Fresh C :=
  if h < C.D then { f with keys := f.keys.setIfInBounds ak.1 ak.2 }
  else if h > C.D then { f with sds := f.sds.setIfInBounds ak.1 ak.2 }
  else { f with keys := f.keys.setIfInBounds (C.P.pos ak.1 (C.idx δ ak.1)) ak.2 }

theorem avg_plant (h : Nat) (δ : C.Chal) (a : Nat) (g : Fresh C → Rat) :
    (avg fun f => avg fun k => g (C.plant h δ f (a, k))) = avg g := by
  have hk : ∀ b, (avg fun f : Fresh C => avg fun k =>
      g { f with keys := f.keys.setIfInBounds b k }) = avg g := fun b => by
    rw [avg_comm, avg_fresh C g, ← sr_avg_set b, avg_comm (fun (v : Vector C.Key _) (k : C.Key) => _)]
    exact avg_congr fun k => avg_fresh C _
  unfold plant
  split
  · exact hk a
  split
  · rw [avg_comm, avg_fresh C g]
    simp only [avg_fresh C]
    rw [avg_comm]
    refine avg_congr fun x => ?_
    rw [avg_comm]
    refine avg_congr fun y => ?_
    rw [avg_comm]
    exact sr_avg_set a fun c => avg fun d => avg fun e => g ⟨x, y, c, d, e⟩
  · exact hk (C.P.pos a (C.idx δ a))

def srKeys (C : Ctx) (l : List Nat) : Prog Sig.empty (List (Nat × C.Key)) :=
  mapList (fun a => (bits C.P.lam).bind fun k => .pure (a, k)) l

theorem expect_plant (h : Nat) (δ : C.Chal) (l : List Nat) (g : Fresh C → Rat) :
    (C.srKeys l).expect (fun ps => avg fun f => g (ps.foldl (C.plant h δ) f)) = avg g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [srKeys, mapList, expect_bind, expect_pure, expect_bits, List.foldl_cons]
    rw [← expect_avg_comm, ← ih]
    refine congrArg _ (funext fun ps => ?_)
    rw [avg_comm]
    exact avg_plant h δ a fun f => g (ps.foldl (C.plant h δ) f)

theorem expect_encSet (iv : BitVec 128) (S : Nat → List (Nat × Nat)) (l : List Nat)
    (F : List (Nat × List Block) → Rat) :
    (mapList (C.encSet iv) (l.map S)).expect (fun bs => F (l.zip bs)) =
      (C.srKeys l).expect fun ps => F (ps.map fun p => (p.1, C.realBlocks iv p.2 (S p.1))) := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    simp only [srKeys, List.map_cons, mapList, encSet, expect_bind, expect_pure, expect_bits,
      List.zip_cons_cons]
    exact avg_congr fun k => ih fun r => F ((a, C.realBlocks iv k (S a)) :: r)

theorem all_srKeys (l : List Nat) : All (fun ps => ps.map (·.1) = l) (C.srKeys l) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact fun i => ih.bind fun ps hps => by show a :: _ = _; rw [hps]

theorem sr_mem_level_lt {h : Nat} (hh : h < C.D) (δ : C.Chal) (a : Nat) :
    a ∈ C.level h δ ↔ a < C.P.L - 1 ∧ C.hidden δ a = true ∧ depth a = h := by
  simp [level, hh]

theorem sr_level_nodup (h : Nat) (δ : C.Chal) : (C.level h δ).Nodup := by
  unfold level; split
  · exact List.nodup_range.sublist List.filter_sublist
  · exact List.nodup_range

theorem treeOut_ext {a b : TreeOut C} (h1 : a.ivpre = b.ivpre) (h2 : a.nodes = b.nodes)
    (h3 : a.uhi = b.uhi) (h4 : a.coms = b.coms) (h5 : a.hid = b.hid) : a = b := by
  cases a; cases b; simp_all

section
variable (h : Nat) (δ : C.Chal) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) (κ : Nat → C.Key)
def srPatch (f : Fresh C) (a : Nat) : Fresh C :=
  C.patch h uh f (a, C.realBlocks iv (κ a) (C.levelSet h a))
def srPlant (f : Fresh C) (a : Nat) : Fresh C := C.plant h δ f (a, κ a)
end

variable {h : Nat} {δ : C.Chal} {iv : BitVec 128} {uh : BitVec (3 * C.P.lam)} {κ : Nat → C.Key}

theorem point_lt (hP : ParamsOK C.P) (hh : h < C.D) (ivpre) (f : Fresh C) :
    C.hybOut (h + 1) δ ivpre iv uh ((C.level h δ).foldl (srPatch h iv uh κ) f) =
      C.hybOut h δ ivpre iv uh ((C.level h δ).foldl (srPlant h δ κ) f) := by
  have hL := Params.L_ge hP; have ht := hP.tau_ge
  have k1 : ∀ β, 0 < β → β < 2 * C.P.L - 1 →
      ((C.level h δ).foldl (srPatch h iv uh κ) f).keys.getD β 0 =
      if (β - 1) / 2 ∈ C.level h δ then C.childKey iv β (κ ((β - 1) / 2)) else f.keys.getD β 0 := by
    intro β h0 hβ
    rw [sr_fold_proj (fun f : Fresh C => f.keys.getD β 0) _ (fun a => a = (β - 1) / 2)
      (C.childKey iv β (κ ((β - 1) / 2)))]
    · simp
    · intro f a _
      simp only [srPatch, patch, levelSet, ite_eq_left hh, sr_join0, sr_vec_getD_set, childKey]
      by_cases e : a = (β - 1) / 2
      · subst e
        by_cases o : β % 2 = 1
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left o]
        · rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right o]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e]
  have k10 : ((C.level h δ).foldl (srPatch h iv uh κ) f).keys.getD 0 0 = f.keys.getD 0 0 :=
    sr_fold_same (fun f : Fresh C => f.keys.getD 0 0) _ _ (fun f a _ => by
      simp only [srPatch, patch, ite_eq_left hh, sr_vec_getD_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]) f
  have k0 : ∀ β, β < 2 * C.P.L - 1 → ((C.level h δ).foldl (srPlant h δ κ) f).keys.getD β 0 =
      if β ∈ C.level h δ then κ β else f.keys.getD β 0 := by
    intro β hβ
    rw [sr_fold_proj (fun f : Fresh C => f.keys.getD β 0) _ (fun a => a = β) (κ β)]
    · simp
    · intro f a _
      simp only [srPlant, plant, ite_eq_left hh, sr_vec_getD_set]
      by_cases e : a = β
      · subst e; simp [hβ]
      · simp [e]
  have u1 : ((C.level h δ).foldl (srPatch h iv uh κ) f).uhi =
      if 0 ∈ C.level h δ then C.prg (κ 0) iv (2 ^ 31 - 1) _ else f.uhi := by
    rw [sr_fold_proj (fun f : Fresh C => f.uhi) _ (fun a => a = 0) (C.prg (κ 0) iv (2 ^ 31 - 1) _)]
    · simp
    · intro f a _
      simp only [srPatch, patch, levelSet, ite_eq_left hh]
      by_cases e : a = 0
      · subst e; simp only [ite_true, sr_join1]
      · simp only [ite_eq_right e]
  have u0 : ((C.level h δ).foldl (srPlant h δ κ) f).uhi = f.uhi :=
    sr_fold_same (fun f : Fresh C => f.uhi) _ _ (fun f a _ => by simp only [srPlant, plant, ite_eq_left hh]) f
  generalize (C.level h δ).foldl (srPatch h iv uh κ) f = f1 at k1 k10 u1
  generalize (C.level h δ).foldl (srPlant h δ κ) f = f0 at k0 u0
  have lv : ∀ β ∈ C.level h δ,
      (C.expandTree iv (fun α => depth α < h) f0.keys.toArray).getD β 0 = κ β := fun β hβ => by
    have hm := (sr_mem_level_lt hh δ β).1 hβ
    rw [expandTree_getD, ite_eq_right]
    · exact (k0 β (by omega)).trans (ite_eq_left hβ)
    · rintro ⟨h0, -, -, h3⟩
      have := sr_depth_parent h0
      simp at h3; omega
  have key : ∀ β, β < 2 * C.P.L - 1 → C.hidden δ ((β - 1) / 2) = true → β ∉ C.level h δ →
      (C.expandTree iv (fun α => depth α < h + 1) f1.keys.toArray).getD β 0 =
      (C.expandTree iv (fun α => depth α < h) f0.keys.toArray).getD β 0 := by
    intro β
    induction β using Nat.strongRecOn with
    | _ β ih =>
    intro hβ hp hn
    have e0 : f0.keys.toArray.getD β 0 = f.keys.getD β 0 := (k0 β hβ).trans (ite_eq_right hn)
    by_cases h0 : 0 < β
    · have e1 := k1 β h0 hβ
      have hm := sr_mem_level_lt hh δ ((β - 1) / 2)
      have hpl : (β - 1) / 2 < C.P.L - 1 := by omega
      rw [expandTree_getD iv _ _ β, expandTree_getD iv _ f0.keys.toArray β]
      rcases Nat.lt_trichotomy (depth ((β - 1) / 2)) h with c | c | c
      · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), e0]
        exact e1.trans (ite_eq_right fun x => by have := (hm.1 x).2.2; omega)
      · have hin := hm.2 ⟨hpl, hp, c⟩
        rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega), lv _ hin]
        exact e1.trans (ite_eq_left hin)
      · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega),
          ih _ (by omega) (by omega) (hidden_parent hp) fun x => by have := (hm.1 x).2.2; omega]
    · obtain rfl : β = 0 := by omega
      rw [expandTree_getD, expandTree_getD iv _ f0.keys.toArray, ite_eq_right (by omega), ite_eq_right (by omega), e0]
      exact k10
  have lf : ∀ i, i < C.P.tau →
      (C.expandTree iv (fun α => depth α < h + 1) f1.keys.toArray).getD (C.P.pos i (C.idx δ i)) 0 =
      (C.expandTree iv (fun α => depth α < h) f0.keys.toArray).getD (C.P.pos i (C.idx δ i)) 0 :=
    fun i hi => key _ (Params.pos_lt hP hi (idx_lt δ i))
      (hidden_parent ((hidden_pos_iff hP δ hi (idx_lt δ i)).2 rfl)) fun x => by
        have := ((sr_mem_level_lt hh δ _).1 x).1; have := Params.pos_ge C.P i (C.idx δ i); omega
  have n1 : h + 1 < C.nh := by unfold nh; split <;> omega
  refine treeOut_ext rfl (List.map_congr_left fun β hβ => ?_) ?_ ?_ ?_
  · obtain ⟨-, a, b, c⟩ := (mem_revealed δ β).1 hβ
    exact key β a c fun x => by have := ((sr_mem_level_lt hh δ _).1 x).2.1; simp [b] at this
  · simp only [hybOut, ite_eq_right (Nat.succ_ne_zero h), u1, u0]
    have hm : 0 ∈ C.level h δ ↔ h = 0 := by
      rw [sr_mem_level_lt hh, hidden_zero hP]
      have : depth 0 = 0 := by decide
      constructor
      · intro x; omega
      · intro x; exact ⟨by omega, rfl, by omega⟩
    by_cases e : h = 0
    · rw [ite_eq_left (hm.2 e), ite_eq_left e, lv 0 (hm.2 e)]
    · rw [ite_eq_right (mt hm.1 e), ite_eq_right e]
  · simp only [hybOut, ite_eq_left (show h + 1 ≤ C.D from hh), ite_eq_left (Nat.le_of_lt hh)]
    exact congrArg _ (funext fun i => by rw [lf i i.isLt])
  · simp only [hybOut, ite_eq_left (show h + 1 ≤ C.D from hh), ite_eq_left (Nat.le_of_lt hh), ite_eq_left n1,
      ite_eq_left (show h < C.nh by omega)]
    exact congrArg _ (funext fun i => by rw [lf i i.isLt])

theorem sr_expand_top (hh : C.D ≤ h) (k : Array C.Key) (β : Nat) :
    (C.expandTree iv (fun α => depth α < h) k).getD β 0 = k.getD β 0 := by
  rw [expandTree_getD, ite_eq_right]
  rintro ⟨-, -, h2, h3⟩
  have := sr_depth_lt h2
  simp at h3; omega

theorem sr_D_pos (hP : ParamsOK C.P) : 0 < C.D := by
  have hL := Params.L_ge hP; have ht := hP.tau_ge
  have := sr_depth_lt (C := C) (p := 0) (by omega); omega

/-- Folding "set entry `a`" over `range τ`. -/
theorem sr_fold_set {α : Type} (π : Fresh C → Vector α C.P.tau) (step : Fresh C → Nat → Fresh C)
    (v : Nat → α) (hs : ∀ f a, π (step f a) = (π f).setIfInBounds a (v a)) (f : Fresh C) (d : α)
    {i : Nat} (hi : i < C.P.tau) : (π ((List.range C.P.tau).foldl step f)).getD i d = v i := by
  rw [sr_fold_proj (fun f => (π f).getD i d) _ (fun a => a = i) (v i)]
  · simp [hi]
  · intro f a _
    simp only [hs, sr_vec_getD_set]
    by_cases e : a = i
    · subst e; simp [hi]
    · simp [e]

theorem point_eq (hP : ParamsOK C.P) (ivpre) (f : Fresh C) :
    C.hybOut (C.D + 1) δ ivpre iv uh ((C.level C.D δ).foldl (srPatch C.D iv uh κ) f) =
      C.hybOut C.D δ ivpre iv uh ((C.level C.D δ).foldl (srPlant C.D δ κ) f) := by
  have ir := Nat.lt_irrefl C.D
  have hD := sr_D_pos hP
  simp only [level, ite_eq_right ir]
  have k1 : ((List.range C.P.tau).foldl (srPatch C.D iv uh κ) f).keys = f.keys :=
    sr_fold_same (fun f : Fresh C => f.keys) _ _ (fun f a _ => by
      simp only [srPatch, patch, ite_eq_right ir]; split <;> rfl) f
  have u1 : ((List.range C.P.tau).foldl (srPatch C.D iv uh κ) f).uhi = f.uhi :=
    sr_fold_same (fun f : Fresh C => f.uhi) _ _ (fun f a _ => by
      simp only [srPatch, patch, ite_eq_right ir]; split <;> rfl) f
  have u0 : ((List.range C.P.tau).foldl (srPlant C.D δ κ) f).uhi = f.uhi :=
    sr_fold_same (fun f : Fresh C => f.uhi) _ _ (fun f a _ => by
      simp only [srPlant, plant, ite_eq_right ir]) f
  have k0 : ∀ i, i < C.P.tau → ((List.range C.P.tau).foldl (srPlant C.D δ κ) f).keys.toArray.getD
      (C.P.pos i (C.idx δ i)) 0 = κ i := fun i hi => by
    show Vector.getD _ _ _ = _
    rw [sr_fold_proj (fun f : Fresh C => f.keys.getD (C.P.pos i (C.idx δ i)) 0) _ (fun a => a = i) (κ i)]
    · simp [hi]
    · intro f a ha
      simp only [srPlant, plant, ite_eq_right ir, sr_vec_getD_set]
      by_cases e : a = i
      · subst e; simp [Params.pos_lt hP hi (idx_lt δ a)]
      · rw [ite_eq_right e, ite_eq_right]
        exact fun x => e (Params.pos_inj hP (List.mem_range.1 ha) (idx_lt δ a) hi (idx_lt δ i) x.1).1
  have cm : ∀ i, i < C.P.tau → ((List.range C.P.tau).foldl (srPatch C.D iv uh κ) f).coms.getD i 0 =
      (C.leafCommit uh iv i (κ i)).2 := fun i hi =>
    sr_fold_set (fun f => f.coms) _ (fun a => (C.leafCommit uh iv a (κ a)).2) (fun f a => by
      simp only [srPatch, patch, levelSet, leafCommit, ite_eq_right ir]
      split <;> simp only [sr_join0, sr_join00]) f 0 hi
  refine treeOut_ext rfl (List.map_congr_left fun β hβ => ?_) ?_ ?_ ?_
  · obtain ⟨-, a, b, c⟩ := (mem_revealed δ β).1 hβ
    rw [sr_expand_top (by omega), sr_expand_top (Nat.le_refl _), k1]
    exact (sr_fold_same (fun f : Fresh C => f.keys.getD β 0) _ _ (fun f a ha => by
      simp only [srPlant, plant, ite_eq_right ir, sr_vec_getD_set]
      refine ite_eq_right fun x => ?_
      have := (hidden_pos_iff hP δ (List.mem_range.1 ha) (idx_lt δ a)).2 rfl
      rw [x.1, b] at this; cases this) f).symm
  · simp only [hybOut, ite_eq_right (Nat.succ_ne_zero C.D), ite_eq_right (Nat.ne_of_gt hD), u1, u0]
  · simp only [hybOut, ite_eq_right (Nat.not_succ_le_self C.D), ite_eq_left (Nat.le_refl C.D),
      sr_expand_top (Nat.le_refl C.D)]
    exact congrArg _ (funext fun i => by rw [k0 i i.isLt, cm i i.isLt])
  · simp only [hybOut, ite_eq_right (Nat.not_succ_le_self C.D), ite_eq_left (Nat.le_refl C.D),
      sr_expand_top (Nat.le_refl C.D), ite_eq_left (show C.D < C.nh by unfold nh; split <;> omega)]
    refine congrArg _ (funext fun i => ?_)
    rw [k0 i i.isLt]
    by_cases em : C.P.em = true
    · rw [ite_eq_right (by simp [nh, em]), Fin.getElem_fin, ← vec_getD_eq _ _ i.isLt 0]
      exact sr_fold_set (fun f => f.hid) _ (fun a => C.stream iv a (C.leafCommit uh iv a (κ a)).1)
        (fun f a => by
          simp only [srPatch, patch, levelSet, leafCommit, ite_eq_right ir, ite_eq_left em, sr_join1, stream]) f 0 i.isLt
    · rw [ite_eq_left (by simp [nh, em])]
      congr 1
      exact sr_fold_set (fun f => f.sds) _ (fun a => (C.leafCommit uh iv a (κ a)).1)
        (fun f a => by
          simp only [srPatch, patch, levelSet, leafCommit, ite_eq_right ir, ite_eq_right em, sr_join00]) f 0 i.isLt

theorem point_gt (hh : C.D < h) (h1 : h < C.nh) (h2 : ¬ h + 1 < C.nh) (ivpre) (f : Fresh C) :
    C.hybOut (h + 1) δ ivpre iv uh ((C.level h δ).foldl (srPatch h iv uh κ) f) =
      C.hybOut h δ ivpre iv uh ((C.level h δ).foldl (srPlant h δ κ) f) := by
  have nl : ¬ h < C.D := by omega
  have gt : h > C.D := hh
  simp only [level, ite_eq_right nl]
  have s1 : ∀ {V : Type} (π : Fresh C → V), (∀ f x, π { f with hid := x } = π f) →
      π ((List.range C.P.tau).foldl (srPatch h iv uh κ) f) = π f := fun π hπ =>
    sr_fold_same π _ _ (fun f a _ => by simp only [srPatch, patch, ite_eq_right nl, ite_eq_left gt, hπ]) f
  have s0 : ∀ {V : Type} (π : Fresh C → V), (∀ f x, π { f with sds := x } = π f) →
      π ((List.range C.P.tau).foldl (srPlant h δ κ) f) = π f := fun π hπ =>
    sr_fold_same π _ _ (fun f a _ => by simp only [srPlant, plant, ite_eq_right nl, ite_eq_left gt, hπ]) f
  refine treeOut_ext rfl (List.map_congr_left fun β _ => ?_) ?_ ?_ ?_
  · rw [sr_expand_top (by omega), sr_expand_top (by omega), s1 Fresh.keys fun _ _ => rfl,
      s0 Fresh.keys fun _ _ => rfl]
  · simp only [hybOut, ite_eq_right (Nat.succ_ne_zero h), ite_eq_right (show h ≠ 0 by omega)]
    rw [s1 Fresh.uhi fun _ _ => rfl, s0 Fresh.uhi fun _ _ => rfl]
  · simp only [hybOut, ite_eq_right (show ¬ h + 1 ≤ C.D by omega), ite_eq_right (show ¬ h ≤ C.D by omega)]
    rw [s1 Fresh.coms fun _ _ => rfl, s0 Fresh.coms fun _ _ => rfl]
  · simp only [hybOut, ite_eq_right (show ¬ h ≤ C.D by omega), ite_eq_left h1, ite_eq_right h2]
    refine congrArg _ (funext fun i => ?_)
    rw [Fin.getElem_fin, ← vec_getD_eq _ _ i.isLt 0,
      sr_fold_set (fun f => f.hid) _ (fun a => C.stream iv a (κ a)) (fun f a => by
        simp only [srPatch, patch, levelSet, ite_eq_right nl, ite_eq_left gt, sr_join00, stream]) f 0 i.isLt,
      sr_fold_set (fun f => f.sds) _ κ (fun f a => by
        simp only [srPlant, plant, ite_eq_right nl, ite_eq_left gt]) f 0 i.isLt]

theorem step_real (hP : ParamsOK C.P) {h : Nat} (hh : h < C.nh) (δ : C.Chal) (ivpre iv uh) (g : TreeOut C → Rat) :
    (mapList (C.encSet iv) ((C.level h δ).map (C.levelSet h))).expect
      (fun bs => avg fun f => g (C.hybOut (h + 1) δ ivpre iv uh (((C.level h δ).zip bs).foldl (C.patch h uh) f)))
      = avg fun f => g (C.hybOut h δ ivpre iv uh f) := by
  rw [expect_encSet iv (C.levelSet h) (C.level h δ)
      (fun r => avg fun f => g (C.hybOut (h + 1) δ ivpre iv uh (r.foldl (C.patch h uh) f))),
    ← expect_plant h δ (C.level h δ) fun f => g (C.hybOut h δ ivpre iv uh f)]
  refine expect_congr_on (all_srKeys _) fun ps hps => avg_congr fun f => congrArg g ?_
  obtain ⟨κ, hκ⟩ := sr_exists_fun ps (hps ▸ sr_level_nodup h δ)
  rw [hps] at hκ
  rw [hκ, List.map_map, List.foldl_map, List.foldl_map]
  rcases Nat.lt_trichotomy h C.D with c | c | c
  · exact point_lt hP c ivpre f
  · subst c; exact point_eq hP ivpre f
  · exact point_gt c hh (by unfold nh at *; split <;> omega) ivpre f

end Ctx
end Faest
