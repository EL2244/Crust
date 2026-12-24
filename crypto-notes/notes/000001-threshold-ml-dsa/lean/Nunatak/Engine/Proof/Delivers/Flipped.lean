import Nunatak.Engine.Proof.Delivers.BesideFalse
import Nunatak.Engine.Proof.Delivers.Sound
/-! # The exchange with a difference in one signer's last half

All other halves are true, the coins are true, and the signer's levels are the honest levels on the tables with the
difference. So the other signer takes each body before the fifth level, and takes that one only if the final test passes on
these tables. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

/-- A level comes only after all halves, and signer `m` sends its fifth level in body `T + 9 + m`. -/
def LevelTurn (T : ℕ) : Prop :=
  (∀ k < T + 12, Cnt.Level (turn T k).1 (turn T k).2 → (turn T k).1.h = T ∧ (turn T k).2.h = T) ∧
  ∀ m < 2, (T + 9 + m) % 2 = m ∧ (turn T (T + 9 + m)).1.l = 4 ∧ Cnt.Level (turn T (T + 9 + m)).1 (turn T (T + 9 + m)).2 ∧
    ∀ k < T + 9 + m, k % 2 = m → (turn T k).1.l ≠ 4
instance (T : ℕ) : Decidable (LevelTurn T) := by unfold LevelTurn; infer_instance
theorem levelTurn_short : LevelTurn 15 := by decide +kernel
theorem levelTurn_long : LevelTurn 31 := by decide +kernel
attribute [local irreducible] Ex.tr Ex.trc turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

/-- Adds `δ` to the last of `T` halves. -/
def addLast (T : ℕ) (δ : Opening .commit) (st : RunState F M) (b : Body F) : Body F :=
  { b with halves := b.halves.mapIdx fun x h => if (Inputs.halvesOf st true).length + x + 1 = T then h + δ else h }
theorem shapely_addLast (T : ℕ) (δ : Opening .commit) : Shapely (addLast (F := F) (M := M) T δ) := fun st b => by
  simp only [addLast, Body.shape, Body.mk.injEq, true_and, and_true]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp
theorem takes_addLast {I : Inputs F M} {P : Part F M} {st : RunState F M} {b : Body F} (T : ℕ) (δ : Opening .commit)
    (st' : RunState F M) (h : Takes o I P st b) (hf : b.fin = none) : Takes o I P st (addLast T δ st' b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  have e : (addLast T δ st' b).halves.length = b.halves.length := List.length_mapIdx
  refine ⟨h1.imp_right (Or.imp_left fun x y => x ?_), h2, h3, e ▸ h4, e ▸ h5, h6, fun t ht => ?_⟩
  · rw [← List.length_eq_zero_iff, ← e, y]; rfl
  · exact absurd (hf.symm.trans ht) (by simp)

theorem mapIdx_last {α : Type} [Add α] (f : ℕ → α) (δ : α) (T m d : ℕ) :
    ((List.range' m d).map f).mapIdx (fun x h => if m + x + 1 = T then h + δ else h) =
      (List.range' m d).map fun x => if x + 1 = T then f x + δ else f x :=
  List.ext_getElem (by simp) fun x _ _ => by simp

namespace Ex
variable (e : Ex F M) (j : Signer) (δ : Opening .commit)
theorem levelTurn : LevelTurn e.T := by
  rcases e.T_cases with h | h <;> rw [h]
  exacts [levelTurn_long, levelTurn_short]
/-- Half `x` of signer `i`, with the difference in the last half of signer `j`. -/
def halfc (i : Signer) (x : ℕ) : Opening .commit := if i = j ∧ x + 1 = e.T then e.half i x + δ else e.half i x
/-- The state of signer `i` with all halves of both signers. -/
def fullc (i : Signer) : RunState F M := only ((List.range e.T).map (e.halfc j δ i)) ((List.range e.T).map (e.halfc j δ (1 - i)))
/-- The tables of signer `j`'s proof at its second verifier. -/
def vc := (e.I j).secondTables (e.fullc j δ j) j
/-- Level `i` of signer `j`'s proof. -/
def levelc (i : Fin 5) : LevelVals F :=
  Check.Field.level F (e.u j).1 (e.u j).2.1 (e.vc j δ).2.1 (e.u j).2.2 (e.vc j δ).2.2 (ev o (weightsOf (e.coins j).1))
    ((e.seed (pieceOf j) e.sd).proof j) ((e.seed 2 e.sd).proof j 0) (points (e.coins j)) i
/-- The bodies `X` of signer `i` hold these halves, true coins, and for signer `j` these levels. -/
structure Goodc (i : Signer) (X : List (Body F)) : Prop where
  halves : X.flatMap (·.halves) = (List.range (cnt X).h).map (e.halfc j δ i)
  coins : X.filterMap (·.coin) = (List.range (cnt X).c).map (e.coin i)
  levels : i = j → X.filterMap (·.level) = (List.range (cnt X).l).map fun x => e.levelc o j δ (five x)

variable {e j δ o}
theorem halfc_lt {i : Signer} {x : ℕ} (h : x + 1 < e.T) : e.halfc j δ i x = e.half i x := if_neg fun c => h.ne c.2
theorem myHalf_below (hC : Facts.Causal) {i : Signer} {st : RunState F M} {x : ℕ}
    (h1 : ∀ y < x, (Inputs.halvesOf st true).getD y 0 = e.half i y)
    (h2 : ∀ y < x, (Inputs.halvesOf st false).getD y 0 = e.half (1 - i) y) : (e.I i).myHalf (e.P i) st x = e.half i x := by
  refine hC.1 F M _ _ _ _ x fun y hy => ?_
  unfold Inputs.opened
  rw [h1 y hy, h2 y hy, only_true, only_false, e.hs_getD hy, e.hs_getD hy]
theorem fold_below (hC : Facts.Causal) {i : Signer} {st : RunState F M} {m t : ℕ}
    (h1 : Inputs.halvesOf st true = (List.range m).map (e.halfc j δ i))
    (h2 : Inputs.halvesOf st false = (List.range t).map (e.halfc j δ (1 - i))) (d : ℕ) (hd : m + d ≤ t + 1) (hT : m + d ≤ e.T) :
    (List.range' m d).foldl (fun acc x => acc ++ [(e.I i).myHalf (e.P i) (withHalves st acc) x]) [] =
      (List.range' m d).map (e.half i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, one_mul, ih (by omega) (by omega),
      List.map_append, List.map_singleton]
    refine congrArg (fun x => _ ++ [x]) (myHalf_below hC (fun y hy => ?_) fun y hy => ?_)
    · rw [halves_with, h1]
      by_cases hm : y < m
      · rw [List.getD_append _ _ _ _ (by simpa using hm), getD_map_range _ hm, halfc_lt (by omega)]
      · rw [List.getD_append_right _ _ _ _ (by simpa using hm)]
        simp [List.getD_eq_getElem?_getD, show y - m < d by omega, show m + (y - m) = y by omega]
    · rw [show Inputs.halvesOf (withHalves st _) false = _ from h2, getD_map_range _ (by omega), halfc_lt (by omega)]
theorem second_fullc (hC : Facts.Causal) (old : ∀ n, e.rq.plan.fresh ≤ n → e.g 0 n = e.g 1 n) (i : Signer)
    {st : RunState F M} (h1 : Inputs.halvesOf st true = (List.range e.T).map (e.halfc j δ i))
    (h2 : Inputs.halvesOf st false = (List.range e.T).map (e.halfc j δ (1 - i))) : (e.I i).secondTables st j = e.vc j δ := by
  refine hC.2.1 F M (e.I i) (e.I j) st (e.fullc j δ j) j rfl rfl rfl rfl (fun n hn => ?_) (fun x _ => ?_) fun x _ => ?_
  · have := old n hn
    show e.g i n = e.g j n
    rcases signer_cases i with rfl | rfl <;> rcases signer_cases j with rfl | rfl <;> simp [this]
  · show (Inputs.halvesOf st (decide (j = i))).getD x 0 = (Inputs.halvesOf (e.fullc j δ j) (decide (j = j))).getD x 0
    rw [decide_eq_true (rfl : j = j), fullc, only_true]
    rcases self_or_other i j with rfl | rfl
    · rw [decide_eq_false (other_ne j).symm, h2, other_other]
    · rw [decide_eq_true rfl, h1]
  · unfold Inputs.opened
    rw [h1, h2, fullc, only_true, only_false]
    rcases self_or_other i j with rfl | rfl
    · rw [other_other]; funext k c; exact add_comm _ _
    · rfl

theorem Goodc.next (K : Known) (H : e.Honest o) {i : Signer} {X Y : List (Body F)} (gx : e.Goodc o j δ i X)
    (gy : e.Goodc o j δ (1 - i) Y) (h2 : (cnt X).h + Cnt.halves e.T (cnt X) (cnt Y) ≤ e.T)
    (h3 : Cnt.Level (cnt X) (cnt Y) → (cnt X).h = e.T ∧ (cnt Y).h = e.T) :
    e.Goodc o j δ i (X ++ [e.out o j (addLast e.T δ) i X Y]) := by
  have hc : cnt (X ++ [e.out o j (addLast e.T δ) i X Y]) = Cnt.next e.T (cnt X) (cnt Y) :=
    (cnt_of_shape _ (e.shape_out o (shapely_addLast _ _) _ _ _)).trans
      (e.total_eq i ▸ cnt_next o (e.I i) (e.P i) (e.at' i X Y))
  have hh : newHalves (e.I i) (e.P i) (e.at' i X Y) = (List.range' (cnt X).h (Cnt.halves e.T (cnt X) (cnt Y))).map (e.half i) := by
    by_cases h0 : Cnt.halves e.T (cnt X) (cnt Y) = 0
    · have := length_newHalves (e.I i) (e.P i) (e.at' i X Y)
      rw [e.total_eq] at this
      rw [List.length_eq_zero_iff.1 (this.trans h0), h0]; rfl
    · unfold newHalves
      rw [opens_eq, e.total_eq]
      exact fold_below K.causal (st := e.at' i X Y) (m := (cnt X).h) (t := (cnt Y).h) gx.halves gy.halves
        (Cnt.halves e.T (cnt X) (cnt Y)) (by unfold Cnt.halves at h0 ⊢; omega) h2
  have o1 : (e.out o j (addLast e.T δ) i X Y).halves =
      (List.range' (cnt X).h (Cnt.halves e.T (cnt X) (cnt Y))).map (e.halfc j δ i) := by
    unfold out
    split
    · next hi =>
      refine Eq.trans (congrArg (List.mapIdx fun x h => if (cnt X).h + x + 1 = e.T then h + δ else h) hh)
        ((mapIdx_last _ _ _ _ _).trans (List.map_congr_left fun x _ => ?_))
      simp only [halfc, hi, true_and]
    · next hi =>
      rw [next_halves, hh]
      exact List.map_congr_left fun x _ => (if_neg fun c => hi c.1).symm
  have o2 : (e.out o j (addLast e.T δ) i X Y).coin = (Delivery.next o (e.I i) (e.P i) (e.at' i X Y)).coin := by
    unfold out; split <;> rfl
  have o3 : (e.out o j (addLast e.T δ) i X Y).level = (Delivery.next o (e.I i) (e.P i) (e.at' i X Y)).level := by
    unfold out; split <;> rfl
  have sc : SendsCoin (e.I i) (e.at' i X Y) ↔ Cnt.Coin e.T (cnt X) (cnt Y) := e.total_eq i ▸ sendsCoin_iff (e.I i) (e.at' i X Y)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, List.flatMap_append, gx.halves, List.flatMap_singleton, o1, ← List.map_append, List.range_eq_range',
      List.range_eq_range']
    refine congrArg _ ?_
    simpa [Cnt.next] using List.range'_append (s := 0) (m := (cnt X).h) (n := Cnt.halves e.T (cnt X) (cnt Y)) (step := 1)
  · rw [hc, filterMap_concat_ite _ _ _ _ _ (o2.trans (next_coin o _ _ _)), gx.coins]
    by_cases hl : Cnt.Coin e.T (cnt X) (cnt Y)
    · rw [if_pos (sc.2 hl)]
      simp only [Cnt.next, if_pos hl]
      rw [List.range_succ, List.map_append]; rfl
    · rw [if_neg (mt sc.1 hl)]
      simp [Cnt.next, if_neg hl]
  · rintro rfl
    rw [hc, filterMap_concat_ite _ _ _ _ _ (o3.trans (next_level o _ _ _)), gx.levels rfl]
    by_cases hl : Cnt.Level (cnt X) (cnt Y)
    swap
    · rw [if_neg (mt (sendsLevel_iff (e.at' i X Y)).1 hl)]
      simp [Cnt.next, if_neg hl]
    rw [if_pos ((sendsLevel_iff (e.at' i X Y)).2 hl)]
    simp only [Cnt.next, if_pos hl]
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine congrArg (fun x => _ ++ [x]) ?_
    obtain ⟨e1, e2⟩ := h3 hl
    have hcs : Inputs.coinsIn (withHalves (e.at' i X Y) (newHalves (e.I i) (e.P i) (e.at' i X Y))) =
      (List.range (cnt Y).c).map (e.coin (1 - i)) := gy.coins
    have hl2 : (cnt X).l + 1 ≤ (cnt Y).c := hl.2
    have hl1 : (cnt X).l < 5 := hl.1
    unfold Inputs.myLevel
    simp only [ev_bind, ev_pure, hcs]
    rw [show (e.I i).me = i from rfl, second_fullc (δ := δ) K.causal H.old i (by
        rw [halves_with, hh, show Cnt.halves e.T (cnt X) (cnt Y) = 0 by omega, ← e1]; exact (List.append_nil _).trans gx.halves)
      (by rw [← e2]; exact gy.halves), (K.causal.2.2 F M (e.I i) (e.P i) _ (e.full i)).2.1, getD_map_range _ (by omega)]
    have e0 : (e.coin (1 - i) 0).1 = (e.coins i).1 := by simp only [coin, other_other]; rfl
    rw [e0]
    refine field_levelReads F _ _ _ _ _ _ _ _ _ _ _ fun k hk => ?_
    have hk' : k.val < (cnt X).l := by
      have : k.val < (five (cnt X).l).val := hk
      rwa [five_val hl.1] at this
    rw [getD_map_range _ (by omega)]
    simp only [coin, other_other, shown, points]
    rw [if_neg (by intro e5; have := congrArg Fin.val e5; rw [five_val (by omega)] at this; simp at this)]
    refine congrArg (fun x => (((e.seed (pieceOf (1 - i)) e.sd).coins i).2 x).1) (Fin.ext ?_)
    show (five (k.val + 1)).val - 1 = k.val
    rw [five_val (by omega)]; rfl
theorem goodc_trc (K : Known) (H : e.Honest o) {k : ℕ} (hk : k ≤ e.T + 12) :
    e.Goodc o j δ (who k) (e.trc o j (addLast e.T δ) k).1 ∧ e.Goodc o j δ (1 - who k) (e.trc o j (addLast e.T δ) k).2 := by
  induction k with
  | zero => rw [trc_zero]; exact ⟨⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨gx, gy⟩ := ih (by omega)
    rw [trc_succ]
    refine ⟨gy, ?_⟩
    rw [who, other_other]
    refine gx.next K H gy ?_ ?_ <;> rw [cnt_trc₁ o e (shapely_addLast _ _), cnt_trc₂ o e (shapely_addLast _ _)]
    exacts [(e.turn_at (by omega)).2.1, e.levelTurn.1 k (by omega)]

/-- Each body of signer `j` before its fifth level is taken. -/
theorem takenc_early (H : e.Honest o) {k : ℕ} (hk : k < e.T + 9 + j.val) (hj : who k = j) :
    e.Takenc o j (addLast e.T δ) k := by
  have hm := j.isLt
  have ht := e.turn_at (k := k) (by omega)
  have c1 := cnt_trc₁ o e (j := j) (shapely_addLast e.T δ) k
  have c2 := cnt_trc₂ o e (j := j) (shapely_addLast e.T δ) k
  rw [Takenc, e.bodyc_own o hj]
  refine takes_addLast o _ _ _ (takes_of H (by rw [c1, c2]; exact ht.1) (by rw [c1, c2]; exact ht.2.1) fun h4 => ?_) ?_
  · exact absurd (c1 ▸ h4) ((e.levelTurn.2 _ hm).2.2.2 k hk ((who_iff _ _).1 hj))
  · rw [next_fin, if_neg]
    rw [sendsEnd_iff]
    show ¬ Cnt.End (cnt (e.trc o j (addLast e.T δ) k).1) (cnt (e.trc o j (addLast e.T δ) k).2)
    rw [c1, c2, ht.2.2.2.2.2.2.1]
    omega
/-- The body with the fifth level is taken only if the test passes on the tables with the difference. -/
theorem passes_of_takenc (K : Known) (H : e.Honest o) (h : e.Takenc o j (addLast e.T δ) (e.T + 9 + j.val)) :
    PassesAt (e.u j).1 (e.u j).2.1 (e.vc j δ).2.1 (e.u j).2.2 (e.vc j δ).2.2 ((e.seed (pieceOf j) e.sd).proof j)
      ((e.seed 2 e.sd).proof j 0) (ev o (weightsOf (e.coins j).1)) (points (e.coins j)) := by
  have hm := j.isLt
  obtain ⟨t1, t2, t3, -⟩ := e.levelTurn.2 _ hm
  obtain ⟨t4, t5⟩ := e.levelTurn.1 _ (by omega) t3
  have hj := (who_iff _ _).2 t1
  have c1 := cnt_trc₁ o e (j := j) (shapely_addLast e.T δ) (e.T + 9 + j.val)
  have c2 := cnt_trc₂ o e (j := j) (shapely_addLast e.T δ) (e.T + 9 + j.val)
  obtain ⟨gx, gy⟩ := goodc_trc (j := j) (δ := δ) K H (k := e.T + 9 + j.val) (by omega)
  have gn := (goodc_trc (j := j) (δ := δ) K H (k := e.T + 9 + j.val + 1) (by omega)).2.levels (by rw [who, other_other, hj])
  rw [cnt_trc₂ o e (shapely_addLast _ _), turn_succ, trc_succ] at gn
  simp only [Cnt.next, if_pos t3, t2, List.filterMap_append] at gn
  rw [hj] at gx gy
  have l4 : (Inputs.levelsIn (e.heard o j (addLast e.T δ) (e.T + 9 + j.val))).length = 4 := (congrArg Cnt.l c1).trans t2
  obtain ⟨lv, hlv⟩ : ∃ lv, (e.bodyc o j (addLast e.T δ) (e.T + 9 + j.val)).level = some lv := by
    rw [e.bodyc_own o hj]
    exact ⟨_, (next_level o _ _ _).trans (if_pos ((sendsLevel_iff _).2 (by rw [← c1, ← c2] at t3; exact t3)))⟩
  have pass := (h.2.2.2.2.2.1 lv hlv).2.2 l4
  rw [show Inputs.levelsIn (e.heard o j (addLast e.T δ) (e.T + 9 + j.val)) ++ [lv] =
    (List.range 5).map fun x => e.levelc o j δ (five x) by rw [← gn]; simp [hlv]; rfl] at pass
  unfold Inputs.otherPasses at pass
  simp only [ev_bind, ev_pure] at pass
  rw [show (e.I (1 - j)).other = j from other_other j, second_fullc (δ := δ) (j := j) K.causal H.old (1 - j)
    (st := e.heard o j (addLast e.T δ) (e.T + 9 + j.val))
    (gy.halves.trans (by rw [c2, t5])) (gx.halves.trans (by rw [c1, t4, other_other])), H.pair j] at pass
  have e3 : (fun i : Fin 5 => ((List.range 5).map fun x => e.levelc o j δ (five x)).getD i 0) = e.levelc o j δ := by
    funext i
    rw [getD_map_range _ i.isLt]
    congr 1
    exact Fin.ext (five_val i.isLt)
  have sh : (e.vc j δ).1 = (e.u j).1 := (K.lanes.1 e.rq _ _ (K.sizes.1 ((e.I j).loc (e.P j) (e.full j)) j
    (fun s k c => ((e.I j).indices (e.fullc j δ j) s k c).2) ((e.I j).openedOn (e.fullc j δ j))
    ((e.I j).sentOn (e.fullc j δ j) (decide (j = (e.I j).me)))).2.2.2).trans (shape_u K j).symm
  rw [e3, sh] at pass
  exact pass
end Ex
end Nunatak.Engine.Delivery
