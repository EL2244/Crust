import Refine.GyreHelpedBatch.Proof.EngineBase
import GyreHelped.Engine.Proof.Check.Bounded
/-! # The model's plan, node by node -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## Views -/
section
variable {κ : ℕ} {α : Type}
theorem run_append (c : Plan κ Fq α) (V W : List (Input κ)) : c.run (V ++ W) = (c.run V).run W := List.foldl_append
theorem takesIn_append (V W : List (Input κ)) : takesIn (V ++ W) = takesIn V + takesIn W := by simp [takesIn]
theorem coversUsed_taken (V : List (Input κ)) : coversUsed (V ++ [.taken]) = 0 := by simp [coversUsed]
theorem coversUsed_shown (V : List (Input κ)) (o) : coversUsed (V ++ [.shown o]) = coversUsed V + o.length := by
  simp [coversUsed, add_comm]
theorem coversUsed_echoed (V : List (Input κ)) : coversUsed (V ++ [.echoed]) = coversUsed V := by simp [coversUsed]
theorem coversUsed_listed (V : List (Input κ)) (p) : coversUsed (V ++ [.listed p]) = coversUsed V := by simp [coversUsed]
theorem coversUsed_coin (V : List (Input κ)) (r) : coversUsed (V ++ [.coin r]) = coversUsed V := by simp [coversUsed]
/-- The echoes passed in a view. -/
def echoesIn (V : List (Input κ)) : ℕ := V.countP (· matches .echoed)
/-- The last coin of a view. -/
def lastCoin (V : List (Input κ)) : List Fq := ((V.filterMap fun | .coin r => some (ofFn r) | _ => none).getLast?).getD []
end

/-! ## Folds -/
def chunksOf (len : ℕ) : ℕ := if 16 < len then 16 else max len 1
def loOf (len : ℕ) : ℕ := if 16 < len then 1 else 0
/-- The count of shown nodes. -/
def shownOf (len : ℕ) : ℕ := 2 * chunksOf len - 2 * loOf len
theorem chunks_range (len : ℕ) : 1 ≤ chunksOf len ∧ chunksOf len ≤ 16 ∧ loOf len ≤ 1 := by
  unfold chunksOf loOf; split_ifs <;> omega
theorem shownNodes_eq {K lo : ℕ} (hK : 1 ≤ K) (hlo : lo ≤ 1) :
    shownNodes K lo = (List.range (2 * K - 2 * lo)).map fun p => if p + lo < K then p + lo else p + lo + 1 := by
  have e : List.range' lo (2 * K + 1 - 2 * lo) = List.range' lo (K - lo) ++ K :: List.range' (K + 1) (K - lo) := by
    have : 2 * K + 1 - 2 * lo = (K - lo) + (1 + (K - lo)) := by omega
    rw [this, ← List.range'_append_1, show lo + (K - lo) = K by omega, add_comm 1, List.range'_succ]
  rw [shownNodes, e, List.filter_append, List.filter_cons_of_neg (by simp), List.filter_eq_self.2, List.filter_eq_self.2]
  · refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_range', List.getElem_range']
    split_ifs <;> omega
  · intro a ha; simp at ha ⊢; omega
  · intro a ha; simp at ha ⊢; omega
theorem shownNodes_count {K lo : ℕ} (hK : 1 ≤ K) (hlo : lo ≤ 1) : (shownNodes K lo).length = 2 * K - 2 * lo := by
  simp [shownNodes_eq hK hlo]
theorem flatMap_sixteen {β : Type} (n : ℕ) (F : ℕ → Fin 16 → β) :
    (List.range n).flatMap (fun p => ofFn (F p)) = (List.range (16 * n)).map fun t => F (t / 16) (.ofNat 16 t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.flatMap_singleton]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < 16 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    congr 1
    · omega
    · exact Fin.ext (by simp only [Fin.ofNat]; omega)
theorem prodShow_value' (ab : List (Ext Fq × Ext Fq)) (l : Fq) (k : Fin 16) :
    (prodShow ab l k).value = (ab.map fun p => p.1.mul p.2).sum k - l := by
  have key : ((ab.flatMap fun p => (List.finRange 16).map fun i => ((if i ≤ k then 1 else 5 : Fq) • p.1 i, p.2 (k - i))).map
      fun p => p.1 * p.2).sum = (ab.map fun p => p.1.mul p.2).sum k := by
    induction ab with
    | nil => rfl
    | cons p ab ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, Pi.add_apply]
      congr 1
  rw [prodShow, Show.value, key, sub_eq_add_neg]
theorem atNode_congr {K lo len : ℕ} {u u' : ℕ → Ext Fq} {a a' : Ext Fq} (h : ∀ i < len, u i = u' i) (ha : lo = 0 → a = a') (x p) :
    atNode K lo len u a x p = atNode K lo len u' a' x p := by
  unfold atNode interp
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  simp only [chunk]
  have := (Finset.mem_Ico.1 hc).1
  split_ifs with h1 h2
  · exact ha (by omega)
  · exact h _ h2
  · rfl
theorem getD_range {β : Type} [Zero β] (u : ℕ → β) {n i : ℕ} (h : i < n) : ((List.range n).map u).getD i 0 = u i := by
  simp [List.getD_eq_getElem?_getD, h]

variable {g : Geometry} {α : Type} (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (τ' : ℕ → Fq)
/-- The claim before fold `f`, with the places `i` of the tape and `j` of the covers. -/
structure Claim where (fuel f i j len : ℕ) (u v : ℕ → Ext Fq) (z : Ext Fq)
namespace Claim
variable (c : Claim) (last : ℕ → Ext Fq → Ext Fq → Ext Fq → Plan g.κ Fq α)
def a : Ext Fq := if 16 < c.len then 0 else Ext.read τ' c.i
def b : Ext Fq := if 16 < c.len then 0 else Ext.read τ' (c.i + 16)
def start : ℕ := if 16 < c.len then c.i else c.i + 32
def plan : Plan g.κ Fq α := foldsTo g pub τ' last (c.fuel + 1) c.f c.i c.len c.u c.v c.z
/-- The claim after the fold, at the coin `r` and on the kept values `H`. -/
def next (κ : ℕ) (H : List (Ext Fq)) (r : Ext Fq) : Claim :=
  ⟨c.fuel - 1, c.f + 1, c.start + 16 * shownOf c.len + coinShares κ, c.j + 16 * shownOf c.len, entries (chunksOf c.len) (loOf c.len) c.len,
    atNode (chunksOf c.len) (loOf c.len) c.len c.u (c.a τ') r, atNode (chunksOf c.len) (loOf c.len) c.len c.v (c.b τ') r,
    claimAt (chunksOf c.len) (loOf c.len) H c.z r⟩
/-- The plan after the fold's coin. -/
def tossed (H : List (Ext Fq)) (r : Ext Fq) : Plan g.κ Fq α :=
  let d := c.next τ' g.κ H r
  if IsNode (loOf c.len) (2 * chunksOf c.len + 1 - 2 * loOf c.len) r then .stop
  else if 16 < c.len then foldsTo g pub τ' last c.fuel d.f d.i d.len d.u d.v d.z else last d.i (d.u 0) (d.v 0) d.z
/-- The plan at the fold's coin. -/
def opens (H : List (Ext Fq)) : Plan g.κ Fq α :=
  coinPlan g τ' (c.start + 16 * shownOf c.len) (.coin (c.f + 1)) (c.tossed pub τ' last H)
/-- The kept values after the lanes `o`. -/
def keptOf (o : List (Fin g.κ → Fq)) : List Fq :=
  (List.range (16 * shownOf c.len)).map fun t => kept pub (τ' (c.start + t)) (o.getD t 0)
end Claim
/-- Sixteen values to an element. -/
def coinsOf (n : ℕ) (l : List Fq) : List (Ext Fq) := (List.range n).map fun p => Ext.read (l.getD · 0) (16 * p)

theorem fold_eq (f K lo : ℕ) (a b : Ext Fq) (i len : ℕ) (u v : ℕ → Ext Fq) (z : Ext Fq)
    (k : ℕ → Ext Fq → (ℕ → Ext Fq) → (ℕ → Ext Fq) → Ext Fq → Plan g.κ Fq α) (hK : 1 ≤ K) (hlo : lo ≤ 1) :
    ∃ V, fold g pub τ' f K lo a b i len u v z k = .show V (fun o => .echo <| coinPlan g τ' (i + 16 * (2 * K - 2 * lo)) (.coin (f + 1))
      fun r => if IsNode lo (2 * K + 1 - 2 * lo) r then .stop else k (i + 16 * (2 * K - 2 * lo) + coinShares g.κ) r
        (atNode K lo len u a r) (atNode K lo len v b r) (claimAt K lo (coinsOf (2 * K - 2 * lo)
          ((List.range (16 * (2 * K - 2 * lo))).map fun t => kept pub (τ' (i + t)) (o.getD t 0))) z r)) ∧
      V.map Show.value = (List.range (16 * (2 * K - 2 * lo))).map fun t =>
        (inners K lo len u v a b).getD (t / 16) 0 (.ofNat 16 t) - τ' (i + t) := by
  have hl := shownNodes_count hK hlo
  refine ⟨(shownNodes K lo).flatMap fun (c : ℕ) => List.ofFn fun kk : Fin 16 =>
      prodShow ((List.range (entries K lo len)).map fun p => (atNode K lo len u a (.of ((c : ℕ) : Fq)) p, atNode K lo len v b (.of ((c : ℕ) : Fq)) p))
        (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk)) kk, ?_, ?_⟩
  · unfold GyreHelped.Engine.fold
    simp only []
    congr 1
    funext o
    rw [show ((List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)).length = 2 * K - 2 * lo from hl]
    refine congrArg Plan.echo (congrArg (coinPlan g τ' _ _) (funext fun r => ?_))
    refine if_congr Iff.rfl rfl (congrArg (k _ r _ _) ?_)
    have key (c : ℕ) (h1 : lo ≤ c) (h2 : c < lo + (2 * K + 1 - 2 * lo)) (h3 : c ≠ K) :
        (coinsOf (2 * K - 2 * lo) ((List.range (16 * (2 * K - 2 * lo))).map fun t => kept pub (τ' (i + t)) (o.getD t 0))).getD
          (if c < K then c - lo else c - lo - 1) 0 = fun kk : Fin 16 => kept pub (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk))
            (o.getD (16 * (if c < K then c - lo else c - lo - 1) + kk) 0) := by
      have hp : (if c < K then c - lo else c - lo - 1) < 2 * K - 2 * lo := by split_ifs <;> omega
      generalize (if c < K then c - lo else c - lo - 1) = p at hp
      rw [coinsOf, getD_range _ hp]
      funext kk
      have := kk.2
      rw [Ext.read, getD_range _ (by omega), add_assoc]
    unfold claimAt interp
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hc
    congr 1
    by_cases e : c = K
    · simp only [e, if_true]
      congr 1
      refine Finset.sum_congr rfl fun c' hc' => ?_
      obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hc'
      exact (key c' (by omega) (by omega) (by omega)).symm
    · simp only [e, if_false]
      exact (key c h1 h2 e).symm
  · rw [inners, shownNodes_eq hK hlo, List.flatMap_map, List.map_flatMap, List.map_map]
    simp only [List.map_ofFn]
    rw [flatMap_sixteen]
    refine List.map_congr_left fun t ht => ?_
    have ht : t < 16 * (2 * K - 2 * lo) := List.mem_range.1 ht
    rw [getD_range _ (by omega), Function.comp, Function.comp, prodShow_value', List.map_map]
    have : (Fin.ofNat 16 t).val = t % 16 := rfl
    congr 2
    split_ifs <;> omega
theorem Claim.plan_eq (c : Claim) (last : ℕ → Ext Fq → Ext Fq → Ext Fq → Plan g.κ Fq α) :
    ∃ V, c.plan pub τ' last = .show V (fun o => .echo (c.opens pub τ' last (coinsOf (shownOf c.len) (c.keptOf pub τ' o)))) ∧
      V.map Show.value = (List.range (16 * shownOf c.len)).map fun t =>
        (inners (chunksOf c.len) (loOf c.len) c.len c.u c.v (c.a τ') (c.b τ')).getD (t / 16) 0 (.ofNat 16 t) - τ' (c.start + t) := by
  obtain ⟨h1, -, h3⟩ := chunks_range c.len
  obtain ⟨V, e, hV⟩ := fold_eq pub τ' c.f (chunksOf c.len) (loOf c.len) (c.a τ') (c.b τ') c.start c.len c.u c.v c.z
    (fun i' _ u' v' z' => if 16 < c.len then foldsTo g pub τ' last c.fuel (c.f + 1) i' (entries (chunksOf c.len) (loOf c.len) c.len) u' v' z'
      else last i' (u' 0) (v' 0) z') h1 h3
  refine ⟨V, Eq.trans ?_ e, hV⟩
  by_cases h : 16 < c.len <;>
    simp only [Claim.plan, foldsTo, Claim.a, Claim.b, Claim.start, chunksOf, loOf, entries, h, if_true, if_false, one_ne_zero] <;> rfl

/-! ## Counts -/
/-- The kept values of the folds of a schedule. -/
def keptBy (s : List ℕ) : ℕ := (s.dropLast.map fun K => 2 * K - 2).sum + (s.getLast?.map (2 * ·)).getD 0
theorem checkCounts_eq (κ pairs : ℕ) : checkCounts κ pairs = (((scheduleTo 8 pairs).length + 1) * coinShares κ +
    16 * keptBy (scheduleTo 8 pairs) + 32 + 16, 16 * keptBy (scheduleTo 8 pairs)) := by
  rw [← schedule_min]; rfl
theorem schedule_open {fuel len : ℕ} (h : 16 < len) : scheduleTo (fuel + 1) len = 16 :: scheduleTo fuel ((len + 15) / 16) := by
  rw [scheduleTo, if_pos h]
theorem schedule_last {fuel len : ℕ} (h : ¬ 16 < len) : scheduleTo (fuel + 1) len = [max len 1] := by rw [scheduleTo, if_neg h]
theorem schedule_ne (fuel len : ℕ) : scheduleTo (fuel + 1) len ≠ [] := by rw [scheduleTo]; split_ifs <;> simp
theorem keptBy_cons {s : List ℕ} (h : s ≠ []) : keptBy (16 :: s) = 30 + keptBy s := by
  obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [keptBy, List.getLast?_cons_cons]; omega
theorem schedule_most : ∀ fuel len, (scheduleTo fuel len).length ≤ fuel ∧ keptBy (scheduleTo fuel len) ≤ 32 * fuel
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | fuel + 1, len => by
    by_cases h : 16 < len
    · obtain ⟨h1, h2⟩ := schedule_most fuel ((len + 15) / 16)
      rw [schedule_open h]
      cases fuel with
      | zero => simp [scheduleTo, keptBy]
      | succ n => rw [keptBy_cons (schedule_ne _ _)]; simp only [List.length_cons]; omega
    · rw [schedule_last h]; simp [keptBy]; omega
theorem coinShares_le {κ : ℕ} (h : 1 ≤ κ) : coinShares κ ≤ 16 := by
  unfold coinShares
  exact Nat.div_le_of_le_mul (by rcases κ with _ | κ; omega; omega)
theorem checkCounts_le {κ : ℕ} (h : 1 ≤ κ) (pairs : ℕ) : (checkCounts κ pairs).1 ≤ 2 ^ 13 ∧ (checkCounts κ pairs).2 ≤ 2 ^ 13 := by
  obtain ⟨h1, h2⟩ := schedule_most 8 pairs
  have := coinShares_le h
  have : ((scheduleTo 8 pairs).length + 1) * coinShares κ ≤ 9 * 16 := Nat.mul_le_mul (by omega) this
  rw [checkCounts_eq]; constructor <;> simp only <;> omega

/-! ## The check -/
/-- The plan at the first coin. -/
def opening (n : ℕ) (τ : ℕ → Fq) (l : List (Show Fq × Fq)) (k : Plan g.κ Fq α) : Plan g.κ Fq α :=
  coinPlan g τ' 0 (.coin 0) fun γ => Claim.plan pub τ' ⟨7, 0, coinShares g.κ, 0, pairsOf l, ((lefts l γ).getD · 0),
    ((rights l).getD · 0), total l γ⟩ fun i F G H => lastOpen g n τ τ' i F G H k
variable {pub}
theorem Logged.parts {l log} (h : Logged pub l log) : l.length = log.length ∧ pairsOf l = (log.map (·.1.pairs.length)).sum ∧
    rights l = (log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten ∧
    ∀ γ : Ext Fq, lefts l γ = (log.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten ∧
      total l γ = (log.mapIdx fun t x => (γ.pow (t + 1)).scale (pub x.2 - x.1.lin)).sum := by
  obtain ⟨hl, h⟩ := List.forall₂_iff_get.1 h
  simp only [List.get_eq_getElem] at h
  refine ⟨hl, ?_, ?_, fun γ => ⟨?_, ?_⟩⟩
  · rw [pairsOf]; congr 1
    exact List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp only [List.getElem_map]; rw [(h i (by simpa using h1) (by simpa using h2)).1]
  · rw [rights]; congr 1
    exact List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp only [List.getElem_map]; rw [(h i (by simpa using h1) (by simpa using h2)).1]
  · rw [lefts]; congr 1
    exact List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp only [List.getElem_mapIdx]; rw [(h i (by simpa using h1) (by simpa using h2)).1]
  · rw [total]; congr 1
    exact List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp only [List.getElem_mapIdx]; rw [(h i (by simpa using h1) (by simpa using h2)).2]
theorem check_eq {l log} (h : Logged pub l log) (n : ℕ) (τ : ℕ → Fq) (k : Plan g.κ Fq α) (h1 : n + l.length ≤ 2 ^ 24) :
    check g pub n τ τ' log k = if 16 ^ 8 < pairsOf l then .stop else .deal (checkCounts g.κ (pairsOf l)).1
      (checkCounts g.κ (pairsOf l)).2 (.echo (.take (.echo (opening pub τ' n τ l k)))) := by
  obtain ⟨e1, e2, e3, e4⟩ := h.parts
  simp only [check_to]
  unfold checkTo opening Claim.plan
  simp only [← e1, ← e2, ← e3, ← (e4 _).1, ← (e4 _).2, show ¬ 2 ^ 24 < n + l.length by omega, false_or]
theorem lefts_count (l) (γ) : (lefts l γ).length = pairsOf l := by
  rw [lefts, pairsOf, List.length_flatten]; congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem rights_as (l) : rights l = (l.flatMap fun s : Show Fq × Fq => s.1.pairs.map (·.2)).map Ext.of := by
  simp [rights, List.flatMap_def, List.map_flatten, Function.comp_def]
theorem rights_length (l) : (rights l).length = pairsOf l := by
  simp [rights, pairsOf, List.length_flatten, Function.comp_def]
end Refine.GyreHelpedBatch
