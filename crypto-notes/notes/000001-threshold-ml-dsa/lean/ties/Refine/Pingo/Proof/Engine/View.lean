import Refine.Pingo.Proof.Engine.Sizes
import Refine.Pingo.Proof.Claim
import Pingo.Engine.Proof.Struct
import Pingo.Engine.Proof.CircuitReads
/-! # The model's step on a view -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch)
open Engine.Setting (last replies claim toward shownCoins points keep IsLevel reply coins weight)
open Engine.Proof
variable {Γ : Family} {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ}

theorem filter_step {α : Type} (f : α → ℕ) (r : ℕ) : ∀ l : List α, l.Pairwise (fun a b => f a ≤ f b) →
    l.filter (f · ≤ r + 1) = l.filter (f · ≤ r) ++ l.filter (f · = r + 1)
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := filter_step f r l h2
    by_cases c : f a ≤ r
    · simp [List.filter_cons, c, show f a ≤ r + 1 by omega, show f a ≠ r + 1 by omega, ih]
    · have e : l.filter (f · ≤ r) = [] := List.filter_eq_nil_iff.2 fun b hb => by have := h1 b hb; simp; omega
      rw [e] at ih
      by_cases d : f a = r + 1 <;> simp [List.filter_cons, c, d, ih, e]
      omega
theorem order_sorted : (Rig.circuit Γ).order.Pairwise fun a b => (Rig.circuit Γ).round a ≤ (Rig.circuit Γ).round b := by
  refine List.pairwise_flatMap.2 ⟨fun r _ => List.pairwise_of_forall_mem_list fun a ha b hb => ?_,
    (List.pairwise_lt_range' (s := 1) (n := 25)).imp fun h a ha b hb => ?_⟩
  · exact ((of_decide_eq_true (List.mem_filter.1 ha).2).trans (of_decide_eq_true (List.mem_filter.1 hb).2).symm).le
  · exact ((of_decide_eq_true (List.mem_filter.1 ha).2).trans_lt (h.trans_eq (of_decide_eq_true (List.mem_filter.1 hb).2).symm)).le
theorem sum_range' {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) : ((List.range n).map g).sum = ∑ k ∈ range n, g k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem zipIdx_nodup {α β : Type} [BEq α] [LawfulBEq α] {o : List α} (h : o.Nodup) (r : α → β) :
    (o.map r).zipIdx = o.map fun q => (r q, o.idxOf q) :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [h.idxOf_getElem]

/-- The view after a reply that is read. -/
def after (L : R.G.Lay) (v : R.G.View) (e : Bytes) : R.G.View :=
  v.snoc (keep L (v.len + 1) (R.decode L.atts.length (v.len + 1) e)) (R.chain (.chain (v.len + 1) v.now e)).2 (R.chain (.chain (v.len + 1) v.now e)).1
def Fits (Γ : Family) (n r : ℕ) (e : Bytes) : Prop := e.length = (width Γ n r + 7) / 8 ∧ number e < 2 ^ width Γ n r
theorem stepOn_lt {v : R.G.View} (hv : v.len < last L) (e : Bytes) : R.stepOn L v e = if Fits Γ L.atts.length (v.len + 1) e then
    if IsLevel L (v.len + 1) ∧ Engine.IsNode R.τ.byte ((R.chain (.chain (v.len + 1) v.now e)).2 0) then .error .Test
    else .ok (.inl (after L v e, R.said L (after L v e))) else .error .Malformed := by
  unfold Rig.stepOn
  rw [if_pos hv]
  by_cases c : Fits Γ L.atts.length (v.len + 1) e
  · have r : R.G.read L (v.len + 1) e = some (R.decode L.atts.length (v.len + 1) e) := if_pos c
    rw [if_pos c, sure_pure (a := if IsLevel L (v.len + 1) ∧ Engine.IsNode R.τ.byte ((R.chain (.chain (v.len + 1) v.now e)).2 0) then none
      else some (after L v e)) (by unfold Engine.Setting.advance; rw [r]; rfl), r]
    split_ifs <;> simp_all
  · have r : R.G.read L (v.len + 1) e = none := if_neg c
    rw [if_neg c, sure_pure (a := none) (by unfold Engine.Setting.advance; rw [r]; rfl), r]
    simp
theorem after_len (v : R.G.View) (e) : (after L v e).len = v.len + 1 := snoc_len ..
theorem after_mine (v : R.G.View) (e) : mine R L (after L v e) = mine R L v := rfl
theorem after_now (v : R.G.View) (e) : List.ofFn (after L v e).now =
    read (stream cshake "pingo/coin-chain" [two (v.len + 1), List.ofFn v.now, e]) 0 64 := by
  rw [after, snoc_now]
  refine List.ext_getElem (by simp [Mldsa.read]) fun i h1 h2 => ?_
  simp only [Rig.chain, List.getElem_ofFn, fix]
  rw [List.getD_eq_getElem _ _ h2]
theorem after_reply (v : R.G.View) (e) : reply (after L v e).seen (v.len + 1) = keep L (v.len + 1) (R.decode L.atts.length (v.len + 1) e) := by
  rw [after, snoc_seen, ← seen_length, reply_snoc]
theorem after_coins (v : R.G.View) (e) : coins (after L v e).seen (v.len + 1) = (R.chain (.chain (v.len + 1) v.now e)).2 := by
  rw [after, snoc_seen, ← seen_length, coins_snoc]

variable (c : Ctx R L p n)
include c
theorem Ctx.reads : (Rig.circuit Γ).Reads := Wires.coin_reads ((by decide : ∀ r ∈ Coin.rows.take 10, r.nE ≤ 21) _ c.parts.row.2)
theorem Ctx.ofNat_val {k : ℕ} (h : k < n) : (Fin.ofNat (2 ^ 16) k).val = k := Nat.mod_eq_of_lt (h.trans_le c.most)
theorem Ctx.mem {k : ℕ} (h : k < n) : Fin.ofNat _ k ∈ L.atts := by rw [c.atts]; exact List.mem_map_of_mem (List.mem_range.2 h)
theorem Ctx.idx {k : ℕ} (h : k < n) : L.atts.idxOf (Fin.ofNat _ k) = k := by
  have l : k < L.atts.length := c.len ▸ h
  have : L.atts[k] = Fin.ofNat _ k := by simp [c.atts]
  rw [← this, L.nodup.idxOf_getElem]
theorem Ctx.old (v : R.G.View) (e) (a q) (h : (Rig.circuit Γ).round q ≤ v.len) : replies (after L v e).seen a q = replies v.seen a q := by
  rw [after, snoc_seen]; exact replies_append (G := R.G) c.reads _ _ a (by rwa [seen_length])
theorem Ctx.new (v : R.G.View) (e) {j q} (h : (sentIn Γ (v.len + 1))[j]? = some q) {k} (hk : k < n) :
    (pointsOf R L (after L v e)).e k q = ((number e).testBit (j * n + k)).toNat := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have r : (Rig.circuit Γ).round (sentIn Γ (v.len + 1))[j] = v.len + 1 := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem hj)).2
  show (reply (after L v e).seen ((Rig.circuit Γ).round _)).1 _ _ = _
  rw [r, after_reply]
  refine (if_pos ⟨r, c.mem hk⟩).trans ?_
  simp only [Rig.decode]
  rw [(show (sentIn Γ (v.len + 1)).Nodup from c.reads.1.filter _).idxOf_getElem, c.len, c.ofNat_val hk]
theorem Ctx.row_old (v : R.G.View) (e) (q) (h : (Rig.circuit Γ).round q ≤ v.len) :
    rowOf R (pointsOf R L (after L v e)) q = rowOf R (pointsOf R L v) q := by
  have u (k x) (hx : (Rig.circuit Γ).Uses q x) : (pointsOf R L (after L v e)).e k x = (pointsOf R L v).e k x :=
    c.old v e _ x ((c.reads.2.2.2.2 q x hx).le.trans h)
  refine Prod.ext (List.map_congr_left fun t ht => Prod.ext (funext fun k => ?_) (funext fun k => ?_)) (funext fun k => ?_)
  · exact wire_congr fun x hx => u k x (.inl ⟨t, ht, .inl hx⟩)
  · exact wire_congr fun x hx => u k x (.inl ⟨t, ht, .inr hx⟩)
  · exact congrArg₂ (· + ·) (congrArg (· + _) (linear_congr (u k))) (congrArg _ (c.old v e _ q h))
theorem Ctx.claim_old (v : R.G.View) (e) {i} (h : 25 + i ≤ v.len) (I) : claim L (after L v e).seen I i = claim L v.seen I i := by
  rw [after, snoc_seen]; exact claim_append (G := R.G) c.reads L _ _ I (by rwa [seen_length])
theorem Ctx.coins_old (v : R.G.View) (x) (h : 25 ≤ v.len) : shownCoins (after L v x).seen = shownCoins v.seen :=
  funext fun a => congrArg Engine.number (funext fun l => c.old v x a _ ((c.reads.2.2.2.1 _).2.trans h))
theorem Ctx.all : ((Rig.circuit Γ).order.filter fun q => (Rig.circuit Γ).round q ≤ 25) = (Rig.circuit Γ).order :=
  List.filter_eq_self.2 fun q _ => decide_eq_true (c.reads.2.2.2.1 q).2
theorem Ctx.batch_eq (v : R.G.View) (w : ℕ → ℕ → R.τ.E)
    (hw : ∀ q, ∀ k < n, w ((Rig.circuit Γ).order.idxOf q) k = weight L v.seen q (.ofNat _ k)) :
    batchOf R.τ n ((Rig.circuit Γ).order.map (rowOf R (pointsOf R L v))) w (mine R L v).last = claim L v.seen (mine R L v) 0 := by
  have e : (((Rig.circuit Γ).order.map (rowOf R (pointsOf R L v))).zipIdx.flatMap fun x => x.1.1.flatMap fun t =>
      (List.range n).map fun a => (w x.2 a * t.1 a, t.2 a)) = (Engine.Setting.pairs L).map fun y =>
        (weight L v.seen y.1.1 y.2 * R.G.circ.wire ((mine R L v).x y.2) ((mine R L v).μ y.2) (replies v.seen y.2) y.1.2.1,
          R.G.circ.wire ((mine R L v).x y.2) ((mine R L v).μ y.2) (replies v.seen y.2) y.1.2.2) := by
    rw [zipIdx_nodup c.reads.1, Engine.Setting.pairs, Engine.Circuit.products, List.flatMap_map, List.flatMap_assoc, List.map_flatMap]
    refine List.flatMap_congr fun q _ => ?_
    simp only [rowOf, List.flatMap_map, List.map_flatMap, c.atts, List.map_map]
    refine List.flatMap_congr fun t _ => List.map_congr_left fun k hk => ?_
    rw [hw q k (List.mem_range.1 hk)]; rfl
  simp only [batchOf, e, Engine.Setting.claim, Engine.Setting.batch, List.length_map, List.getElem?_map]
  congr 1
  · funext i; cases (Engine.Setting.pairs L)[i]? <;> rfl
  · funext i; cases (Engine.Setting.pairs L)[i]? <;> rfl
  · rw [zipIdx_nodup c.reads.1, List.map_map, ← List.sum_toFinset _ c.reads.1,
      show (Rig.circuit Γ).order.toFinset = Finset.univ from Finset.eq_univ_of_forall fun q => List.mem_toFinset.2 (c.reads.2.1 q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Eq.trans ?_ (@List.sum_toFinset _ _ (fun a b => propDecidable (a = b)) _ _ _ L.nodup).symm
    rw [c.atts, List.map_map, sum_range']
    exact Finset.sum_congr rfl fun k hk => by
      show w _ k * _ = _
      rw [hw q k (Finset.mem_range.1 hk)]; rfl
theorem Ctx.level (v : R.G.View) {i m : ℕ} (hi : i < Engine.levels (batch Γ n)) (hm : m < 14) : (mine R L v).level (i + 1) (m + 1) =
    R.π.point (fun U => R.τ.get (read (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U)
      (8 * (rowsBelow Γ 26 * wide n + 4 * (offset Γ n i + m))) 32)) R.K.j := by
  have t : i < R.G.top := by
    have a : n ≤ @Fintype.card R.G.Att R.G.att := c.len ▸ @List.Nodup.length_le_card _ R.G.att _ L.nodup
    unfold Engine.Setting.top
    generalize @Fintype.card R.G.Att R.G.att = N at a ⊢
    exact hi.trans_le (Nat.clog_mono_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ a)))
  have f : rowsBelow Γ 26 = 94 + Γ.row.nE + (maskedPlaces Γ).length := by
    rw [rowsBelow, List.filter_eq_self.2 fun q _ => decide_eq_true (show _ < 26 from Nat.lt_succ_of_le (c.reads.2.2.2.1 q).2)]
  show R.π.point (fun U => Engine.entry (Engine.entry ((R.table L).draw v.pid (Engine.Setting.group L U)).level (i + 1 - 1)) (m + 1 - 1)) R.K.j = _
  refine congrArg (R.π.point · R.K.j) (funext fun U => ?_)
  simp only [Engine.entry, Nat.add_sub_cancel, dif_pos t, dif_pos hm, Rig.table, Rig.drawn, Ctx.ofGroup, c.len, f, offset]
  congr 2; ring
theorem Ctx.last_mask (v : R.G.View) : (mine R L v).last = R.π.point (fun U => R.τ.get (read (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U)
      (8 * (rowsBelow Γ 26 * wide n + 4 * offset Γ n (Engine.levels (batch Γ n)))) 32)) R.K.j := by
  have f : rowsBelow Γ 26 = 94 + Γ.row.nE + (maskedPlaces Γ).length := by
    rw [rowsBelow, List.filter_eq_self.2 fun q _ => decide_eq_true (show _ < 26 from Nat.lt_succ_of_le (c.reads.2.2.2.1 q).2)]
  show R.π.point (fun U => ((R.table L).draw v.pid (Engine.Setting.group L U)).last) R.K.j = _
  refine congrArg (R.π.point · R.K.j) (funext fun U => ?_)
  simp only [Rig.table, Rig.drawn, Ctx.ofGroup, c.len, f, offset]
  congr 2; ring

end Refine.Pingo.Eng
