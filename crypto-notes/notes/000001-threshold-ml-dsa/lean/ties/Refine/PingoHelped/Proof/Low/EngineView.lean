import Refine.Pingo.Proof.Engine.View
import Refine.PingoHelped.Proof.Low.EngineSizes
import Refine.PingoHelped.Statement.Engine
/-! # The model's step on a view -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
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

variable (c : Ctx R L p n)
include c
theorem Ctx.reads : (Rig.circuit Γ).Reads := Wires.coin_reads ((by decide : ∀ r ∈ PingoHelped.rows, r.nE ≤ 21) _ c.parts.row.2)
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

end Refine.PingoHelped.Eng
