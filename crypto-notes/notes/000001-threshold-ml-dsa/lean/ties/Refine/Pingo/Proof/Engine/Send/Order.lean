import Refine.Pingo.Proof.Engine.Sizes
import Refine.Pingo.Proof.Engine.Bits
import Pingo.Engine.Proof.CircuitReads
import Refine.Mldsa.Proof.Wipe
/-! # The order of places, and the points of drawn values -/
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
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch fairAt)
open Engine.Setting (last replies claim toward shownCoins points delta keep padOf termOf message send group pair)
namespace Sn
variable {Γ : Family}

theorem split_rounds {α : Type} (l : List α) (g : α → ℕ) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 25) : ∃ A B,
    ((List.range' 1 25).flatMap fun k => l.filter (g · = k)) = A ++ l.filter (g · = r) ++ B ∧ (∀ x ∈ A, g x < r) ∧ ∀ x ∈ B, r < g x := by
  have e : List.range' 1 25 = List.range' 1 (r - 1) ++ [r] ++ List.range' (r + 1) (25 - r) := by
    interval_cases r <;> rfl
  refine ⟨(List.range' 1 (r - 1)).flatMap fun k => l.filter (g · = k), (List.range' (r + 1) (25 - r)).flatMap fun k => l.filter (g · = k),
    by rw [e]; simp, fun x hx => ?_, fun x hx => ?_⟩ <;>
  · simp only [List.mem_flatMap, List.mem_range'_1, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨k, hk, -, rfl⟩ := hx
    omega
def allP (Γ : Family) : List (Rig.circuit Γ).P := Engine.Place.all Γ.row.active Γ.row.nE
theorem order_def : (Rig.circuit Γ).order = (List.range' 1 25).flatMap fun k => (allP Γ).filter ((Rig.circuit Γ).round · = k) := rfl
theorem round_mem {x} (h : x ∈ (Rig.circuit Γ).order) : 1 ≤ (Rig.circuit Γ).round x ∧ (Rig.circuit Γ).round x ≤ 25 := by
  rw [order_def] at h
  simp only [List.mem_flatMap, List.mem_range'_1, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨k, hk, -, e⟩ := h
  omega
theorem sent_def (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 25) : sentIn Γ r = (allP Γ).filter ((Rig.circuit Γ).round · = r) := by
  obtain ⟨A, B, e, hA, hB⟩ := split_rounds (allP Γ) (Rig.circuit Γ).round r h1 h2
  rw [sentIn, order_def, e, List.filter_append, List.filter_append, List.filter_eq_nil_iff.2 fun x hx => by simpa using (hA x hx).ne,
    (List.filter_eq_nil_iff (l := B)).2 fun x hx => by simpa using (hB x hx).ne', List.filter_filter]
  simp
theorem order_split (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 25) : ∃ A B, (Rig.circuit Γ).order = A ++ sentIn Γ r ++ B ∧
    (∀ x ∈ A, (Rig.circuit Γ).round x < r) ∧ ∀ x ∈ B, r < (Rig.circuit Γ).round x := by
  rw [sent_def r h1 h2, order_def]; exact split_rounds (allP Γ) (Rig.circuit Γ).round r h1 h2
theorem sent_round {r p} (h : p ∈ sentIn Γ r) : (Rig.circuit Γ).round p = r := by simpa using (List.mem_filter.1 h).2
abbrev closed (l : List (Rig.circuit Γ).P) : ℕ := (l.filter fun p => ¬ (Rig.circuit Γ).Open p).length
theorem below_eq {r A B} (e : (Rig.circuit Γ).order = A ++ sentIn Γ r ++ B) (hA : ∀ x ∈ A, (Rig.circuit Γ).round x < r)
    (hB : ∀ x ∈ B, r < (Rig.circuit Γ).round x) :
    rowsBelow Γ r = 94 + Γ.row.nE + closed A ∧ rowsBelow Γ (r + 1) = 94 + Γ.row.nE + closed A + closed (sentIn Γ r) := by
  have all (l : List (Rig.circuit Γ).P) (k) (h : ∀ x ∈ l, (Rig.circuit Γ).round x < k) :
      (l.filter fun p => ¬ (Rig.circuit Γ).Open p).filter (fun q => (Rig.circuit Γ).round q < k) = l.filter fun p => ¬ (Rig.circuit Γ).Open p :=
    List.filter_eq_self.2 fun x hx => by simpa using h x (List.mem_filter.1 hx).1
  have non (l : List (Rig.circuit Γ).P) (k) (h : ∀ x ∈ l, k ≤ (Rig.circuit Γ).round x) :
      (l.filter fun p => ¬ (Rig.circuit Γ).Open p).filter (fun q => (Rig.circuit Γ).round q < k) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simpa using h x (List.mem_filter.1 hx).1
  simp only [rowsBelow, maskedPlaces, e, List.filter_append, List.length_append, closed]
  rw [all A r hA, non _ r fun x hx => (sent_round hx).ge, non B r fun x hx => (hB x hx).le, all A _ fun x hx => (hA x hx).trans (by omega),
    all _ _ fun x hx => by rw [sent_round hx]; omega, non B _ hB]
  simp [Nat.add_assoc]
theorem below_succ (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 25) : rowsBelow Γ (r + 1) = rowsBelow Γ r + closed (sentIn Γ r) := by
  obtain ⟨A, B, e, hA, hB⟩ := order_split (Γ := Γ) r h1 h2
  obtain ⟨a, b⟩ := below_eq e hA hB
  omega
theorem below_one : rowsBelow Γ 1 = 94 + Γ.row.nE := by
  obtain ⟨A, B, e, hA, hB⟩ := order_split (Γ := Γ) 1 le_rfl (by norm_num)
  have : A = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    have m : x ∈ (Rig.circuit Γ).order := by rw [e]; simp [hx]
    have := hA x hx; have := round_mem m
    omega
  rw [(below_eq e hA hB).1, this]; rfl
theorem below_all : rowsBelow Γ 26 = 94 + Γ.row.nE + (maskedPlaces Γ).length := by
  rw [rowsBelow, List.filter_eq_self.2 fun x hx => ?_]
  have := round_mem (List.mem_filter.1 hx).1
  simp only [decide_eq_true_eq]; omega
theorem below_mono {r s : ℕ} (h : r ≤ s) : rowsBelow Γ r ≤ rowsBelow Γ s :=
  Nat.add_le_add_left (List.Sublist.length_le (List.monotone_filter_right _ fun x hx => by simp at hx ⊢; omega)) _
theorem masked_idx (hn : (Rig.circuit Γ).order.Nodup) {r} (h1 : 1 ≤ r) (h2 : r ≤ 25) {pre rest p} (e : sentIn Γ r = pre ++ p :: rest)
    (hp : ¬ (Rig.circuit Γ).Open p) : 94 + Γ.row.nE + (maskedPlaces Γ).idxOf p = rowsBelow Γ r + closed pre := by
  obtain ⟨A, B, eo, hA, hB⟩ := order_split (Γ := Γ) r h1 h2
  rw [(below_eq eo hA hB).1]
  have nm : p ∉ A ++ pre := by
    rw [eo, e, show A ++ (pre ++ p :: rest) ++ B = (A ++ pre) ++ p :: (rest ++ B) by simp] at hn
    exact fun h => (List.nodup_append.1 hn).2.2 p h p (by simp) rfl
  rw [maskedPlaces, eo, e, show A ++ (pre ++ p :: rest) ++ B = (A ++ pre) ++ p :: (rest ++ B) by simp, List.filter_append,
    List.idxOf_append_of_notMem fun h => nm (List.mem_filter.1 h).1, List.filter_cons_of_pos (by simpa using hp), List.idxOf_cons_self,
    List.filter_append, List.length_append]
  simp only [closed]; omega
theorem order_length : (Rig.circuit Γ).order.length = ∑ r ∈ range 25, (sentIn Γ (r + 1)).length := by
  rw [Finset.sum_congr rfl fun r h => congrArg List.length (sent_def (r + 1) (by omega) (by have := Finset.mem_range.1 h; omega)), order_def,
    List.length_flatMap, List.range'_eq_map_range, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact Finset.sum_congr rfl fun r _ => by simp [Nat.add_comm]

theorem up_toNat (τ : Tower) (b : Bool) : up τ.E (b.toNat : Bit) = (b.toNat : τ.E) := map_natCast _ _
theorem wipe {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ x, ∃ y, i.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns i.zeroize h v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem wipe_ext (x : ext.Ext) : ∃ y, ext.Ext.Insts.ZeroizeZeroize.zeroize x = ok y := by
  obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns _ Mldsa.u32_returns x
  exact ⟨b, by simp [ext.Ext.Insts.ZeroizeZeroize.zeroize, hb]⟩
theorem yields_vec {T : Type} : ∀ (l : List T) (v : alloc.vec.Vec T), v.val = l → Yields alloc.vec.into_iter.IteratorIntoIter.next v l
  | [], v, h => .nil (s' := v) (by unfold alloc.vec.into_iter.IteratorIntoIter.next; split <;> simp_all)
  | x :: l, v, h => by
    have hl : l.length ≤ Usize.max := by have := v.len_ineq; simp [h] at this; omega
    refine .cons (s' := alloc.vec.Vec.from l hl) ?_ (yields_vec l _ (by simp [alloc.vec.Vec.from]))
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · simp_all
    · rename_i a t e; obtain ⟨rfl, rfl⟩ := List.cons.inj (h.symm.trans e); rfl
theorem label_ok (l : String) (h : l ∈ ["pingo/coin-draw", "pingo/coin-blind", "pingo/coin-verdict"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩

variable {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ} (c : Ctx R L p n)
include c
theorem chain_le : Γ.row.nE ≤ 21 ∧ Γ.row.T ≤ 17 ∧ Γ.row.far < 2 ^ 16 := by
  have : ∀ r ∈ Coin.rows.take 10, r.nE ≤ 21 ∧ r.T ≤ 17 ∧ r.far < 2 ^ 16 := by decide +kernel
  exact this _ c.parts.row.2
theorem nodup : (Rig.circuit Γ).order.Nodup := (Pingo.Engine.Proof.Wires.coin_reads (chain_le c).1).1
theorem len : L.atts.length = n := by rw [c.atts]; simp
theorem att_val {k} (h : k < n) : (Fin.ofNat (2 ^ 16) k).val = k := Nat.mod_eq_of_lt (h.trans_le c.most)
theorem att_mem {k} (h : k < n) : Fin.ofNat (2 ^ 16) k ∈ L.atts := by rw [c.atts]; exact List.mem_map_of_mem (List.mem_range.2 h)
theorem last_eq : last L = 25 + Engine.levels (batch Γ n) + 1 := by rw [Engine.Setting.last, c.count_eq]; rfl
theorem words_lt : rowsBelow Γ 26 ≤ 2 ^ 11 ∧ wide n ≤ 2 ^ 10 ∧ offset Γ n (Engine.levels (batch Γ n)) ≤ 140 := by
  have := counts c.parts.row; have := chain_le c; have := c.most
  obtain ⟨-, h2, -, h4⟩ := c.plan
  refine ⟨by rw [below_all]; omega, by unfold wide; omega, ?_⟩
  calc _ ≤ ∑ _ ∈ range (Engine.levels (batch Γ n)), 14 := Finset.sum_le_sum fun i hi => by
        have := (h4 i (Finset.mem_range.1 hi)).1; unfold shown; omega
    _ ≤ 140 := by simp; omega
variable (v : R.G.View)
theorem mu_eq {k} (h : k < n) (q) : (pointsOf R L v).μ k q = R.π.point (fun U => ((bitsOf (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U)
    (64 * ((94 + Γ.row.nE + (maskedPlaces Γ).idxOf q) * wide n) + k)).toNat : R.τ.E)) R.K.j := by
  show R.π.point (fun U => up _ ((R.drawn L (R.ofGroup L _ _ (group L U))).mask _ q)) _ = _
  simp only [Ctx.ofGroup, Rig.drawn, len c, att_val c h, up_toNat]
  congr; funext U; congr 3; unfold wide; ring
theorem fair_eq {k} (h : k < n) (i) : (pointsOf R L v).x k (.inl i) = R.π.point (fun U =>
    ((bitsOf (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U) (64 * (fairAt i * wide n) + k)).toNat : R.τ.E)) R.K.j := by
  show R.π.point (fun U => up _ ((R.drawn L (R.ofGroup L _ _ (group L U))).fair _ i)) _ = _
  simp only [Ctx.ofGroup, Rig.drawn, len c, att_val c h, up_toNat]
  congr; funext U; congr 3; unfold wide; ring
theorem bits_eq {k} (h : k < n) (a : Slot Γ) (l) : (pointsOf R L v).x k (.inr (a, l)) = R.π.point (without (Γ.seat R.K.j (k / R.K.size) a) fun U =>
    ((R.K.bit (List.ofFn v.pid) (k / R.K.size) (k % R.K.size) a l U).toNat : R.τ.E)) R.K.j := by
  show R.π.point (without (L.act _ a) fun U => (((R.table L).bits v.pid (group L U) _ a l).toNat : R.τ.E)) _ = _
  rw [c.lays.2.2 _ (att_mem c h)]
  simp only [Rig.table, Ctx.ofGroup, att_val c h, Signer.bit]
omit v in
theorem top_lt {i} (hi : i < Engine.levels (batch Γ n)) : i < R.G.top := by
  have card : n ≤ @Fintype.card R.G.Att R.G.att :=
    (Fintype.card_fin n).symm.trans_le (@Fintype.card_le_of_injective _ _ _ R.G.att (Fin.castLE c.most) (Fin.castLE_injective _))
  have mono (a b k : ℕ) (h : a ≤ b) : Engine.levels (k * a + 1) ≤ Engine.levels (k * b + 1) :=
    Nat.clog_mono_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ h))
  exact hi.trans_le (mono _ _ _ card)
theorem level_eq {i m} (hi : i < Engine.levels (batch Γ n)) (hm : m < 14) : (mine R L v).level (i + 1) (m + 1) = R.π.point (fun U =>
    R.τ.get (read (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U) (8 * (rowsBelow Γ 26 * wide n + 4 * offset Γ n i + 4 * m)) 32)) R.K.j := by
  have top := top_lt c hi
  have en {β : Type} [Zero β] {k : ℕ} (t : Fin k → β) (i) (h : i < k) : Engine.entry t i = t ⟨i, h⟩ := dif_pos h
  have e0 : (mine R L v).level (i + 1) (m + 1) = R.π.point (fun U => Engine.entry (Engine.entry
    ((R.table L).draw v.pid (group L U)).level (i + 1 - 1)) (m + 1 - 1)) R.K.j := rfl
  rw [e0]
  refine congrArg (R.π.point · R.K.j) (funext fun U => ?_)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, en _ i top, en _ m hm]
  have e : ∀ f, (R.drawn L f).level ⟨i, top⟩ ⟨m, hm⟩ = R.τ.get (read f (8 * ((L.atts.length + 63) / 64) * (94 + Γ.row.nE + (maskedPlaces Γ).length) +
    32 * (∑ k ∈ Finset.range i, shown Γ L.atts.length (k + 1) + m)) 32) := fun _ => rfl
  refine (e _).trans ?_
  rw [Ctx.ofGroup, len c, below_all]
  refine congrArg (fun x => R.τ.get (read _ x 32)) ?_
  unfold wide offset; ring
end Sn

end Refine.Pingo.Eng
