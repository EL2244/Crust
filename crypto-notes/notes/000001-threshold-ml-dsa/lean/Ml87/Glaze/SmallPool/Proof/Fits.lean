import Ml87.Glaze.SmallPool.Proof.Reading
import Ml87.Glaze.SmallPool.Proof.Room
-- At the constants of ML-DSA-87.
/-! # The layouts of both families fit the engine's bound -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Var Cell Setup Task)
variable {r : Request} {x : Shape}

theorem Pool.base_inj {G} (P : Pool G) (ok : Prop) (S : Setup) : Injective (P.layout ok S).base := OnEngine.base_inj (r := ⟨0, 0, 0, false⟩) ok S
theorem atoms_take (cells) (u : List (List Fp)) (k s) : (x.atoms r cells (u.take s) k).opens r x s = (x.atoms r cells u k).opens r x s := by
  have := wires_congr (r := r) (x := x) (x.atoms r cells u k) (x.atoms r cells (u.take s) k).t s fun i hi => funext fun j => by
    simp only [Shape.atoms, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  rw [Atoms.opens, Atoms.opens, ← this]; rfl
theorem length_blocks {α : Type} {f : ℕ → List α} {L : ℕ} (h : ∀ k, (f k).length = L) (A) : ((List.range A).flatMap f).length = A * L := by
  simp [List.length_flatMap, h]
theorem mat_eq (ok : x.Accepted r) (S : Setup) (i j : Fin 176) : ((onSquares r x).layout True S).mat i j = entries (x.pairs r) i j := by
  have c (i j : Fin 176) : ((x.pairs r).map fun p => ((.ofNat _ p.1, .ofNat _ p.2) : Fin 176 × Fin 176)).countP (· = (i, j)) = (x.pairs r).count (i.val, j.val) := by
    rw [List.countP_map, List.count]
    refine List.countP_congr fun p hp => ?_
    have := pairs_lt hp; have := ok.2.2.2.2.1
    simp only [comp, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff, Nat.mod_eq_of_lt (show p.1 < 176 by omega), Nat.mod_eq_of_lt (show p.2 < 176 by omega)]
  simp only [Moulin.Engine.Layout.mat, Pool.layout, if_true, onSquares, entries, Nat.cast_add, ← c]
theorem norm_le (ok : x.Accepted r) (S : Setup) (a : Fin 176 → ℝ) : ∑ k, (∑ k', ((onSquares r x).layout True S).mat k k' * a k') ^ 2 ≤ 25 * ∑ k, a k ^ 2 := by
  refine (MoulinUnaided.Proof.Placing.schur ((onSquares r x).layout True S).mat (fun i j => by unfold Moulin.Engine.Layout.mat; positivity) (fun i j => add_comm _ _)
    (fun _ => 1) (fun _ => one_pos) (c := 5) (by norm_num) (fun i => ?_) a).trans (by norm_num)
  simp only [mat_eq ok, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => (entries (x.pairs r) i j : ℝ)), ← sum_subset (range_mono ok.2.2.2.2.1) fun j _ hj => ?_]
  · exact_mod_cast (rows_le i).1
  · rw [mem_range] at hj
    rw [entries_eq, if_neg fun q => hj (pairs_lt q).2, if_neg fun q => hj ((pairs_lt q).1.trans_lt (pairs_lt q).2)]; simp
/-- The cells within the ciphertexts and pairs. -/
def Inside (r : Request) (x : Shape) (v : Var) : Prop := v.elim (·.1.val < x.cts r) (·.1.val < (x.pairs r).length)
theorem spot_inside (ok : x.Accepted r) {k a} (hk : k < r.A) (ha : Has r.n r.w x a) : Inside r x (.inl (x.spot r k a)) := (spot_val ok hk ha).1.trans_lt (spot_val ok hk ha).2
theorem Before.inside (ok : x.Accepted r) {k m v} (hk : k < r.A) (hm : m ≤ masks r.n r.w x) (h : Before r x k m v) : Inside r x v := by
  obtain ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨a, b, rd, -, rfl⟩ := h
  exacts [spot_inside ok hk (a := source i) hi, spot_inside ok hk (a := mask j) (hj.trans_le hm), (product_exact ok ⟨0, 0, 0, 0, 0, ∅, 0, 0, 0⟩ hk rd.paired).1]
theorem reads_mono {P Q : Var → Prop} (h : ∀ v, P v → Q v) : reads P ≤ reads Q := fun _ hf v hv => hf v fun p => hv (h v p)
/-- All that opens reads cells with the property `P`, if the values and the cells that a coin reads have it. -/
theorem opens_read (ok : x.Accepted r) {P : Var → Prop} (h : ∀ k < r.A, (∀ v, Before r x k (masks r.n r.w x) v → P v) ∧ P (.inl (x.spot r k plain))) (cells) :
    (∀ t, t.length < depth r.n x → ∀ f ∈ (onSquares r x).opens cells t, f ∈ reads P) ∧ (∀ t, ∀ k < r.A, (onSquares r x).E cells t k ∈ reads P) ∧
      ∀ t lam, ∀ f ∈ (onSquares r x).links cells t lam, f ∈ reads P := by
  have E (t k) (hk : k < r.A) : (onSquares r x).E cells t k ∈ reads P := reads_mono (h k hk).1 (E_mem ok (holds_before cells t k le_rfl))
  refine ⟨fun t ht f hf => ?_, E, fun t lam f hf => ?_⟩
  · obtain ⟨k, hk, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨⟨g, j⟩, hg, rfl⟩ := List.mem_map.1 hf
    have H := holds_before cells t k (le_refl (masks r.n r.w x))
    exact reads_mono (h k (List.mem_range.1 hk)).1 ((reads _).sub_mem (sum_mem _ (wires_mem ok _ ⟨H.one, H.source, H.cross, fun j hj => H.mask j (hj.trans_le (served_mono ht.le))⟩) g 1)
      (H.mask _ (served_lt ht (mem_zipIdx hg).1)).1)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    have hk := List.mem_range.1 hk
    exact (reads P).sub_mem ((reads P).sum_mem fun p hp => (reads P).smul_mem _ (E t _ (by have := mem_range.1 hp; unfold Request.A; omega))) (one_reads (h k hk).2)
theorem squares_fit (ok : x.Accepted r) {S : Setup} {t : Task S} (ht : t.to = none) : ((onSquares r x).layout True S).Fits t := by
  have cts : ((onSquares r x).layout True S).cts = x.cts r := if_pos trivial
  have prs : ((onSquares r x).layout True S).pairs = (x.pairs r).map fun p => (.ofNat _ p.1, .ofNat _ p.2) := if_pos trivial
  have len : ((onSquares r x).layout True S).pairs.length = (x.pairs r).length := by rw [prs, List.length_map]
  have hc := ok.2.2.2.2.1
  have pos : 0 < r.A := by have := ok.1; unfold Request.A; omega
  refine ⟨⟨len.trans_le ok.2.2.2.2.2.1, prs ▸ nodup_pairs.map_on fun p hp p' hp' e => ?_, fun p hp => ?_⟩, norm_le ok S,
    ⟨Pool.base_inj _ _ _, fun _ => cts ▸ (Nat.zero_le _).trans_lt (spot_val ok pos (a := plain) trivial).2⟩, fun p c ⟨_, k, hk, i, hi, e⟩ => ?_, fun cells g => ?_, fun cells g => ?_⟩
  · have a := pairs_lt hp; have a' := pairs_lt hp'
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    ext <;> omega
  · obtain ⟨p, hq, rfl⟩ := List.mem_map.1 (prs ▸ hp)
    have a := pairs_lt hq
    simp only [Fin.le_def, Fin.val_ofNat, cts]
    omega
  · rw [len, show p = (x.product r k (source i) (source i)).1 from congrArg Prod.fst e]
    exact (product_exact ok S hk (a := source i) (.inl ⟨hi, rfl⟩)).1
  · rw [cts, len]
    simp only [Pool.layout]
    split_ifs
    swap; · trivial
    obtain ⟨a, -, b⟩ := opens_read ok (P := Inside r x) (fun k hk => ⟨fun v => Before.inside ok hk le_rfl, spot_inside ok hk trivial⟩) cells
    refine Pool.rounds_within _ _ (fun t lam f hf => back (b t lam f hf)) (fun s => r.A * (gates r.n r.w x (s + 1)).length) (depth r.n x)
      (fun t ht => ⟨length_blocks (fun _ => length_opens ..) _, fun f hf => back (a t ht f hf)⟩) _ _ _ (zero_add _).le ?_
    have c := Nat.mul_le_mul_left r.A (slots_ge (w := r.w) ok.2.1 ok.2.2.1 ok.2.2.2.1).2
    have d := (le_max_left _ _).trans hc
    simp only [List.length_nil, zero_add, ← mul_sum]
    rw [show ∑ i ∈ range (onSquares r x).R, (gates r.n r.w x (i + 1)).length = masks r.n r.w x from rfl, show 4 * r.G = r.A from rfl]
    rw [mul_left_comm, mul_add, mul_left_comm r.A 8] at c
    omega
  · simp only [Pool.layout, ht]
    split_ifs
    · exact Pool.rounds_lists ..
    · exact fun _ => rfl
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)}
theorem layout_kinds {t : Task (setup Γ C)} (h : byte t 0 = 0) : layout t = OnEngine.layout t := by
  rw [layout, show pool t = byKinds (request (order t)) from if_pos h, Served, if_pos h]; exact kinds ..
theorem layout_squares {t : Task (setup Γ C)} (h : byte t 0 ≠ 0) (sv : Served t) :
    (shapeOf t).Accepted (request (order t)) ∧ layout t = (onSquares (request (order t)) (shapeOf t)).layout True _ :=
  ⟨((if_neg h).mp sv.2).2, by rw [layout, show pool t = onSquares (request (order t)) (shapeOf t) from if_neg h, eq_true sv]; rfl⟩
omit [Cap] in
theorem fits : Fits := @fun _ Γ C t ok => by
  by_cases h : byte t 0 = 0
  · exact layout_kinds h ▸ OnEngine.fits Γ C t ok
  by_cases sv : Served t
  · exact (layout_squares h sv).2 ▸ squares_fit (layout_squares h sv).1 sv.batch
  · rw [layout, eq_false sv]
    refine ⟨by simp [Pool.layout], by simp [Pool.layout, Moulin.Engine.Layout.mat, Finset.sum_nonneg, sq_nonneg],
      ⟨Pool.base_inj _ _ _, by simp [Pool.layout]⟩, fun _ _ h => h.1.elim, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
      simp [Pool.layout, Moulin.Engine.Rounds.Within, Moulin.Engine.Rounds.Lists]

end Glaze.Game.Joined.OnEngine.Squares
