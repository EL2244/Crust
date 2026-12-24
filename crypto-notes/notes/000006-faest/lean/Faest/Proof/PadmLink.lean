import Faest.Proof.PadmEval
import Faest.Proof.SanityWin
/-! From the tuple count to the fraction of admissible challenges. -/
namespace Faest
namespace Padm
open Ctx

/-- Number of `j < n` with `lo ≤ c + step·j < hi`. -/
def apCount (c step n lo hi : Nat) : Nat :=
  min n ((hi - c + step - 1) / step) - (lo - c + step - 1) / step

theorem apCount_le (c step n lo hi o : Nat) (hs : 0 < step) (p : Nat → Bool)
    (hp : ∀ j, j < n → lo ≤ c + step * j → c + step * j < hi → p (o + j) = true) :
    apCount c step n lo hi ≤ (List.range' o n).countP p := by
  unfold apCount
  generalize h0 : (lo - c + step - 1) / step = j0
  generalize h1 : (hi - c + step - 1) / step = j1
  by_cases hlt : min n j1 ≤ j0
  · omega
  have e : List.range' o n = List.range' o j0 ++ (List.range' (o + j0) (min n j1 - j0) ++
      List.range' (o + j0 + (min n j1 - j0)) (n - min n j1)) := by
    rw [List.range'_append_1, List.range'_append_1]; congr 1; omega
  rw [e, List.countP_append, List.countP_append]
  have : (List.range' (o + j0) (min n j1 - j0)).countP p = min n j1 - j0 := by
    rw [List.countP_eq_length.2, List.length_range']
    intro a ha
    obtain ⟨ha1, ha2⟩ := List.mem_range'_1.1 ha
    have := hp (a - o) (by omega) ?_ ?_
    · rwa [show o + (a - o) = a by omega] at this
    · have h2 := Nat.lt_mul_div_succ (lo - c + step - 1) hs
      have h3 := Nat.mul_le_mul_left step (show j0 ≤ a - o by omega)
      rw [h0, Nat.mul_add] at h2; omega
    · have h2 := Nat.mul_div_le (hi - c + step - 1) step
      have h3 := Nat.mul_le_mul_left step (show a - o + 1 ≤ j1 by omega)
      rw [h1] at h2; rw [Nat.mul_add] at h3; omega
  omega

def cnt (P : Params) (dd α i : Nat) : Nat :=
  let h := 2 ^ (P.k - 1)
  apCount (P.L + i) P.tau h ((α + 1) * 2 ^ dd) ((α + 2) * 2 ^ dd) +
    if i < P.tau1 then apCount (P.L + P.tau * h + i) P.tau1 h ((α + 1) * 2 ^ dd) ((α + 2) * 2 ^ dd) else 0

def cands (P : Params) (i : Nat) : List El := (List.range (P.N i)).map fun j => (j, P.pos i j)

theorem cnt_le (P : Params) (hL : 0 < P.L) (ht : 0 < P.tau) (ma mb dd α i : Nat) :
    cnt P dd α i ≤ ((cands P i).filter (inSh (.cell ma mb dd) α)).length := by
  have key (x : Nat) (h1 : (α + 1) * 2 ^ dd ≤ x) (h2 : x < (α + 2) * 2 ^ dd) : x / 2 ^ dd = α + 1 :=
    Nat.div_eq_of_lt_le h1 h2
  rw [← List.countP_eq_length_filter, cands, List.countP_map, List.range_eq_range', cnt]
  have a1 := apCount_le (P.L + i) P.tau (2 ^ (P.k - 1)) ((α + 1) * 2 ^ dd) ((α + 2) * 2 ^ dd) 0 ht
    (inSh (.cell ma mb dd) α ∘ fun j => (j, P.pos i j)) fun j hj h1 h2 => by
      simp only [Function.comp, inSh, Nat.zero_add, Params.pos, ite_eq_left hj, beq_iff_eq]
      exact key _ (by omega) (by omega)
  by_cases hi : i < P.tau1
  · have hN : P.N i = 2 ^ (P.k - 1) + 2 ^ (P.k - 1) := by
      have : P.k = (P.k - 1) + 1 := by unfold Params.k; simp
      rw [Params.N, Params.d, ite_eq_left hi, this, Nat.pow_succ]; simp; omega
    have a2 := apCount_le (P.L + P.tau * 2 ^ (P.k - 1) + i) P.tau1 (2 ^ (P.k - 1)) ((α + 1) * 2 ^ dd)
      ((α + 2) * 2 ^ dd) (2 ^ (P.k - 1)) (by omega)
      (inSh (.cell ma mb dd) α ∘ fun j => (j, P.pos i j)) fun j hj h1 h2 => by
        simp only [Function.comp, inSh, Params.pos, ite_eq_right (show ¬ 2 ^ (P.k - 1) + j < 2 ^ (P.k - 1) by omega),
          beq_iff_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        exact key _ (by omega) (by omega)
    rw [hN, ← List.range'_append_1, List.countP_append, ite_eq_left hi, Nat.zero_add]
    omega
  · rw [ite_eq_right hi, Params.N, Params.d, ite_eq_right hi]; omega

def minOver (l : List Nat) (f : Nat → Nat) : Nat := l.foldr (fun i m => min (f i) m) (2 ^ 20)

theorem minOver_le {l : List Nat} {i : Nat} (h : i ∈ l) (f) : minOver l f ≤ f i := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (ih h)

/-- Ignore tuples with more than this many leaves below one node of height `H + 1`. -/
def capOf (H : Nat) : Nat := [6, 9, 14, 22].getD H 99

/-- Cut the tree at depth `H`; leaves lie `d0` or `d0 - 1` levels below. -/
def build (P : Params) (A d0 : Nat) : Nat → Nat → Sh
  | 0, α =>
    let dd := if (α + 2) * 2 ^ d0 ≤ 2 * P.L then d0 else d0 - 1
    .cell (minOver (List.range A) (cnt P dd α)) (minOver (List.range' A (P.tau - A)) (cnt P dd α)) dd
  | H + 1, α => .node (capOf H) (build P A d0 H (2 * α + 1)) (build P A d0 H (2 * α + 2))

theorem build_valid (P : Params) (hL : 0 < P.L) (A d0 H α i : Nat) (hi : i < P.tau) :
    Valid (build P A d0 H α) α (decide (i < A), cands P i) := by
  induction H generalizing α with
  | zero =>
    refine Nat.le_trans ?_ (cnt_le P hL (by omega) _ _ _ α i)
    by_cases h : i < A
    · simpa [h] using minOver_le (List.mem_range.2 h) _
    · simpa [h] using minOver_le (List.mem_range'_1.2 ⟨by omega, by omega⟩) _
  | succ H ih => exact ⟨ih _, ih _⟩

def prodL {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | c :: cs => c.flatMap fun x => (prodL cs).map (x :: ·)

theorem nsum_eq {α : Type} (l : List α) (f : α → Nat) : nsum l f = (l.map f).sum := by
  induction l <;> simp [nsum, *]

theorem sumT_countP {α : Type} (cs : List (List α)) (p : List α → Bool) :
    sumT cs (fun xs => if p xs then 1 else 0) = (prodL cs).countP p := by
  induction cs generalizing p with
  | nil => simp [sumT, prodL, List.countP_cons]
  | cons c cs ih =>
    simp only [sumT, prodL, List.countP_flatMap, nsum_eq]
    congr 2; funext x
    simp only [Function.comp, List.countP_map]; exact ih _

theorem prodL_nodup {α : Type} (cs : List (List α)) (h : ∀ c ∈ cs, c.Nodup) : (prodL cs).Nodup := by
  induction cs with
  | nil => simp [prodL]
  | cons c cs ih =>
    refine nodup_flatMap_of (h c (by simp))
      (fun x => nodup_map_of_inj (ih fun c hc => h c (by simp [hc])) (by simp)) ?_
    intro a b x h1 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, _, e⟩ := List.mem_map.1 h2
    exact (List.cons.inj e).1.symm

theorem mem_prodL {α : Type} {cs : List (List α)} {xs : List α} (h : xs ∈ prodL cs) (d : α) :
    xs.length = cs.length ∧ ∀ i, i < cs.length → xs.getD i d ∈ cs.getD i [] := by
  induction cs generalizing xs with
  | nil => simp [prodL] at h; simp [h]
  | cons c cs ih =>
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.1 h
    refine ⟨by simp [(ih hy).1], fun i hi => ?_⟩
    cases i with
    | zero => exact hx
    | succ i => exact (ih hy).2 i (by simpa using hi)

variable {C : Ctx}

def blocks (P : Params) (A : Nat) : List Blk := (List.range P.tau).map fun i => (decide (i < A), cands P i)

def toKey (C : Ctx) (xs : List El) : C.Key :=
  (C.concatBlocks fun i => (xs.getD i (0, 0)).1).setWidth _

theorem tuple_spec {s : Sh} {A : Nat} {xs} (h : xs ∈ prodL (res (inSh s 0) (blocks C.P A))) :
    xs.length = C.P.tau ∧ ∀ i, i < C.P.tau → inSh s 0 (xs.getD i (0, 0)) = true ∧
      (xs.getD i (0, 0)).1 < C.P.N i ∧ (xs.getD i (0, 0)).2 = C.P.pos i (xs.getD i (0, 0)).1 := by
  have ⟨h1, h2⟩ := mem_prodL h (0, 0)
  simp only [res, blocks, List.length_map, List.length_range] at h1 h2
  refine ⟨h1, fun i hi => ?_⟩
  have := h2 i hi
  simp only [List.map_map, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Function.comp, List.mem_filter, cands,
    List.mem_map, List.mem_range] at this
  obtain ⟨⟨j, hj, e⟩, h3⟩ := this
  exact ⟨h3, e ▸ hj, by rw [← e]⟩

theorem toKey_back (_hP : ParamsOK C.P) (xs : List El) :
    (toKey C xs).setWidth C.P.nD = C.concatBlocks fun i => (xs.getD i (0, 0)).1 := by
  unfold toKey
  rw [BitVec.setWidth_setWidth_of_le _ (by unfold Params.nD; omega), BitVec.setWidth_eq]

theorem keys_nodup (hP : ParamsOK C.P) (s : Sh) (A : Nat) (p : List El → Bool) :
    (((prodL (res (inSh s 0) (blocks C.P A))).filter p).map (toKey C)).Nodup := by
  have hn : (prodL (res (inSh s 0) (blocks C.P A))).Nodup := prodL_nodup _ fun c hc => by
    simp only [res, blocks, List.map_map, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact (nodup_map_of_inj List.nodup_range fun a b e => (Prod.mk.inj e).1).filter _
  rw [List.Nodup, List.pairwise_map]
  refine (hn.filter p).imp_of_mem fun {xs ys} hx hy hne e => hne ?_
  have ⟨l1, h1⟩ := tuple_spec (List.mem_filter.1 hx).1
  have ⟨l2, h2⟩ := tuple_spec (List.mem_filter.1 hy).1
  have e' := congrArg (BitVec.setWidth C.P.nD) e
  rw [toKey_back hP, toKey_back hP] at e'
  refine List.ext_getElem (l1.trans l2.symm) fun i hi hi' => ?_
  have hi2 : i < C.P.tau := l1 ▸ hi
  have e2 := congrArg (C.idx · i) e'
  rw [idx_concatBlocks_of_lt hP hi2 (h1 i hi2).2.1, idx_concatBlocks_of_lt hP hi2 (h2 i hi2).2.1] at e2
  have := Prod.ext e2 ((h1 i hi2).2.2.trans (e2 ▸ (h2 i hi2).2.2.symm))
  simpa [List.getD_eq_getElem?_getD, hi, hi'] using this

theorem length_le_of_subset' {l s : List Nat} (hl : l.Nodup) (h : ∀ a ∈ l, a ∈ s) :
    l.length ≤ s.length := by
  have := lsum_le_of_subset (f := fun _ => 1) hl h (by intros; grind)
  simp only [lsum_const, Rat.mul_one] at this
  exact Rat.natCast_le_natCast.1 this

theorem toKey_adm (hP : ParamsOK C.P) {s : Sh} {A : Nat} {xs}
    (h : xs ∈ prodL (res (inSh s 0) (blocks C.P A)))
    (hc : (cover s 0 xs).length ≤ C.P.Topen + 2 * C.P.tau - 1) : C.admissible (toKey C xs) = true := by
  have ⟨l1, h1⟩ := tuple_spec h
  have ht := hP.tau_ge
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨grindOk_setWidth hP _, ?_⟩
  rw [List.countP_eq_length_filter, toKey_back hP]
  have := length_le_of_subset' (s := cover s 0 xs) (List.nodup_range (n := 2 * C.P.L - 1) |>.filter
      (C.hidden (C.concatBlocks fun i => (xs.getD i (0, 0)).1))) fun a ha => by
    obtain ⟨i, hi, hα⟩ := (hidden_iff _ a).1 (List.mem_filter.1 ha).2
    rw [idx_concatBlocks_of_lt hP hi (h1 i hi).2.1, ← (h1 i hi).2.2] at hα
    refine mem_cover s 0 xs ?_ (h1 i hi).1 (isAnc_zero _) hα
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l1 ▸ hi)]
    exact List.getElem_mem _
  omega

theorem cA_blocks (P : Params) {A : Nat} (hA : A ≤ P.tau) :
    cA (blocks P A) = A ∧ cB (blocks P A) = P.tau - A := by
  have h1 : cA (blocks P A) = A := by
    rw [cA, blocks, List.countP_map, show P.tau = A + (P.tau - A) by omega, List.range_add,
      List.countP_append, List.countP_eq_length.2, List.countP_eq_zero.2] <;> simp
  have := cAB (blocks P A)
  simp only [blocks, List.length_map, List.length_range] at this h1 ⊢
  omega

/-- Remove `k` levels from every cell; this only shifts the cost. -/
def red (k : Nat) : Sh → Sh
  | .cell ma mb dd => .cell ma mb (dd - k)
  | .node cap l r => .node cap (red k l) (red k r)

def Deep (k : Nat) : Sh → Prop
  | .cell _ _ dd => k ≤ dd
  | .node _ l r => Deep k l ∧ Deep k r

theorem LB_red (k : Nat) (s : Sh) (h : Deep k s) (a b : Nat) (φ : Nat → Nat) :
    LB s a b φ = LB (red k s) a b fun c => φ (c + k * (a + b)) := by
  induction s generalizing a b φ with
  | cell ma mb dd =>
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [LB, red, Nat.add_sub_cancel_left]; split
    · simp [*]
    · congr 2; grind
  | node cap l r ihl ihr =>
    simp only [LB, red]; split
    · simp [*]
    · split; rfl
      refine bsum_congr _ fun x x' hx => bsum_congr _ fun y y' hy => ?_
      rw [ihl h.1]; congr 1; funext c
      rw [ihr h.2]; congr 1; funext c'
      congr 1; subst hx hy; grind

theorem build_deep (P : Params) (A d0 H α : Nat) : Deep (d0 - 1) (build P A d0 H α) := by
  induction H generalizing α with
  | zero => simp only [build, Deep]; split <;> omega
  | succ H ih => exact ⟨ih _, ih _⟩

noncomputable def bound (P : Params) (A d0 H : Nat) : Nat :=
  rootVal (2 ^ P.lam + 1) A (P.tau - A) (capOf H) (red (d0 - 1) (build P A d0 H 1)) (red (d0 - 1) (build P A d0 H 2))
    % (2 ^ P.lam + 1) ^ (P.Topen + 2 * P.tau - 1 - (d0 - 1) * P.tau + 1) % 2 ^ P.lam

theorem bound_le (hP : ParamsOK C.P) (hL : 0 < C.P.L) {A : Nat} (hA : A ≤ C.P.tau) (d0 H : Nat)
    (hd : (d0 - 1) * C.P.tau ≤ C.P.Topen + 2 * C.P.tau - 1) :
    (bound C.P A d0 H : Rat) / 2 ^ C.P.lam ≤ C.padm := by
  let s := build C.P A d0 (H + 1) 0
  have hv : ∀ b ∈ blocks C.P A, Valid s 0 b := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact build_valid _ hL _ _ _ _ _ (List.mem_range.1 hi)
  have hLB (φ) := LB_le s 0 _ hv φ
  rw [(cA_blocks C.P hA).1, (cA_blocks C.P hA).2] at hLB
  have cnt (p : List El → Bool) := sumT_countP (res (inSh s 0) (blocks C.P A)) p
  have htot : LB s A (C.P.tau - A) (fun _ => 1) ≤ 2 ^ C.P.lam := by
    have h1 := length_le_card (keys_nodup hP s A fun _ => true)
    have h2 := cnt fun _ => true
    rw [List.length_map, ← List.countP_eq_length_filter, card_bitVec] at h1
    simp only [ite_true] at h2
    exact Nat.le_trans (hLB _) (h2 ▸ h1)
  have hr := LB_red (d0 - 1) s (build_deep ..) A (C.P.tau - A)
  rw [hr] at htot
  have h1 := extract_le _ A (C.P.tau - A) (C.P.Topen + 2 * C.P.tau - 1 - (d0 - 1) * C.P.tau) _ htot
  have h2 := hLB fun c => if c ≤ C.P.Topen + 2 * C.P.tau - 1 then 1 else 0
  rw [hr, show A + (C.P.tau - A) = C.P.tau by omega] at h2
  replace h2 := Nat.le_trans (LB_mono _ _ _ (φ := fun c =>
    if c ≤ C.P.Topen + 2 * C.P.tau - 1 - (d0 - 1) * C.P.tau then 1 else 0) fun c => by
      split
      · rw [ite_eq_left (by omega)]; omega
      · omega) h2
  have h3 := cnt fun xs => (cover s 0 xs).length ≤ C.P.Topen + 2 * C.P.tau - 1
  simp only [decide_eq_true_eq] at h3
  have h4 := lsum_le_of_subset (f := fun ch : C.Key => ind (C.admissible ch = true))
    (keys_nodup hP s A fun xs => (cover s 0 xs).length ≤ C.P.Topen + 2 * C.P.tau - 1)
    (fun a _ => Enum.complete a) fun a _ => ind_nonneg _
  rw [lsum_congr (g := fun _ => 1) fun a ha => by
      obtain ⟨xs, hx, rfl⟩ := List.mem_map.1 ha
      have := List.mem_filter.1 hx
      exact ind_true (toKey_adm hP this.1 (by simpa using this.2)),
    lsum_const, Rat.mul_one, List.length_map, ← List.countP_eq_length_filter] at h4
  have h5 := Nat.le_trans h1 (h3 ▸ h2)
  rw [show PP (2 ^ C.P.lam + 1) (red (d0 - 1) s) A (C.P.tau - A) = _ from (rootVal_eq ..).symm] at h5
  unfold padm avg
  rw [card_bitVec, Rat.natCast_pow]
  exact div_le_div_right' (Rat.pow_nonneg (by grind)) (Rat.le_trans (Rat.natCast_le_natCast.2 h5) h4)

end Padm
end Faest
