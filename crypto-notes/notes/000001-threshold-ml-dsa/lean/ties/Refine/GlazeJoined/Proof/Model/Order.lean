import Refine.GlazeJoined.Statement.ModelMore
import Refine.Mldsa.Proof.Exact
import Fips204.Proof.Model
import Mathlib.Data.List.MinMax
/-! # Tools for the join of steering: least and largest entries of lists, turns, phases and SampleInBall -/
noncomputable section
namespace Refine.GlazeJoined.Model.Rule
open Classical Finset
open Common (Bytes Fq q rot)
open Fips204 (R ml65)
open Mldsa (used)
open Refine.Glaze
variable {α β : Type}

theorem argAux_map (φ : α → β) (r : α → α → Prop) (s : β → β → Prop) [DecidableRel r] [DecidableRel s] (h : ∀ a b, r a b ↔ s (φ a) (φ b))
    (l : List α) (o : Option α) : (l.map φ).foldl (List.argAux s) (o.map φ) = (l.foldl (List.argAux r) o).map φ := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    cases o with
    | none => rfl
    | some c => simp only [List.argAux, Option.map_some, ← h]; split <;> rfl
theorem argmin_map {γ δ : Type} [LinearOrder γ] [LinearOrder δ] (φ : α → β) (f : α → γ) (g : β → δ)
    (h : ∀ a b, f a < f b ↔ g (φ a) < g (φ b)) (l : List α) : (l.map φ).argmin g = (l.argmin f).map φ := argAux_map φ _ _ h l none
theorem argmax_map (φ : α → β) (g : β → ℤ) (l : List α) : (l.map φ).argmax g = (l.argmax (g ∘ φ)).map φ :=
  argAux_map φ _ _ (fun _ _ => .rfl) l none
/-- In a rising list, the first largest entry is the least one. -/
theorem argmax_rising {n : ℕ} {f : Fin n → ℤ} {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {m} (hm : m ∈ l) (h1 : ∀ a ∈ l, f a ≤ f m)
    (h2 : ∀ a ∈ l, f m ≤ f a → m ≤ a) : l.argmax f = some m := by
  refine List.argmax_eq_some_iff.2 ⟨hm, h1, fun a ha e => not_lt.1 fun c => ?_⟩
  have := List.pairwise_iff_getElem.1 hl _ _ (List.idxOf_lt_length_of_mem ha) (List.idxOf_lt_length_of_mem hm) c
  rw [List.getElem_idxOf, List.getElem_idxOf] at this
  exact absurd (h2 a ha e) (not_le.2 this)
/-- Entry i of the sorted list is the first largest among those that do not come before it. -/
theorem argmax_sorted {n : ℕ} (f : Fin n → ℤ) (s : List (Fin n)) (hs : s = (List.finRange n).insertionSort fun i j => f j ≤ f i)
    (i : ℕ) (hi : i < s.length) : ((List.finRange n).filter (· ∉ s.take i)).argmax f = some s[i] := by
  have : Std.Total fun i j => f j ≤ f i := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans _ fun i j => f j ≤ f i := ⟨fun _ _ _ a b => b.trans a⟩
  have perm : s.Perm (List.finRange n) := hs ▸ List.perm_insertionSort _ _
  have nd : s.Nodup := perm.nodup_iff.2 (List.nodup_finRange _)
  have sorted : s.Pairwise fun i j => f j ≤ f i := hs ▸ List.pairwise_insertionSort _ _
  have late : ∀ a ∈ (List.finRange n).filter (· ∉ s.take i), ∃ j, ∃ hj : j < s.length, i ≤ j ∧ a = s[j] := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (perm.mem_iff.2 (List.mem_finRange a))
    refine ⟨j, hj, not_lt.1 fun c => ?_, rfl⟩
    exact of_decide_eq_true (List.mem_filter.1 ha).2 (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)
  refine argmax_rising ((List.pairwise_lt_finRange n).filter _) (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true fun c => ?_⟩)
    (fun a ha => ?_) fun a ha e => not_lt.1 fun c => ?_
  · obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 c
    have := (List.Nodup.getElem_inj_iff nd).1 e
    omega
  · obtain ⟨j, hj, le, rfl⟩ := late a ha
    rcases le.eq_or_lt with rfl | lt
    · rfl
    · exact List.pairwise_iff_getElem.1 sorted _ _ hi hj lt
  · obtain ⟨j, hj, le, rfl⟩ := late a ha
    have sub : [s[j], s[i]].Sublist (List.finRange n) := List.sublist_of_subperm_of_pairwise (r := (· < ·))
      (List.subperm_of_subset (by simp [c.ne]) fun x _ => List.mem_finRange x) (by simp [c]) (List.pairwise_lt_finRange n)
    have sub' : [s[j], s[i]].Sublist s := by
      have := List.pair_sublist_insertionSort (r := fun i j => f j ≤ f i) e sub
      rwa [← hs] at this
    have idx : s.Pairwise fun a b => s.idxOf a < s.idxOf b := List.pairwise_iff_getElem.2 fun a b ha hb lt => by
      rwa [nd.idxOf_getElem, nd.idxOf_getElem]
    have := List.pairwise_pair.1 (idx.sublist sub')
    rw [nd.idxOf_getElem, nd.idxOf_getElem] at this
    omega
/-- A place of the flat vector, as row and column. -/
def place {m : ℕ} (x : Fin (m * 256)) : ℕ × ℕ := (x.val / 256, x.val % 256)
theorem place_inj {m : ℕ} {x y : Fin (m * 256)} (h : place x = place y) : x = y := by
  simp only [place, Prod.mk.injEq] at h
  exact Fin.ext (by omega)
theorem grid_eq (m : ℕ) : Steering.grid m 256 = (List.finRange (m * 256)).map place := by
  rw [← List.ofFn_eq_map, List.ofFn_mul, Steering.grid, ← List.map_coe_finRange_eq_range (n := m), List.flatMap_map,
    List.ofFn_eq_map,
    ← List.flatMap_def]
  refine List.flatMap_congr fun i _ => ?_
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  have := j.isLt
  simp only [place, Function.comp, Prod.mk.injEq]
  omega
theorem sum_grid (m : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range 256, f k i = ∑ x : Fin (m * 256), f (x.val / 256) (x.val % 256) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range fun k => ∑ i ∈ Finset.range 256, f k i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.isLt
  simp only [finProdFinEquiv_apply_val]
  congr 1 <;> omega

/-- The function on ℕ that a ring element gives. -/
def lifted {S : Type} [Zero S] (a : Fin 256 → S) (i : ℕ) : S := if h : i < 256 then a ⟨i, h⟩ else 0
theorem twist_eq {S : Type} [CommRing S] (a : Fin 256 → S) (k e : Fin 256) : (if e ≤ k then a (k - e) else -a (k - e)) =
    if e.val ≤ k.val then lifted a (k - e) else -lifted a (k + 256 - e) := by
  have := k.isLt; have := e.isLt
  by_cases c : e ≤ k
  · have c' : e.val ≤ k.val := c
    rw [if_pos c, if_pos c', lifted, dif_pos (by omega)]
    exact congrArg a (Fin.ext (by rw [Fin.sub_val_of_le c]))
  · have c' : ¬ e.val ≤ k.val := c
    rw [if_neg c, if_neg c', lifted, dif_pos (by omega)]
    exact congrArg (fun x => -a x) (Fin.ext (by rw [Fin.coe_sub_iff_lt.2 (not_le.1 c)]; dsimp only; omega))
/-- The product of a with ± X^e. -/
theorem times_mono {S : Type} [CommRing S] (a v : Fin 256 → S) (g : ℕ) (hg : g < 512)
    (hv : ∀ e, v e = if g = e.val then 1 else if g = e.val + 256 then -1 else 0) (k : Fin 256) :
    ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * v e =
      (Steering.sign g : ℤ) * if g % 256 ≤ k.val then lifted a (k - g % 256) else -lifted a (k + 256 - g % 256) := by
  rw [sum_eq_single ⟨g % 256, Nat.mod_lt _ (by norm_num)⟩ (fun e _ ne => ?_) (by simp), twist_eq, hv, Steering.sign, mul_comm]
  · dsimp only
    by_cases c : g < 256
    · rw [if_pos (by omega), if_pos c]; simp
    · rw [if_neg (by omega), if_pos (by omega), if_neg c]; simp
  · have : e.val ≠ g % 256 := fun c => ne (Fin.ext c)
    have := e.isLt
    rw [hv, if_neg (show ¬ g = e.val by omega), if_neg (show ¬ g = e.val + 256 by omega), mul_zero]
theorem rot_get {S : Type} [CommRing S] (g : ZMod 512) (v : Common.Vec 6 S) (x : Fin (6 * 256)) (f : ℕ → ℤ)
    (h : ∀ i : Fin 256, v (finProdFinEquiv (x.divNat, i)) = f i) :
    rot g v x = ((Steering.sign g.val * Steering.turn f (g.val % 256) (x.val % 256) : ℤ) : S) := by
  have hx : x.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hg : g.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [rot, Common.scale, Fips204.ringMul_eq, Fips204.mul1_comm]
  refine (times_mono _ _ g.val (ZMod.val_lt g) (fun e => by split_ifs <;> simp) _).trans ?_
  simp only [Steering.turn, Fin.coe_modNat, lifted, Fips204.Ntt.elt, h]
  push_cast
  split
  · rw [dif_pos (by omega)]
  · rw [dif_pos (by omega)]

theorem phase_eq (v : Common.Vec 6 Fq) (x) : JointTest.phase v x = (Steering.phase (v x).val : ℤ) := by
  rw [Steering.phase, show ((2 : ℤ) ^ 16) = (65536 : ℕ) from rfl, ZMod.intCast_mod, JointTest.phase]
  norm_cast
theorem coarse_eq (v : ℤ) : JointTest.coarse v = (Steering.coarse v : ℤ) := by
  have := ZMod.val_intCast (n := 65536) (v + 8)
  rw [JointTest.coarse, show (v : ZMod 65536) + 8 = ((v + 8 : ℤ) : ZMod 65536) by push_cast; rfl, ← Int.cast_natCast,
    ZMod.intCast_eq_intCast_iff', Steering.coarse]
  generalize ((v + 8 : ℤ) : ZMod 65536).val = y at this
  omega
theorem w1_bytes (W : Vector R 6) (v : Common.Vec 6 (ZMod 16)) (h : ∀ x, Fips204.toVec W x = (v x).val) :
    Fips204.w1Encode ml65 W = Common.w1Encode v := by
  have f : (q - 1) / (2 * ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, Common.w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _,
    ← Vector.ofFn_getElem (xs := W), Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have g (j : Fin 256) : W[i.val][j].toNat = (v (finProdFinEquiv (i, j))).val := by
    have := h (finProdFinEquiv (i, j))
    simp only [Fips204.toVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.getElem_fin] at this ⊢
    rw [this, Int.toNat_natCast]
  rw [Fips204.simpleBitPack_eq _ _ fun j => by rw [g, f4]; exact ZMod.val_lt _, f4]
  exact congrArg _ (funext g)
theorem ball_after (X : Fips204.Xof) (ct : Bytes) (k : Fin 256) : Common.sampleInBall (X.out ct) k = (Fips204.ballAfter 49 (X.H ct) 256).1 k := by
  have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by
        simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Fips204.Xof.out, one_mul]
  unfold Common.sampleInBall Fips204.ballAfter
  rw [l]
  generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
  refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - 49) L).1 k) ?_
  funext ⟨c, i⟩ j
  unfold Fips204.ballStep
  by_cases h : i < 256 ∧ j.val ≤ i
  · have e2 : X.out ct (Fin.ofNat 256 ((i - 207) / 8)) = X.H ct ((i - (256 - 49)) / 8) :=
      congrArg (X.H ct) (Nat.mod_eq_of_lt (by omega))
    simp only [if_pos h, e2]
  · simp only [h, if_false]
theorem after_weight (tau n : ℕ) (x : ℕ → Fin 256) : (∀ k, ((Fips204.ballAfter tau x n).1 k).natAbs ≤ 1) ∧
    ∑ k ∈ Finset.range 256, ((Fips204.ballAfter tau x n).1 k).natAbs + (256 - tau) = (Fips204.ballAfter tau x n).2 :=
  Fips204.ballStep_weight tau x ((List.range' 8 (n - 8)).map x) (fun _ => 0, 256 - tau) (by simp) (by simp) (by simp)
section
attribute [local irreducible] Common.sampleInBall Fips204.ballAfter Mldsa.ballLoop
theorem ball_out (X : Fips204.Xof) (ct : Bytes) : (Mldsa.ballLoop X used 49 ct).1 = Vector.ofFn (Common.sampleInBall (X.out ct)) :=
  Vector.ext fun k hk => by
    rw [Vector.getElem_ofFn, ball_after]
    exact (Mldsa.ballLoop_after (X := X) (b := used) (rho := ct) (by norm_num)).2 ⟨k, hk⟩
theorem ball_small (X : Fips204.Xof) (ct : Bytes) (k : Fin 256) : |Common.sampleInBall (X.out ct) k| ≤ 1 := by
  have := (after_weight 49 256 (X.H ct)).1 k
  rw [← ball_after] at this
  exact abs_le.2 (by omega)
end

end Refine.GlazeJoined.Model.Rule
