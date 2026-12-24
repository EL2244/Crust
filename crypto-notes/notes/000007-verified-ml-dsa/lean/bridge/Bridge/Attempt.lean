import Bridge.Main
import Bridge.RevealsTwin
/-! One attempt: c~, the bound of SampleInBall, and the first polynomial that fails. -/
namespace Bridge
open MlDsa PQ.Spec Sig
open PQ.Math.Dsa (ballStep ballWalk)
open PQ.Dsa (FullC FullA commitHash firstRefused)

theorem idx_flatten : ∀ L : List (List Nat), (∀ a ∈ L, a.length = 256) →
    L.flatten.idxOf 1 / 256 = (L.map fun a => decide (1 ∈ a)).findIdx id
  | [], _ => rfl
  | a :: L, h => by
    have ha := h a List.mem_cons_self
    rw [List.flatten_cons, List.idxOf_append, List.map_cons, List.findIdx_cons]
    by_cases c : 1 ∈ a
    · have := List.idxOf_lt_length_of_mem c
      simp only [c, if_true, decide_true, id]; omega
    · simp only [c, if_false, decide_false, id, Bool.false_eq_true]
      rw [← idx_flatten L fun b hb => h b (List.mem_cons_of_mem _ hb)]; omega
theorem places_eq (p : Nat → Nat → Bool) : ∀ n, View.places n p =
    ((List.range n).map fun i => (List.range 256).map fun j => (p i j).toNat).flatten
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ (n := n), List.map_append, List.flatten_append, ← places_eq p n, View.places, View.places, Nat.mul_succ, List.range_add,
      List.map_append, List.map_map, List.map_singleton, List.flatten_singleton]
    exact congrArg _ (tab_congr fun j hj => by
      simp only [Function.comp]; rw [show (256 * n + j) / 256 = n by omega, show (256 * n + j) % 256 = j by omega])
theorem first_places {a b : Nat} {p q : Nat → Nat → Bool} {u v : Nat → Bool} (hp : ∀ i < a, u i = true ↔ ∃ j < 256, p i j = true)
    (hq : ∀ i < b, v i = true ↔ ∃ j < 256, q i j = true) :
    (View.places a p ++ View.places b q).idxOf 1 / 256 = ((List.range a).map u ++ (List.range b).map v).findIdx id := by
  have row {n : Nat} {p : Nat → Nat → Bool} {u : Nat → Bool} (hp : ∀ i < n, u i = true ↔ ∃ j < 256, p i j = true) :
      ((List.range n).map fun i => (List.range 256).map fun j => (p i j).toNat).map (fun a => decide (1 ∈ a)) = (List.range n).map u := by
    rw [List.map_map]
    refine tab_congr fun i hi => Bool.eq_iff_iff.2 ?_
    rw [hp i hi]
    simp only [Function.comp, decide_eq_true_eq, List.mem_map, List.mem_range]
    exact exists_congr fun j => and_congr_right fun _ => by cases p i j <;> simp
  rw [places_eq, places_eq, ← List.flatten_append, idx_flatten _ fun x hx => by
    rcases List.mem_append.1 hx with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 h <;> simp, List.map_append, row hp, row hq]
theorem first_lt {a b : Nat} {p q : Nat → Nat → Bool} (h : a + b < 256) : (View.places a p ++ View.places b q).idxOf 1 / 256 < 256 := by
  have := List.idxOf_le_length (a := 1) (l := View.places a p ++ View.places b q)
  simp only [View.places, List.length_append, List.length_map, List.length_range] at this ⊢
  omega
theorem normGe_one (f : Dsa.Poly) (b : Nat) : Dsa.normGe [f] b = true ↔ ∃ j < 256, b ≤ Rounding.norm (f.at j) := by
  simpa using normGe_range 1 b fun _ => f

theorem walk_eq (sign : Nat → Bool) : ∀ (z : List Byte) (i : Nat) (p : List Nat) (c : Nat → Int),
    (Sig.sibLoop sign (nat z) i c).2 = (z.foldl ballStep (i, p)).1
  | [], _, _, _ => rfl
  | b :: z, i, p, c => by
    rw [show nat (b :: z) = b.toNat :: nat z from rfl, Sig.sibLoop, List.foldl_cons, ballStep]
    by_cases h : 256 ≤ i
    · rw [if_pos h, if_neg (by omega), ← walk_eq sign z i p c]
      cases z with
      | nil => rfl
      | cons d z => rw [show nat (d :: z) = d.toNat :: nat z from rfl, Sig.sibLoop, if_pos h]
    · rw [if_neg h]
      by_cases g : i < b.toNat
      · rw [if_pos g, if_neg (by omega)]; exact walk_eq ..
      · rw [if_neg g, if_pos ⟨by omega, by omega⟩]; exact walk_eq ..
theorem walk_done (p : List Nat) : ∀ z : List Byte, z.foldl ballStep (256, p) = (256, p)
  | [] => rfl
  | _ :: z => by rw [List.foldl_cons, ballStep, if_neg (by simp), walk_done p z]
theorem walk_more {τ m n : Nat} (s : Nat → Byte) (h : (ballWalk τ (take s m)).1 = 256) (h8 : 8 ≤ m) :
    (ballWalk τ (take s (m + n))).1 = 256 := by
  unfold ballWalk at h ⊢
  rw [← bytesAt_zero] at h ⊢
  rw [bytesAt_add, List.drop_append_of_le_length (by simp [bytesAt, h8]), List.foldl_append]
  generalize List.foldl ballStep _ (List.drop 8 _) = w at h
  obtain ⟨i, p⟩ := w
  cases h
  rw [walk_done]
/-- At ML-DSA-87 the stream of this note is the longer one. -/
theorem complete87 (h : P = Dsa.mldsa87) {ct : List Byte} (f : FullC P ct) :
    ∃ c, Gives keccakOracle (Fips.sampleInBall (nat ct)) c ∧ 256 ≤ c.2 := by
  first
  | exact absurd (congrArg (·.k) h) (by decide)
  | refine ⟨_, by simp only [Fips.sampleInBall_eq, gives_bind, hash256, gives_pure, exists_eq_left, byt_nat]; rfl, ?_⟩
    rw [drop_nat, walk_eq _ _ _ []]
    exact Nat.le_of_eq (walk_more (n := 112) _ f (by decide)).symm

attribute [local irreducible] Fips.nttInv Dsa.ntt Dsa.nttInv Fips.poly Dsa.poly Sig.sumTo dot MlDsa.hash Dsa.H
  Fips.expandA Fips.expandS Fips.expandMask Fips.sampleInBall Dsa.expandA Dsa.expandS Dsa.expandMask Dsa.sampleInBall
  Encode.bitPack Dsa.bitPack matrix nat product Encode.weight Rounding.modpm Dsa.w1Encode
  View.places

set_option maxRecDepth 20000 in
theorem view {A μ ρ κ x r ρ₀ K tr} {s1 s2 t0 : Nat → Dsa.Poly}
    (g : Gives keccakOracle (View.attempt A ((List.range P.l).map fun i => (Dsa.ntt (s1 i)).toArray)
      ((List.range P.k).map fun i => (Dsa.ntt (s2 i)).toArray) ((List.range P.k).map fun i => (Dsa.ntt (t0 i)).toArray) (nat μ) (nat ρ) κ) x)
    (f : Gives keccakOracle (Fips.pass A ((List.range P.l).map fun i => (Dsa.ntt (s1 i)).toArray)
      ((List.range P.k).map fun i => (Dsa.ntt (s2 i)).toArray) ((List.range P.k).map fun i => (Dsa.ntt (t0 i)).toArray) (nat μ) (nat ρ) κ) r) :
    x[0]! = nat (commitHash P (matrix A) μ ρ κ) ∧ first x < 256 ∧ ((∃ c, Gives keccakOracle (Fips.sampleInBall x[0]!) c ∧ 256 ≤ c.2) → r ≠ none ∧
      firstRefused P ⟨ρ₀, K, tr, (List.range P.l).map s1, (List.range P.k).map s2, (List.range P.k).map t0⟩ (matrix A) μ ρ κ =
        some (first x)) := by
  simp only [View.attempt, gives_bind, hash256, exists_eq_left, gives_pure] at g
  simp only [Fips.pass, Fips.bitPack_eq, Fips.bitUnpack_eq, Fips.centred_eq, gives_bind, hash256, exists_eq_left] at f
  obtain ⟨y, gy, c, gc, g⟩ := g
  obtain ⟨y', gy', c', gc', f⟩ := f
  cases gy.unique gy'
  cases gc.unique gc'
  obtain ⟨u, hu, rfl⟩ := expandMask_eq gy
  rw [times_eq A fun i _ => near_poly (w := u i) fun _ _ => rfl] at gc g
  rw [ntt_eq (near_poly (w := Dsa.poly c.1) fun j hj => by rw [at_poly _ hj]), scale_eq, scale_eq, scale_eq] at g
  simp only [firstRefused, commitHash, hu, times_range]
  simp only [List.map_map, Function.comp_def, matrix_eq, each_range (Dsa.highBits _), each_range (Dsa.lowBits _), each2_range]
  erw [w1Encode_eq (fun i hi j hj => by erw [get_tab _ hi, get_arr, ← highBits_eq, ← at_map (Dsa.highBits P.γ2) _ hj]) (by exact fun _ _ => high_lt _)] at gc g
  simp only [byt_append, byt_nat] at gc g
  subst g
  refine ⟨rfl, first_lt (a := P.l) (b := P.k) (by decide), fun ⟨d, gd, full⟩ => ?_⟩
  cases gc.unique gd
  refine ⟨fun e => ?_, ?_⟩
  · rw [if_neg (by omega), e] at f
    split at f <;> cases f
  erw [sampleInBall_eq gc (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, times_range, each2_range, each_range, List.map_map, Function.comp_def]
  refine congrArg some (first_places (fun i hi => ?_) fun i hi => ?_).symm
  · rw [normGe_one]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    have := near_poly (w := u i) (fun _ _ => rfl) j
    erw [decide_eq_true_eq, get_tab _ hi, get_tab _ hi, get_arr, at_map2 _ _ _ hj]
    refine iff_of_eq (congrArg _ ?_)
    simp only [Rounding.norm_eq, Rounding.modpm]
    rw [Int.add_emod, ← this, ← Int.add_emod]
  · rw [normGe_one]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    erw [decide_eq_true_eq, get_tab _ hi, get_tab _ hi, get_arr, get_arr, at_map _ _ hj, at_map2 _ _ _ hj, lowBits_eq, norm_low]
    rfl

end Bridge
