import Aggregate.Flat.Statement.Stream

/-! # The stream of a pair: reading what was written, and writing back -/

namespace Aggregate.Flat.Ring
open Digest.Family

theorem p_lt : p < 2 ^ 41 := by decide

/-! ## Lists of draws -/

theorem length_overW : ∀ ds vs : List ℕ, (overW ds vs).length = ds.length
  | d :: ds, v :: vs => by unfold overW; split <;> simp [length_overW]
  | [], _ => by unfold overW; rfl
  | _ :: _, [] => by unfold overW; rfl

theorem overW_lt (ds vs : List ℕ) (hd : ∀ d ∈ ds, d < 2 ^ 41) (hv : ∀ v ∈ vs, v < p) :
    ∀ d ∈ overW ds vs, d < 2 ^ 41 := by
  have := p_lt
  induction ds generalizing vs with
  | nil => cases vs <;> simpa [overW] using hd
  | cons d ds ih =>
    cases vs with
    | nil => simpa [overW] using hd
    | cons v vs =>
      simp only [List.forall_mem_cons] at hd hv
      unfold overW
      split
      · simp only [List.forall_mem_cons]; exact ⟨by omega, ih vs hd.2 hv.2⟩
      · simp only [List.forall_mem_cons]; exact ⟨hd.1, ih _ hd.2 (List.forall_mem_cons.2 hv)⟩

theorem kept_overW (ds vs : List ℕ) (hv : ∀ v ∈ vs, v < p) (hl : vs.length ≤ (ds.filter (· < p)).length) :
    (overW ds vs).filter (· < p) = vs ++ (ds.filter (· < p)).drop vs.length := by
  induction ds generalizing vs with
  | nil => cases vs <;> simp_all [overW]
  | cons d ds ih =>
    cases vs with
    | nil => simp [overW]
    | cons v vs =>
      have hv' := List.forall_mem_cons.1 hv
      unfold overW
      by_cases h : d < p
      · rw [List.filter_cons_of_pos (by simpa using h)] at hl
        rw [if_pos h, List.filter_cons_of_pos (by simpa using hv'.1), List.filter_cons_of_pos (by simpa using h),
          ih vs hv'.2 (by simpa using hl)]
        simp
      · rw [List.filter_cons_of_neg (by simpa using h)] at hl
        rw [if_neg h, List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_neg (by simpa using h), ih _ hv hl]

theorem overW_back (ds vs : List ℕ) (hv : ∀ v ∈ vs, v < p) (hl : vs.length ≤ (ds.filter (· < p)).length) :
    overW (overW ds vs) ((ds.filter (· < p)).take vs.length) = ds := by
  induction ds generalizing vs with
  | nil => cases vs <;> simp_all [overW]
  | cons d ds ih =>
    cases vs with
    | nil => cases ds <;> simp [overW]
    | cons v vs =>
      have hv' := List.forall_mem_cons.1 hv
      by_cases h : d < p
      · rw [List.filter_cons_of_pos (by simpa using h)] at hl ⊢
        rw [overW, if_pos h, List.length_cons, List.take_succ_cons, overW, if_pos hv'.1, ih vs hv'.2 (by simpa using hl)]
      · rw [List.filter_cons_of_neg (by simpa using h)] at hl ⊢
        have e := ih _ hv hl
        rw [overW, if_neg h]
        cases hk : ds.filter (· < p) with
        | nil => rw [hk] at hl; simp at hl
        | cons w ws =>
          rw [hk, List.length_cons, List.take_succ_cons] at e
          rw [List.length_cons, List.take_succ_cons, overW, if_neg h, e]

/-! ## Numbers of 128 bits -/

theorem dig (a b c s : ℕ) (ha : a < 2 ^ 41) (hb : b < 2 ^ 41) (hc : c < 2 ^ 41) :
    (a + 2 ^ 41 * b + 2 ^ 82 * c + 2 ^ 123 * s) % 2 ^ 41 = a ∧ (a + 2 ^ 41 * b + 2 ^ 82 * c + 2 ^ 123 * s) / 2 ^ 41 % 2 ^ 41 = b ∧
    (a + 2 ^ 41 * b + 2 ^ 82 * c + 2 ^ 123 * s) / 2 ^ 82 % 2 ^ 41 = c ∧ (a + 2 ^ 41 * b + 2 ^ 82 * c + 2 ^ 123 * s) / 2 ^ 123 = s := by
  norm_num at *
  omega
theorem split128 (v : ℕ) (h : v < 2 ^ 128) : v % 2 ^ 64 + 2 ^ 64 * (v / 2 ^ 64) = v ∧ v / 2 ^ 64 < 2 ^ 64 := by
  norm_num at *; omega
theorem join128 (v : ℕ) : v % 2 ^ 41 + 2 ^ 41 * (v / 2 ^ 41 % 2 ^ 41) + 2 ^ 82 * (v / 2 ^ 82 % 2 ^ 41) + 2 ^ 123 * (v / 2 ^ 123) = v := by
  norm_num; omega

/-! ## Words and draws -/

theorem length_draws (x : Stream) : (draws x).length = 8211 := List.length_ofFn

theorem draws_lt (x : Stream) : ∀ d ∈ draws x, d < 2 ^ 41 := fun d hd => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
  exact Nat.mod_lt _ (by positivity)

theorem pairAt_congr (x : Stream) {a b : ℕ} (e : a = b) (ha hb) : pairAt x a ha = pairAt x b hb := by subst e; rfl

theorem pairAt_lt (x : Stream) (k hk) : pairAt x k hk < 2 ^ 128 := by
  have := (x ⟨2 * k, by omega⟩).isLt; have := (x ⟨2 * k + 1, by omega⟩).isLt
  unfold pairAt; norm_num at *; omega

theorem getD_draws (x : Stream) (k j : ℕ) (hk : k < 2737) (hj : j < 3) :
    (draws x).getD (3 * k + j) 0 = pairAt x k hk / 2 ^ (41 * j) % 2 ^ 41 := by
  rw [draws, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
    pairAt_congr x (show (3 * k + j) / 3 = k by omega), show (3 * k + j) % 3 = j by omega]

theorem getD_lt {ds : List ℕ} (hd : ∀ d ∈ ds, d < 2 ^ 41) (i : ℕ) : ds.getD i 0 < 2 ^ 41 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ds[i]? with
  | none => simp
  | some d => exact hd d (List.mem_of_getElem? h)

theorem vAt_congr (x : Stream) (ds : List ℕ) {a b : ℕ} (e : a = b) (ha hb) : vAt x ds a ha = vAt x ds b hb := by
  subst e; rfl

theorem vAt_lt (x : Stream) (ds : List ℕ) (hd : ∀ d ∈ ds, d < 2 ^ 41) (k hk) : vAt x ds k hk < 2 ^ 128 := by
  have := getD_lt hd (3 * k); have := getD_lt hd (3 * k + 1); have := getD_lt hd (3 * k + 2)
  have := pairAt_lt x k hk
  unfold vAt; norm_num at *; omega

theorem pairAt_ofDraws (x : Stream) (ds : List ℕ) (hd : ∀ d ∈ ds, d < 2 ^ 41) (k hk) :
    pairAt (ofDraws x ds) k hk = vAt x ds k hk := by
  obtain ⟨s1, s2⟩ := split128 _ (vAt_lt x ds hd k hk)
  unfold pairAt ofDraws
  simp only [Fin.val_ofNat, show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, if_true,
    show ((1 : ℕ) = 0) = False from by decide, if_false]
  rw [vAt_congr x ds (show 2 * k / 2 = k by omega) _ hk, vAt_congr x ds (show (2 * k + 1) / 2 = k by omega) _ hk]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.mod_eq_of_lt s2]
  exact s1

theorem draws_ofDraws (x : Stream) (ds : List ℕ) (hl : ds.length = 8211) (hd : ∀ d ∈ ds, d < 2 ^ 41) :
    draws (ofDraws x ds) = ds := by
  refine List.ext_getElem (by rw [length_draws, hl]) fun i h1 h2 => ?_
  have h1' := h1
  rw [length_draws] at h1'
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, show i = 3 * (i / 3) + i % 3 by omega,
    getD_draws _ _ _ (by omega) (by omega), pairAt_ofDraws x ds hd]
  obtain ⟨d0, d1, d2, -⟩ := dig _ _ _ (pairAt x (i / 3) (by omega) / 2 ^ 123) (getD_lt hd (3 * (i / 3)))
    (getD_lt hd (3 * (i / 3) + 1)) (getD_lt hd (3 * (i / 3) + 2))
  unfold vAt
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h <;> rw [h]
  · simpa using d0
  · simpa using d1
  · simpa using d2

theorem ofDraws_draws (x : Stream) : ofDraws x (draws x) = x := funext fun i => by
  have hi := i.isLt
  apply Fin.ext
  have lt := pairAt_lt x (i.val / 2) (by omega)
  have j := join128 (pairAt x (i.val / 2) (by omega))
  have g0 := getD_draws x (i.val / 2) 0 (by omega) (by omega)
  have g1 := getD_draws x (i.val / 2) 1 (by omega) (by omega)
  have g2 := getD_draws x (i.val / 2) 2 (by omega) (by omega)
  simp only [Nat.add_zero, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at g0 g1 g2
  have hv : vAt x (draws x) (i.val / 2) (by omega) = pairAt x (i.val / 2) (by omega) := by
    unfold vAt; rw [g0, g1, g2, show 41 * 2 = 82 by rfl, j]
  simp only [ofDraws, Fin.val_ofNat, hv]
  obtain ⟨s1, s2⟩ := split128 _ lt
  have w0 := (x ⟨2 * (i.val / 2), by omega⟩).isLt
  have w1 := (x ⟨2 * (i.val / 2) + 1, by omega⟩).isLt
  unfold pairAt at s1 s2 ⊢
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · rw [if_pos h, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by simp only; omega)
    conv_rhs => rw [this]
    norm_num at *; omega
  · rw [if_neg (by omega)]
    have : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by simp only; omega)
    conv_rhs => rw [this]
    norm_num at *; omega

theorem ofDraws_ofDraws (x : Stream) (ds ds' : List ℕ) (hd : ∀ d ∈ ds, d < 2 ^ 41) :
    ofDraws (ofDraws x ds) ds' = ofDraws x ds' := funext fun i => by
  have hi := i.isLt
  have top : vAt (ofDraws x ds) ds' (i.val / 2) (by omega) = vAt x ds' (i.val / 2) (by omega) := by
    have e : pairAt (ofDraws x ds) (i.val / 2) (by omega) / 2 ^ 123 = pairAt x (i.val / 2) (by omega) / 2 ^ 123 := by
      rw [pairAt_ofDraws x ds hd]; unfold vAt; exact (dig _ _ _ _ (getD_lt hd _) (getD_lt hd _) (getD_lt hd _)).2.2.2
    unfold vAt; rw [e]
  simp only [ofDraws, top]

/-! ## Values and pairs -/

theorem pair_values (G : KeyMatrix flatRing) : pair (values G) = G := by
  ext t c u
  have hu : u.val < 4096 := u.isLt
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rcases t with t | t <;> obtain rfl : t = 0 := Subsingleton.elim _ _
  · show values G (.ofNat _ (0 + u.val)) = G (.inl 0) 0 u
    have : (Fin.ofNat 8192 (0 + u.val)).val < 4096 := by simp [Fin.val_ofNat]; omega
    rw [values, if_pos this]
    exact congrArg (G _ 0) (Fin.ext (by simp only [Fin.val_ofNat]; omega))
  · show values G (.ofNat _ (4096 + u.val)) = G (.inr 0) 0 u
    have : ¬ (Fin.ofNat 8192 (4096 + u.val)).val < 4096 := by simp [Fin.val_ofNat]; omega
    rw [values, if_neg this]
    exact congrArg (G _ 0) (Fin.ext (by simp only [Fin.val_ofNat]; omega))

theorem values_pair (v : Fin 8192 → ZMod p) : values (pair v) = v := funext fun i => by
  have := i.isLt
  unfold values pair
  split_ifs with h
  · exact congrArg v (Fin.ext (by simp [Fin.val_ofNat]; omega))
  · exact congrArg v (Fin.ext (by simp [Fin.val_ofNat]; omega))

/-! ## Reading what was written, and writing back -/

theorem values_lt (G : KeyMatrix flatRing) : ∀ v ∈ List.ofFn (fun i => (values G i).val), v < p := fun v hv => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  exact ZMod.val_lt _

theorem kept_write (x : Stream) (G : KeyMatrix flatRing) (h : ¬ (kept x).length < 8192) :
    kept (write x G) = List.ofFn (fun i => (values G i).val) ++ (kept x).drop 8192 := by
  have hl : (List.ofFn fun i => (values G i).val).length ≤ ((draws x).filter (· < p)).length := by
    rw [List.length_ofFn]; exact not_lt.1 h
  have := kept_overW _ _ (values_lt G) hl
  rw [List.length_ofFn] at this
  rw [write, if_neg h, kept, draws_ofDraws _ _ (by rw [length_overW, length_draws])
    (overW_lt _ _ (draws_lt x) (values_lt G)), this]; rfl

theorem read_write (x : Stream) (G : KeyMatrix flatRing) : read (write x G) = (read x).map fun _ => G := by
  by_cases h : (kept x).length < 8192
  · rw [write, if_pos h, read, if_pos h]; rfl
  · have hk := kept_write x G h
    have hl : ¬ (kept (write x G)).length < 8192 := by rw [hk, List.length_append, List.length_ofFn]; omega
    rw [read, if_neg hl, read, if_neg h, Option.map_some, Option.some_inj]
    refine (congrArg pair (funext fun i => ?_)).trans (pair_values G)
    rw [hk, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    exact ZMod.natCast_zmod_val _

theorem write_back (x : Stream) (G : KeyMatrix flatRing) : write (write x G) ((read x).getD G) = x := by
  by_cases h : (kept x).length < 8192
  · rw [show write x G = x from if_pos h, write, if_pos h]
  · have hk := kept_write x G h
    have hl : ¬ (kept (write x G)).length < 8192 := by rw [hk, List.length_append, List.length_ofFn]; omega
    have hv : (List.ofFn fun i => (values (pair fun i : Fin 8192 => (((kept x).getD i 0 : ℕ) : ZMod p)) i).val) =
        (kept x).take 8192 := by
      rw [values_pair]
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_take]; omega) fun i h1 h2 => ?_
      rw [List.length_ofFn] at h1
      rw [List.getElem_ofFn, List.getElem_take, ZMod.val_natCast, List.getD_eq_getElem _ _ (by omega)]
      exact Nat.mod_eq_of_lt (of_decide_eq_true (List.mem_filter.1 (List.getElem_mem (l := kept x) (by omega))).2)
    rw [read, if_neg h, Option.getD_some, show write (write x G) _ = ofDraws (write x G) _ from if_neg hl, hv]
    have hw : write x G = ofDraws x (overW (draws x) (List.ofFn fun i => (values G i).val)) := if_neg h
    rw [hw, ofDraws_ofDraws _ _ _ (overW_lt _ _ (draws_lt x) (values_lt G)),
      draws_ofDraws _ _ (by rw [length_overW, length_draws]) (overW_lt _ _ (draws_lt x) (values_lt G))]
    have := overW_back (draws x) (List.ofFn fun i => (values G i).val) (values_lt G)
      (by rw [List.length_ofFn]; exact not_lt.1 h)
    rw [List.length_ofFn] at this
    rw [show kept x = (draws x).filter (· < p) from rfl, this, ofDraws_draws]

/-- The streams of the flat digest, as a source of pairs. -/
def source : Aggregate.Streams.Source (KeyMatrix flatRing) where
  X := Stream
  read := read
  write := write
  read_write := read_write
  write_back := write_back

end Aggregate.Flat.Ring
