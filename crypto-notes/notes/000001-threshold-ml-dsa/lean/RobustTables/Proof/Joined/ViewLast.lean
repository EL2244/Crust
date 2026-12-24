import RobustTables.Proof.Joined.FormsRounds
/-! How the parts of an honest prover move with its masks. -/
noncomputable section
namespace RobustTables.Groups.Form
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Used Straight Sound Stops talk)
open RobustTools.Proof.Form (said_congr coin_congr weight_congr)
open SeedEngine (Triple lag)
open SeedEngine.Proof.Check

/-- The first claim holds `x₀` after all products. -/
theorem start_X {η K : Type} [CommRing K] (x : Grouped η K) (ω : ℕ → K) (v : η × (ℕ → K)) (a b : K) (k : ℕ) :
    (x.start ω v b).X () k = (x.start ω v a).X () k + (b - a) * if k = x.count then 1 else 0 := by
  by_cases s : k < x.shared.length
  · rw [if_neg (by unfold Grouped.count; omega), mul_zero, add_zero]
    simp only [Grouped.start, if_pos s]
  obtain ⟨k, rfl⟩ : ∃ m, k = x.shared.length + m := ⟨k - x.shared.length, by omega⟩
  rw [if_congr (show x.shared.length + k = x.count ↔ k = x.own.products.length from Nat.add_left_cancel_iff) rfl rfl]
  simp only [Grouped.start, if_neg s, Claim.start, List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left]
  rcases lt_trichotomy k x.own.products.length with c | rfl | c
  · rw [List.getElem?_append_left (by simpa using c), List.getElem?_append_left (by simpa using c), if_neg c.ne, mul_zero, add_zero]
  · rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_eq_none (by simpa using c), List.getElem?_eq_none (by simpa using c), if_neg c.ne', mul_zero, add_zero]

variable {G : Checks} (S : Statement G) (t : G.Talk) (c : G.Rg)

/-- The factor of `x₀` in the entries of `X` after `n` levels. -/
def share : ℕ → ℕ → G.K c
  | 0 => fun k => if k = (S c).count then 1 else 0
  | n + 1 => SeedEngine.fold (G.node c) ((spread S c).blocks.getD n 0) ((spread S c).blocks.drop (n + 1)).prod (share n) (coin t c (n + 1))
/-- The factor of `x₀` in the value of level `n` at node `m`. -/
def slope (h : G.Held c) (n m : ℕ) : G.K c :=
  let b := (spread S c).blocks.getD n 0
  let B := ((spread S c).blocks.drop (n + 1)).prod
  SeedEngine.inner B (SeedEngine.fold (G.node c) b B (share S t c n) (G.node c m))
    (SeedEngine.fold (G.node c) b B ((folded S t c h n).Y ()) (G.node c m))
variable {S t c}
/-- One hand, with one mask for each input. -/
def Like (h h' : G.Held c) : Prop := h'.1 = h.1 ∧ ∀ i, h'.2 (.input i) = h.2 (.input i)

theorem Like.wires {h h' : G.Held c} (l : Like h h') (e) : (spread S c).wires h' e = (spread S c).wires h e := by simp only [Claim.wires, l.1, l.2]

theorem Like.Y {h h' : G.Held c} (l : Like h h') (n : ℕ) : (folded S t c h' n).Y = (folded S t c h n).Y := by
  induction n with
  | zero => simp only [folded, Grouped.start, Claim.start, l.wires]
  | succ n ih => simp only [folded, Triple.next, ih]

theorem Like.slope {h h' : G.Held c} (l : Like h h') (n m : ℕ) : slope S t c h' n m = slope S t c h n m := by
  simp only [Form.slope, l.Y]

theorem Like.X {h h' : G.Held c} (l : Like h h') (n k : ℕ) :
    (folded S t c h' n).X () k = (folded S t c h n).X () k + (h'.2 .last - h.2 .last) * share S t c n k := by
  induction n generalizing k with
  | zero =>
    rw [folded, folded, l.wires, share]
    exact start_X ..
  | succ n ih =>
    simp only [folded, Triple.next, share, SeedEngine.fold, ih, mul_add, sum_add_distrib, mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)

theorem Like.part {h h' : G.Held c} (l : Like h h') (n m : ℕ) :
    (folded S t c h' n).part (G.node c) ((spread S c).blocks.getD n 0) ((spread S c).blocks.drop (n + 1)).prod (G.node c m) () =
      (folded S t c h n).part (G.node c) ((spread S c).blocks.getD n 0) ((spread S c).blocks.drop (n + 1)).prod (G.node c m) () +
        (h'.2 .last - h.2 .last) * Form.slope S t c h n m := by
  simp only [Triple.part, Form.slope, SeedEngine.inner, l.Y, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← add_mul]
  congr 1
  simp only [SeedEngine.fold, l.X, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem share_congr {t' : G.Talk} {n : ℕ} (e : ∀ i ≤ n, t[i]? = t'[i]?) : share S t c n = share S t' c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [share, share, ih fun i hi => e i (by omega), coin_congr (e _ le_rfl)]

theorem slope_take (h : G.Held c) {n k : ℕ} (hn : n < k) (m : ℕ) : slope S (t.take k) c h n m = slope S t c h n m := by
  simp only [slope, folded_take h hn]
  rw [share_congr (t' := t) fun i hi => by rw [List.getElem?_take, if_pos (by omega)]]

/-- A later part moves with `x₀` and with the masks of its level. -/
theorem part_like {h h' : G.Hand} (l : Like (h c) (h' c)) (m : ℕ) : part S t h' c m = part S t h c m +
    if Used (spread S) c t.length m ∧ t.length ≠ 0 then
      if t.length ≤ depth (spread S) then ((h' c).2 .last - (h c).2 .last) * slope S t c (h c) (t.length - 1) m -
        ((h' c).2 (.level (t.length - 1) m) - (h c).2 (.level (t.length - 1) m))
      else ((h' c).2 .last - (h c).2 .last) * share S t c (spread S c).blocks.length 0
    else 0 := by
  by_cases u : Used (spread S) c t.length m
  · by_cases z : t.length = 0
    · rw [if_neg fun w => w.2 z, add_zero]
      simp only [part, if_pos u, if_pos z, l.1, l.2]
    · rw [if_pos ⟨u, z⟩]
      simp only [part, if_pos u, if_neg z]
      split_ifs with d
      · obtain ⟨n, hn⟩ : ∃ n, t.length = n + 1 := ⟨t.length - 1, by omega⟩
        simp only [hn, Nat.add_sub_cancel, l.part]
        ring
      · exact l.X ..
  · rw [if_neg fun w => u w.1, add_zero]
    simp only [part, if_neg u]

/-- If no coin meets a node, one entry in range holds `x₀`, with a unit for its factor. -/
theorem share_one (ok : G.Ok) (v : Valid S) (p : ¬ (spread S c).Plain) {n : ℕ} (hn : n ≤ (spread S c).blocks.length)
    (no : ∀ i < n, ¬ SeedEngine.Meets (G.node c) (coin t c (i + 1))) :
    ∃ k₀ < len S c n, ∃ r, IsUnit r ∧ ∀ k < len S c n, share S t c n k = if k = k₀ then r else 0 := by
  induction n with
  | zero =>
    refine ⟨(S c).count, ?_, 1, isUnit_one, fun _ _ => rfl⟩
    exact count_lt v p
  | succ n ih =>
    obtain ⟨k₀, hk, r, hr, e⟩ := ih (by omega) fun i hi => no i (by omega)
    obtain ⟨-, -, h8⟩ := blocks_ok v c (n := n) hn
    rw [(len_step v hn).1] at hk e
    rw [(len_step v hn).2]
    set b := (spread S c).blocks.getD n 0
    set B := ((spread S c).blocks.drop (n + 1)).prod
    have pos : 0 < B := Nat.pos_of_ne_zero fun z => by simp [z] at hk
    have lt : k₀ / B < b := (Nat.div_lt_iff_lt_mul pos).2 hk
    refine ⟨k₀ % B, Nat.mod_lt _ pos, _, (isUnit_lag (ok c).2.1 (by omega) lt (no n n.lt_succ_self)).mul hr, fun k hk' => ?_⟩
    have at' (m) (hm : m ∈ range b) : share S t c n (m * B + k) = if m = k₀ / B ∧ k = k₀ % B then r else 0 := by
      rw [e _ (by have := mem_range.1 hm; nlinarith)]
      refine if_congr ⟨fun w => ?_, fun w => by rw [w.1, w.2, Nat.div_add_mod']⟩ rfl rfl
      subst w
      rw [add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hk', zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk']
      exact ⟨rfl, rfl⟩
    rw [share, SeedEngine.fold, sum_congr rfl fun m hm => by rw [at' m hm]]
    split_ifs with w
    · rw [sum_eq_single_of_mem _ (mem_range.2 lt) fun m _ ne => by simp [ne], if_pos ⟨rfl, w⟩]
    · simp [w]

theorem share_unit (ok : G.Ok) (v : Valid S) (p : ¬ (spread S c).Plain) (hl : t.length = depth (spread S) + 1) (no : ¬ Stops (spread S) t) :
    IsUnit (share S t c (spread S c).blocks.length 0) := by
  have := le_depth S c
  obtain ⟨k₀, hk, r, hr, e⟩ := share_one (t := t) ok v p le_rfl fun i hi w => no ⟨c, i, hi, by omega, w⟩
  simp only [len, if_neg p, List.drop_length, List.prod_nil, Nat.lt_one_iff] at hk e
  rw [e 0 rfl, if_pos hk.symm]
  exact hr

theorem used_level (v : Valid S) {n m : ℕ} (h0 : n ≠ 0) (hn : n ≤ depth (spread S)) (u : Used (spread S) c n m) : m < 15 := by
  simp only [Used, if_neg h0, if_pos hn] at u
  by_cases k : n - 1 < (spread S c).blocks.length
  · have := (blocks_ok v c k).2.2; omega
  · rw [List.getD_eq_default _ _ (not_lt.1 k)] at u; omega

end RobustTables.Groups.Form
