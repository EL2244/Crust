import LargeTables.Witness.Honest.RealStart

/-! # An honest batch from any state: the rounds -/
noncomputable section
namespace LargeTables.Setting
open Finset Function Classical Common SeedEngine Program
open scoped ENNReal
variable {G : Setting} {C' : Finset G.H} {X : G.Profile}

/-- A call of the chain holds the digest g. -/
def Asked (T : Tab (Hash.Ans G)) (g : G.Dg) : Prop := ∃ r e, T (.chain r g e) ≠ none
theorem mean_asked {T : Tab (Hash.Ans G)} {c : ℕ} (h : Tab.size T ≤ c) : mean (unif G.Dg) (fun g => ind (Asked T g)) ≤ c / Fintype.card G.Dg := by
  let φ : G.Hash → G.Dg := fun | .chain _ g _ => g | _ => Classical.arbitrary _
  refine le_trans (mean_ind_mono _ fun g _ ⟨r, e, k⟩ => ?_) (mean_unif_set (φ '' Tab.dom T) c ((Set.encard_image_le _ _).trans h))
  exact ⟨.chain r g e, k, rfl⟩
namespace Fixed
variable {F : G.Fixed} {M : G.Moving} {n : ℕ}
theorem round_early [Nonempty G.H] {s : G.State} (hs : On C' n F M s.1) {z : G.Hash} {g : G.H → Hash.Ans G z → Option G.Live}
    (hT : ∀ j, F.take M j = g j <$> call z) (φ) : mean (lawWith (host C' X) (roundAt n F M) s) φ =
      mean (ro (Hash.law G) z s.2) fun a => mean (lawWith (host C' X) (roundAt n F M) (s.1, a.2)) φ := by
  rw [all_first ((ro (Hash.law G) z s.2).map fun a => (s.1, a.2)) ?_, mean_map]
  intro j ψ
  obtain ⟨mem, e⟩ := host_reply (C' := C') (X := X) (hs.2 j) (F.reply M j)
  have t : s.1.parties.table ∅ C' (F.live M j).prog = F.t := hs.1
  have k : (F.live M j).take F.t j (F.reply M j) = g j <$> call z := hT j
  obtain ⟨s, T⟩ := s
  simp only at e t
  simp only [lawWith_call, mean_map, e, t, k, mean_lawWith_map]
  refine mean_congr _ fun a ha => ?_
  rw [ro_some _ (v := a.1) (by rw [(mem_ro _ ha).1]; simp), mean_pure]
/-- The chance that the batch does not end well after i more rounds, seen from the state s₀. -/
def misses (C' : Finset G.H) (X : G.Profile) (n : ℕ) (F : G.Fixed) (s₀ : G.Real) (i : ℕ) (m : G.H → G.Sent) (s : G.State) : ℝ≥0∞ :=
  mean (lawWith (host C' X) (rounds F.P F.B F.c n i m) s) fun r => ind (¬ ∃ g, Ended C' n F g s₀ r.2.1)
theorem misses_succ (s₀) (i : ℕ) (s : G.State) : misses C' X n F s₀ (i + 1) (F.msgs M) s =
    mean (lawWith (host C' X) (roundAt n F M) s) fun r => misses C' X n F s₀ i r.1 r.2 := by
  simp only [misses, rounds, mean_lawWith_seq]; rfl
theorem asked [Nonempty G.H] {s₀} {s : G.State} (hs : On C' n F M s.1) {z : G.Hash} {bad worse : Hash.Ans G z → Prop} {N : Hash.Ans G z → G.Moving}
    (hT : ∀ j, F.take M j = (fun a => if bad a then none else some (F.live (N a) j)) <$> call z) (ne : ∀ a, (N a).taken ≠ F.levels + 4) {i : ℕ} {x δ : ℝ≥0∞}
    (hδ : mean (ro (Hash.law G) z s.2) (fun a => ind (bad a.1 ∨ worse a.1)) ≤ δ)
    (ih : ∀ a (u : G.State), ¬ worse a → u.2 = update s.2 z (some a) → Same s.1 u.1 → u.1.memory = s.1.memory → On C' n F (N a) u.1 →
      misses C' X n F s₀ i (F.msgs (N a)) u ≤ x) : misses C' X n F s₀ (i + 1) (F.msgs M) s ≤ x + δ := by
  rw [misses_succ, round_early hs hT]
  refine le_trans (mean_mono _ fun a ha => ?_) ((mean_add _ (fun _ => x) fun a => ind (bad a.1 ∨ worse a.1)).trans_le (add_le_add (mean_const ..).le hδ))
  by_cases b : bad a.1 ∨ worse a.1
  · exact (mean_le_one _ fun _ => mean_ind_le_one ..).trans (by rw [ind_pos b]; exact le_add_self)
  refine (mean_le _ fun r hr => ?_).trans le_self_add
  have e := (mem_ro _ ha).1
  obtain ⟨e1, sm, me, M', rfl, h1, h2⟩ := moved_on (s := (s.1, a.2)) hs (N := fun j L => L = F.live (N a.1) j) (I := (· = N a.1)) (fun j p hp => by
    rw [hT, mem_lawWith_map, lawWith_call, ro_some _ (v := a.1) (by rw [e]; simp)] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    exact ⟨rfl, _, if_neg fun k => b (.inl k), rfl⟩) (fun L h => ⟨_, rfl, ne _, h⟩) (by rintro j L rfl; rfl) r hr
  rw [h2]; exact ih _ _ (fun k => b (.inr k)) (e1.trans e) sm me h1
theorem Same.trans {s t u : G.Real} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
theorem misses_le (ok : F.Ok) (s₀ : G.Real) (c : ℕ) (i : ℕ) : ∀ (M : G.Moving) (s : G.State), M.taken + (i + 1) = F.levels + 4 → F.Holds M → On C' n F M s.1 →
    Same s₀ s.1 → s.1.memory = s₀.memory → (M.taken < F.levels → (∀ e, s.2 (.chain M.seen.length M.now e) = none) ∧ Tab.size s.2 ≤ (c + M.seen.length : ℕ)) →
    misses C' X n F s₀ (i + 1) (F.msgs M) s ≤ (min (F.levels - M.taken) F.P.height : ℕ) * .ofReal (15 * F.P.load) +
      (min (F.levels - M.taken) (F.P.height + 1) : ℕ) * ((c + F.P.height : ℕ) / Fintype.card G.Dg) := by
  haveI : Nonempty G.H := Fintype.card_pos_iff.1 (by have := ok.ok.holders; omega)
  have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  induction i with
  | zero =>
    intro M s hM h hs sm me _
    rw [misses_succ]
    refine (mean_le _ fun r hr => le_of_eq ?_).trans zero_le
    simp only [misses, rounds, mean_lawWith_pure]
    exact ind_neg (not_not.2 ⟨_, (last_on ok h (by omega) hs r hr).2.back sm me⟩)
  | succ i ih =>
    intro M s hM h hs sm me fr
    let x₀ : ℝ≥0∞ := (min (F.levels - (M.taken + 1)) F.P.height : ℕ) * .ofReal (15 * F.P.load) +
      (min (F.levels - (M.taken + 1)) (F.P.height + 1) : ℕ) * ((c + F.P.height : ℕ) / Fintype.card G.Dg)
    rcases lt_or_ge M.taken F.P.depth with k | k
    · rw [misses_succ]
      refine mean_le _ fun r hr => ?_
      obtain ⟨a, x, y, M', ⟨h', t, w, v⟩, hon, b⟩ := slices_on ok h k hs r hr
      rw [b]
      refine (ih M' r.2 (by omega) h' hon (Same.trans sm x) (y.trans me) fun _ => ?_).trans_eq (by congr 3 <;> omega)
      rw [a, w, v]; exact fr (by omega)
    rcases stage ok h k (by omega) with ⟨l, hT, hI⟩ | ⟨z, bad, hT, hI, -, nl, hb⟩
    · refine (asked (z := .form M.now) (N := fun a => { M with taken := M.taken + 1, formCoins := a }) (x := x₀) (bad := fun _ => False) (worse := fun _ => False) (δ := 0) hs (by simpa using hT) (fun _ => by simp only; omega) (by simp)
        fun a u _ _ x y hon => ih _ u (by simp only; omega) (hI a) hon (Same.trans sm x) (y.trans me) fun w => by simp only at w; omega).trans_eq ?_
      rw [add_zero]; simp only [x₀]; congr 3 <;> omega
    rcases lt_or_ge M.taken F.levels with l | l
    swap
    · refine (asked (z := .chain M.seen.length M.now z) (N := chained M z) (x := x₀) (worse := fun _ => False) (δ := 0) hs hT (fun _ => by simp only [chained]; omega)
        ((mean_ind_eq_zero ..).2 fun a _ w => w.elim (fun w => by have := (hb _ w).2.1; omega) id).le
        fun a u _ _ x y hon => ih _ u (by simp only [chained]; omega) (hI a) hon (Same.trans sm x) (y.trans me) fun w => by simp only [chained] at w; omega).trans_eq ?_
      rw [add_zero]; simp only [x₀]; congr 3 <;> omega
    obtain ⟨new, size⟩ := fr l
    have len : M.seen.length ≤ F.P.height := by have := h.1.len; split_ifs at this <;> omega
    refine (asked (z := .chain M.seen.length M.now z) (N := chained M z) (x := x₀) (worse := fun a : G.Dg × G.Coins => Asked s.2 a.1) (δ := (if F.P.depth < M.taken then 1 else 0 : ℕ) * .ofReal (15 * F.P.load) +
      (c + F.P.height : ℕ) / Fintype.card G.Dg) hs hT (fun _ => by simp only [chained]; omega) ?_
      fun a u w eu x y hon => ih _ u (by simp only [chained]; omega) (hI a) hon (Same.trans sm x) (y.trans me) fun _ => ⟨fun e' => ?_, ?_⟩).trans_eq ?_
    · rw [ro_none _ (new z), mean_map]
      refine (mean_ind_or_le ..).trans (add_le_add ?_ ?_)
      · split_ifs with d
        · rw [Nat.cast_one, one_mul]
          exact (mean_ind_mono _ fun a _ w => let ⟨_, _, ρ, x, y⟩ := hb a w; ⟨ρ, x, trivial, y⟩).trans (mean_meets_any F.P fun _ => True)
        · exact ((mean_ind_eq_zero ..).2 fun a _ w => d (hb a w).1).trans_le zero_le
      · show mean (unif (G.Dg × G.Coins)) (fun a => ind (Asked s.2 a.1)) ≤ _
        rw [mean_unif_prod]
        simp only [mean_const]
        exact mean_asked (size.trans (by exact_mod_cast Nat.add_le_add_left len c))
    · rw [eu, update_of_ne (by intro k; injection k with k; simp [chained] at k)]
      by_contra k'
      exact w ⟨_, _, k'⟩
    · rw [eu]
      refine (Tab.size_update_le ..).trans ((add_le_add size le_rfl).trans_eq ?_)
      simp [chained, add_assoc]
    · have a : min (F.levels - M.taken) F.P.height = min (F.levels - (M.taken + 1)) F.P.height + if F.P.depth < M.taken then 1 else 0 := by
        split_ifs <;> omega
      have b : min (F.levels - M.taken) (F.P.height + 1) = min (F.levels - (M.taken + 1)) (F.P.height + 1) + 1 := by omega
      rw [a, b]; simp only [x₀]; push_cast; ring
end Fixed
end LargeTables.Setting
