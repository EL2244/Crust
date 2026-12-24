-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgSolveAll`.
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSolveEqn
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSolveTri
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchReads
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog
namespace Solve
open Classical Finset Moulin.Proof
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G)

def sameSub (R : Dealt → Dealt → Prop) : Submodule Fp Affine where
  carrier := {x | ∀ v v', R v v' → x v = x v'}
  add_mem' := fun {x y} hx hy v v' h => show x v + y v = x v' + y v' by rw [hx v v' h, hy v v' h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx v v' h => show c • x v = c • x v' by rw [hx v v' h]
abbrev Before (n : ℕ) : Dealt → Dealt → Prop := Agree (Eqn.Valid t) (Eqn.cell t γ) Eqn.rank n
def Low (n : ℕ) : Submodule Fp Affine := sameSub fun u u' => ∃ v v' s, s < t.slots ∧ Before t γ n v v' ∧ u = atSlot t v s ∧ u' = atSlot t v' s
def LowK (n : ℕ) : Submodule Fp Affine := sameSub (Before t γ n)
variable {t γ} {n : ℕ}
theorem Low.at {x : Affine} (h : x ∈ Low t γ n) {v v' : Dealt} (e : Before t γ n v v') {s : ℕ} (hs : s < t.slots) :
    x (atSlot t v s) = x (atSlot t v' s) := h _ _ ⟨v, v', s, hs, e, rfl, rfl⟩
theorem low_of {x : Affine} (h : ∀ v v' s, s < t.slots → Before t γ n v v' → x (atSlot t v s) = x (atSlot t v' s)) : x ∈ Low t γ n := by
  rintro _ _ ⟨v, v', s, hs, e, rfl, rfl⟩; exact h v v' s hs e
theorem low_mono {n' : ℕ} (h : n ≤ n') : Low t γ n ≤ Low t γ n' := fun _ hx => low_of fun _ _ _ hs e => Low.at hx (e.mono h) hs
theorem one_low : (1 : Affine) ∈ Low t γ n := low_of fun _ _ _ _ _ => rfl
theorem points_low {l : List (Affine × Affine)} {x : Affine} (hx : x ∈ Low t γ n) (hl : ∀ z ∈ l, z.1 ∈ Low t γ n ∧ z.2 ∈ Low t γ n)
    {v v' : Dealt} (e : Before t γ n v v') {s : ℕ} (hs : s < t.slots) :
    onPoints (read (atSlot t v s)) (l, x) = onPoints (read (atSlot t v' s)) (l, x) := by
  simp only [onPoints, read, Low.at hx e hs]
  exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun z hz => by
    rw [Low.at (hl z hz).1 e hs, Low.at (hl z hz).2 e hs]))

variable (hz : Sized t) (h3 : Test t γ 3)
include hz
theorem a_low {e : ℕ} (he : e < roots t) : plainValue t e ∈ Low t γ n :=
  low_of fun _ _ _ hs h => h false _ fun x hx e' => absurd e' (x.ne_a hz hx he hs)
include h3
theorem given_low {m : ℕ} (hm : 3 ≤ m) (g : ℕ) : given t false m g ∈ Low t γ n :=
  low_of fun _ _ s _ h => h false _ fun x hx e' => absurd e' (x.ne_given hz h3 hx
    ((Nat.mul_le_mul_left t.slots ((count_le_place hm).trans (Nat.le_add_right _ g))).trans (Nat.le_add_right _ s)))
theorem given_lowK {m : ℕ} (hm : 3 ≤ m) (g : ℕ) : given t true m g ∈ LowK t γ n :=
  fun _ _ h => h true _ fun x hx e' => absurd e' (x.ne_given hz h3 hx ((count_le_place hm).trans (Nat.le_add_right _ g)))
theorem before_cell {x : Eqn} (hx : x.Valid t) (hn : x.rank < n) {v v' : Dealt} (h : Before t γ n v v') :
    v (x.cell t γ).1 (x.cell t γ).2 = v' (x.cell t γ).1 (x.cell t γ).2 :=
  h _ _ fun y hy e => by rw [y.cell_inj hz h3 x hy hx e]; exact hn
theorem out_low {m j : ℕ} (hm : m ∈ Icc 4 10) (hj : j < zeroed t m) (hn : m < n) : out t m j ∈ Low t γ n :=
  (Low t γ n).add_mem (low_of fun _ _ s hs h => before_cell hz h3 (x := .mask m j s) ⟨hm, hj, hs⟩ hn h)
    (given_low hz h3 (by have := (mem_Icc.1 hm).1; omega) _)
theorem mixed_low {p : ℕ} (hp : p < polysPerVector t) (hn : 5 < n) : mixed t p ∈ Low t γ n :=
  (Low t γ n).add_mem (low_of fun _ _ s hs h => before_cell hz h3 (x := .mix p s) ⟨hp, hs⟩ hn h) (given_low hz h3 (by omega) _)
theorem sign_low (w : Fp) {e : ℕ} (he : e < roots t) : (sign t w e).1 ∈ Low t γ n ∧ (sign t w e).2 ∈ Low t γ n :=
  ⟨(Low t γ n).smul_mem _ (a_low hz he), given_low hz h3 le_rfl _⟩
variable (h4 : 4 ∣ t.attempts)
include h4
theorem block_low (w : Fp) {e p : ℕ} (he : e < 22) (hp : p < polysPerVector t) :
    (sign t w (inBlock t 22 e p)).1 ∈ Low t γ n ∧ (sign t w (inBlock t 22 e p)).2 ∈ Low t γ n :=
  sign_low hz h3 w ((inBlock_lt hz h4 he hp).trans_le (Nat.le_add_right _ _))
theorem signs_low (w : Fin 14 → ℤ) {p : ℕ} (hp : p < polysPerVector t) : ∀ z ∈ signs t w p, z.1 ∈ Low t γ n ∧ z.2 ∈ Low t γ n := by
  intro z hz'
  obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hz'
  exact block_low hz h3 h4 _ (by have := e.2; omega) hp
theorem out4_low {e p : ℕ} (he : e < 3) (hp : p < polysPerVector t) (hn : 4 < n) : out t 4 (inBlock t 3 e p) ∈ Low t γ n :=
  out_low hz h3 (by simp) ((inBlock_lt hz h4 he hp).trans_le (Nat.le_add_right _ _)) hn

theorem four_low : ∀ x ∈ claimsAt t 4, x.v ∈ Low t γ 4 ∧ ∀ z ∈ x.pairs, z.1 ∈ Low t γ 4 ∧ z.2 ∈ Low t γ 4 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj : j < 3 * polysPerVector t + 764 * attemptGroups t := List.mem_range.1 hj
  have pos : 0 < 44 * polysPerUnit t := by have := c_pos hz; omega
  have hp (h : ¬ 3 * polysPerVector t ≤ j) : inBlock t 1 (j / (44 * polysPerUnit t) / 3) (j % (44 * polysPerUnit t)) < polysPerVector t := by
    obtain ⟨q, hq⟩ := h4
    have hB : polysPerVector t = 44 * polysPerUnit t * q := by unfold polysPerVector; rw [hq]; ring
    have : j / (44 * polysPerUnit t) < 3 * q := by rw [Nat.div_lt_iff_lt_mul pos]; rw [hB] at h; linarith [not_le.1 h]
    unfold inBlock
    rw [Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt _ pos), hB]
    exact radix_lt (Nat.mod_lt _ pos) (by omega)
  dsimp only
  split_ifs with h h0 h1
  · refine ⟨(Low t γ 4).smul_mem _ one_low, fun z hz' => ?_⟩
    rw [List.mem_singleton.1 hz']
    exact sign_low hz h3 _ (by unfold roots; omega)
  · exact ⟨(Low t γ 4).zero_mem, signs_low hz h3 h4 _ (hp h)⟩
  · refine ⟨(Low t γ 4).smul_mem _ one_low, fun z hz' => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz'
    exact block_low hz h3 h4 _ (by have := List.mem_range'_1.1 he; omega) (hp h)
  · refine ⟨(Low t γ 4).zero_mem, fun z hz' => ?_⟩
    rw [List.mem_singleton.1 hz']
    exact block_low hz h3 h4 _ (by omega) (hp h)
theorem lead_low {m p : ℕ} (hm : m = 5 ∨ m = 6) {v v' : Dealt} (e : Before t γ m v v') {s : ℕ} (hs : s < t.slots) :
    leadAt t γ v m p s = leadAt t γ v' m p s := by
  unfold leadAt
  rcases h : (leading t (γ 3) m)[p]? with _ | x
  · rfl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
  replace hq : q < polysPerVector t := by simpa only [ahead, if_pos hm, List.mem_range] using hq
  rcases hm with rfl | rfl
  · refine points_low (Low t γ 5).zero_mem (fun z hz' => ?_) e hs
    rcases List.mem_append.1 hz' with hz' | hz'
    · exact signs_low hz h3 h4 _ hq z hz'
    · rw [List.mem_singleton.1 hz']
      exact ⟨out4_low hz h3 h4 (by omega) hq (by omega), out4_low hz h3 h4 (by omega) hq (by omega)⟩
  · refine points_low (Low t γ 6).zero_mem (fun z hz' => ?_) e hs
    rw [List.mem_singleton.1 hz']
    refine ⟨out4_low hz h3 h4 (by omega) hq (by omega), ?_⟩
    dsimp only
    apply (Low t γ 6).sum_mem
    intro i hi
    refine (Low t γ 6).smul_mem _ (mixed_low hz h3 (lt_B ?_ (Nat.mod_lt _ (c_pos hz))) (by omega))
    have := unit_lt hz hq
    have := mem_range.1 hi
    generalize q / polysPerUnit t = u at *
    omega
omit hz h3 h4
theorem claims_length (hs : Shaped t γ) (hn : n ∈ Icc 4 10) : (claimsAt t n).length = zeroed t n := by
  obtain ⟨a, b⟩ := mem_Icc.1 hn
  have := hs.lengths.1 n (mem_Icc.2 ⟨by omega, by omega⟩)
  simp only [showsAt, if_neg (show ¬ n = 3 by omega), if_pos (show n < 11 by omega), less, leading, openedIn,
    if_neg (show ¬ n = 11 by omega), List.length_append, List.length_map, List.length_range, List.length_zipIdx] at this
  omega
include hz h3
theorem prog_reads (hs : Shaped t γ) (hk : Kinds t) (m : ℕ) (hm : m ≤ 6) :
    (prog t (m + 1)).Reads (fun _ _ _ => True) (Low t γ (m + 5)) ⊤ := by
  induction m with
  | zero =>
    rw [show prog t (0 + 1) = noiseAndMasks (attemptGroups t) fun g j => out t 4 (3 * polysPerVector t + 764 * g + j) by simp only [prog, program]]
    refine (Prog.reads_coins (A := Low t γ 5) (B := ⊤) (attemptGroups t) (fun g j => out t 4 (3 * polysPerVector t + 764 * g + j)) one_low fun i hi j hj =>
      out_low hz h3 (by simp) ?_ (by omega)).mono le_rfl le_rfl fun _ _ _ _ _ _ _ _ => trivial
    rw [zeroed_four]; omega
  | succ m ih =>
    obtain ⟨k, e⟩ := hs.steps (m + 1) (by omega)
    have hn : m + 1 + 4 ∈ Icc 4 10 := mem_Icc.2 ⟨by omega, by omega⟩
    have h := ih (by omega)
    have next : prog t (m + 1 + 1) = k ((List.range (claimsAt t (m + 1 + 4)).length).map fun j => (0, out t (m + 1 + 4) j)) := by
      rw [prog, e]
    rw [e] at h
    rw [next]
    refine (h.2 _ (List.forall₂_iff_get.2 ⟨by simp, fun i _ _ hi => ?_⟩)).mono (sup_le (low_mono (by omega)) (Submodule.span_le.2 ?_))
      le_top fun _ _ _ _ _ _ _ _ => trivial
    · rw [hk.1 _ hn _ (List.get_mem _ _)] at hi; cases hi
    · rintro _ ⟨z, hz', -, rfl⟩
      obtain ⟨j, hj, e'⟩ := List.mem_map.1 (List.of_mem_zip hz').2
      rw [← e']
      exact out_low hz h3 hn (claims_length hs hn ▸ List.mem_range.1 hj) (by omega)
include h4
theorem truth_low (hs : Shaped t γ) (hk : Kinds t) (hn : n ∈ Icc 4 11) (j : ℕ) {v v' : Dealt} (e : Before t γ n v v') {s : ℕ}
    (hs' : s < t.slots) : truthAt t v n j s = truthAt t v' n j s := by
  obtain ⟨a, b⟩ := mem_Icc.1 hn
  have low : ∀ x ∈ claimsAt t n, x.v ∈ Low t γ n ∧ ∀ z ∈ x.pairs, z.1 ∈ Low t γ n ∧ z.2 ∈ Low t γ n := by
    rcases a.eq_or_lt with rfl | a
    · exact four_low hz h3 h4
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    obtain ⟨k, e⟩ := hs.steps (m + 1) (by omega)
    have h := prog_reads hz h3 hs hk m (by omega)
    rw [e] at h
    exact h.1
  unfold truthAt
  rcases h : (claimsAt t n)[j]? with _ | x
  · rfl
  · exact points_low (low x (List.mem_of_getElem? h)).1 (low x (List.mem_of_getElem? h)).2 e hs'
omit h4
theorem kept_low {j : ℕ} (hj : j < 2816) : keptValue t j ∈ LowK t γ n :=
  fun _ _ h => h true _ fun z hz' e' => absurd e' (z.ne_m hz h3 hz' hj)
theorem nx_low {p s : ℕ} (hp : p < polysPerVector t) (hs : s < t.slots) : nonceSlot t (γ 3) p s ∈ LowK t γ 7 :=
  (LowK t γ 7).add_mem (fun _ _ h => before_cell hz h3 (x := .cx p s) ⟨hp, hs⟩ (by simp [Eqn.rank]) h) (given_lowK hz h3 (by omega) _)
theorem nxOf_low {τ : ℕ} (hτ : τ < t.attempts) (i : ℕ) : nonceCoeffs t (γ 3) τ i ∈ LowK t γ 7 := by
  have hc := c_pos hz
  unfold nonceCoeffs
  refine mem_below (fun g hg => nx_low hz h3 (lt_B (by omega) (Nat.mod_lt _ hc)) ?_) i
  rw [Nat.div_lt_iff_lt_mul hc, Nat.mul_comm]; have := hz.units.1; omega
omit hz h3 in
theorem us_mem {r : Broadcast G} {C : Submodule Fp Affine} (hx : ∀ τ < t.attempts, ∀ i, nonceCoeffs t r τ i ∈ C) (hy : ∀ j < 2816, keptValue t j ∈ C) :
    ∀ x ∈ crossRelations t r, ∀ z ∈ x.1, z.1 ∈ C ∧ z.2 ∈ C := by
  intro x hx' z hz'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz'
  replace hj := List.mem_range.1 hj
  replace hb := List.mem_range.1 hb
  have x := Prog.mem_slot' (x := nonceCoeffs t r (j / 256)) (b := b) (fun i => hx _ (by omega) _) (j % 256)
  have y := Prog.mem_slot' (x := keptValue t) (b := b) (fun i => hy _ (by have := i.2; omega)) (255 - j % 256)
  dsimp only
  constructor
  · exact C.smul_mem _ x
  · exact y
theorem u_low (j : ℕ) {v v' : Dealt} (e : Before t γ 7 v v') : (Eqn.u j).value t γ v = (Eqn.u j).value t γ v' := by
  simp only [Eqn.value]
  rcases h : (crossRelations t (γ 3))[j]? with _ | x
  · rfl
  have low := us_mem (fun _ => nxOf_low hz h3) (fun _ => kept_low hz h3) x (List.mem_of_getElem? h)
  exact congrArg (· - _) (congrArg List.sum (List.map_congr_left fun z hz' => by rw [(low z hz').1 v v' e, (low z hz').2 v v' e]))
include h4
theorem value_low (hs : Shaped t γ) (hk : Kinds t) (x : Eqn) (hx : x.Valid t) (v v' : Dealt) (e : Before t γ x.rank v v') :
    x.value t γ v = x.value t γ v' := by
  rcases x with ⟨n, j, s⟩ | ⟨p, s⟩ | ⟨p, s⟩ | ⟨j, s⟩ | n
  · obtain ⟨a, b⟩ := mem_Icc.1 hx.1
    exact congrArg₂ (· - ·) (truth_low hz h3 h4 hs hk (mem_Icc.2 ⟨a, by omega⟩) j e hx.2.2)
      (Low.at (given_low hz h3 (by omega) _) e hx.2.2)
  · refine congrArg₂ (· - ·) (mix_congr hz.units.1 (radix_lt (Nat.mod_lt _ (c_pos hz)) hx.2) fun i hi =>
      lead_low hz h3 h4 (.inl rfl) e ?_).1 (Low.at (given_low hz h3 (by omega) _) e hx.2)
    rw [Nat.div_lt_iff_lt_mul (c_pos hz), Nat.mul_comm]; exact hi
  · exact congrArg₂ (· - ·) (lead_low hz h3 h4 (.inr rfl) e hx.2) (given_lowK hz h3 (by omega) _ v v' e)
  · exact congrArg (· - _) (truth_low hz h3 h4 hs hk (n := 11) (by simp) _ e hx.2)
  · exact u_low hz h3 n e
end Solve
open Classical Finset MoulinHelped.Adaptive.Packed.Prog.Solve in
theorem solvable : Solvable := by
  intro G t ht γ hz hs hk hkr h3
  have h4 : 4 ∣ t.attempts := by
    obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed ht.packed
    exact ht.task.2.2.2.2.2.1
  obtain ⟨fill, dep, off, eqs, fix⟩ := triangle (Eqn.value t γ) 12
    (fun x hx => by rcases x with ⟨n, j, s⟩ | _ | _ | _ | _ <;> simp only [Eqn.rank] <;> first | omega | (have := (mem_Icc.1 hx.1).2; omega))
    (fun x y => x.cell_inj hz h3 y) (value_low hz h3 h4 hs hk)
  have small (x : Eqn) (hx : x.Valid t) : (x.cell t γ).2 < 2 ^ 22 := by
    have := (x.free hz h3 hx).2
    have := hz.counts.1
    have := hz.counts.2.1
    split_ifs at * <;> omega
  let M : Finset (Bool × ℕ) := {z ∈ univ ×ˢ range (2 ^ 22) | ∃ x : Eqn, x.Valid t ∧ x.cell t γ = z}
  have mem {z} : z ∈ M ↔ ∃ x : Eqn, x.Valid t ∧ x.cell t γ = z := by
    refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 ?_⟩, h⟩⟩
    obtain ⟨x, hx, rfl⟩ := h
    exact small x hx
  refine ⟨M, fill, fun z h => ?_, fun e he s hs' h => ?_, fun n hn h => ?_, fun j hj h => ?_, fun n hn h => ?_,
    fun v v' h => dep v v' fun b k hk' => h b k fun m => ?_, fun v b k h => off v b k fun x hx e => absurd (mem.2 ⟨x, hx, e⟩) h,
    fun v => (masked_iff hz hkr _).2 (eqs v), fun v h => fix v ((masked_iff hz hkr v).1 h)⟩
  all_goals obtain ⟨x, hx, e'⟩ := mem.1 ‹_ ∈ M›
  · subst e'; exact ⟨(x.free hz h3 hx).1, small x hx⟩
  · exact x.ne_a hz hx he hs' e'
  · exact x.ne_given hz h3 hx (b := false) hn e'
  · exact x.ne_m hz h3 hx hj e'
  · exact absurd (x.lt_top hz h3 hx e') (not_lt.2 hn)
  · exact Nat.not_lt_zero _ (hk' x hx e')
end MoulinHelped.Adaptive.Packed.Prog
