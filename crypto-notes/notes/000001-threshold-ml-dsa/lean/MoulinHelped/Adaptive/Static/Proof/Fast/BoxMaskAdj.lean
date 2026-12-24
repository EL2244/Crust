-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxMaskAdj`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxMaskDefs
open MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

abbrev Fix := ℕ → ℕ → Option (Keys → K) × Option (Keys → MacField.Kq)
def puts (n : ℕ) (y : ℕ → ℕ → Two') : Vals := ∑ τ ∈ range 32, put n τ (y τ)
def corr (f : Fix) (n : ℕ) (u : Vals) (τ e : ℕ) : Two' :=
  ((f τ e).1.elim 0 fun φ => φ (keys u) - (elt n τ e u).1, (f τ e).2.elim 0 fun φ => φ (keys u) - (elt n τ e u).2)
def adj (f : Fix) (n : ℕ) (u : Vals) : Vals := u + puts n (corr f n u)
variable {f f' : Fix} {n τ e : ℕ} {u : Vals} {y y' : ℕ → ℕ → Two'}
theorem keys_zero : keys 0 = 0 := put_zero (n := 0) (τ := 0) ▸ keys_put
theorem elt_nil : elt n τ e 0 = 0 := by
  have := elt_add (n := n) (τ := τ) (e := e) (u := 0) (u' := 0); rwa [add_zero, left_eq_add] at this
theorem keys_puts : keys (puts n y) = 0 := by
  unfold puts; induction range 32 using Finset.induction_on with
  | empty => exact keys_zero
  | insert a s h ih => rw [sum_insert h, keys_add, keys_put, ih, add_zero]
theorem elt_sum (s : Finset ℕ) (x : ℕ → Vals) : elt n τ e (∑ i ∈ s, x i) = ∑ i ∈ s, elt n τ e (x i) := by
  induction s using Finset.induction_on with
  | empty => exact elt_nil
  | insert a s h ih => rw [sum_insert h, sum_insert h, elt_add, ih]
theorem elt_puts1 (ht : τ < 32) (h : e ≤ 320) : (elt n τ e (puts n y)).1 = (y τ e).1 := by
  rw [puts, elt_sum, Prod.fst_sum, sum_congr rfl fun _ _ => elt_put1 h, sum_ite_eq, if_pos (mem_range.2 ht)]
theorem elt_puts2 (ht : τ < 32) (h : e ≤ n) : (elt n τ e (puts n y)).2 = (y τ e).2 := by
  rw [puts, elt_sum, Prod.snd_sum, sum_congr rfl fun _ _ => elt_put2 h, sum_ite_eq, if_pos (mem_range.2 ht)]
theorem puts_congr (h1 : ∀ τ < 32, ∀ e ≤ 320, (y τ e).1 = (y' τ e).1) (h2 : ∀ τ < 32, ∀ e ≤ n, (y τ e).2 = (y' τ e).2) :
    puts n y = puts n y' := sum_congr rfl fun τ h => put_congr (h1 τ (mem_range.1 h)) (h2 τ (mem_range.1 h))
theorem puts_add : puts n (y + y') = puts n y + puts n y' := by simp only [puts, Pi.add_apply, put_add, sum_add_distrib]
theorem cut_puts (hn : n ≤ 128) : cut (2 ^ 16, 2 ^ 16) (puts n y) = puts n y := by
  rw [puts, ← cutL_apply, map_sum]; exact sum_congr rfl fun τ h => cut_put (mem_range.1 h) hn
theorem keys_adj : keys (adj f n u) = keys u := by rw [adj, keys_add, keys_puts, add_zero]
theorem elt_adj1 (ht : τ < 32) (h : e ≤ 320) : (elt n τ e (adj f n u)).1 = (f τ e).1.elim (elt n τ e u).1 (· (keys u)) := by
  rw [adj, elt_add, Prod.fst_add, elt_puts1 ht h, corr]; cases (f τ e).1 <;> simp
theorem elt_adj2 (ht : τ < 32) (h : e ≤ n) : (elt n τ e (adj f n u)).2 = (f τ e).2.elim (elt n τ e u).2 (· (keys u)) := by
  rw [adj, elt_add, Prod.snd_add, elt_puts2 ht h, corr]; cases (f τ e).2 <;> simp
theorem adj_none (n : ℕ) (u : Vals) : adj (fun _ _ => (none, none)) n u = u := by
  have : corr (fun _ _ => (none, none)) n u = fun _ => 0 := rfl
  simp [adj, this, puts, put_zero]
theorem adj_puts (h1 : ∀ τ e, (f τ e).1 = none → (y τ e).1 = 0) (h2 : ∀ τ e, (f τ e).2 = none → (y τ e).2 = 0) :
    adj f n (u + puts n y) = adj f n u := by
  rw [adj, adj, add_assoc, ← puts_add]
  refine congrArg _ (puts_congr (fun τ ht e he => ?_) fun τ ht e he => ?_) <;>
    simp only [Pi.add_apply, corr, keys_add, keys_puts, add_zero, elt_add, Prod.fst_add, Prod.snd_add]
  · rw [elt_puts1 ht he]; rcases h : (f τ e).1 with _ | φ
    · simp [h1 τ e h]
    · simp only [Option.elim]; ring
  · rw [elt_puts2 ht he]; rcases h : (f τ e).2 with _ | φ
    · simp [h2 τ e h]
    · simp only [Option.elim]; ring

variable (c : Call G) (b : Box G) (f)
def multK (κ : Keys) (τ : ℕ) : Two' := match stage c.step with
  | 1 => (0, -1) | 2 => (-1, (f τ 0).2.elim 0 (· κ) + (c.got τ).2) | _ => ((f τ 0).1.elim 0 (· κ) + (c.got τ).1, 0)
def In1 (τ e : ℕ) : Prop := τ ∈ c.live ∧ c.start.1 ≤ e ∧ e < c.start.1 + c.size.1 ∧ ¬ (Bare c b τ).1
def In2 (τ e : ℕ) : Prop := τ ∈ c.live ∧ c.start.2 ≤ e ∧ e < c.start.2 + c.size.2 ∧ ¬ (Bare c b τ).2
def seen (v : Vals) (τ e : ℕ) : Two' :=
  ((pick c.size v (c.live.idxOf τ) (e - c.start.1)).1, (pick c.size v (c.live.idxOf τ) (e - c.start.2)).2)
def refix (v : Vals) : Fix := fun τ e =>
  (if In1 c b τ e then some fun κ => ((seen c v τ e).1 - (plus c b κ τ).1) * (multK f c κ τ).1⁻¹ else (f τ e).1,
    if In2 c b τ e then some fun κ => ((seen c v τ e).2 - (plus c b κ τ).2) * (multK f c κ τ).2⁻¹ else (f τ e).2)
def Fine (κ : Keys) : Prop := ∀ τ e, (In1 c b τ e → (multK f c κ τ).1 ≠ 0) ∧ (In2 c b τ e → (multK f c κ τ).2 ≠ 0)
def shift (δ : Vals) (κ : Keys) (τ e : ℕ) : Two' := (if In1 c b τ e then (seen c δ τ e).1 * (multK f c κ τ).1⁻¹ else 0,
  if In2 c b τ e then (seen c δ τ e).2 * (multK f c κ τ).2⁻¹ else 0)
structure Ready : Prop where
  formed : c.Formed
  free : ∀ τ ∈ c.live, ∀ j, (j < c.size.1 → (f τ (j + c.start.1)).1 = none) ∧ (j < c.size.2 → (f τ (j + c.start.2)).2 = none)
  veil : ∀ τ ∈ c.live, (stage c.step = 2 → (f τ 0).2 ≠ none) ∧ (stage c.step = 3 → (f τ 0).1 ≠ none)
  bare : ∀ τ ∈ c.live, ∀ κ, (0 < c.size.1 → (Bare c b τ).1 → (multK f c κ τ).1 = 0 ∧ (plus c b κ τ).1 = 0) ∧
    (0 < c.size.2 → (Bare c b τ).2 → (multK f c κ τ).2 = 0 ∧ (plus c b κ τ).2 = 0)
def veilOn (u : Vals) : Vals := field c.live c.size fun τ j => masked c b τ (multK f c (keys u) τ *
  ((elt #c.dg.task.signers τ (j + c.start.1) u).1, (elt #c.dg.task.signers τ (j + c.start.2) u).2) + plus c b (keys u) τ)
variable {c b f}
theorem sizes (F : c.Formed) : c.size.1 ≤ 320 ∧ c.size.2 ≤ #c.dg.task.signers ∧ c.size.1 + c.start.1 ≤ 321 ∧
    c.size.2 + c.start.2 ≤ #c.dg.task.signers + 1 := by
  have : 0 < #c.dg.task.signers := card_pos.2 ⟨_, (mem_sdiff.1 F.seat.1).1⟩
  unfold Call.size Call.start; split <;> split <;> simp_all
theorem live_lt (F : c.Formed) (h : τ ∈ c.live) : τ < 32 := F.ts.2 τ (live_ts h)
theorem real_adj (R : Ready f c b) (x : ℕ → Vals) (hx : x c.no = adj f #c.dg.task.signers u) (v : Vals) :
    real c { b with guards := x } v = veilOn f c b u := by
  obtain ⟨s1, s2, s3, s4⟩ := sizes R.formed
  rw [real_eq _ R.formed]
  dsimp only
  rw [hx, keys_adj]
  refine field_congr (fun τ h j hj => ?_) fun τ h j hj => ?_
  · have m : (mult c (adj f #c.dg.task.signers u) τ).1 = (multK f c (keys u) τ).1 := by
      have : stage c.step = 2 ∨ stage c.step = 3 := by unfold Call.size at hj; split at hj <;> simp_all
      rcases this with k | k
      · simp only [mult, multK, k]
      · obtain ⟨φ, e⟩ := Option.ne_none_iff_exists'.1 ((R.veil τ h).2 k)
        simp only [mult, multK, k, Prod.fst_add, elt_adj1 (live_lt R.formed h) (Nat.zero_le _), e, Option.elim]
    simp only [masked, Prod.fst_add, Prod.fst_mul, m, elt_adj1 (live_lt R.formed h) (show j + c.start.1 ≤ 320 by omega),
      (R.free τ h j).1 hj, Option.elim]
    split_ifs with e
    · obtain ⟨e1, e2⟩ := (R.bare τ h (keys u)).1 (by omega) e
      rw [e1, zero_mul, zero_add]; exact e2
    · rfl
  · have m : (mult c (adj f #c.dg.task.signers u) τ).2 = (multK f c (keys u) τ).2 := by
      have : stage c.step = 1 ∨ stage c.step = 2 := by unfold Call.size at hj; split at hj <;> simp_all
      rcases this with k | k
      · simp only [mult, multK, k]
      · obtain ⟨φ, e⟩ := Option.ne_none_iff_exists'.1 ((R.veil τ h).1 k)
        simp only [mult, multK, k, Prod.snd_add, elt_adj2 (live_lt R.formed h) (Nat.zero_le _), e, Option.elim]
    simp only [masked, Prod.snd_add, Prod.snd_mul, m, elt_adj2 (live_lt R.formed h) (show j + c.start.2 ≤ #c.dg.task.signers by omega),
      (R.free τ h j).2 hj, Option.elim]
    split_ifs with e
    · obtain ⟨e1, e2⟩ := (R.bare τ h (keys u)).2 (by omega) e
      rw [e1, zero_mul, zero_add]; exact e2
    · rfl
theorem masked_twice (x : Two') : masked c b τ (masked c b τ x) = masked c b τ x := by
  unfold masked; ext <;> dsimp only <;> split_ifs <;> rfl
theorem ideal_field (F : c.Formed) (x : ℕ → ℕ → Two') : ideal c b (field c.live c.size fun τ j => masked c b τ (x τ j)) =
    field c.live c.size fun τ j => masked c b τ (x τ j) := by
  rw [ideal_eq _ F]
  refine field_congr (fun τ h j hj => ?_) fun τ h j hj => ?_
  · rw [← masked_twice (x τ j)]; simp only [masked, pick_field1 (live_nodup F) h hj]
  · rw [← masked_twice (x τ j)]; simp only [masked, pick_field2 (live_nodup F) h hj]
theorem ideal_add (F : c.Formed) (v v' : Vals) : ideal c b (v + v') = ideal c b v + ideal c b v' := by
  rw [ideal_eq _ F, ideal_eq _ F, ideal_eq _ F, ← field_add]
  refine field_congr (fun τ h j hj => ?_) fun τ h j hj => ?_ <;>
    simp only [masked, pick_add, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> simp
theorem veil_shift (F : c.Formed) (fine : Fine f c b (keys u)) (δ : Vals) :
    veilOn f c b (u + puts #c.dg.task.signers (shift f c b δ (keys u))) = veilOn f c b u + ideal c b δ := by
  obtain ⟨s1, s2, s3, s4⟩ := sizes F
  rw [veilOn, veilOn, ideal_eq _ F, ← field_add, keys_add, keys_puts, add_zero]
  refine field_congr (fun τ h j hj => ?_) fun τ h j hj => ?_ <;>
    simp only [masked, elt_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul] <;> split_ifs with e
  · simp
  · have i : In1 c b τ (j + c.start.1) := ⟨h, by omega, by omega, e⟩
    rw [elt_puts1 (live_lt F h) (by omega), shift, if_pos i, seen, Nat.add_sub_cancel]
    have := (fine τ _).1 i; field_simp; ring
  · simp
  · have i : In2 c b τ (j + c.start.2) := ⟨h, by omega, by omega, e⟩
    rw [elt_puts2 (live_lt F h) (by omega), shift, if_pos i, seen, Nat.add_sub_cancel]
    have := (fine τ _).2 i; field_simp; ring
theorem adj_refix (R : Ready f c b) (fine : Fine f c b (keys u)) :
    adj (refix f c b (veilOn f c b u)) #c.dg.task.signers u = adj f #c.dg.task.signers u := by
  refine congrArg (u + ·) (puts_congr (fun τ ht e he => ?_) fun τ ht e he => ?_) <;> simp only [corr, refix] <;> split_ifs with i
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + c.start.1 := ⟨e - c.start.1, by have := i.2.1; omega⟩
    have hj : j < c.size.1 := by have := i.2.2.1; omega
    have := (fine τ _).1 i
    simp only [(R.free τ i.1 j).1 hj, Option.elim, seen, Nat.add_sub_cancel, veilOn, pick_field1 (live_nodup R.formed) i.1 hj, masked,
      if_neg i.2.2.2, Prod.fst_add, Prod.fst_mul]
    field_simp; ring
  · rfl
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + c.start.2 := ⟨e - c.start.2, by have := i.2.1; omega⟩
    have hj : j < c.size.2 := by have := i.2.2.1; omega
    have := (fine τ _).2 i
    simp only [(R.free τ i.1 j).2 hj, Option.elim, seen, Nat.add_sub_cancel, veilOn, pick_field2 (live_nodup R.formed) i.1 hj, masked,
      if_neg i.2.2.2, Prod.snd_add, Prod.snd_mul]
    field_simp; ring
  · rfl
theorem refix_shift (v δ : Vals) (κ : Keys) : adj (refix f c b v) n (u + puts n (shift f c b δ κ)) = adj (refix f c b v) n u :=
  adj_puts (fun τ e h => by simp only [refix] at h; split_ifs at h with i; simp [shift, i])
    fun τ e h => by simp only [refix] at h; split_ifs at h with i; simp [shift, i]
def spread (x : ℕ → Vals → Vals) (no n : ℕ) (f : Fix) (ν : Noise G) : ℕ → Vals := fun i => update x no (adj f n) i (base ν i)
theorem resend (R : Ready f c b) (lt : c.no < G.maxRuns) (x : ℕ → Vals → Vals) (Γ : Vals → (ℕ → Vals) → ℝ≥0∞) :
    let n := #c.dg.task.signers
    avg (unif (Noise G)) (fun ν => if Fine f c b (keys (base ν c.no)) then Γ (veilOn f c b (base ν c.no)) (spread x c.no n f ν) else 0) =
      avg (unif Flat) fun u => avg (unif (Noise G)) fun ν => if Fine f c b (keys (base ν c.no)) then
        Γ (ideal c b (nth u)) (spread x c.no n (refix f c b (ideal c b (nth u))) ν) else 0 := by
  intro n
  have F := R.formed
  obtain ⟨s1, s2, -, -⟩ := sizes F
  let φ (ν : Noise G) : Flat := fun k => veilOn f c b (base ν c.no) k
  let T (δ : Flat) (ν : Noise G) : Noise G := lone c.no (puts n (shift f c b (nth δ) (keys (base ν c.no))))
  have hb (δ ν μ) : base (ν + T δ μ) c.no = base ν c.no + puts n (shift f c b (nth δ) (keys (base μ c.no))) := by
    rw [base_add, base_lone lt, if_pos rfl, cut_puts F.seat.2]
  have hφ (ν) : nth (φ ν) = veilOn f c b (base ν c.no) := by
    rw [← cut_field (l := c.live) (s := c.size) (live_length F) s1 (s2.trans F.seat.2) |>.trans (show _ = veilOn f c b _ from rfl)]
    funext k; unfold nth cut; split_ifs <;> ext <;> simp_all [φ, veilOn]
  have hi (ν) : ideal c b (nth (φ ν)) = veilOn f c b (base ν c.no) := by rw [hφ]; exact ideal_field F _
  rw [← mean_resample φ T (fun δ ν μ => by simp only [T, hb, keys_add, keys_puts, add_zero]) (fun u ν =>
    if Fine f c b (keys (base ν c.no)) then Γ (ideal c b (nth u)) (spread x c.no n (refix f c b (ideal c b (nth u))) ν) else 0) ?_]
  · refine Up.mean_congr _ fun ν _ => ?_
    split_ifs with fine
    · rw [hi]
      refine congrArg _ (funext fun i => ?_)
      unfold spread
      by_cases e : i = c.no
      · subst e; rw [update_self, update_self, adj_refix R fine]
      · rw [update_of_ne e, update_of_ne e]
    · rfl
  · intro δ ν
    have hk : keys (base (ν + T δ ν) c.no) = keys (base ν c.no) := by rw [hb, keys_add, keys_puts, add_zero]
    rw [hk]
    split_ifs with fine
    · have nadd : nth (φ ν + δ) = nth (φ ν) + nth δ := by funext k; simp only [nth, Pi.add_apply]; split_ifs <;> simp
      have e : ideal c b (nth (φ (ν + T δ ν))) = ideal c b (nth (φ ν + δ)) := by
        rw [hi, hb, veil_shift F fine, nadd, ideal_add F, hi]
      rw [e]
      refine congrArg _ (funext fun i => ?_)
      unfold spread
      by_cases e : i = c.no
      · subst e; rw [update_self, hb, refix_shift]
      · rw [update_of_ne e, base_add, base_lone lt, if_neg e, add_zero]
    · rfl
end MoulinHelped.Adaptive.Brief
