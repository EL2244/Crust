import LatticeCommitment.Basic
import Mathlib.Data.ZMod.Basic

/-! The Chase failure event (the Chase decoder). -/
open Finset BigOperators FiniteLaw

namespace TicketKem
namespace Chase

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [AddCommGroup S]

/-- The kernel of the syndrome map is a binary code of minimum distance at least 4. -/
def MinDist4 (syn : (ι → ZMod 2) →+ S) : Prop :=
  ∀ x, syn x = 0 → x ≠ 0 → 4 ≤ #{i | x i ≠ 0}

/-- Parity vector (c & 1). -/
def par (c : ι → ℤ) : ι → ZMod 2 := fun i => (c i : ZMod 2)

/-- Front end of the decoder, every tie left open: h a nearest integer, h + sg a second nearest
integer, o a set of 2 least reliable positions. -/
structure Front (w : ι → ℝ) (h sg : ι → ℤ) (o : Finset ι) : Prop where
  near : ∀ i, |w i - h i| ≤ 1 / 2
  sgn : ∀ i, sg i = 1 ∨ sg i = -1
  side : ∀ i, 0 ≤ (sg i : ℝ) * (w i - h i)
  card : #o = 2
  least : ∀ k ∈ o, ∀ i ∉ o, |w i - h i| ≤ |w k - h k|

/-- Move the positions in F to their second nearest integer. -/
def flip (h sg : ι → ℤ) (F : Finset ι) : ι → ℤ := fun i => if i ∈ F then h i + sg i else h i

/-- Single-error correction of the test pattern F0: toggle at most one position so that the
syndrome is sy. -/
def Corrects (syn : (ι → ZMod 2) →+ S) (sy : S) (h sg : ι → ℤ) (F0 F : Finset ι) : Prop :=
  (F = F0 ∨ ∃ a, F = symmDiff F0 {a}) ∧ syn (par (flip h sg F)) = sy

/-- Chase candidates. -/
def Cand (syn : (ι → ZMod 2) →+ S) (sy : S) (h sg : ι → ℤ) (o : Finset ι) (c : ι → ℤ) : Prop :=
  ∃ F0 ⊆ o, ∃ F, Corrects syn sy h sg F0 F ∧ c = flip h sg F

noncomputable def dist2 (w : ι → ℝ) (c : ι → ℤ) : ℝ := ∑ i, (w i - c i) ^ 2

/-- out is a possible output: a nearest candidate if there is one (any tie-break), anything if
there is none (the decoder returns h). -/
def Output (syn : (ι → ZMod 2) →+ S) (sy : S) (w : ι → ℝ) (h sg : ι → ℤ) (o : Finset ι)
    (out : ι → ℤ) : Prop :=
  ∀ c, Cand syn sy h sg o c → Cand syn sy h sg o out ∧ dist2 w out ≤ dist2 w c

theorem top_sub {α : Type*} [DecidableEq α] (g : α → ℝ) (m : ℕ) :
    ∀ (n : ℕ) (T : Finset α), #T = m + n → 0 ≤ ∑ i ∈ T, g i →
      ∃ U ⊆ T, #U = m ∧ 0 ≤ ∑ i ∈ U, g i := by
  intro n
  induction n with
  | zero => exact fun T hT h => ⟨T, subset_rfl, hT, h⟩
  | succ n ih =>
    intro T hT h
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image T g (Finset.card_pos.1 (by omega))
    have h2 : 0 ≤ ∑ i ∈ T.erase x, g i := by
      rcases le_total 0 (g x) with h0 | h0
      · exact Finset.sum_nonneg fun i hi => h0.trans (hmin i (Finset.mem_of_mem_erase hi))
      · have := Finset.add_sum_erase T g hx
        linarith
    obtain ⟨U, hU, h3⟩ := ih (T.erase x) (by rw [Finset.card_erase_of_mem hx]; omega) h2
    exact ⟨U, hU.trans (Finset.erase_subset _ _), h3⟩

/-- Two flip patterns with one syndrome are equal or differ in at least 4 places. -/
theorem flip_dist {syn : (ι → ZMod 2) →+ S} (hd : MinDist4 syn) {h sg : ι → ℤ}
    (hs : ∀ i, sg i = 1 ∨ sg i = -1) {F F' : Finset ι}
    (he : syn (par (flip h sg F)) = syn (par (flip h sg F'))) (hne : F ≠ F') :
    4 ≤ #(symmDiff F F') := by
  have key : ∀ i, (par (flip h sg F) - par (flip h sg F')) i ≠ 0 ↔ i ∈ symmDiff F F' := by
    intro i
    simp only [par, flip, Pi.sub_apply, Finset.mem_symmDiff]
    by_cases h1 : i ∈ F <;> by_cases h2 : i ∈ F' <;> rcases hs i with h3 | h3 <;> simp [h1, h2, h3]
  have h4 := hd (par (flip h sg F) - par (flip h sg F')) (by rw [map_sub, he, sub_self]) (by
    intro h0
    apply hne
    rw [← symmDiff_eq_bot, Finset.bot_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact (key i).2 hi (by rw [h0]; rfl))
  have : ({i | (par (flip h sg F) - par (flip h sg F')) i ≠ 0} : Finset ι) = symmDiff F F' := by
    ext i; rw [Finset.mem_filter, key]; simp
  rwa [this] at h4

/-- The correction step is a partial function: each test pattern gives at most one candidate. -/
theorem corrects_unique {syn : (ι → ZMod 2) →+ S} (hd : MinDist4 syn) {sy : S} {h sg : ι → ℤ}
    (hs : ∀ i, sg i = 1 ∨ sg i = -1) {F0 F F' : Finset ι}
    (h1 : Corrects syn sy h sg F0 F) (h2 : Corrects syn sy h sg F0 F') : F = F' := by
  by_contra hne
  have h4 := flip_dist hd hs (h1.2.trans h2.2.symm) hne
  have hle : ∀ a b : ι, symmDiff F F' ⊆ {a, b} → False := fun a b hh => by
    have := (Finset.card_le_card hh).trans (Finset.card_le_two (a := a) (b := b))
    omega
  rcases h1.1 with rfl | ⟨a, rfl⟩ <;> rcases h2.1 with rfl | ⟨b, rfl⟩
  · exact hne rfl
  · refine hle b b fun i => ?_
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; tauto
  · refine hle a a fun i => ?_
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; tauto
  · refine hle a b fun i => ?_
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; tauto

/-- The decoder compares at most four vectors. -/
theorem cand_le_four {syn : (ι → ZMod 2) →+ S} (hd : MinDist4 syn) {sy : S} {w : ι → ℝ} {h sg : ι → ℤ}
    {o : Finset ι} (hf : Front w h sg o) : {c | Cand syn sy h sg o c}.ncard ≤ 4 := by
  have : ∀ c, ∃ F0, Cand syn sy h sg o c → F0 ⊆ o ∧ ∃ F, Corrects syn sy h sg F0 F ∧ c = flip h sg F :=
    fun c => by by_cases hc : Cand syn sy h sg o c
                · exact hc.imp fun _ g _ => g
                · exact ⟨∅, fun g => (hc g).elim⟩
  choose φ hφ using this
  refine (Set.ncard_le_ncard_of_injOn (t := ↑o.powerset) φ (fun c hc => by simpa using (hφ c hc).1) ?_).trans ?_
  · intro c hc c' hc' e
    obtain ⟨F, h1, rfl⟩ := (hφ c hc).2
    obtain ⟨F', h2, e'⟩ := (hφ c' hc').2
    rw [e', corrects_unique hd hf.sgn h1 (e ▸ h2)]
  · rw [Set.ncard_coe_finset, Finset.card_powerset, hf.card]; norm_num

theorem coord {w : ℝ} {h sg k : ℤ} (h1 : |w - h| ≤ 1 / 2) (h2 : sg = 1 ∨ sg = -1)
    (h3 : 0 ≤ (sg : ℝ) * (w - h)) (h4 : |w - k| < 1) :
    k = h ∨ (k = h + sg ∧ |w - k| = 1 - |w - h|) := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h4
  rcases h2 with rfl | rfl
  · have h3' : 0 ≤ w - h := by simpa using h3
    have c1 : h - 1 < k := by
      have : (h : ℝ) - 1 < k := by linarith
      exact_mod_cast this
    have c2 : k < h + 2 := by
      have : (k : ℝ) < h + 2 := by linarith
      exact_mod_cast this
    rcases (by omega : k = h ∨ k = h + 1) with e | e
    · exact Or.inl e
    · refine Or.inr ⟨e, ?_⟩
      subst e; push_cast
      rw [abs_of_nonneg h3', abs_of_nonpos (by linarith)]; ring
  · have h3' : w - h ≤ 0 := by
      push_cast at h3; linarith
    have c1 : h - 2 < k := by
      have : (h : ℝ) - 2 < k := by linarith
      exact_mod_cast this
    have c2 : k < h + 1 := by
      have : (k : ℝ) < h + 1 := by linarith
      exact_mod_cast this
    rcases (by omega : k = h ∨ k = h + -1) with e | e
    · exact Or.inl e
    · refine Or.inr ⟨e, ?_⟩
      subst e; push_cast
      rw [abs_of_nonpos h3', abs_of_nonneg (by linarith)]; ring

/-- **Chase failure.** k the true integer vector, n = w - k the noise (in units of the lattice step). If the decoder,
given the syndrome of k, outputs something else, then some |n_i| ≥ 1 or four coordinates have
sum |n_i| ≥ 2. -/
theorem chase_failure {syn : (ι → ZMod 2) →+ S} (hd : MinDist4 syn) {w : ι → ℝ} {h sg : ι → ℤ}
    {o : Finset ι} (hf : Front w h sg o) (k out : ι → ℤ)
    (hout : Output syn (syn (par k)) w h sg o out) (hne : out ≠ k) :
    (∃ i, 1 ≤ |w i - k i|) ∨ ∃ T : Finset ι, #T = 4 ∧ 2 ≤ ∑ i ∈ T, |w i - k i| := by
  by_cases h1 : ∃ i, 1 ≤ |w i - k i|
  · exact Or.inl h1
  right
  push Not at h1
  have hc := fun i => coord (hf.near i) (hf.sgn i) (hf.side i) (h1 i)
  set E : Finset ι := {i | k i ≠ h i} with hE
  have mE : ∀ i, i ∈ E ↔ k i ≠ h i := fun i => by simp [hE]
  have hk : k = flip h sg E := by
    funext i
    unfold flip
    split_ifs with hi
    · exact ((hc i).resolve_left ((mE i).1 hi)).1
    · exact not_not.1 fun e => hi ((mE i).2 e)
  by_cases h2 : #(E \ o) ≤ 1
  · have hcand : Cand syn (syn (par k)) h sg o k := by
      refine ⟨E ∩ o, Finset.inter_subset_right, E, ⟨?_, by rw [← hk]⟩, hk⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with e | e
      · left
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at e
        exact (Finset.inter_eq_left.2 e).symm
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 e
        refine Or.inr ⟨a, ?_⟩
        rw [← ha]
        ext i
        simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff]; tauto
    obtain ⟨⟨F0, -, F, ⟨-, hF⟩, rfl⟩, hle⟩ := hout k hcand
    have h4 : 4 ≤ #(symmDiff F E) :=
      flip_dist hd hf.sgn (by rw [hF, ← hk]) (fun e => hne (by rw [e, ← hk]))
    have hsum : 0 ≤ ∑ i ∈ symmDiff F E, (|w i - k i| - 1 / 2) := by
      have hpt : ∀ i, (w i - k i) ^ 2 - (w i - flip h sg F i) ^ 2
          ≤ 2 * if i ∈ symmDiff F E then |w i - k i| - 1 / 2 else 0 := by
        intro i
        have e : k i = flip h sg E i := congrFun hk i
        have a1 := le_abs_self (w i - k i)
        have a2 := neg_abs_le (w i - k i)
        generalize |w i - k i| = A at a1 a2 ⊢
        rw [e] at a1 a2 ⊢
        simp only [flip, Finset.mem_symmDiff] at a1 a2 ⊢
        by_cases c1 : i ∈ F <;> by_cases c2 : i ∈ E <;> rcases hf.sgn i with c3 | c3 <;>
          simp only [c1, c2, c3, ite_true, ite_false, not_true, not_false_iff, and_true, and_false,
            or_false, false_or, and_self, or_self] at a1 a2 ⊢ <;>
          push_cast at a1 a2 ⊢ <;> nlinarith
      have := Finset.sum_le_sum fun i (_ : i ∈ univ) => hpt i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter] at this
      unfold dist2 at hle
      linarith
    obtain ⟨U, -, hU, h5⟩ := top_sub _ 4 (#(symmDiff F E) - 4) _ (by omega) hsum
    refine ⟨U, hU, ?_⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, hU] at h5
    norm_num at h5
    linarith
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (not_le.1 h2)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hf.card
    rw [Finset.mem_sdiff] at hi hj
    have ei := ((hc i).resolve_left ((mE i).1 hi.1)).2
    have ej := ((hc j).resolve_left ((mE j).1 hj.1)).2
    have ge : ∀ x, |w x - h x| ≤ |w x - k x| := fun x => by
      rcases hc x with e | ⟨-, e⟩
      · rw [e]
      · have := hf.near x; linarith
    have la := hf.least a (by simp) i hi.2
    have lb := hf.least b (by simp) j hj.2
    have ni : i ∉ insert j ({a, b} : Finset ι) := by
      rw [Finset.mem_insert]; exact fun e => e.elim hij hi.2
    refine ⟨insert i (insert j {a, b}), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ni, Finset.card_insert_of_notMem hj.2, Finset.card_pair hab]
    · rw [Finset.sum_insert ni, Finset.sum_insert hj.2, Finset.sum_pair hab]
      have := ge a; have := ge b
      linarith

/-- Syndrome of the extended Hamming code: positions are bit strings, the syndrome is
(xor of the odd positions, overall parity). r = 6 is the [64,57,4] code. -/
def hamSyn (r : ℕ) : ((Fin r → ZMod 2) → ZMod 2) →+ (Fin r → ZMod 2) × ZMod 2 where
  toFun x := (∑ i, x i • i, ∑ i, x i)
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

theorem hamSyn_minDist4 (r : ℕ) : MinDist4 (hamSyn r) := by
  intro x hx hne
  have one : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  set T : Finset (Fin r → ZMod 2) := {i | x i ≠ 0} with hT
  have h1 : ∑ i, x i • i = 0 := congrArg Prod.fst hx
  have h2 : ∑ i, x i = 0 := congrArg Prod.snd hx
  have h1' : ∑ i ∈ T, i = 0 := by
    rw [← h1, hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [one (x i)]
    split_ifs <;> simp
  have h2' : ((#T : ℕ) : ZMod 2) = 0 := by
    rw [← h2, hT, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => (one (x i)).symm
  have hev := (ZMod.natCast_eq_zero_iff _ _).1 h2'
  have h0 : #T ≠ 0 := fun e => hne (funext fun i => by
    by_contra c
    have : i ∈ T := by simpa [hT] using c
    rw [Finset.card_eq_zero.1 e] at this
    simp at this)
  have h3 : #T ≠ 2 := fun e => by
    obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 e
    rw [e, Finset.sum_pair hab] at h1'
    refine hab (funext fun t => ?_)
    have : a t + b t = 0 := congrFun h1' t
    revert this; generalize a t = u; generalize b t = v; revert u v; decide
  omega

/-- Chase failure for the extended Hamming code (r = 6: 64 positions, 7-bit syndrome). -/
theorem chase_failure_hamming (r : ℕ) {w : (Fin r → ZMod 2) → ℝ} {h sg : (Fin r → ZMod 2) → ℤ}
    {o : Finset (Fin r → ZMod 2)} (hf : Front w h sg o) (k out : (Fin r → ZMod 2) → ℤ)
    (hout : Output (hamSyn r) (hamSyn r (par k)) w h sg o out) (hne : out ≠ k) :
    (∃ i, 1 ≤ |w i - k i|) ∨ ∃ T : Finset _, #T = 4 ∧ 2 ≤ ∑ i ∈ T, |w i - k i| :=
  chase_failure (hamSyn_minDist4 r) hf k out hout hne

/-- Output is never an empty predicate. -/
theorem output_exists (syn : (ι → ZMod 2) →+ S) (sy : S) (w : ι → ℝ) (h sg : ι → ℤ) (o : Finset ι) :
    ∃ out, Output syn sy w h sg o out := by
  classical
  by_cases hc : ∃ c, Cand syn sy h sg o c
  · obtain ⟨_, F0, h0, F, hF, rfl⟩ := hc
    obtain ⟨G, hG, hmin⟩ := Finset.exists_min_image
      ({G | Cand syn sy h sg o (flip h sg G)} : Finset (Finset ι)) (fun G => dist2 w (flip h sg G))
      ⟨F, by simpa using ⟨F0, h0, F, hF, rfl⟩⟩
    refine ⟨flip h sg G, ?_⟩
    rintro _ ⟨F1, h1, F', hF', rfl⟩
    exact ⟨by simpa using hG, hmin F' (by simpa using ⟨F1, h1, F', hF', rfl⟩)⟩
  · exact ⟨h, fun c c' => (hc ⟨c, c'⟩).elim⟩

/-- Torus form: the key is k mod M, M even (M = 16), the output is reduced mod M, and the noise is
measured against any lift k + M t. -/
theorem chase_failure_mod {syn : (ι → ZMod 2) →+ S} (hd : MinDist4 syn) {w : ι → ℝ} {h sg : ι → ℤ}
    {o : Finset ι} (hf : Front w h sg o) (k out t : ι → ℤ) (M : ℤ) (hM : Even M)
    (hout : Output syn (syn (par k)) w h sg o out) (hne : ∃ i, out i % M ≠ k i % M) :
    (∃ i, 1 ≤ |w i - (k i + M * t i : ℤ)|) ∨
      ∃ T : Finset ι, #T = 4 ∧ 2 ≤ ∑ i ∈ T, |w i - (k i + M * t i : ℤ)| := by
  have e : par k = par fun i => k i + M * t i := by
    funext i
    have : (M : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd M 2).2 hM.two_dvd
    simp [par, this]
  rw [e] at hout
  refine chase_failure hd hf (fun i => k i + M * t i) out hout ?_
  rintro rfl
  obtain ⟨i, hi⟩ := hne
  exact hi (Int.add_mul_emod_self_left _ _ _)

/-- Front is satisfiable for every input with at least 2 positions. -/
theorem front_exists (w : ι → ℝ) (h2 : 1 < Fintype.card ι) : ∃ h sg o, Front w h sg o := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (univ : Finset ι) (fun i => |w i - round (w i)|)
    (Finset.card_pos.1 (by rw [Finset.card_univ]; omega))
  obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image (univ.erase a) (fun i => |w i - round (w i)|)
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (mem_univ a), Finset.card_univ]; omega))
  refine ⟨fun i => round (w i), fun i => if 0 ≤ w i - round (w i) then 1 else -1, {a, b},
    fun i => abs_sub_round _, fun i => ?_, fun i => ?_,
    Finset.card_pair (Finset.ne_of_mem_erase hb).symm, fun k hk i hi => ?_⟩
  · split_ifs <;> simp
  · split_ifs with c
    · simpa using c
    · push_cast; linarith [not_le.1 c]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hi
    rcases hk with rfl | rfl
    · exact ha i (mem_univ i)
    · exact hb' i (Finset.mem_erase.2 ⟨hi.1, mem_univ i⟩)

/-- An instance with 64 positions: one is off by 9/10 and rounds the wrong way, and the decoder corrects it. -/
theorem corrects_one : ∃ h sg o out, Front (Pi.single (0 : Fin 6 → ZMod 2) (9 / 10 : ℝ)) h sg o ∧
    Output (hamSyn 6) (hamSyn 6 (par 0)) (Pi.single 0 (9 / 10)) h sg o out ∧ h ≠ 0 ∧ out = 0 := by
  obtain ⟨h, sg, o, hf⟩ := front_exists (Pi.single (0 : Fin 6 → ZMod 2) (9 / 10 : ℝ)) (by simp)
  obtain ⟨out, ho⟩ := output_exists (hamSyn 6) (hamSyn 6 (par 0)) (Pi.single 0 (9 / 10)) h sg o
  refine ⟨h, sg, o, out, hf, ho, ?_, ?_⟩
  · rintro rfl
    have := hf.near 0
    norm_num [abs_le] at this
  · by_contra hne
    have e : ∀ i : Fin 6 → ZMod 2, |(Pi.single 0 (9 / 10) : (Fin 6 → ZMod 2) → ℝ) i
        - ((0 : (Fin 6 → ZMod 2) → ℤ) i : ℤ)|
        = if i = 0 then 9 / 10 else 0 := fun i => by
      split_ifs with c <;> simp [c]; norm_num
    rcases chase_failure_hamming 6 hf 0 out ho hne with ⟨i, hi⟩ | ⟨T, -, hT⟩
    · rw [e] at hi; split_ifs at hi <;> norm_num at hi
    · simp only [e, Finset.sum_ite_eq'] at hT; split_ifs at hT <;> norm_num at hT

#print axioms corrects_one
#print axioms chase_failure
#print axioms chase_failure_mod
#print axioms front_exists
#print axioms chase_failure_hamming
#print axioms cand_le_four
#print axioms output_exists
end Chase
end TicketKem
