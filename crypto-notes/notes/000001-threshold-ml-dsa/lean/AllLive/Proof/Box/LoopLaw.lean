import AllLive.Proof.Box.Even
import AllLive.Proof.Facts.Table
import Rime.Proof.Box.LoopLaw
/-! # One attempt: the response drawn on the coset of a uniform image, or first, in the loop -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Trial target cellsAt)
open Rime.Core (avg_mul avg_add avg_mono avg_comm avg_one_of avg_zero avg_update avg_prod avg_coset both geo geo_succ geo_sum)
open scoped ENNReal
attribute [local irreducible] Rime.cells Row.choose sampleInBall
variable {r : Row} (C : Finset r.Party) (g : Table) (s : Inner.State r) (off : Pad r.bits) (others : Vec 6 Fq)

theorem base_take (o : Out) : base (some g) (take 48 o) = pure (g fun i => o (i.castLE (by decide))) := by
  have : (fun i : Fin 48 => (take 48 o).getD i 0) = fun i => o (i.castLE (by decide)) := by
    funext i
    rw [List.getD_eq_getElem _ _ (by rw [length_take48]; exact i.2)]
    simp only [take, List.getElem_take, List.getElem_ofFn]; rfl
  simp only [base, length_take48, if_true, this]
theorem challenges_at (o : Fin 8 → Out) : Inner.challenges (base (some g)) o = pure fun j => g.at (o j) := by
  simp only [Inner.challenges, base_take, map_pure]; exact Common.each_pure _
def pk (w : Vec 6 Fq) (o : Fin 8 → Out) : Option (Fin 8) := r.choose s.t (cellsAt s.A off w) fun j => g.at (o j)
def keptAt (w : Vec 6 Fq) (o : Fin 8 → Out) (z : Option Pair) : Trial := ⟨w, o, pickOn (r := r) g s.t (cellsAt s.A off w) o, z⟩
def aim (c : Rime.Challenge) : Vec 6 Fq := others + scale c s.star
abbrev Round := Fin 8 × Pair × (Fin 8 → Out)
def roundLaw : PMF Round := (unif (Fin 8 × Out)).bind fun x => (target r #Cᶜ (g.at x.2) s.rest).bind fun z =>
  (unif (Fin 8 → Out)).map fun o => (x.1, z, update o x.1 x.2)
def Round.w (t : Round) : Vec 6 Fq := image s.A t.2.1 - aim s others (g.at (t.2.2 t.1))
def Round.Hit (t : Round) : Prop := pk g s off (t.w g s others) t.2.2 = some t.1
def cosetAt (w : Vec 6 Fq) (c : Rime.Challenge) : PMF Pair := onCoset s.A (target r #Cᶜ c s.rest) (w + aim s others c)
/-- A uniform trial, with the response on its coset if it has a pick and all bits are set. -/
def plain (ok : Prop) : PMF Trial := (unif (Vec 6 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o =>
  (pk g s off w o).elim (.pure (keptAt g s off w o none)) fun J =>
    if ok then (cosetAt C s others w (g.at (o J))).map fun z => keptAt g s off w o (some z) else .pure (keptAt g s off w o none)
variable (G : Bytes → Out)
theorem again_succ (n : ℕ) : fixed G (Inner.again C (base (some g)) s off others (n + 1)) = (roundLaw C g s).bind fun t =>
    if t.Hit g s off others then .pure (some (keptAt g s off (t.w g s others) t.2.2 (some t.2.1)))
    else fixed G (Inner.again C (base (some g)) s off others n) := by
  rw [Inner.again, roundLaw, fixed_sample, PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨J, out⟩ := x
  have e1 : sampleInBall (g fun i => out (i.castLE (by decide))) = g.at out := by rw [Table.at]
  have e2 (c) : others + scale c s.star = aim s others c := rfl
  simp only [base_take, challenges_at, LawfulMonad.pure_bind, fixed_sample, PMF.bind_bind, PMF.bind_map, e1, e2]
  refine congrArg _ (funext fun z => congrArg _ (funext fun o => ?_))
  have c : Round.w g s others (J, z, update o J out) = image s.A z - aim s others (g.at out) := by simp only [Round.w, update_self]
  simp only [comp, Round.Hit, c]
  by_cases h : pk g s off (image s.A z - aim s others (g.at out)) (update o J out) = some J
  · rw [if_pos h, if_pos (show r.choose _ _ _ = _ from h), keptAt, pickOn, show r.choose _ _ _ = _ from h]
    simp only [Option.map_some, update_self]; rfl
  · rw [if_neg h, if_neg (show ¬ r.choose _ _ _ = _ from h)]
theorem attempt_eq (ok : Prop) : fixed G (Inner.attempt C (base (some g)) s off others ok) =
    (unif (Vec 6 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o => if (pk g s off w o).isSome ∧ ok then
      fixed G (Inner.again C (base (some g)) s off others 2700) else .pure (some (keptAt g s off w o none)) := by
  unfold Inner.attempt
  simp only [fixed_sample, challenges_at, LawfulMonad.pure_bind, Option.isSome_map]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  by_cases h : (pk g s off w o).isSome ∧ ok
  · rw [if_pos h, if_pos (show (r.choose _ _ _).isSome ∧ ok from h)]
  · rw [if_neg h, if_neg (show ¬ ((r.choose _ _ _).isSome ∧ ok) from h)]; rfl

variable {e : ℝ≥0∞}
def Smooth (e : ℝ≥0∞) : Prop := ∀ c, Rime.Constants.Within e ((target r #Cᶜ c s.rest).map (image s.A)) (unif _)
variable (φ : Option Trial → ℝ≥0∞)
def part : ℝ≥0∞ := both fun w o => (pk g s off w o).elim 0 fun J =>
  avg (cosetAt C s others w (g.at (o J))) fun z => φ (some (keptAt g s off w o (some z)))
def rest : ℝ≥0∞ := both fun w o => if (pk g s off w o).isSome then 0 else φ (some (keptAt g s off w o none))
def hit : ℝ≥0∞ := avg (roundLaw C g s) fun t =>
  if t.Hit g s off others then φ (some (keptAt g s off (t.w g s others) t.2.2 (some t.2.1))) else 0
def pickRate : ℝ≥0∞ := both fun w o => if (pk g s off w o).isSome then 1 else 0
def missRate : ℝ≥0∞ := avg (roundLaw C g s) fun t => if t.Hit g s off others then 0 else 1
theorem hit_miss : hit C g s off others (fun _ => 1) + missRate C g s off others = 1 := by
  rw [hit, missRate, ← avg_add]
  exact (congrArg _ (funext fun t => by split_ifs <;> simp)).trans (avg_const _ 1)
theorem part_one : part C g s off others (fun _ => 1) = pickRate g s off :=
  congrArg both (funext fun w => funext fun o => by cases pk g s off w o <;> simp [avg_const])
variable {C s} in
theorem avg_round (h : Smooth C s e) (ψ : Fin 8 → Vec 6 Fq → (Fin 8 → Out) → Pair → ℝ≥0∞) :
    let l := avg (roundLaw C g s) fun t => ψ t.1 (t.w g s others) t.2.2 t.2.1
    let r := both fun w o => avg (unif (Fin 8)) fun J => avg (cosetAt C s others w (g.at (o J))) (ψ J w o)
    l ≤ e * r ∧ r ≤ e * l := by
  intro l r'
  have e1 : l = avg (unif (Fin 8)) fun J => avg (unif (Fin 8 → Out)) fun o => avg (target r #Cᶜ (g.at (o J)) s.rest) fun z =>
      ψ J (image s.A z - aim s others (g.at (o J))) o z := by
    simp only [l, roundLaw, Rime.Core.avg_bind', Rime.Core.avg_map, avg_prod]
    refine congrArg _ (funext fun J => ?_)
    rw [← avg_update J]
    refine congrArg _ (funext fun out => ?_)
    rw [avg_comm]
    simp only [Round.w, update_self]
  have e2 : r' = avg (unif (Fin 8)) fun J => avg (unif (Fin 8 → Out)) fun o => avg (unif (Vec 6 Fq)) fun w =>
      avg (cosetAt C s others w (g.at (o J))) (ψ J w o) := by
    rw [avg_comm (unif (Fin 8))]
    exact (avg_comm _ _ _).trans (congrArg _ (funext fun o => avg_comm _ _ _))
  rw [e1, e2]
  constructor <;> rw [← avg_mul] <;> refine avg_mono fun J => ?_ <;> rw [← avg_mul] <;> refine avg_mono fun o => ?_
  exacts [(avg_coset (h _) _ fun w => ψ J w o).1, (avg_coset (h _) _ fun w => ψ J w o).2]
variable {C s} in
theorem hit_part (h : Smooth C s e) : 8 * hit C g s off others φ ≤ e * part C g s off others φ ∧
    part C g s off others φ ≤ e * (8 * hit C g s off others φ) := by
  have := avg_round g others h fun J w o z => if pk g s off w o = some J then φ (some (keptAt g s off w o (some z))) else 0
  have e1 : part C g s off others φ = 8 * both fun w o => avg (unif (Fin 8)) fun J => avg (cosetAt C s others w (g.at (o J))) fun z =>
      if pk g s off w o = some J then φ (some (keptAt g s off w o (some z))) else 0 := by
    rw [part, both, both, ← avg_mul]
    refine congrArg _ (funext fun w => ?_)
    rw [← avg_mul]
    refine congrArg _ (funext fun o => ?_)
    rw [← avg_one_of]
    refine congrArg _ (congrArg _ (funext fun J => ?_))
    split_ifs
    exacts [rfl, (avg_zero _).symm]
  have e2 : hit C g s off others φ = avg (roundLaw C g s) fun t => if pk g s off (t.w g s others) t.2.2 = some t.1 then
      φ (some (keptAt g s off (t.w g s others) t.2.2 (some t.2.1))) else 0 := by
    unfold hit Round.Hit
    exact congrArg _ (funext fun t => by split_ifs <;> rfl)
  rw [e1, e2]
  exact ⟨(mul_le_mul_right this.1 _).trans_eq (mul_left_comm ..), (mul_le_mul_right this.2 _).trans_eq (mul_left_comm ..)⟩
theorem avg_again (h0 : φ none = 0) (n : ℕ) : avg (fixed G (Inner.again C (base (some g)) s off others n)) φ =
    hit C g s off others φ * geo (missRate C g s off others) n := by
  induction n with
  | zero => rw [Inner.again, fixed_pure, avg_pure, h0]; simp [geo]
  | succ n ih =>
    rw [again_succ, Rime.Core.avg_bind', geo_succ, mul_add, mul_one, mul_left_comm, ← ih, mul_comm (missRate ..),
      missRate, ← avg_mul, hit, ← avg_add]
    refine congrArg _ (funext fun t => ?_)
    split_ifs <;> simp [avg_pure]
variable {C s} in
/-- The plain attempt against the loop. -/
theorem attempt_le (h : Smooth C s e) (he : 1 ≤ e) (et : e ≠ ⊤) (h0 : φ none = 0) (ok : Prop) {c : ℝ≥0∞} (hc : 1 ≤ c)
    (k : e ^ 2 ≤ c * (1 - missRate C g s off others ^ 2700)) :
    avg (plain C g s off others ok) (fun t => φ (some t)) ≤ c * avg (fixed G (Inner.attempt C (base (some g)) s off others ok)) φ := by
  rw [attempt_eq, plain]
  by_cases o : ok
  swap
  · refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left' hc)
    simp only [Rime.Core.avg_bind', o, and_false, if_false, avg_pure]
    refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
    cases pk g s off w o <;> exact avg_pure _ _
  have l : avg ((unif (Vec 6 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o => if (pk g s off w o).isSome ∧ ok then
      fixed G (Inner.again C (base (some g)) s off others 2700) else .pure (some (keptAt g s off w o none))) φ = rest g s off φ +
      pickRate g s off * (hit C g s off others φ * geo (missRate C g s off others) 2700) := by
    rw [← avg_again C g s off others G φ h0, mul_comm (pickRate ..), pickRate, rest]
    simp only [both, Rime.Core.avg_bind', ← avg_mul, ← avg_add, o, and_true]
    refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
    cases (pk g s off w o).isSome <;> simp [avg_pure]
  have p : avg ((unif (Vec 6 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o =>
      (pk g s off w o).elim (.pure (keptAt g s off w o none)) fun J => if ok then
        (cosetAt C s others w (g.at (o J))).map fun z => keptAt g s off w o (some z) else .pure (keptAt g s off w o none))
      (fun t => φ (some t)) = rest g s off φ + part C g s off others φ := by
    rw [rest, part]
    simp only [both, Rime.Core.avg_bind', ← avg_add, o, if_true]
    refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
    cases pk g s off w o <;> simp [avg_pure, Rime.Core.avg_map]
  rw [l, p]
  obtain ⟨-, p2⟩ := hit_part g off others φ h
  obtain ⟨r1, -⟩ := hit_part g off others (fun _ => 1) h
  rw [part_one] at r1
  have sum := geo_sum (hit_miss C g s off others) 2700
  rw [ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (sum ▸ le_add_self)) sum.symm] at k
  generalize geo (missRate C g s off others) 2700 = S at *
  generalize hit C g s off others (fun _ => 1) = y at *
  generalize hit C g s off others φ = x at *
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left' hc) ?_
  refine (ENNReal.mul_le_mul_iff_right (a := e ^ 2) (zero_lt_one.trans_le (one_le_pow₀ he)).ne' (ENNReal.pow_ne_top et)).1 ?_
  calc e ^ 2 * _ ≤ c * (y * S) * (e * (8 * x)) := mul_le_mul' k p2
    _ = c * (e * x * S) * (8 * y) := by ring
    _ ≤ c * (e * x * S) * (e * pickRate g s off) := mul_le_mul_right r1 _
    _ = _ := by ring

/-! ## The factor -/
theorem room : 0 < 1 - runsOut ∧ 1 - runsOut ≤ 1 ∧ 0 ≤ 1 - 0.688 / (8 * es) := by
  have := one_le_es
  have a : 0 < 0.688 / (8 * es) := by positivity
  have b : 0.688 / (8 * es) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h1 : runsOut < 1 := pow_lt_one₀ (sub_nonneg.2 b) (sub_lt_self 1 a) (by norm_num)
  have h0 : 0 ≤ runsOut := pow_nonneg (sub_nonneg.2 b) _
  exact ⟨sub_pos.2 h1, sub_le_self _ h0, sub_nonneg.2 b⟩
def factor : ℝ := es ^ 2 / (1 - runsOut)
theorem one_le_factor : 1 ≤ factor := (one_le_div room.1).2 (room.2.1.trans (one_le_pow₀ one_le_es))
variable {C s g} in
theorem cap_paid (hg : Balanced g) (h : Smooth C s (.ofReal es)) :
    ENNReal.ofReal es ^ 2 ≤ .ofReal factor * (1 - missRate C g s off others ^ 2700) := by
  obtain ⟨r1, -, r3⟩ := room
  have e0 : 0 < es := zero_lt_one.trans_le one_le_es
  have pick : .ofReal 0.688 ≤ pickRate g s off := by
    refine (avg_const (unif (Vec 6 Fq)) _).ge.trans (avg_mono fun w => (picks r g s.t (cellsAt s.A off w) hg).trans_eq ?_)
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun o => by by_cases q : (pk g s off w o).isSome <;> simp only [Set.indicator, Set.mem_setOf_eq] <;>
      simp [q, show (r.choose s.t (cellsAt s.A off w) fun j => g.at (o j)) = pk g s off w o from rfl]
  have y : ENNReal.ofReal (0.688 / (8 * es)) ≤ hit C g s off others fun _ => 1 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_of_le_mul (pick.trans ((part_one C g s off others ▸ (hit_part g off others _ h).2).trans_eq (by ring)))
  have m : missRate C g s off others ≤ .ofReal (1 - 0.688 / (8 * es)) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add_left y _).trans_eq (hit_miss ..))
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (tsub_le_tsub_left (pow_le_pow_left' m _) 1) _)
  rw [← ENNReal.ofReal_pow r3, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg r3 _),
    ← ENNReal.ofReal_mul (zero_le_one.trans one_le_factor), factor, ← runsOut, div_mul_cancel₀ _ r1.ne', ENNReal.ofReal_pow e0.le]
variable {C s g} in
theorem plain_le (hr : V₀ < r.V) (hA : Good s.A) (hg : Balanced g) (one : 1 ≤ #Cᶜ) (h0 : φ none = 0) (ok : Prop) :
    avg (plain C g s off others ok) (fun t => φ (some t)) ≤
      .ofReal factor * avg (fixed G (Inner.attempt C (base (some g)) s off others ok)) φ :=
  have h : Smooth C s (.ofReal es) := fun c x => ⟨((flatImages r s.A hr hA).2 _ c _ one).1 x, ((flatImages r s.A hr hA).2 _ c _ one).2 x⟩
  attempt_le g off others G φ h (ENNReal.one_le_ofReal.2 one_le_es) ENNReal.ofReal_ne_top h0 ok
    (ENNReal.one_le_ofReal.2 one_le_factor) (cap_paid off others hg h)
end AllLive.Proof.Steps
