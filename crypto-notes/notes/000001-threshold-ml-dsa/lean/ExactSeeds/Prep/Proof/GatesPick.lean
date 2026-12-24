import ExactSeeds.Prep.Proof.Gates
import ExactSeeds.Statement.Sorting
/-! # Gates for the place inside a block -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Sorter
open scoped BigOperators

variable {W : World} {S : Finset (Gate W)} {τ : ℕ}

/-! ## Linear steps on rows -/

theorem Flat.hot {e : W.Ω → Row} (d : ℕ) (h : ∀ r ≤ d, Known S τ (e · r)) : Flat S τ fun ω => hot d (e ω) := fun _ =>
  .sum _ fun r hr => h r (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hr).1))
theorem Flat.upto {a : W.Ω → Row} (h : Flat S τ a) (r : ℕ) : Known S τ fun ω => upto (a ω) r := .sum _ fun k _ => h k
theorem Flat.fill {ν : W.Ω → Bit} {x : W.Ω → Row} {n : ℕ} (hν : Known S τ ν) (h : ∀ r, 1 ≤ r → r < n → Known S τ (x · r)) :
    Flat S τ fun ω => fill (ν ω) n (x ω) := fun r =>
  .cond (fun _ => hν.add (.sum _ fun s hs => h s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2)) fun a =>
    .cond (fun b => h r (by omega) b) fun _ => .zero
/-- A family on the entries 1 to `n` of a row. -/
theorem Builds.from_one (n : ℕ) {c : ℕ × ℕ} {Q : ℕ → Finset (Gate W) → Prop} (h : ∀ r, 1 ≤ r → r ≤ n → Builds S c (Q r)) :
    Builds S (n • c) fun T => ∀ r, 1 ≤ r → r ≤ n → Q r T :=
  (Builds.each n (Q := fun i => Q (i + 1)) fun i hi => h (i + 1) (by omega) hi).imp fun _ _ a r h₁ h₂ => by
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    exact a i h₂

/-! ## Symmetric forms of up to four flags -/

theorem syms_zero (g : Row) (r : ℕ) : syms g 0 r = if r = 0 then 1 else 0 := rfl
theorem syms_one (g : Row) (r : ℕ) : syms g 1 r = if r = 0 then 1 else if r = 1 then g 0 else 0 := by
  rcases r with _ | _ | r <;> simp [syms, prefixes, conv, unit, sum_range_succ]
theorem syms_two (g : Row) (r : ℕ) :
    syms g 2 r = if r = 0 then 1 else if r = 1 then g 0 + g 1 else if r = 2 then g 0 * g 1 else 0 := by
  rcases r with _ | _ | _ | r <;> simp [syms, prefixes, conv, unit, sum_range_succ]
  exact add_comm ..
theorem syms_three (g : Row) (r : ℕ) : syms g 3 r = if r = 0 then 1 else if r = 1 then g 0 + g 1 + g 2 else
    if r = 2 then g 0 * g 1 + (g 0 + g 1) * g 2 else if r = 3 then g 0 * g 1 * g 2 else 0 := by
  rcases r with _ | _ | _ | _ | r <;> simp [syms, prefixes, conv, unit, sum_range_succ] <;> ring
theorem syms_four (f g : Row) (r : ℕ) : conv 4 (syms f 2) (syms g 2) r = if r = 0 then 1 else
    if r = 1 then f 0 + f 1 + (g 0 + g 1) else if r = 2 then f 0 * f 1 + g 0 * g 1 + (f 0 + f 1) * (g 0 + g 1) else
    if r = 3 then (f 0 + f 1) * (g 0 * g 1) + f 0 * f 1 * (g 0 + g 1) else if r = 4 then f 0 * f 1 * (g 0 * g 1) else 0 := by
  rcases r with _ | _ | _ | _ | _ | r <;> simp [conv, syms_two, sum_range_succ] <;> ring
/-- One gate for a sum of two products. -/
theorem dot_two {a b c d : W.Ω → Bit} (ha : Known S τ a) (hb : Known S τ b) (hc : Known S τ c) (hd : Known S τ d) :
    Makes S (τ + 1) (1, 2) fun ω => a ω * b ω + c ω * d ω :=
  (dot (univ : Finset Bool) (f := fun ω i => if i then a ω else c ω) (g := fun ω i => if i then b ω else d ω)
    (fun _ _ => .cond (fun _ => ha) fun _ => hc) fun _ _ => .cond (fun _ => hb) fun _ => hd).congr fun ω => by simp

/-- The row of the count of the first four flags. -/
theorem counted_four {f : W.Ω → Row} (hf : ∀ t < 8, Known S τ (f · t)) :
    Builds S (5, 6) (Flat · (τ + 2) fun ω => hot 4 (conv 4 (syms (f ω) 2) (syms (fun t => f ω (2 + t)) 2))) := by
  refine ((((hf 0 (by omega)).mul (hf 1 (by omega))).and ((hf 2 (by omega)).mul (hf 3 (by omega)))).bind fun T s ⟨a, b⟩ => ?_ :
    Builds S ((1, 1) + (1, 1) + ((1, 1) + (1, 2) + (1, 1))) _)
  have x (t) (ht : t < 8) : Known T (τ + 1) (f · t) := ((hf t ht).up s).mono (Nat.le_succ τ)
  have a' := (x 0 (by omega)).add (x 1 (by omega))
  have b' := (x 2 (by omega)).add (x 3 (by omega))
  refine (((a'.mul b').and (dot_two a' b a b')).and (a.mul b)).imp fun U r ⟨⟨p, q⟩, w⟩ => Flat.hot 4 fun i _ => ?_
  have up {y} (h : Known T (τ + 1) y) : Known U (τ + 2) y := (h.up r).mono (Nat.le_succ _)
  exact .congr (.cond (fun _ => .one) fun _ => .cond (fun _ => (up a').add (up b')) fun _ =>
    .cond (fun _ => ((up a).add (up b)).add p) fun _ => .cond (fun _ => q) fun _ => .cond (fun _ => w) fun _ => .zero)
    fun ω => syms_four ..
/-- The rows of the counts of the first 0 to 3 flags. -/
theorem counted_three {g : W.Ω → Row} (hg : ∀ t < 3, Known S τ (g · t)) :
    Builds S (3, 3) fun T => ∀ t ≤ 3, Flat T (τ + 2) fun ω => hot t (syms (g ω) t) := by
  refine (((hg 0 (by omega)).mul (hg 1 (by omega))).bind fun T s a => ?_ : Builds S ((1, 1) + ((1, 1) + (1, 1))) _)
  have x (t) (ht : t < 3) : Known T (τ + 1) (g · t) := ((hg t ht).up s).mono (Nat.le_succ τ)
  have a' := (x 0 (by omega)).add (x 1 (by omega))
  refine ((a'.mul (x 2 (by omega))).and (a.mul (x 2 (by omega)))).imp fun U r ⟨p, q⟩ t ht => Flat.hot t fun i _ => ?_
  have up {y} (h : Known T (τ + 1) y) : Known U (τ + 2) y := (h.up r).mono (Nat.le_succ _)
  interval_cases t
  · exact .const _
  · exact .congr (.cond (fun _ => .one) fun _ => .cond (fun _ => up (x 0 (by omega))) fun _ => .zero) fun ω => syms_one ..
  · exact .congr (.cond (fun _ => .one) fun _ => .cond (fun _ => up a') fun _ => .cond (fun _ => up a) fun _ => .zero)
      fun ω => syms_two ..
  · exact .congr (.cond (fun _ => .one) fun _ => .cond (fun _ => (up a').add (up (x 2 (by omega)))) fun _ =>
      .cond (fun _ => (up a).add p) fun _ => .cond (fun _ => q) fun _ => .zero) fun ω => syms_three ..

/-! ## The place -/

theorem picked (m : ℕ) {f ρ : W.Ω → Row} {ν : W.Ω → Bit} (hf : ∀ t < 8, Known S τ (f · t)) (hρ : Flat S τ ρ) (hν : Known S τ ν) :
    Builds S (25, 57) fun T => ∀ t < 8, Known T (τ + 8) fun ω => pick m (f ω) (ρ ω) (ν ω) t := by
  let pre (ω : W.Ω) := hot 4 (conv 4 (syms (f ω) 2) (syms (fun t => f ω (2 + t)) 2))
  let s₀ (ω : W.Ω) := ∑ r ∈ range 8, ρ ω r * (1 + upto (pre ω) r)
  let s₁ (ω : W.Ω) := ν ω + s₀ ω
  let star (ω : W.Ω) := fill (ν ω) (min m 5) fun s => s₁ ω * pre ω s
  let res (ω : W.Ω) := fill (ν ω) 4 fun r => ∑ s ∈ range 5, star ω s * ρ ω (s + r)
  let g (ω : W.Ω) : Row := fun t => s₀ ω * f ω t + s₁ ω * f ω (4 + t)
  let at' (ω : W.Ω) : Row := fun t => ∑ r ∈ range 4,
    res ω r * (upto (hot t (syms (g ω) t)) r + upto (hot (t + 1) (syms (g ω) (t + 1))) r)
  let last (ω : W.Ω) : Row := fun t => if t < 3 then at' ω t else ν ω + at' ω 0 + at' ω 1 + at' ω 2
  refine ((counted_four hf).bind fun T₁ r₁ hpre => ?_ : Builds S ((5, 6) + ((1, 8) +
    ((4 • (1, 1) + 3 • (1, 5) + (3 • (1, 2) + (3, 3))) + (3 • (1, 4) + 3 • (1, 1))))) _)
  change Flat T₁ (τ + 2) pre at hpre
  refine (dot (range 8) (fun r _ => ((hρ r).up r₁).mono (Nat.le_add_right τ 2)) fun r _ => (hpre.upto r).one_add).bind
    fun T₂ r₂ h₀ => ?_
  change Known T₂ (τ + 3) s₀ at h₀
  have r₂' := r₁.trans r₂
  have h₁ : Known T₂ (τ + 3) s₁ := ((hν.up r₂').mono (by omega)).add h₀
  have hres : Builds T₂ (4 • (1, 1) + 3 • (1, 5)) (Flat · (τ + 5) res) := by
    refine (Builds.from_one 4 (Q := fun s T => Known T (τ + 4) fun ω => s₁ ω * pre ω s) fun s _ _ =>
      h₁.mul (((hpre s).up r₂).mono (by omega))).bind fun T r a => ?_
    have hstar : Flat T (τ + 4) star := Flat.fill ((hν.up (r₂'.trans r)).mono (by omega)) fun s b c => a s b (by omega)
    exact (Builds.from_one 3 (Q := fun i T => Known T (τ + 5) fun ω => ∑ s ∈ range 5, star ω s * ρ ω (s + i)) fun i _ _ =>
      dot (range 5) (fun s _ => hstar s) fun s _ => ((hρ (s + i)).up (r₂'.trans r)).mono (by omega)).imp fun U r' b =>
        Flat.fill ((hν.up (r₂'.trans (r.trans r'))).mono (by omega)) fun i c d => b i c (by omega)
  have hg : Builds T₂ (3 • (1, 2) + (3, 3)) fun T => ∀ t ≤ 3, Flat T (τ + 4 + 2) fun ω => hot t (syms (g ω) t) :=
    (Builds.each 3 (Q := fun t T => Known T (τ + 4) (g · t)) fun t ht => dot_two h₀ (((hf t (by omega)).up r₂').mono (by omega)) h₁
      (((hf (4 + t) (by omega)).up r₂').mono (by omega))).bind fun _ _ a => counted_three a
  refine (hres.and hg).bind fun T₃ r₃ ⟨hres, hg⟩ => ?_
  refine (Builds.each 3 (Q := fun t T => Known T (τ + 7) (at' · t)) fun t ht => dot (range 4)
    (fun r _ => (hres r).mono (Nat.le_succ _)) fun r _ => ((hg t ht.le).upto r).add ((hg (t + 1) ht).upto r)).bind fun T₄ r₄ hat => ?_
  have hlast : Flat T₄ (τ + 7) last := fun t => .cond (hat t) fun _ =>
    ((((hν.up (r₂'.trans (r₃.trans r₄))).mono (by omega)).add (hat 0 (by omega))).add (hat 1 (by omega))).add (hat 2 (by omega))
  refine (Builds.from_one 3 (Q := fun i T => Known T (τ + 8) fun ω => s₁ ω * last ω i) fun i _ _ =>
    ((h₁.up (r₃.trans r₄)).mono (by omega)).mul (hlast i)).imp fun U r₅ a t _ => ?_
  have r := r₃.trans (r₄.trans r₅)
  exact .cond (fun _ => Flat.fill ((h₀.up r).mono (by omega))
      (fun i b c => (((hlast i).up r₅).mono (Nat.le_succ _)).add (a i b (by omega))) t)
    fun _ => Flat.fill ((h₁.up r).mono (by omega)) (fun i b c => a i b (by omega)) (t - 4)
end ExactSeeds.Prep.Gates
