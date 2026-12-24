import Nunatak.Engine.Statement.Labels
import Nunatak.Engine.Proof.Labels.Unif
/-! # Rejection sampling on a uniform stream

A *reader* takes bytes in order and gives a value. On a string whose start is uniform it meets independent uniform bytes. The
reader `take` keeps `n` candidates among at most `m`. Each tuple of kept values is at most as likely as under the uniform
distribution, and the reader runs out with chance at most `16^n / 2^m` if a candidate is refused with chance at most 7/15. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common
open scoped ENNReal

/-- A reader: it gives a value, or takes the next byte. -/
inductive Rd (α : Type) : Type | ret (a : α) | next (k : Fin 256 → Rd α)
namespace Rd
variable {α β : Type}
def bind : Rd α → (α → Rd β) → Rd β
  | ret a, g => g a
  | next k, g => next fun b => (k b).bind g
/-- The distribution of the value on independent uniform bytes. -/
def law : Rd α → PMF α
  | ret a => .pure a
  | next k => (U (Fin 256)).bind fun b => (k b).law
/-- The value on a stream from a place on, with the place after the last byte taken. -/
def run : Rd α → Flow → ℕ → α × ℕ
  | ret a, _, i => (a, i)
  | next k, f, i => (k (f i)).run f (i + 1)
/-- The reader takes at most `n` bytes. -/
def Depth : Rd α → ℕ → Prop
  | ret _, _ => True
  | next k, n => 0 < n ∧ ∀ b, (k b).Depth (n - 1)
theorem law_bind (p : Rd α) (g : α → Rd β) : (p.bind g).law = p.law.bind fun a => (g a).law := by
  induction p with
  | ret a => simp [bind, law]
  | next k ih => simp only [bind, law, ih, PMF.bind_bind]
theorem run_bind (p : Rd α) (g : α → Rd β) (f : Flow) (i : ℕ) : (p.bind g).run f i = (g (p.run f i).1).run f (p.run f i).2 := by
  induction p generalizing i with
  | ret a => rfl
  | next k ih => exact ih _ _
theorem Depth.mono {p : Rd α} {m n : ℕ} (h : p.Depth m) (l : m ≤ n) : p.Depth n := by
  induction p generalizing m n with
  | ret a => trivial
  | next k ih => exact ⟨h.1.trans_le l, fun b => ih b (h.2 b) (by omega)⟩
theorem Depth.bind {p : Rd α} {g : α → Rd β} {m n : ℕ} (h : p.Depth m) (h' : ∀ a, (g a).Depth n) : (p.bind g).Depth (m + n) := by
  induction p generalizing m with
  | ret a => exact (h' a).mono (by omega)
  | next k ih => exact ⟨by have := h.1; omega, fun b => (ih b (h.2 b)).mono (by have := h.1; omega)⟩
theorem run_shift (p : Rd α) (f : Flow) (i : ℕ) : (p.run f (i + 1)).1 = (p.run (fun j => f (j + 1)) i).1 := by
  induction p generalizing i with
  | ret a => rfl
  | next k ih => exact ih _ _
theorem U_cons (n : ℕ) (α : Type) [Finite α] [Nonempty α] :
    U (Fin (n + 1) → α) = (U α).bind fun b => (U (Fin n → α)).map (Fin.cons b) := by
  rw [← push_equiv (Fin.consEquiv fun _ : Fin (n + 1) => α), U_prod, PMF.map_bind]
  simp only [PMF.map_comp]; rfl
/-- On a string whose start is uniform, a reader meets independent uniform bytes. -/
theorem law_eq {p : Rd α} {L : ℕ} (h : p.Depth L) : (U (Fin L → Fin 256)).map (fun x => (p.run (ext x) 0).1) = p.law := by
  induction p generalizing L with
  | ret a => exact PMF.map_const _ _
  | next k ih =>
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by have := h.1; omega⟩
    rw [U_cons, PMF.map_bind, law]
    refine congrArg _ (funext fun b => ?_)
    rw [← ih b (h.2 b), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun x => ?_)
    have e : (fun j => ext (Fin.cons b x : Fin (L + 1) → Fin 256) (j + 1)) = ext x := funext fun j => by
      unfold ext
      by_cases c : j < L
      · rw [dif_pos c, dif_pos (Nat.succ_lt_succ c)]; rfl
      · rw [dif_neg c, dif_neg (fun c' => c (Nat.lt_of_succ_lt_succ c'))]
    show ((k b).run _ (0 + 1)).1 = _
    rw [run_shift, e]

/-- Takes `n` bytes. -/
def bytes : (n : ℕ) → Rd (Fin n → Fin 256)
  | 0 => ret Fin.elim0
  | n + 1 => next fun b => (bytes n).bind fun v => ret (Fin.cons b v)
/-- The `n` bytes of a stream from a place on. -/
def win (n : ℕ) (f : Flow) (i : ℕ) : Fin n → Fin 256 := fun j => f (i + j)
theorem run_bytes (n : ℕ) (f : Flow) (i : ℕ) : (bytes n).run f i = (win n f i, i + n) := by
  induction n generalizing i with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih =>
    simp only [bytes, run, run_bind, ih]
    refine Prod.ext (funext fun j => ?_) (by simp only; omega)
    refine Fin.cases rfl (fun j => ?_) j
    simp only [Fin.cons_succ, win, Fin.val_succ]; congr 1; omega
theorem depth_bytes (n : ℕ) : (bytes n).Depth n := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨Nat.succ_pos n, fun _ => Depth.bind (n := 0) ih fun _ => trivial⟩
theorem law_bytes (n : ℕ) : (bytes n).law = U (Fin n → Fin 256) := by
  rw [← law_eq (depth_bytes n)]
  simp only [run_bytes]
  rw [show (fun x : Fin n → Fin 256 => win n (ext x) 0) = id from funext fun x => funext fun j => by simp [win, ext], PMF.map_id]

/-- Keeps `n` candidates of `w` bytes among at most `m`, where `g` gives the value of a candidate that is kept. -/
def take (w : ℕ) (g : (Fin w → Fin 256) → Option α) : (m n : ℕ) → Rd (Option (Fin n → α))
  | _, 0 => ret (some Fin.elim0)
  | 0, _ + 1 => ret none
  | m + 1, n + 1 => (bytes w).bind fun x => (g x).elim (take w g m (n + 1)) fun a =>
      (take w g m n).bind fun o => ret (o.map (Fin.cons a))
variable {w : ℕ} {g : (Fin w → Fin 256) → Option α}
theorem depth_take (m n : ℕ) : (take w g m n).Depth (w * m) := by
  induction m generalizing n with
  | zero => cases n <;> trivial
  | succ m ih =>
    cases n with
    | zero => trivial
    | succ n =>
      rw [Nat.mul_succ, add_comm (w * m)]
      refine (depth_bytes w).bind fun x => ?_
      cases g x with
      | none => exact ih _
      | some a => exact Depth.bind (n := 0) (ih _) fun _ => trivial
/-- The kept values of candidates are uniform, and a candidate is refused with chance at most 7/15. -/
structure Fair [Finite α] [Nonempty α] (g : (Fin w → Fin 256) → Option α) : Prop where
  even : ∀ G : α → ℝ≥0∞, mean (U _) (fun x => (g x).elim (mean (U α) G) G) ≤ mean (U α) G
  rare : 15 * mean (U _) (fun x => ind (g x = none)) ≤ 7
variable [Finite α] [Nonempty α]
theorem take_even (h : Fair g) (m n : ℕ) (G : (Fin n → α) → ℝ≥0∞) :
    mean (take w g m n).law (fun o => o.elim 0 G) ≤ mean (U (Fin n → α)) G := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp only [take, law, mean_pure, Option.elim]; exact le_mean _ fun v _ => by rw [Subsingleton.elim v Fin.elim0]
    | succ n => simp [take, law]
  | succ m ih =>
    cases n with
    | zero => simp only [take, law, mean_pure, Option.elim]; exact le_mean _ fun v _ => by rw [Subsingleton.elim v Fin.elim0]
    | succ n =>
      have e : mean (U (Fin (n + 1) → α)) G = mean (U α) fun a => mean (U (Fin n → α)) fun v => G (Fin.cons a v) := by
        rw [U_cons, mean_bind]; simp only [mean_map]
      rw [take, law_bind, law_bytes, mean_bind, e]
      refine (mean_mono _ fun x _ => ?_).trans (h.even _)
      cases g x with
      | none => exact (ih _ G).trans e.le
      | some a =>
        simp only [Option.elim, law_bind, law, mean_bind, mean_pure]
        refine le_trans (le_of_eq ?_) (ih n fun v => G (Fin.cons a v))
        exact congrArg _ (funext fun o => by cases o <;> rfl)
theorem take_fails (h : Fair g) (m n : ℕ) : mean (take w g m n).law (fun o => ind (o = none)) ≤ 16 ^ n * 2⁻¹ ^ m := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [take, law]
    | succ n => exact (mean_ind_le_one _ _).trans (by simpa using one_le_pow₀ (by norm_num))
  | succ m ih =>
    cases n with
    | zero => simp [take, law]
    | succ n =>
      rw [take, law_bind, law_bytes, mean_bind]
      set b : ℝ≥0∞ := 16 ^ n * 2⁻¹ ^ m with hb
      calc _ ≤ mean (U (Fin w → Fin 256)) fun x => b + b * (15 * ind (g x = none)) := mean_mono _ fun x _ => by
            cases g x with
            | none =>
              refine (ih _).trans (le_of_eq ?_)
              simp only [ind_true, hb]; ring
            | some a =>
              simp only [Option.elim, law_bind, law, mean_bind, mean_pure]
              refine le_trans (le_of_eq ?_) ((ih n).trans le_self_add)
              exact congrArg _ (funext fun o => by cases o <;> simp)
        _ = b + b * (15 * mean (U (Fin w → Fin 256)) fun x => ind (g x = none)) := by
            rw [mean_add, mean_const, mean_mul, mean_mul]
        _ ≤ b + b * 7 := by gcongr; exact h.rare
        _ = 16 ^ (n + 1) * 2⁻¹ ^ (m + 1) := by
            have : (16 : ℝ≥0∞) * 2⁻¹ = 8 := by
              rw [show (16 : ℝ≥0∞) = 8 * 2 by norm_num, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
            rw [hb, pow_succ, pow_succ, mul_mul_mul_comm, this]; ring
/-- The chance that a sampler runs past the candidates that the solver reads. -/
def eps : ℝ≥0∞ := 2⁻¹ ^ 320
/-- A reader that may fail gives a uniform value, up to `δ`. -/
abbrev Gives (p : Rd (Option α)) (δ : ℝ≥0∞) : Prop := Coupled (fun o a => o = some a) 1 δ p.law (U α)
theorem gives_take (h : Fair g) (n : ℕ) : Gives (take w g (tries n) n) eps := by
  intro F F' h1 hF
  have e : (16 : ℝ≥0∞) ^ n * 2⁻¹ ^ tries n = eps := by
    rw [tries, pow_add, ← mul_assoc, pow_mul, ← mul_pow, eps, show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_pow, one_mul]
  calc _ ≤ mean (take w g (tries n) n).law fun o => o.elim 0 F' + ind (o = none) := mean_mono _ fun o _ => by
        cases o with
        | none => simpa using h1 none
        | some v => exact (hF _ v rfl).trans le_self_add
    _ ≤ _ := by rw [mean_add, one_mul, ← e]; exact add_le_add (take_even h _ _ _) (take_fails h _ _)
/-- Bytes, as a reader that does not fail. -/
def sure (n : ℕ) : Rd (Option (Fin n → Fin 256)) := (bytes n).bind fun v => ret (some v)
theorem gives_sure (n : ℕ) : Gives (sure n) 0 := by
  unfold Gives
  rw [sure, law_bind, law_bytes, ← PMF.map_id (U (Fin n → Fin 256))]
  simp only [PMF.map_id]
  intro F F' _ hF
  simp only [law, mean_bind, mean_pure, one_mul, add_zero]
  exact mean_mono _ fun v _ => hF _ _ rfl
/-- Two readers in turn. -/
def both (p : Rd (Option α)) (p' : Rd (Option β)) : Rd (Option (α × β)) :=
  p.bind fun o => o.elim (ret none) fun a => p'.bind fun o' => ret (o'.map (a, ·))
theorem Gives.both [Finite β] [Nonempty β] {p : Rd (Option α)} {p' : Rd (Option β)} {δ δ' : ℝ≥0∞} (h : Gives p δ)
    (h' : Gives p' δ') : Gives (both p p') (δ + δ') := by
  unfold Gives
  rw [Rd.both, law_bind, U_prod]
  have := Coupled.bind h (Rel₂ := fun (o : Option (α × β)) u => o = some u) (k₂ := 1) (ε₂ := δ')
    (f := fun o => (o.elim (ret none) fun a => p'.bind fun o' => ret (o'.map (a, ·))).law)
    (f' := fun a => (U β).map (a, ·)) fun o a r => by
      subst r
      simp only [Option.elim, law_bind]
      exact Coupled.map (f := fun o' : Option β => o'.map (a, ·)) (h'.mono (fun _ _ r => by rw [r]; rfl) le_rfl le_rfl)
  simpa using this
omit [Finite α] [Nonempty α] in
theorem depth_both {p : Rd (Option α)} {p' : Rd (Option β)} {m n : ℕ} (h : p.Depth m) (h' : p'.Depth n) :
    (both p p').Depth (m + n) := h.bind fun o => by
  cases o with
  | none => trivial
  | some a => exact Depth.bind (n := 0) h' fun _ => trivial
omit [Finite α] [Nonempty α] in
theorem run_both {p : Rd (Option α)} {p' : Rd (Option β)} {f : Flow} {i j : ℕ} {u : α × β} (h : (both p p').run f i = (some u, j)) :
    ∃ k, p.run f i = (some u.1, k) ∧ p'.run f k = (some u.2, j) := by
  rw [both, run_bind] at h
  rcases e : p.run f i with ⟨_ | a, k⟩
  · rw [e] at h; simp [run] at h
  · rw [e] at h
    simp only [Option.elim, run_bind, run] at h
    rcases e' : p'.run f k with ⟨_ | b, k'⟩
    · rw [e'] at h; simp at h
    · rw [e'] at h
      simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k, rfl, e'⟩
theorem run_sure {n : ℕ} {f : Flow} {i j : ℕ} {v : Fin n → Fin 256} (h : (sure n).run f i = (some v, j)) :
    v = win n f i ∧ j = i + n := by
  rw [sure, run_bind, run_bytes] at h
  exact ⟨(Option.some.inj (congrArg Prod.fst h)).symm, (congrArg Prod.snd h).symm⟩
theorem depth_sure (n : ℕ) : (sure n).Depth n := Depth.bind (n := 0) (depth_bytes n) fun _ => trivial
/-- A reader couples a string with a uniform start and a uniform value along each relation that its runs meet. -/
theorem Gives.near {p : Rd (Option α)} {δ : ℝ≥0∞} {L : ℕ} (h : Gives p δ) (d : p.Depth L) {R : Flow → α → Prop}
    (hR : ∀ f a j, p.run f 0 = (some a, j) → R f a) : Near (fun (x : Fin L → Fin 256) a => R (ext x) a) δ := by
  unfold Gives at h
  rw [← law_eq d, ← PMF.map_id (U α)] at h
  exact (Coupled.of_map h).mono (fun x a r => hR _ a _ (Prod.ext r rfl)) le_rfl le_rfl
end Rd

/-! ## The reader and the places of a rule -/
namespace Rule
variable {R : Rule} {f : Flow} {i : ℕ}
theorem place_succ (n : ℕ) : R.place f i (n + 1) = R.place f (i + R.width * (R.refused f i + 1)) n := rfl
theorem finds_of_keeps (h : R.keeps f i) : R.Finds f i := ⟨0, h⟩
theorem refused_of_keeps (h : R.keeps f i) : R.refused f i = 0 := by
  rw [refused, dif_pos (finds_of_keeps h)]; exact (Nat.find_eq_zero _).2 h
theorem finds_of_next (h : R.Finds f (i + R.width)) : R.Finds f i :=
  h.elim fun t ht => ⟨t + 1, by rwa [Nat.mul_succ, add_comm (R.width * t), ← add_assoc]⟩
theorem refused_of_next (c : ¬ R.keeps f i) (h : R.Finds f (i + R.width)) : R.refused f i = R.refused f (i + R.width) + 1 := by
  rw [refused, refused, dif_pos h, dif_pos (finds_of_next h)]
  refine (Nat.find_eq_iff _).2 ⟨by simpa only [Nat.mul_succ, add_comm (R.width * _), ← add_assoc] using Nat.find_spec h, fun t ht => ?_⟩
  cases t with
  | zero => exact c
  | succ t => simpa only [Nat.mul_succ, add_comm (R.width * _), ← add_assoc] using Nat.find_min h (Nat.lt_of_succ_lt_succ ht)
/-- A run of the reader that keeps its values finds them at the places of the rule. -/
theorem run_take {α : Type} {g : (Fin R.width → Fin 256) → Option α} (hg : ∀ f i, R.keeps f i ↔ (g (Rd.win _ f i)).isSome)
    (m n : ℕ) {v : Fin n → α} {j : ℕ} (h : (Rd.take _ g m n).run f i = (some v, j)) :
    (∀ k < n, R.Finds f (R.place f i k)) ∧ j = R.place f i n ∧ j ≤ i + R.width * m ∧
      ∀ k : Fin n, g (Rd.win _ f (R.spot f i k)) = some (v k) := by
  induction m generalizing n i j with
  | zero =>
    cases n with
    | zero => obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact ⟨fun _ c => absurd c (by omega), rfl, by omega, fun k => k.elim0⟩
    | succ n => simp [Rd.take, Rd.run] at h
  | succ m ih =>
    cases n with
    | zero => obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact ⟨fun _ c => absurd c (by omega), rfl, by omega, fun k => k.elim0⟩
    | succ n =>
      rw [Rd.take, Rd.run_bind, Rd.run_bytes] at h
      rcases e : g (Rd.win _ f i) with _ | a
      · have c : ¬ R.keeps f i := by rw [hg, e]; simp
        simp only [e, Option.elim] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih _ h
        have r := refused_of_next c (h1 0 (Nat.succ_pos n))
        have p : ∀ k, R.place f i (k + 1) = R.place f (i + R.width) (k + 1) := fun k => by
          rw [place_succ, place_succ, r]; congr 1; ring
        refine ⟨fun k hk => ?_, by rw [p, h2], by rw [Nat.mul_succ]; omega, fun k => ?_⟩
        · cases k with
          | zero => exact finds_of_next (h1 0 hk)
          | succ k => rw [p]; exact h1 _ hk
        · have : R.spot f i k = R.spot f (i + R.width) k := by
            rcases k with ⟨_ | k, hk⟩
            · show i + R.width * R.refused f i = i + R.width + R.width * R.refused f (i + R.width)
              rw [r]; ring
            · simp only [spot, p]
          rw [this]; exact h4 k
      · have c : R.keeps f i := by rw [hg, e]; simp
        simp only [e, Option.elim, Rd.run_bind, Rd.run] at h
        rcases e' : (Rd.take _ g m n).run f (i + R.width) with ⟨_ | v', j'⟩
        · rw [e'] at h; simp at h
        rw [e'] at h
        simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3, h4⟩ := ih _ e'
        have p : ∀ k, R.place f i (k + 1) = R.place f (i + R.width) k := fun k => by
          rw [place_succ, refused_of_keeps c, zero_add, mul_one]
        refine ⟨fun k hk => ?_, by rw [p, h2], by rw [Nat.mul_succ]; omega, fun k => ?_⟩
        · cases k with
          | zero => exact finds_of_keeps c
          | succ k => rw [p]; exact h1 _ (by omega)
        · refine Fin.cases ?_ (fun k => ?_) k
          · show g (Rd.win _ f (i + R.width * R.refused f i)) = some a
            rw [refused_of_keeps c, mul_zero, add_zero, e]
          · simp only [spot, Fin.val_succ, p, Fin.cons_succ]; exact h4 k
end Rule

/-! ## Fair candidates -/
/-- Candidates that name a uniform value of `V`, kept when that value is in the image of `α`, at least 8/15 of `V`. -/
theorem fair_of {α V : Type} [Finite α] [Nonempty α] [Finite V] [Nonempty V] {w : ℕ} {g : (Fin w → Fin 256) → Option α}
    {t : (Fin w → Fin 256) → V} (ht : Push t) {ι : α → V} (hι : Injective ι) (hg : ∀ x a, g x = some a ↔ t x = ι a)
    (card : 8 * Nat.card V ≤ 15 * Nat.card α) : Rd.Fair g := by
  letI := Fintype.ofFinite α; letI := Fintype.ofFinite V
  let g' : V → Option α := partialInv ι
  have e : ∀ x, g x = g' (t x) := fun x => Option.ext fun a => by
    rw [hg]; exact ⟨fun c => c ▸ partialInv_left hι a, fun c => ((partialInv_of_injective hι) a _).1 c |>.symm⟩
  have key : ∀ (c : ℝ≥0∞) (G : α → ℝ≥0∞), mean (U _) (fun x => (g x).elim c G) =
      (∑ a, G a + (Fintype.card V - Fintype.card α : ℕ) * c) / Fintype.card V := fun c G => by
    have : mean (U _) (fun x => (g x).elim c G) = mean (U V) fun v => (g' v).elim c G := by
      rw [← ht, mean_map]; simp only [e]
    rw [this, ← unif_eq_U, mean_unif, ← sum_add_sum_compl (univ.map ⟨ι, hι⟩), sum_map]
    congr 2
    · exact sum_congr rfl fun a _ => by simp only [Embedding.coeFn_mk, g', partialInv_left hι, Option.elim]
    · rw [sum_congr rfl (g := fun _ => c), sum_const, card_compl, card_map, card_univ, nsmul_eq_mul]
      intro v hv
      have : g' v = none := by
        simp only [g', partialInv]
        exact dif_neg fun ⟨a, ha⟩ => (mem_compl.1 hv) (mem_map.2 ⟨a, mem_univ a, ha⟩)
      rw [this]; rfl
  have le : Fintype.card α ≤ Fintype.card V := Fintype.card_le_of_injective ι hι
  have hV0 : (Fintype.card V : ℝ≥0∞) ≠ 0 := by simp
  have hα0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  refine ⟨fun G => ?_, ?_⟩
  · rw [key]
    have s : ∑ a, G a = Fintype.card α * mean (U α) G := by
      rw [← unif_eq_U, mean_unif, ENNReal.mul_div_cancel hα0 (by simp)]
    rw [s, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]
    exact ENNReal.div_le_of_le_mul' le_rfl
  · have : (fun x => ind (g x = none)) = fun x => (g x).elim 1 fun _ => 0 := funext fun x => by cases g x <;> simp
    rw [this, key, sum_const_zero, zero_add, mul_one, ← mul_div_assoc]
    refine ENNReal.div_le_of_le_mul ?_
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at card
    exact_mod_cast (by omega : 15 * (Fintype.card V - Fintype.card α) ≤ 7 * Fintype.card V)
end Nunatak.Engine.Labels
