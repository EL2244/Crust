import Gyre.Async.Proof.Count.Reads
import Gyre.Async.Proof.Signing.Run
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Count
open scoped ENNReal

variable {X Y : Type} [Fintype Y] [Nonempty Y]

abbrev uY (Y : Type) [Fintype Y] [Nonempty Y] : PMF Y := PMF.uniformOfFintype Y

def anew (ρ : X → Y) : List X → PMF (X → Y)
  | [] => pure ρ
  | x :: S => do let τ ← anew ρ S; let a ← uY Y; pure (update τ x a)

theorem mean_over_cons (ρ : X → Y) (x : X) (S : List X) (g : (X → Y) → ℝ≥0∞) :
    mean (anew ρ (x :: S)) g = mean (anew ρ S) fun τ => mean (uY Y) fun a => g (update τ x a) := by
  simp [anew]

theorem over_support {ρ τ : X → Y} {L : List X} (h : τ ∈ (anew ρ L).support) {y : X} (hy : y ∉ L) : τ y = ρ y := by
  induction L generalizing τ with
  | nil =>
    have : τ = ρ := by simpa [anew, pure] using h
    rw [this]
  | cons x S ih =>
    simp only [anew, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨τ', h1, a, -, rfl⟩ := h
    rw [update_of_ne (fun e => hy (by rw [e]; exact List.mem_cons_self)), ih h1 fun e => hy (List.mem_cons_of_mem _ e)]

theorem mean_over_again (ρ : X → Y) {y : X} {L : List X} (hy : y ∈ L) (g : (X → Y) → ℝ≥0∞) :
    mean (anew ρ L) g = mean (anew ρ L) fun τ => mean (uY Y) fun a => g (update τ y a) := by
  induction L generalizing g with
  | nil => cases hy
  | cons x S ih =>
    rw [mean_over_cons, mean_over_cons]
    by_cases e : y = x
    · subst e
      simp only [update_idem, mean_const]
    · rw [ih ((List.mem_cons.1 hy).resolve_left e)]
      refine mean_congr _ fun τ _ => ?_
      rw [mean_comm]
      simp only [update_comm e]

theorem mean_over_filter (ρ : X → Y) (y : X) (L : List X) (g : (X → Y) → ℝ≥0∞) :
    mean (anew ρ L) (fun τ => mean (uY Y) fun a => g (update τ y a)) =
      mean (uY Y) fun a => mean (anew (update ρ y a) (L.filter (· ≠ y))) g := by
  induction L generalizing g with
  | nil => simp [anew]
  | cons x S ih =>
    rw [mean_over_cons]
    by_cases e : x = y
    · subst e
      simp only [update_idem, mean_const]
      rw [ih, List.filter_cons_of_neg (by simp)]
    · rw [List.filter_cons_of_pos (by simpa using e)]
      simp only [mean_over_cons]
      rw [← ih fun τ => mean (uY Y) fun a => g (update τ x a)]
      refine mean_congr _ fun τ _ => ?_
      rw [mean_comm]
      simp only [update_comm e]

theorem mean_over_twice (ρ : X → Y) {S L : List X} (h : L ⊆ S) (g : (X → Y) → ℝ≥0∞) :
    mean (anew ρ S) g = mean (anew ρ S) fun τ => mean (anew τ L) g := by
  induction L generalizing g with
  | nil => simp [anew]
  | cons x L ih =>
    simp only [mean_over_cons]
    rw [← ih (fun z hz => h (List.mem_cons_of_mem _ hz)), ← mean_over_again ρ (h List.mem_cons_self)]

variable {Q σ α : Type} {R : Q → Type}

structure Reader (X Y Q : Type) (R : Q → Type) (σ : Type) where
  h : (X → Y) → (x : Q) → σ → R x × σ
  reads : (X → Y) → Q → σ → List X
  call : X → Prop
  pre : X → List X
  bad : (X → Y) → X → Set Y
  Ok : (X → Prop) → σ → Prop
  E : (X → Y) → σ → Prop

namespace Reader
variable (D : Reader X Y Q R σ)

def Off (τ τ' : X → Y) : Prop := ∀ y, ¬ D.call y → τ' y = τ y

structure Good (w : ℕ) (ε : ℝ≥0∞) : Prop where
  loc : ∀ U τ τ' x s, D.Ok U s → D.Off τ τ' → (∀ y ∈ D.reads τ x s, τ' y = τ y) → D.h τ' x s = D.h τ x s
  ord : ∀ U τ τ' x s j, D.Ok U s → D.Off τ τ' → (∀ y ∈ (D.reads τ x s).take j, τ' y = τ y) →
    (D.reads τ' x s).take (j + 1) = (D.reads τ x s).take (j + 1)
  len : ∀ U τ x s, D.Ok U s → (D.reads τ x s).length ≤ w
  isCall : ∀ τ x s, ∀ y ∈ D.reads τ x s, D.call y
  before : ∀ U τ x s j y, D.Ok U s → (D.reads τ x s)[j]? = some y → ∀ z ∈ D.pre y, z ∈ (D.reads τ x s).take j
  badLoc : ∀ τ τ' y, D.Off τ τ' → (∀ z ∈ D.pre y, τ' z = τ z) → D.bad τ' y = D.bad τ y
  share : ∀ τ (y : X), (uY Y).toOuterMeasure (D.bad τ y) ≤ ε
  mono : ∀ (U U' : X → Prop) s, D.Ok U s → (∀ y, U y → U' y) → D.Ok U' s
  keep : ∀ U τ x s, D.Ok U s → (∀ y ∈ D.reads τ x s, U y) → D.Ok U (D.h τ x s).2
  last : ∀ U τ s, D.Ok U s → (∀ y, U y → τ y ∉ D.bad τ y) → ¬ D.E τ s

def val (τ : X → Y) (p : Coin.Prog Q R α) (s : σ) (n : ℕ) : ℝ≥0∞ := ind (D.E τ (stage (D.h τ) p s n).st)

def Along (S : List X) (τ : X → Y) : Coin.Prog Q R α → σ → Prop
  | .ask x k, s => D.reads τ x s ⊆ S ∧ Along S τ (k (D.h τ x s).1) (D.h τ x s).2
  | _, _ => True

def Holds (S : List X) (p : Coin.Prog Q R α) (s : σ) (L : List X) (ρ : X → Y) : Prop :=
  ∀ τ, (∀ y ∉ L, τ y = ρ y) → D.Along S τ p s

def Seen (S L : List X) (y : X) : Prop := y ∈ S ∧ D.call y ∧ y ∉ L

def Clean (S L : List X) (ρ : X → Y) : Prop :=
  (∀ y ∈ L, D.call y) ∧ ∀ y, D.Seen S L y → (∀ z ∈ D.pre y, z ∉ L) ∧ ρ y ∉ D.bad ρ y

variable {D} {w : ℕ} {ε : ℝ≥0∞} {S : List X}

theorem off_over {L : List X} {ρ τ : X → Y} (hc : D.Clean S L ρ) (h : τ ∈ (anew ρ L).support) : D.Off ρ τ :=
  fun y hy => over_support h fun e => hy (hc.1 y e)

theorem one_call (hD : D.Good w ε) (x : Q) (s : σ) (V : (X → Y) → ℝ≥0∞) (hV : ∀ τ, V τ ≤ 1) (B : ℝ≥0∞)
    (J : List X → (X → Y) → Prop) (hJ : ∀ L ρ y a, y ∈ L → J L ρ → J (L.filter (· ≠ y)) (update ρ y a))
    (hB : ∀ L ρ, J L ρ → D.Clean S L ρ → D.Ok (D.Seen S L) s → (∀ y ∈ D.reads ρ x s, y ∉ L) → mean (anew ρ L) V ≤ B) (d : ℕ) :
    ∀ j L ρ, w ≤ j + d → J L ρ → D.Clean S L ρ → D.Ok (D.Seen S L) s → (∀ y ∈ (D.reads ρ x s).take j, y ∉ L) →
      mean (anew ρ L) V ≤ d * ε + B := by
  induction d with
  | zero =>
    intro j L ρ hj hl hc ho hr
    rw [List.take_of_length_le (i := j) ((hD.len _ ρ x s ho).trans hj)] at hr
    simpa using hB L ρ hl hc ho hr
  | succ d ih =>
    intro j L ρ hj hl hc ho hr
    have hstep : d * ε + B ≤ (d + 1 : ℕ) * ε + B := by
      gcongr
      exact_mod_cast Nat.le_succ d
    cases hy : (D.reads ρ x s)[j]? with
    | none =>
      refine (ih (j + 1) L ρ (by omega) hl hc ho ?_).trans hstep
      rwa [List.take_add_one, hy, Option.toList_none, List.append_nil]
    | some y =>
      by_cases hL : y ∈ L
      swap
      · refine (ih (j + 1) L ρ (by omega) hl hc ho ?_).trans hstep
        rw [List.take_add_one, hy]
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact hr z hz
        · obtain rfl : z = y := by simpa using hz
          exact hL
      have hpre : ∀ z ∈ D.pre y, z ∉ L := fun z hz => hr z (hD.before _ ρ x s j y ho hy z hz)
      have hoff : ∀ a, D.Off ρ (update ρ y a) := fun a z hz => update_of_ne (fun e => hz (by rw [e]; exact hc.1 y hL)) _ _
      have hne : ∀ a z, z ∉ L → update ρ y a z = ρ z := fun a z hz => update_of_ne (fun e => hz (by rw [e]; exact hL)) _ _
      rw [mean_over_again ρ hL, mean_over_filter]
      have key : ∀ a, mean (anew (update ρ y a) (L.filter (· ≠ y))) V ≤ ind (a ∈ D.bad ρ y) + (d * ε + B) := by
        intro a
        by_cases ha : a ∈ D.bad ρ y
        · refine (mean_le _ fun τ _ => hV τ).trans ?_
          simp [ind, ha]
        refine le_trans (ih (j + 1) _ _ (by omega) (hJ L ρ y a hL hl) ⟨fun z hz => hc.1 z (List.mem_filter.1 hz).1, fun z hz => ?_⟩
          (hD.mono _ _ s ho fun z hz => ⟨hz.1, hz.2.1, fun e => hz.2.2 (List.mem_filter.1 e).1⟩) ?_) le_add_self
        · by_cases e : z = y
          · subst e
            refine ⟨fun u hu e => hpre u hu (List.mem_filter.1 e).1, ?_⟩
            rw [hD.badLoc ρ _ z (hoff a) fun u hu => hne a u (hpre u hu), update_self]
            exact ha
          · have hz' : z ∉ L := fun m => hz.2.2 (List.mem_filter.2 ⟨m, by simpa using e⟩)
            obtain ⟨h1, h2⟩ := hc.2 z ⟨hz.1, hz.2.1, hz'⟩
            refine ⟨fun u hu e => h1 u hu (List.mem_filter.1 e).1, ?_⟩
            rw [hD.badLoc ρ _ z (hoff a) fun u hu => hne a u (h1 u hu), hne a z hz']
            exact h2
        · rw [hD.ord _ ρ _ x s j ho (hoff a) fun z hz => hne a z (hr z hz), List.take_add_one, hy]
          intro z hz e
          rcases List.mem_append.1 hz with hz | hz
          · exact hr z hz (List.mem_filter.1 e).1
          · obtain rfl : z = y := by simpa using hz
            simpa using (List.mem_filter.1 e).2
      refine (mean_mono _ fun a _ => key a).trans ?_
      rw [mean_add, mean_const, mean_ind_mem, Nat.cast_succ, add_mul, one_mul, add_comm (d * ε) ε, add_assoc]
      exact add_le_add_left (hD.share ρ y) _

theorem stage_ret (h : (x : Q) → σ → R x × σ) (a : α) (s : σ) (n : ℕ) : stage h (.ret a) s n = ⟨.ret a, s⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stage, Function.iterate_succ_apply']; rw [stage] at ih; rw [ih]; rfl

theorem stage_ask (h : (x : Q) → σ → R x × σ) (x : Q) (k : R x → Coin.Prog Q R α) (s : σ) (n : ℕ) :
    stage h (.ask x k) s (n + 1) = stage h (k (h x s).1) (h x s).2 n := by
  simp only [stage, Function.iterate_succ_apply]
  rfl

theorem run_le (hD : D.Good w ε) (p : Coin.Prog Q R α) (hp : Plain p) : ∀ (s : σ) (N n : ℕ) (L : List X) (ρ : X → Y),
    p.Calls (fun _ => true) N → D.Holds S p s L ρ → D.Clean S L ρ → D.Ok (D.Seen S L) s →
    mean (anew ρ L) (fun τ => D.val τ p s n) ≤ N * (w * ε) := by
  induction p with
  | ret a =>
    intro s N n L ρ _ _ hc ho
    refine le_trans (mean_le _ fun τ hτ => ?_) zero_le
    have hn : ¬ D.E τ s := hD.last _ τ s ho fun y hy => by
      obtain ⟨h1, h2⟩ := hc.2 y hy
      rw [hD.badLoc ρ τ y (off_over hc hτ) fun z hz => over_support hτ (h1 z hz), over_support hτ hy.2.2]
      exact h2
    simp [val, stage_ret, ind, hn]
  | coin m k ih => exact absurd hp id
  | ask x k ih =>
    intro s N n L ρ hn hS hc ho
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨N, rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by simp at h1; omega⟩
    cases n with
    | zero =>
      refine le_trans (mean_le _ fun τ hτ => ?_) zero_le
      have hn : ¬ D.E τ s := hD.last _ τ s ho fun y hy => by
        obtain ⟨h1, h2⟩ := hc.2 y hy
        rw [hD.badLoc ρ τ y (off_over hc hτ) fun z hz => over_support hτ (h1 z hz), over_support hτ hy.2.2]
        exact h2
      simp [val, stage, ind, hn]
    | succ n =>
    have h := one_call hD x s (fun τ => D.val τ (.ask x k) s (n + 1)) (fun τ => ind_le_one _) (N * (w * ε))
      (D.Holds S (.ask x k) s) (fun L ρ y a hy hl τ hτ => hl τ fun z hz => by
        have e : z ≠ y := fun e => hz (e ▸ hy)
        rw [hτ z fun m => hz (List.mem_filter.1 m).1, update_of_ne e])
      (fun L ρ hS hc ho hr => ?_) w 0 L ρ (by omega) hS hc ho (by simp)
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm (N * (w * ε))]
      exact h
    · refine le_trans (le_of_eq (mean_congr _ fun τ hτ => ?_)) (ih (D.h ρ x s).1 (hp _) (D.h ρ x s).2 N n L ρ
        (by simpa using h2 _) (fun τ hτ => ?_) hc
        (hD.keep _ ρ x s ho fun y hy => ⟨(hS ρ fun _ _ => rfl).1 hy, hD.isCall ρ x s y hy, hr y hy⟩))
      · simp only [val, stage_ask]
        rw [hD.loc _ ρ τ x s ho (off_over hc hτ) fun y hy => over_support hτ (hr y hy)]
      · rw [← hD.loc _ ρ τ x s ho (fun y hy => hτ y fun e => hy (hc.1 y e)) fun y hy => hτ y (hr y hy)]
        exact (hS τ hτ).2

theorem core_le (hD : D.Good w ε) (p : Coin.Prog Q R α) (hp : Plain p) (s : σ) (N n : ℕ)
    (hN : p.Calls (fun _ => true) N) (ho : D.Ok (fun _ => False) s) (ρ : X → Y) (hS : D.Holds S p s S ρ) :
    mean (anew ρ S) (fun τ => D.val τ p s n) ≤ N * (w * ε) := by
  rw [mean_over_twice _ (L := S.filter fun y => decide (D.call y)) (fun y hy => (List.mem_filter.1 hy).1)]
  refine mean_le _ fun ρ' hρ => run_le hD p hp s N n _ ρ' hN (fun τ hτ => hS τ fun y hy => by
    rw [hτ y fun m => hy (List.mem_filter.1 m).1, over_support hρ hy]) ⟨fun y hy => by simpa using (List.mem_filter.1 hy).2,
    fun y hy => absurd (List.mem_filter.2 ⟨hy.1, by simpa using hy.2.1⟩) hy.2.2⟩ (hD.mono _ _ s ho fun _ h => h.elim)

end Reader
end Gyre.Async.Base.Luck
