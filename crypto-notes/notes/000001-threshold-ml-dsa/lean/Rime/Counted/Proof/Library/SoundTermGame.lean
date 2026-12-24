import Common.Hops.Proof.LawVal
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Counted.Proof.Library.SoundTerm
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val Quantum Function
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β σ Z : Type} {R : Q → Type} {V : Z → Type} {ρ n b : ℕ} {ε : ℝ≥0∞} {e : ℝ}

theorem avg_congr (p : PMF β) {f g : β → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = g a) : avg p f = avg p g :=
  le_antisymm (avg_mono p fun a ha => (h a ha).le) (avg_mono p fun a ha => (h a ha).ge)
theorem Close.inv [∀ x, Data (R x)] {p p' : Prog Q R α} (h : Close ρ ε p p') (g : (x : Q) → σ → PMF (R x × σ))
    (Inv : σ → Prop) (hI : ∀ x s, Inv s → ∀ r ∈ (g x s).support, Inv r.2 ∧ (code r.1).size ≤ ρ) {s : σ} (hs : Inv s)
    {φ : α × σ → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) : avg (lawWith g p s) φ ≤ avg (lawWith g p' s) φ + ε := by
  let g' (x : Q) (t : {s // Inv s}) : PMF (R x × {s // Inv s}) :=
    (g x t.1).map fun r => (r.1, if h : Inv r.2 then ⟨r.2, h⟩ else t)
  have key (p : Prog Q R α) : ∀ t, avg (lawWith g' p t) (fun r => φ (r.1, r.2.1)) = avg (lawWith g p t.1) φ := by
    induction p with
    | ret a => intro t; simp only [lawWith, avg_pure]
    | draw l k ih => intro t; simp only [lawWith, avg_bind', ih]
    | ask x k ih =>
      intro t
      simp only [lawWith, avg_bind', ih, g', avg_map]
      exact avg_congr _ fun r hr => by rw [dif_pos (hI x _ t.2 r hr).1]
  rw [← key p ⟨s, hs⟩, ← key p' ⟨s, hs⟩]
  refine h _ g' _ (fun x t r hr => ?_) _ fun _ => hφ _
  obtain ⟨r₀, h₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact (hI x _ t.2 r₀ h₀).2
theorem chance_near [∀ x, Data (R x)] (ν : (z : Z) → PMF (V z)) (first : Prog Z V (I × σ))
    (host : (x : Q) → σ → Prog Z V (R x × σ)) (last : α → σ → Prog Z V Bool) {A A' : I → Prog Q R α} (good : I → Prop)
    (Inv : σ × Tab V → Prop) (h : ∀ i, good i → Close ρ ε (A i) (A' i))
    (h₀ : ∀ y ∈ (lazyT ν first fun _ => none).support, good y.1.1 ∧ Inv (y.1.2, y.2))
    (hI : ∀ x s T, Inv (s, T) → ∀ r ∈ (lazyT ν (host x s) T).support, Inv (r.1.2, r.2) ∧ (code r.1.1).size ≤ ρ)
    (he : ε ≤ .ofReal e) (h0 : 0 ≤ e) :
    (Game.on ν first host last).chance A ≤ (Game.on ν first host last).chance A' + e := by
  rw [chance_on, chance_on]
  refine toReal_near (PMF.coe_le_one _ _) ?_ he h0
  simp only [play, lazy_bind first, bind_true, lazy_run]
  rw [← avg_add]
  refine avg_mono _ fun y hy => (h _ (h₀ y hy).1).inv _ Inv ?_ (h₀ y hy).2 fun _ => PMF.coe_le_one _ _
  rintro x ⟨s, T⟩ hs r hr
  obtain ⟨r₀, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact hI x s T hs r₀ h₁

variable {ν : (z : Z) → PMF (V z)}
def Drawn (ν : (z : Z) → PMF (V z)) (T : Tab V) : Prop := ∀ z v, T z = some v → v ∈ (ν z).support

theorem size_fun [Data β] {f : Fin n → β} (h : ∀ i, (code (f i)).size ≤ b) : (code f).size ≤ n * (b + 1) + 1 := by
  have key : ∀ l : List β, (∀ x ∈ l, (code x).size ≤ b) → (code l).size ≤ l.length * (b + 1) + 1 := fun l => by
    induction l with
    | nil => intro _; exact Nat.le_add_left _ _
    | cons x l ih =>
      intro hl
      have h1 := hl x (by simp); have h2 := ih fun y hy => hl y (by simp [hy])
      change (code x).size + (code l).size + 1 ≤ _
      rw [List.length_cons, Nat.succ_mul]; omega
  have := key (List.ofFn f) (by simpa using h)
  rwa [List.length_ofFn] at this
theorem size_fq (x : Fq) : (code x).size ≤ 24 := Nat.succ_le_succ (Nat.size_le.2 ((ZMod.val_lt x).trans (by decide)))
theorem size_vec (v : Vec n Fq) : (code v).size ≤ n * 256 * 25 + 1 := size_fun fun i => size_fq (v i)
theorem size_mat (A : Mat) : (code A).size ≤ 192073 :=
  size_fun (b := 32011) fun i => size_fun (b := 6401) fun j => size_fun (b := 24) fun k => size_fq (A i j k)
theorem size_matVec (x : Mat × Vec 6 Fq) : (code x).size ≤ 2 ^ 18 := by
  have := size_mat x.1; have := size_vec x.2
  change (code x.1).size + (code x.2).size + 1 ≤ _
  omega

end Cost
