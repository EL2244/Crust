import Rime.Mldsa87.Proof.Adaptive.GuessSpec
import Rime.Mldsa87.Statement.Claims
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

section
variable {Q Q' Z β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_drawless : ∀ p : Prog Z V β, Drawless p → ∃ b, fixed g p = PMF.pure b
  | .ret a, _ => ⟨a, rfl⟩
  | .draw _ _, h => h.elim
  | .ask z k, h => fixed_drawless (k (g z)) (h _)
theorem fixed_each {n : ℕ} (f : Fin n → Prog Z V β) (v : Fin n → β) (h : ∀ i, fixed g (f i) = PMF.pure (v i)) :
    fixed g (each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    show fixed g (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → β)) = _
    rw [fixed_bind, h 0, PMF.pure_bind, fixed_bind, ih _ _ fun i => h i.succ, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem avg_sample (p : PMF σ) (f : σ → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (sample p >>= f)) F = avg p fun a => avg (fixed g (f a)) F := avg_bind ..
theorem avg_fixed_bind (p : Prog Z V σ) (f : σ → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [fixed_bind]; exact avg_bind ..
theorem avg_then (p : Prog Z V σ) (a : σ) (h : fixed g p = PMF.pure a) (f : σ → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g (f a)) F := by rw [fixed_bind, h, PMF.pure_bind]
theorem each_via (h : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (p : Fin n → Prog Q R β) :
    (each n p).via h = each n fun i => (p i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Hop.via_bind ..).trans (congrArg _ (funext fun _ => (Hop.via_bind ..).trans (congrArg (· >>= _) (ih _))))
theorem each_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (t : σ) {n : ℕ} (f : Fin n → Prog Q R β) (q : Fin n → Prog Q' R' β)
    (e : ∀ i, (f i).serve h t = (fun b => (b, t)) <$> q i) : (each n f).serve h t = (fun b => (b, t)) <$> each n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → β)).serve h t =
      _ <$> (q 0 >>= fun a => each n (fun i => q i.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → β))
    rw [serve_bind, e 0, map_bind', bind_map']
    refine congrArg _ (funext fun a => ?_)
    rw [serve_bind, ih _ _ fun i => e i.succ, map_bind', bind_map']
    rfl
end

section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]
def merge (C : Finset ι) (a b : ι → K) : ι → K := fun j => if j ∈ C then b j else a j
theorem avg_unif {α : Type} [Fintype α] [Nonempty α] (G : α → ℝ≥0∞) :
    avg (unif α) G = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a, G a := by
  unfold avg
  rw [tsum_fintype, mul_sum]
  exact sum_congr rfl fun a _ => by rw [PMF.uniformOfFintype_apply]
theorem avg_merge (C : Finset ι) (G : (ι → K) → ℝ≥0∞) :
    avg (unif (ι → K)) G = avg (unif (ι → K)) fun a => avg (unif (ι → K)) fun b => G (merge C a b) := by
  have inv : Involutive fun p : (ι → K) × (ι → K) => (merge C p.1 p.2, merge C p.2 p.1) := fun p =>
    Prod.ext (funext fun j => by by_cases h : j ∈ C <;> simp [merge, h]) (funext fun j => by by_cases h : j ∈ C <;> simp [merge, h])
  have e : ∑ a, ∑ b, G (merge C a b) = (Fintype.card (ι → K) : ℝ≥0∞) * ∑ a, G a := by
    rw [← Fintype.sum_prod_type' fun a b => G (merge C a b)]
    refine (Equiv.sum_comp inv.toPerm fun p => G p.1).trans ?_
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun a _ => by simp
  simp only [avg_unif]
  rw [← mul_sum, e, ← mul_assoc ((Fintype.card (ι → K) : ℝ≥0∞)⁻¹) (Fintype.card (ι → K) : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
end

variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)
theorem host_value (hdraw : ∀ z, Drawless (Φ.text z)) (g : (z : Φ.Z) → Φ.V z) :
    ∃ v : Key → Option Key, ∀ k, fixed g ((H (T := signer ρ W) (.identity k)).run.via Φ.text) = PMF.pure (v k) := by
  have one (k : Key) : ∃ o, fixed g ((H (T := signer ρ W) (.identity k)).run.via Φ.text) = PMF.pure o := by
    obtain ⟨b, e⟩ := fixed_drawless g _ (hdraw (.h (.identity k)))
    refine ⟨some b, ?_⟩
    show fixed g (Φ.text (.h (.identity k)) >>= fun a => pure (some a)) = _
    rw [fixed_bind, e, PMF.pure_bind]; rfl
  choose v hv using one
  exact ⟨v, hv⟩
abbrev keysOf (xi : Fin ρ.n → Option Key) : Keys ρ W := fun j => (xi j).map fun y => (W.identity.gen y).1
abbrev blank (seed : Fin ρ.n → Key) (vk : Keys ρ W) : Model.State ρ W := ⟨seed, vk, none, [], [], fun _ => Store.init, []⟩
variable {Φ} {g : (z : Φ.Z) → Φ.V z} {v : Key → Option Key}
  (hv : ∀ k, fixed g ((H (T := signer ρ W) (.identity k)).run.via Φ.text) = PMF.pure (v k))
include hv
theorem avg_opening (F : Keys ρ W × State ρ W → ℝ≥0∞) : avg (fixed g (opening.via Φ.text)) F =
    avg (unif (Fin ρ.n → Key)) fun s => F (keysOf fun j => v (s j), blank s (keysOf fun j => v (s j)), ⟨∅, fun _ => []⟩) := by
  unfold opening
  rw [Hop.via_bind]
  refine (avg_sample g _ _ F).trans (congrArg _ (funext fun s => ?_))
  rw [Hop.via_bind, each_via, avg_then g _ _ (fixed_each g _ _ fun j => hv (s j))]
  exact avg_pure ..
theorem avg_static (F : Keys ρ W × Model.State ρ W → ℝ≥0∞) : avg (fixed g (setup.via Φ.text)) F =
    avg (unif (Fin ρ.n → Key)) fun s =>
      F (keysOf fun j => if j ∉ W.C then v (s j) else none, blank s (keysOf fun j => if j ∉ W.C then v (s j) else none)) := by
  unfold setup
  rw [Hop.via_bind]
  refine (avg_sample g _ _ F).trans (congrArg _ (funext fun s => ?_))
  rw [Hop.via_bind, each_via, avg_then g _ _ (fixed_each g _ (fun j => if j ∉ W.C then v (s j) else none) fun j => by
    split
    · exact hv (s j)
    · rfl)]
  exact avg_pure ..
variable {tr}
theorem avg_start (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (vk : Keys ρ W) (t : Model.State ρ W)
    (F : (Keys ρ W × Kept ρ W) × Model.State ρ W → ℝ≥0∞) : avg (fixed g ((start tr vk).serve (Model.host x Φ) t)) F =
    avg (unif (Fin ρ.n → Key)) fun s =>
      let vk' : Keys ρ W := fun j => if j ∈ W.C then (if j ∈ W.C then v (s j) else none).map fun y => (W.identity.gen y).1 else vk j
      F ((vk', ⟨s, vk', none, [], [], fun _ => Store.init, ∅, fun _ => []⟩), t) := by
  unfold start
  rw [serve_bind]
  refine (avg_sample g (unif (Fin ρ.n → Key)) _ F).trans (congrArg _ (funext fun s => ?_))
  have e := each_serve (Model.host x Φ) t
    (fun j => if j ∈ W.C then here tr (H (T := signer ρ W) (.identity (s j))).run else pure none)
    (fun j => if j ∈ W.C then (H (T := signer ρ W) (.identity (s j))).run.via Φ.text else pure none) fun j => by
      split
      · exact serve_here x htr ..
      · rfl
  refine (congrArg (fun p => avg (fixed g p) F) ((serve_bind ..).trans ((congrArg (· >>= _) e).trans (map_bind' ..)))).trans ?_
  rw [avg_then g _ _ (fixed_each g _ (fun j => if j ∈ W.C then v (s j) else none) fun j => by
    split
    · exact hv (s j)
    · rfl)]
  exact avg_pure ..
omit hv
variable (Φ tr)
theorem first_at (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (hdraw : ∀ z, Drawless (Φ.text z)) (g : (z : Φ.Z) → Φ.V z) :
    FirstAt Φ tr x g := fun F F' hF => by
  obtain ⟨v, hv⟩ := host_value Φ hdraw g
  rw [avg_opening hv, avg_merge W.C, opening', avg_fixed_bind, avg_static hv]
  refine avg_le_avg fun a _ => ?_
  rw [fixed_map, avg_map, avg_start x hv htr]
  refine avg_le_avg fun b _ => ?_
  have keys : (keysOf fun j => v (merge W.C a b j) : Keys ρ W) = fun j => if j ∈ W.C then
      (if j ∈ W.C then v (b j) else none).map fun y => (W.identity.gen y).1
      else keysOf (fun j => if j ∉ W.C then v (a j) else none) j :=
    funext fun j => by by_cases h : j ∈ W.C <;> simp [keysOf, merge, h]
  refine le_of_le_of_eq (hF _ _ (⟨b, keysOf fun j => v (merge W.C a b j), none, [], [], fun _ => Store.init, ∅, fun _ => []⟩,
    blank a (keysOf fun j => if j ∉ W.C then v (a j) else none)) (fun h => h (empty_subset _)) ?_) (by rw [keys]; rfl)
  exact ⟨rfl, fun _ _ => rfl, fun j h => by simp [merge, h], fun j h => by simp [merge, h], rfl, fun j h => by simp [keysOf, merge, h], rfl, rfl,
    rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
end Rime.Mldsa87.MaskedForm.Model.Adaptive
