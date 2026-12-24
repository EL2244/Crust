import Refine.GlazeNamed.Proof.Game.Laws.Core
import Refine.Glaze.Proof.Rotation.Entries
import Refine.Glaze.Proof.History.Requests
import Common.Tools.LatticeSum
/-! # Bytes, loops and lists -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
open Common (Bytes each unif)
open Mldsa (read)
variable {α β γ : Type}

/-- n uniform bytes. -/
def bytesLaw (n : ℕ) : PMF Bytes := (unif (Fin n → Fin 256)).map List.ofFn
theorem bytesLaw_apply (n : ℕ) (b : Bytes) : bytesLaw n b = if b.length = n then 256⁻¹ ^ n else 0 := by
  rw [bytesLaw, PMF.map_apply]
  split
  · rename_i h
    subst h
    rw [tsum_eq_single b.get, if_pos (List.ofFn_get _).symm]
    · simp [ENNReal.inv_pow]
    · exact fun v hv => if_neg fun e => hv (List.ofFn_injective (e.symm.trans (List.ofFn_get _).symm))
  · rename_i h
    exact ENNReal.tsum_eq_zero.2 fun v => if_neg fun e => h (by simp [e])
theorem Law.bytes (n : ℕ) : Law (fun f i => some (read f i n, i + n)) (bytesLaw n) := ⟨.bytes n id, fun i b => by
  rw [bytesLaw_apply]
  split
  · rename_i h
    have : gives (fun f i => some (read f i n, i + n)) i b = {f | ∀ m ∈ Finset.Ico i (i + n), f m = b[m - i]!} := by
      ext f
      simp only [gives, Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq', and_true, Set.mem_ofPred_eq, Finset.mem_Ico]
      refine ⟨fun e m hm => ?_, fun e => List.ext_getElem (by simp [Mldsa.read, h]) fun m h1 h2 => ?_⟩
      · subst e
        rw [getElem!_pos _ _ (by omega)]
        simp only [Mldsa.read, List.getElem_ofFn]
        congr 1; omega
      · simp only [Mldsa.read, List.getElem_ofFn]
        rw [e _ (by omega), getElem!_pos _ _ (by omega)]
        congr 1; omega
    rw [this, cylinder _ fun m => b[m - i]!]
    simp
  · rename_i h
    have : gives (fun f i => some (read f i n, i + n)) i b = ∅ :=
      Set.eq_empty_of_forall_notMem fun f ⟨j, e⟩ => h (by cases e; simp [Mldsa.read])
    rw [this, measure_empty]⟩
/-- Uniform bytes are the bytes of a uniform word. -/
theorem bytes_word [Fintype β] [Nonempty β] {n : ℕ} (g : β → Bytes) (back : Bytes → β) (h : ∀ x, back (g x) = x)
    (len : ∀ x, (g x).length = n) (card : Fintype.card β = 256 ^ n) : bytesLaw n = (unif β).map g := by
  have bij : Function.Bijective fun x (j : Fin n) => (g x)[j.val]'(by rw [len]; exact j.isLt) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simp [card]⟩
    rw [← h x, ← h y]
    exact congrArg back (List.ext_getElem (by rw [len, len]) fun j a _ => congrFun e ⟨j, len x ▸ a⟩)
  rw [bytesLaw, ← Common.unif_map_equiv (Equiv.ofBijective _ bij), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun x => List.ext_getElem (by simp [len]) fun j _ _ => by simp)

theorem given_map (p : PMF α) (g : α → β) (T : β → Prop) : Common.given (p.map g) T = (Common.given p fun a => T (g a)).map g := by
  have e : (p.map g).toOuterMeasure {x | T x} = p.toOuterMeasure {a | T (g a)} := PMF.toOuterMeasure_map_apply _ _ _
  by_cases z : p.toOuterMeasure {a | T (g a)} = 0
  · rw [Common.given_of_null z, Common.given_of_null (e.trans z)]
  ext b
  rw [Common.given_apply (e ▸ z), e, PMF.map_apply, PMF.map_apply]
  simp only [Common.given_apply z]
  split
  · rename_i c
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    by_cases u : b = g a
    · simp [u, u ▸ c]
    · simp [u]
  · rename_i c
    rw [zero_mul]
    refine (ENNReal.tsum_eq_zero.2 fun a => ?_).symm
    by_cases u : b = g a
    · simp [u ▸ c]
    · simp [u]
theorem map_given {p : PMF α} {T : α → Prop} {g g' : α → β} (some' : ∃ a ∈ p.support, T a) (h : ∀ a, T a → g a = g' a) :
    (Common.given p T).map g = (Common.given p T).map g' := by
  have P0 : p.toOuterMeasure {a | T a} ≠ 0 := Common.event_ne_zero_iff.2 (let ⟨a, x, y⟩ := some'; ⟨a, y, x⟩)
  ext b
  simp only [PMF.map_apply, Common.given_apply P0]
  refine tsum_congr fun a => ?_
  by_cases c : T a
  · rw [h a c]
  · simp [c]

theorem firstKept_step (w : ℕ) (k : Bytes → Option α) (f : Flow) (i : ℕ) :
    firstKept w k f i = (k (read f i w)).elim (firstKept w k f (i + w)) fun b => some (b, i + w) := by
  cases e : k (read f i w) with
  | some v => exact firstKept_first e
  | none =>
    have sh (t : ℕ) : i + w * (t + 1) = i + w + w * t := by ring
    unfold firstKept
    by_cases h : ∃ t, (k (read f (i + w + w * t) w)).isSome
    · have h' : ∃ t, (k (read f (i + w * t) w)).isSome := let ⟨t, ht⟩ := h; ⟨t + 1, by rwa [sh]⟩
      have z : Nat.find h' = Nat.find h + 1 := by
        rw [Nat.find_eq_iff]
        refine ⟨by rw [sh]; exact Nat.find_spec h, fun n hn => ?_⟩
        cases n with
        | zero => simp [e]
        | succ n => rw [sh]; exact Nat.find_min h (by omega)
      rw [dif_pos h, dif_pos h']
      simp only [z, sh, Option.elim]
    · rw [dif_neg h, dif_neg]
      · rfl
      rintro ⟨n, hn⟩
      cases n with
      | zero => simp [e] at hn
      | succ n => exact h ⟨n, by rwa [sh] at hn⟩
/-- The first kept candidate, for candidates that are the bytes of a uniform word. -/
theorem Law.first [Fintype β] [Nonempty β] {w : ℕ} {g : β → Bytes} (e : bytesLaw w = (unif β).map g) (k : Bytes → Option α)
    (T : β → Prop) (v : β → α) (h : ∀ x, k (g x) = if T x then some (v x) else none) (ends : ∃ f i, (firstKept w k f i).isSome) :
    Law (firstKept w k) ((Common.given (unif β) T).map v) := by
  obtain ⟨f, i, ends⟩ := ends
  obtain ⟨y, ends⟩ := Option.isSome_iff_exists.1 ends
  obtain ⟨j, ej, -⟩ := firstKept_mem ends
  have m : read f j w ∈ (bytesLaw w).support := (Law.bytes w).pos (f := f) (i := j) rfl
  have := (Law.bytes w).loop k y.1 (.kept w k) (firstKept_step w k) ⟨_, m, by simp [ej]⟩
  have t : (fun x => (k (g x)).isSome = true) = T := funext fun x => by rw [h]; by_cases c : T x <;> simp [c]
  rw [e, given_map, PMF.map_comp, t] at this
  rw [e, PMF.support_map] at m
  obtain ⟨x, mx, ex⟩ := m
  refine this.congr (fun _ _ => rfl) (map_given ⟨x, mx, by rw [← t]; simp [ex, ej]⟩ fun a c => ?_)
  simp [h, c]
theorem Law.again [Countable α] {S : Sampler α} {p} (h : Law S p) (keep : α → Prop) (some' : ∃ a ∈ p.support, keep a) :
    Law (fun f i => retry (S f) keep i) (Common.given p keep) := by
  obtain ⟨a, m, ka⟩ := some'
  have := h.loop (fun a => if keep a then some a else none) a (h.near.again keep) (fun f i => by
    rw [retry_eq]; congr 1; funext y; split <;> rfl) ⟨a, m, by simp [ka]⟩
  have t : (fun a => (if keep a then some a else none).isSome = true) = keep := funext fun x => by by_cases c : keep x <;> simp [c]
  rw [t] at this
  refine this.congr (fun _ _ => rfl) ?_
  rw [← map_given (g := id) ⟨a, m, ka⟩ fun x c => by simp [c], PMF.map_id]

theorem Law.many [Countable α] {S : Sampler α} {p} (h : Law S p) :
    ∀ n, Law (fun f i => draws (S f) n i) ((each n fun _ => p).map List.ofFn)
  | 0 => (Law.ret []).congr (fun _ _ => rfl) (PMF.pure_map _ _)
  | n + 1 => (h.bind (fun a => (h.near.many n).map (a :: ·)) fun a _ => (many h n).map (a :: ·)).congr
      (fun _ _ => Rotation.draws_cons _ _ _) (by
        rw [Common.Ladder.each_succ, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ])
theorem Law.fold [Countable α] {S : γ → Sampler α} {p : γ → PMF α} (h : ∀ c, Law (S c) (p c)) : ∀ (n : ℕ) (v : Fin n → γ) (a : List α),
    Law (fun f i => (List.ofFn v).foldlM (fun (q : List α × ℕ) x => (S x f q.2).map fun y => (q.1 ++ [y.1], y.2)) (a, i))
      ((each n fun j => p (v j)).map fun x => a ++ List.ofFn x)
  | 0, _, a => (Law.ret a).congr (fun _ _ => rfl) ((PMF.pure_map _ _).trans (by simp))
  | n + 1, v, a => (((h (v 0)).map (a ++ [·])).bind (fun b => Local.fold (fun c => (h c).near) _ b)
      fun b _ => fold h n (fun j => v j.succ) b).congr (fun _ _ => by rw [List.ofFn_succ]; rfl) (by
        rw [Common.Ladder.each_succ, PMF.map_bind, PMF.bind_map]
        simp only [PMF.map_comp, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.append_assoc,
          List.singleton_append])

end Refine.Glaze.Play
