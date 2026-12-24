import Freshet.Proof.Views.Joint
import QuorumLock.Proof.Hiding.Tensors
/-! # A uniform vector read through linear functionals

A host keeps, for each index, a vector drawn uniformly when the index is dealt, answers reads of linear functionals of
it, and takes guesses: a guess names a functional and a value, and it *hits* if the functional is not in the span of those
read so far at that index and takes that value on the vector. Beside it runs any other host. The mean number of hits is at
most the mean number of guesses divided by `|F|` (`hits_le`): given what has been read, the vector is uniform on a coset
of the common kernel, and a functional outside the span of the reads takes each value on the same number of its points
(`QuorumLock.fiber_card`). -/
noncomputable section
namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal

variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix]

/-- The calls of the lock: deal an index, read a functional at an index, guess a functional's value at an index, or ask
whether a functional lies in the span of those read at an index. -/
inductive LCall (F V Ix : Type) [Field F] [AddCommGroup V] [Module F V]
  | deal (v : Ix) | read (v : Ix) (r : Module.Dual F V) | guess (v : Ix) (k : Module.Dual F V) (e : F)
  | span (v : Ix) (k : Module.Dual F V)
abbrev LCall.Reply : LCall F V Ix → Type | .deal _ => Unit | .read .. => F | .guess .. => Unit | .span .. => Bool
/-- The guesses. -/
def LCall.isGuess : LCall F V Ix → Bool | .guess .. => true | _ => false

/-- The lock's state: the dealt vectors, the functionals read at each index, and the guesses and hits at each index. -/
structure LState (F V Ix : Type) [Field F] [AddCommGroup V] [Module F V] where
  (vec : Ix → Option V) (seen : Ix → List (Module.Dual F V)) (guesses hits : Ix → ℕ)
def LState.empty : LState F V Ix := ⟨fun _ => none, fun _ => [], fun _ => 0, fun _ => 0⟩

/-- The span of the functionals read at an index. -/
def spanOf (l : List (Module.Dual F V)) : Submodule F (Module.Dual F V) := Submodule.span F {r | r ∈ l}
/-- A guess hits: the functional is outside the span of the reads and takes the value on the vector. -/
def Hit (s : LState F V Ix) (v : Ix) (k : Module.Dual F V) (e : F) : Prop :=
  ∃ x, s.vec v = some x ∧ k ∉ spanOf (s.seen v) ∧ k x = e

/-- The lock's host. -/
def lockHost : (c : LCall F V Ix) → LState F V Ix → PMF (c.Reply × LState F V Ix)
  | .deal v, s => match s.vec v with
    | some _ => .pure ((), s)
    | none => (PMF.uniformOfFintype V).map fun x => ((), { s with vec := update s.vec v (some x) })
  | .read v r, s => match s.vec v with
    | some x => .pure (r x, { s with seen := update s.seen v (r :: s.seen v) })
    | none => .pure (0, s)
  | .guess v k e, s =>
    let s' := { s with hits := update s.hits v (s.hits v + if Hit s v k e then 1 else 0) }
    .pure ((), { s' with guesses := update s.guesses v (s.guesses v + 1) })
  | .span v k, s => .pure (decide (k ∈ spanOf (s.seen v)), s)

variable {Z τ α : Type} {W : Z → Type}
/-- The lock beside another host. -/
def both (hO : (z : Z) → τ → PMF (W z × τ)) :
    (c : Z ⊕ LCall F V Ix) → τ × LState F V Ix → PMF (Two W LCall.Reply c × (τ × LState F V Ix))
  | .inl z, (t, s) => (hO z t).map fun r => (r.1, r.2, s)
  | .inr c, (t, s) => (lockHost c s).map fun r => (r.1, t, r.2)

/-! ## Averaging over the coset of what was read -/
/-- The points that agree with `x` on the functionals `l`. -/
def coset (l : List (Module.Dual F V)) (x : V) : Finset V := univ.filter fun y => ∀ r ∈ l, r y = r x
theorem mem_coset_self (l : List (Module.Dual F V)) (x : V) : x ∈ coset l x := by simp [coset]
/-- The uniform law on the coset. -/
def onCoset (l : List (Module.Dual F V)) (x : V) : PMF V :=
  PMF.uniformOfFinset (coset l x) (show (coset l x).Nonempty from ⟨x, mem_coset_self l x⟩)

/-- The mean of a quantity of the lock's state when the vector at `v` is drawn again, uniformly on the coset of what was
read there. -/
def avg (v : Ix) (g : LState F V Ix → ℝ≥0∞) (s : LState F V Ix) : ℝ≥0∞ :=
  match s.vec v with
  | none => g s
  | some x => mean (onCoset (s.seen v) x) fun y => g { s with vec := update s.vec v (some y) }
end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]

theorem mem_coset {l : List (Module.Dual F V)} {x y : V} : y ∈ coset l x ↔ ∀ r ∈ l, r y = r x := by simp [coset]
theorem coset_eq {l : List (Module.Dual F V)} {x y : V} (h : y ∈ coset l x) : coset l y = coset l x := by
  ext z; simp only [mem_coset] at h ⊢
  exact ⟨fun hz r hr => (hz r hr).trans (h r hr), fun hz r hr => (hz r hr).trans (h r hr).symm⟩
theorem onCoset_eq {l : List (Module.Dual F V)} {x y : V} (h : y ∈ coset l x) : onCoset l y = onCoset l x := by
  unfold onCoset; congr 1; exact coset_eq h
/-- A functional in the span of the reads is constant on the coset. -/
theorem span_const {l : List (Module.Dual F V)} {r : Module.Dual F V} (hr : r ∈ spanOf l) {x y : V}
    (hy : y ∈ coset l x) : r y = r x := by
  rw [mem_coset] at hy
  unfold spanOf at hr
  induction hr using Submodule.span_induction with
  | mem r h => exact hy r h
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]
theorem mean_onCoset (l : List (Module.Dual F V)) (x : V) (g : V → ℝ≥0∞) :
    mean (onCoset l x) g = (∑ y ∈ coset l x, g y) / (coset l x).card := by
  unfold mean onCoset
  rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ (coset l x)) (fun y _ hy => by
    rw [PMF.uniformOfFinset_apply_of_notMem _ hy, zero_mul])]
  rw [Finset.sum_congr rfl (fun y hy => by rw [PMF.uniformOfFinset_apply_of_mem _ hy]), ← Finset.mul_sum,
    ENNReal.div_eq_inv_mul]
/-- Averaging over each fiber of a map and then over the set gives the sum over the set. -/
theorem sum_fiber_avg {β : Type} [DecidableEq β] (C : Finset V) (f : V → β) (g : V → ℝ≥0∞) :
    ∑ y ∈ C, (∑ z ∈ C.filter (fun z => f z = f y), g z) / (C.filter (fun z => f z = f y)).card = ∑ y ∈ C, g y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := C.image f) (g := f) (fun y hy => Finset.mem_image_of_mem f hy)]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := C.image f) (g := f)
    (fun y hy => Finset.mem_image_of_mem f hy)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have e : ∀ y ∈ C.filter (fun y => f y = b), C.filter (fun z => f z = f y) = C.filter (fun z => f z = b) :=
    fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl fun y hy => by rw [e y hy], Finset.sum_const, nsmul_eq_mul]
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  have hp : 0 < (C.filter (fun z => f z = f y)).card := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, rfl⟩⟩
  have hc : ((C.filter (fun z => f z = f y)).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  exact ENNReal.mul_div_cancel hc (by simp)

theorem coset_cons {l : List (Module.Dual F V)} {r : Module.Dual F V} {x y : V} (hy : y ∈ coset l x) :
    coset (r :: l) y = (coset l x).filter fun z => r z = r y := by
  ext z
  simp only [Finset.mem_filter, mem_coset, List.mem_cons, forall_eq_or_imp]
  rw [mem_coset] at hy
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun r' hr' => (h2 r' hr').trans (hy r' hr'), h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun r' hr' => (h1 r' hr').trans (hy r' hr').symm⟩

/-- **Averaging twice.** Averaging over the coset equals averaging over the finer coset of each of its points. -/
theorem mean_onCoset_tower (l : List (Module.Dual F V)) (r : Module.Dual F V) (x : V) (g : V → ℝ≥0∞) :
    mean (onCoset l x) g = mean (onCoset l x) fun y => mean (onCoset (r :: l) y) g := by
  classical
  have h1 : ∑ y ∈ coset l x, mean (onCoset (r :: l) y) g
      = ∑ y ∈ coset l x, (∑ z ∈ (coset l x).filter (fun z => r z = r y), g z) /
          ((coset l x).filter (fun z => r z = r y)).card :=
    Finset.sum_congr rfl fun y hy => by rw [mean_onCoset, coset_cons hy]
  have h2 := sum_fiber_avg (coset l x) (fun z => r z) g
  rw [mean_onCoset l x g, mean_onCoset l x, h1, h2]

theorem mean_unif_sum (g : V → ℝ≥0∞) : mean (PMF.uniformOfFintype V) g = (∑ y, g y) / Fintype.card V := by
  unfold mean
  rw [tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [PMF.uniformOfFintype_apply]

/-- Averaging over all of `V` equals averaging over the coset of each point. -/
theorem mean_unif_tower (l : List (Module.Dual F V)) (g : V → ℝ≥0∞) :
    mean (PMF.uniformOfFintype V) g = mean (PMF.uniformOfFintype V) fun x => mean (onCoset l x) g := by
  classical
  rw [mean_unif_sum g, mean_unif_sum]
  congr 1
  have e : ∀ x : V, coset l x = (univ : Finset V).filter fun z => l.map (fun r => r z) = l.map (fun r => r x) := by
    intro x; ext z; simp [coset, List.map_inj_left]
  symm
  calc ∑ x, mean (onCoset l x) g
      = ∑ x, (∑ z ∈ (univ : Finset V).filter (fun z => l.map (fun r => r z) = l.map (fun r => r x)), g z) /
          ((univ : Finset V).filter (fun z => l.map (fun r => r z) = l.map (fun r => r x))).card :=
        Finset.sum_congr rfl fun x _ => by rw [mean_onCoset, e x]
    _ = _ := sum_fiber_avg _ _ _

/-- **A guess outside the span.** -/
theorem mean_guess {l : List (Module.Dual F V)} {k : Module.Dual F V} (hk : k ∉ spanOf l) (x : V) (e : F) :
    mean (onCoset l x) (fun y => ind (k y = e)) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  rw [mean_onCoset]
  have hs : spanOf l = Submodule.span F (Set.range fun i : Fin l.length => l.get i) := by
    unfold spanOf; congr 1; ext r; simp [List.mem_iff_get]
  have hc := QuorumLock.fiber_card (fun i : Fin l.length => l.get i) k (hs ▸ hk) (fun i => l.get i x) e
  replace hc : ((coset l x).filter fun y => k y = e).card * Fintype.card F = (coset l x).card := by
    convert hc using 3 <;> ext z <;> simp [coset, List.forall_mem_iff_get]
  have hsum : ∑ y ∈ coset l x, ind (k y = e) = ((coset l x).filter fun y => k y = e).card := by
    simp [ind, Finset.sum_ite, Finset.filter_filter]
  rw [hsum, ← hc]
  have hpos : ((coset l x).filter fun y => k y = e).card ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hc
    exact (Finset.card_pos.2 ⟨x, mem_coset_self l x⟩).ne' hc.symm
  push_cast
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp [hpos]) (by simp), mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hpos) (by simp), one_mul]
end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix] {Z τ α : Type} {W : Z → Type}

/-- The state with the vector at `v` set to `y`. -/
def LState.setv (s : LState F V Ix) (v : Ix) (y : V) : LState F V Ix := { s with vec := update s.vec v (some y) }
/-- The state with `c` more hits at `v`. -/
def LState.addHits (s : LState F V Ix) (v : Ix) (c : ℕ) : LState F V Ix := { s with hits := update s.hits v (s.hits v + c) }

theorem avg_none {v : Ix} {s : LState F V Ix} (h : s.vec v = none) (g : LState F V Ix → ℝ≥0∞) : avg v g s = g s := by
  simp [avg, h]
theorem avg_some {v : Ix} {s : LState F V Ix} {x : V} (h : s.vec v = some x) (g : LState F V Ix → ℝ≥0∞) :
    avg v g s = mean (onCoset (s.seen v) x) fun y => g (s.setv v y) := by
  simp [avg, h, LState.setv]
/-- A quantity that does not read the vector at `v` is its own average. -/
theorem avg_const' {v : Ix} {g : LState F V Ix → ℝ≥0∞} {s : LState F V Ix} (h : ∀ y, g (s.setv v y) = g s) :
    avg v g s = g s := by
  rcases hv : s.vec v with _ | x
  · exact avg_none hv g
  · rw [avg_some hv]; simp only [h, mean_const]
/-- The average commutes with a mean over draws that do not read the state. -/
theorem avg_mean {β : Type} (v : Ix) (q : PMF β) (G : β → LState F V Ix → ℝ≥0∞) (s : LState F V Ix) :
    avg v (fun s' => mean q fun b => G b s') s = mean q fun b => avg v (G b) s := by
  rcases hv : s.vec v with _ | x
  · simp only [avg_none hv]
  · simp only [avg_some hv]; exact mean_comm _ _ _

variable (hO : (z : Z) → τ → PMF (W z × τ))

/-- The host never reads its counts of hits, and adds to them. -/
theorem both_addHits (v : Ix) (c : ℕ) (x : Z ⊕ LCall F V Ix) (u : τ × LState F V Ix) :
    (both hO x u).map (fun r => (r.1, r.2.1, r.2.2.addHits v c)) = both hO x (u.1, u.2.addHits v c) := by
  rcases u with ⟨t, s⟩
  rcases x with z | c
  · simp only [both, PMF.map_comp]; rfl
  · cases c with
    | deal w =>
      rcases h : s.vec w with _ | y
      · have h' : (s.addHits v c).vec w = none := h
        simp only [both, lockHost, h, h', PMF.map_comp]; rfl
      · have h' : (s.addHits v c).vec w = some y := h
        simp only [both, lockHost, h, h', PMF.pure_map]
    | read w r =>
      rcases h : s.vec w with _ | y
      · have h' : (s.addHits v c).vec w = none := h
        simp only [both, lockHost, h, h', PMF.pure_map]
      · have h' : (s.addHits v c).vec w = some y := h
        simp only [both, lockHost, h, h', PMF.pure_map]; rfl
    | span w k =>
      simp only [both, lockHost, PMF.pure_map]; rfl
    | guess w k e =>
      have hH : Hit (s.addHits v c) w k e = Hit s w k e := rfl
      simp only [both, lockHost, hH, PMF.pure_map]
      congr 3
      simp only [LState.addHits]
      congr 1
      funext i
      rcases eq_or_ne i v with rfl | hi <;> rcases eq_or_ne i w with rfl | hw <;>
        simp only [Function.update_self, Function.update_of_ne, *, ne_eq, not_false_eq_true] <;> omega

theorem mean_addHits (v : Ix) (c : ℕ) (p : Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) (t : τ)
    (s : LState F V Ix) (φ : α × (τ × LState F V Ix) → ℝ≥0∞) :
    mean (lawWith (both hO) p (t, s.addHits v c)) φ =
      mean (lawWith (both hO) p (t, s)) fun r => φ (r.1, r.2.1, r.2.2.addHits v c) := by
  have := lawWith_abs (h := both hO) (h' := both hO) (fun u : τ × LState F V Ix => (u.1, u.2.addHits v c))
    (fun x u => both_addHits hO v c x u) p (t, s)
  rw [← this, mean_map]

end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix] {Z τ α : Type} {W : Z → Type}
variable (hO : (z : Z) → τ → PMF (W z × τ))

/-- The run's mean of a quantity at the end, from a state. -/
abbrev endMean (p : Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) (t : τ) (q : LState F V Ix → ℝ≥0∞)
    (s : LState F V Ix) : ℝ≥0∞ := mean (lawWith (both hO) p (t, s)) fun r => q r.2.2

theorem lawWith_inl (z : Z) (k : W z → Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) (t : τ) (s : LState F V Ix)
    (φ : α × (τ × LState F V Ix) → ℝ≥0∞) :
    mean (lawWith (both hO) (.ask (.inl z) k) (t, s)) φ = mean (hO z t) fun r => mean (lawWith (both hO) (k r.1) (r.2, s)) φ := by
  show mean (((hO z t).map fun r => (r.1, r.2, s)).bind fun r => lawWith (both hO) (k r.1) r.2) φ = _
  rw [mean_bind, mean_map]
theorem lawWith_inr (c : LCall F V Ix) (k : c.Reply → Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) (t : τ)
    (s : LState F V Ix) (φ : α × (τ × LState F V Ix) → ℝ≥0∞) :
    mean (lawWith (both hO) (.ask (.inr c) k) (t, s)) φ =
      mean (lockHost c s) fun r => mean (lawWith (both hO) (k r.1) (t, r.2)) φ := by
  show mean (((lockHost c s).map fun r => (r.1, t, r.2)).bind fun r => lawWith (both hO) (k r.1) r.2) φ = _
  rw [mean_bind, mean_map]

theorem endMean_ret (a : α) (t : τ) (q : LState F V Ix → ℝ≥0∞) :
    endMean hO (W := W) (.ret a) t q = q := by funext s; simp [endMean, lawWith]
theorem endMean_draw {β : Type} (l : PMF β) (k : β → Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) (t : τ)
    (q : LState F V Ix → ℝ≥0∞) : endMean hO (.draw l k) t q = fun s => mean l fun b => endMean hO (k b) t q s := by
  funext s; simp [endMean, lawWith, mean_bind]

end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix] {Z τ α : Type} {W : Z → Type}
variable (hO : (z : Z) → τ → PMF (W z × τ))
theorem endMean_inl (z : Z) (k : W z → Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) (t : τ) (q : LState F V Ix → ℝ≥0∞) :
    endMean hO (.ask (.inl z) k) t q = fun s => mean (hO z t) fun r => endMean hO (k r.1) r.2 q s := by
  funext s; exact lawWith_inl hO z k t s _
theorem endMean_inr (c : LCall F V Ix) (k : c.Reply → Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) (t : τ)
    (q : LState F V Ix → ℝ≥0∞) :
    endMean hO (.ask (.inr c) k) t q = fun s => mean (lockHost c s) fun r => endMean hO (k r.1) t q r.2 := by
  funext s; exact lawWith_inr hO c k t s _
end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix]

theorem avg_congr {v : Ix} {g g' : LState F V Ix → ℝ≥0∞} {s : LState F V Ix} (h0 : g s = g' s)
    (h : ∀ y, g (s.setv v y) = g' (s.setv v y)) : avg v g s = avg v g' s := by
  rcases hv : s.vec v with _ | x
  · rw [avg_none hv, avg_none hv, h0]
  · rw [avg_some hv, avg_some hv]; simp only [h]
@[simp] theorem setv_setv (s : LState F V Ix) (v : Ix) (y y' : V) : (s.setv v y).setv v y' = s.setv v y' := by
  simp [LState.setv]
theorem setv_comm (s : LState F V Ix) {v w : Ix} (h : w ≠ v) (x y : V) :
    (s.setv w x).setv v y = (s.setv v y).setv w x := by
  simp only [LState.setv]; congr 1; exact Function.update_comm h _ _ _
@[simp] theorem setv_vec (s : LState F V Ix) (v : Ix) (y : V) : (s.setv v y).vec v = some y := by simp [LState.setv]
theorem setv_vec_ne (s : LState F V Ix) {v w : Ix} (h : w ≠ v) (y : V) : (s.setv v y).vec w = s.vec w := by
  simp [LState.setv, h]
/-- A state whose parts at `v` agree has the same average at `v`. -/
theorem avg_of_same {v : Ix} {g : LState F V Ix → ℝ≥0∞} {s s' : LState F V Ix} (hv : s'.vec v = s.vec v)
    (hs : s'.seen v = s.seen v) (h0 : g s' = g s) (h : ∀ y, g (s'.setv v y) = g (s.setv v y)) : avg v g s' = avg v g s := by
  rcases hx : s.vec v with _ | x
  · rw [avg_none (hv.trans hx), avg_none hx, h0]
  · rw [avg_some (hv.trans hx), avg_some hx, hs]; simp only [h]
end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix]

/-- One more guess at `w`. -/
def LState.incG (s : LState F V Ix) (w : Ix) : LState F V Ix := { s with guesses := update s.guesses w (s.guesses w + 1) }
/-- One more read at `w`. -/
def LState.addSeen (s : LState F V Ix) (w : Ix) (r : Module.Dual F V) : LState F V Ix :=
  { s with seen := update s.seen w (r :: s.seen w) }

theorem lockHost_deal_some {s : LState F V Ix} {w : Ix} {x : V} (h : s.vec w = some x) :
    lockHost (.deal w) s = .pure ((), s) := by simp [lockHost, h]
theorem lockHost_deal_none {s : LState F V Ix} {w : Ix} (h : s.vec w = none) :
    lockHost (.deal w) s = (PMF.uniformOfFintype V).map fun x => ((), s.setv w x) := by simp [lockHost, h, LState.setv]
theorem lockHost_read_some {s : LState F V Ix} {w : Ix} {x : V} (r : Module.Dual F V) (h : s.vec w = some x) :
    lockHost (.read w r) s = .pure (r x, s.addSeen w r) := by simp [lockHost, h, LState.addSeen]
theorem lockHost_read_none {s : LState F V Ix} {w : Ix} (r : Module.Dual F V) (h : s.vec w = none) :
    lockHost (.read w r) s = .pure (0, s) := by simp [lockHost, h]
theorem lockHost_span (s : LState F V Ix) (w : Ix) (k : Module.Dual F V) :
    lockHost (.span w k) s = .pure (decide (k ∈ spanOf (s.seen w)), s) := rfl
theorem lockHost_guess (s : LState F V Ix) (w : Ix) (k : Module.Dual F V) (e : F) :
    lockHost (.guess w k e) s = .pure ((), (s.incG w).addHits w (if Hit s w k e then 1 else 0)) := by
  simp only [lockHost, LState.incG, LState.addHits]

@[simp] theorem setv_seen (s : LState F V Ix) (v : Ix) (y : V) : (s.setv v y).seen = s.seen := rfl
@[simp] theorem setv_guesses (s : LState F V Ix) (v : Ix) (y : V) : (s.setv v y).guesses = s.guesses := rfl
@[simp] theorem setv_hits (s : LState F V Ix) (v : Ix) (y : V) : (s.setv v y).hits = s.hits := rfl
theorem addSeen_setv (s : LState F V Ix) (w v : Ix) (r : Module.Dual F V) (y : V) :
    (s.setv v y).addSeen w r = (s.addSeen w r).setv v y := rfl
theorem incG_setv (s : LState F V Ix) (w v : Ix) (y : V) : (s.setv v y).incG w = (s.incG w).setv v y := rfl
theorem addHits_setv (s : LState F V Ix) (w v : Ix) (c : ℕ) (y : V) :
    (s.setv v y).addHits w c = (s.addHits w c).setv v y := rfl
theorem hit_setv_ne (s : LState F V Ix) {v w : Ix} (h : w ≠ v) (y : V) (k : Module.Dual F V) (e : F) :
    Hit (s.setv v y) w k e ↔ Hit s w k e := by simp [Hit, setv_vec_ne s h]
theorem hit_setv_self (s : LState F V Ix) (w : Ix) (y : V) (k : Module.Dual F V) (e : F) :
    Hit (s.setv w y) w k e ↔ k ∉ spanOf (s.seen w) ∧ k y = e := by simp [Hit]
theorem hit_none {s : LState F V Ix} {w : Ix} (h : s.vec w = none) (k : Module.Dual F V) (e : F) : ¬ Hit s w k e := by
  simp [Hit, h]
/-- The average of a quantity read after a change elsewhere is the average at the changed state. -/
theorem avg_after {v : Ix} (E : LState F V Ix → ℝ≥0∞) (f : LState F V Ix → LState F V Ix) (s : LState F V Ix)
    (hc : ∀ y, f (s.setv v y) = (f s).setv v y) (hv : (f s).vec v = s.vec v) (hs : (f s).seen v = s.seen v) :
    avg v (fun s' => E (f s')) s = avg v E (f s) := by
  rcases hx : s.vec v with _ | x0
  · rw [avg_none hx, avg_none (hv.trans hx)]
  · rw [avg_some hx, avg_some (hv.trans hx), hs]; simp only [hc]
theorem cast_ite_ind (P : Prop) : ((if P then 1 else 0 : ℕ) : ℝ≥0∞) = ind P := by
  by_cases h : P <;> simp [h, ind]
end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix] {Z τ α : Type} {W : Z → Type}
variable (hO : (z : Z) → τ → PMF (W z × τ))

/-- **Hits against guesses, at one index.** Averaged over the coset of what was read, `|F|` times the hits at the end,
with the guesses so far, is at most the guesses at the end with `|F|` times the hits so far. -/
theorem avg_hits (v : Ix) (p : Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α) : ∀ (t : τ) (s : LState F V Ix),
    avg v (endMean hO p t fun s' => Fintype.card F * (s'.hits v : ℝ≥0∞)) s + s.guesses v ≤
      avg v (endMean hO p t fun s' => (s'.guesses v : ℝ≥0∞)) s + Fintype.card F * s.hits v := by
  induction p with
  | ret a =>
    intro t s
    rw [endMean_ret, endMean_ret, avg_const' (fun y => rfl), avg_const' (fun y => rfl), add_comm]
  | draw l k ih =>
    intro t s
    rw [endMean_draw, endMean_draw, avg_mean, avg_mean]
    calc mean l (fun b => avg v (endMean hO (k b) t fun s' => Fintype.card F * (s'.hits v : ℝ≥0∞)) s) + s.guesses v
        = mean l (fun b => avg v (endMean hO (k b) t fun s' => Fintype.card F * (s'.hits v : ℝ≥0∞)) s + s.guesses v) := by
          rw [mean_add, mean_const]
      _ ≤ mean l (fun b => avg v (endMean hO (k b) t fun s' => (s'.guesses v : ℝ≥0∞)) s + Fintype.card F * s.hits v) :=
          mean_mono _ fun b _ => ih b t s
      _ = _ := by rw [mean_add, mean_const]
  | ask x k ih =>
    intro t s
    rcases x with z | c
    · rw [endMean_inl, endMean_inl, avg_mean, avg_mean]
      calc mean (hO z t) (fun r => avg v (endMean hO (k r.1) r.2 fun s' => Fintype.card F * (s'.hits v : ℝ≥0∞)) s) + s.guesses v
          = mean (hO z t) (fun r => avg v (endMean hO (k r.1) r.2 fun s' => Fintype.card F * (s'.hits v : ℝ≥0∞)) s +
              s.guesses v) := by rw [mean_add, mean_const]
        _ ≤ mean (hO z t) (fun r => avg v (endMean hO (k r.1) r.2 fun s' => (s'.guesses v : ℝ≥0∞)) s +
              Fintype.card F * s.hits v) := mean_mono _ fun r _ => ih r.1 r.2 s
        _ = _ := by rw [mean_add, mean_const]
    · rw [endMean_inr, endMean_inr]
      cases c with
      | deal w =>
        by_cases hw : w = v
        · subst hw
          rcases hx : s.vec w with _ | x0
          · rw [avg_none hx, avg_none hx, lockHost_deal_none hx, mean_map, mean_map]
            have tw : ∀ q : LState F V Ix → ℝ≥0∞, mean (PMF.uniformOfFintype V) (fun x => endMean hO (k ()) t q (s.setv w x)) =
                mean (PMF.uniformOfFintype V) fun x => avg w (endMean hO (k ()) t q) (s.setv w x) := by
              intro q
              rw [mean_unif_tower (s.seen w)]
              refine congrArg _ (funext fun x => ?_)
              rw [avg_some (setv_vec s w x)]; simp
            rw [tw, tw]
            calc mean (PMF.uniformOfFintype V) (fun x => avg w (endMean hO (k ()) t fun s' => Fintype.card F * (s'.hits w : ℝ≥0∞))
                  (s.setv w x)) + s.guesses w
                = mean (PMF.uniformOfFintype V) (fun x => avg w (endMean hO (k ()) t fun s' => Fintype.card F *
                  (s'.hits w : ℝ≥0∞)) (s.setv w x) + s.guesses w) := by rw [mean_add, mean_const]
              _ ≤ mean (PMF.uniformOfFintype V) (fun x => avg w (endMean hO (k ()) t fun s' => (s'.guesses w : ℝ≥0∞))
                  (s.setv w x) + Fintype.card F * s.hits w) := mean_mono _ fun x _ => by
                    simpa using ih () t (s.setv w x)
              _ = _ := by rw [mean_add, mean_const]
          · have e : ∀ q : LState F V Ix → ℝ≥0∞,
                avg w (fun s' => mean (lockHost (.deal w) s') fun r => endMean hO (k r.1) t q r.2) s =
                  avg w (endMean hO (k ()) t q) s := by
              intro q
              refine avg_congr (by rw [lockHost_deal_some hx, mean_pure]) fun y => ?_
              rw [lockHost_deal_some (setv_vec s w y), mean_pure]
            rw [e, e]; exact ih () t s
        · rcases hx : s.vec w with _ | x0
          · have e : ∀ q : LState F V Ix → ℝ≥0∞,
                avg v (fun s' => mean (lockHost (.deal w) s') fun r => endMean hO (k r.1) t q r.2) s =
                  mean (PMF.uniformOfFintype V) fun x => avg v (endMean hO (k ()) t q) (s.setv w x) := by
              intro q
              rw [avg_congr (g' := fun s' => mean (PMF.uniformOfFintype V) fun x => endMean hO (k ()) t q (s'.setv w x))
                (by rw [lockHost_deal_none hx, mean_map])
                (fun y => by rw [lockHost_deal_none ((setv_vec_ne s hw y).trans hx), mean_map]), avg_mean]
              refine congrArg _ (funext fun x => ?_)
              exact avg_after _ (fun s' => s'.setv w x) s (fun y => setv_comm s hw x y |>.symm)
                (setv_vec_ne s (Ne.symm hw) x) rfl
            rw [e, e]
            calc mean (PMF.uniformOfFintype V) (fun x => avg v (endMean hO (k ()) t fun s' => Fintype.card F *
                  (s'.hits v : ℝ≥0∞)) (s.setv w x)) + s.guesses v
                = mean (PMF.uniformOfFintype V) (fun x => avg v (endMean hO (k ()) t fun s' => Fintype.card F *
                  (s'.hits v : ℝ≥0∞)) (s.setv w x) + s.guesses v) := by rw [mean_add, mean_const]
              _ ≤ mean (PMF.uniformOfFintype V) (fun x => avg v (endMean hO (k ()) t fun s' => (s'.guesses v : ℝ≥0∞))
                  (s.setv w x) + Fintype.card F * s.hits v) := mean_mono _ fun x _ => by
                    simpa using ih () t (s.setv w x)
              _ = _ := by rw [mean_add, mean_const]
          · have e : ∀ q : LState F V Ix → ℝ≥0∞,
                avg v (fun s' => mean (lockHost (.deal w) s') fun r => endMean hO (k r.1) t q r.2) s =
                  avg v (endMean hO (k ()) t q) s := by
              intro q
              refine avg_congr (by rw [lockHost_deal_some hx, mean_pure]) fun y => ?_
              rw [lockHost_deal_some ((setv_vec_ne s hw y).trans hx), mean_pure]
            rw [e, e]; exact ih () t s
      | read w r =>
        by_cases hw : w = v
        · subst hw
          rcases hx : s.vec w with _ | x0
          · have e : ∀ q : LState F V Ix → ℝ≥0∞,
                avg w (fun s' => mean (lockHost (.read w r) s') fun rr => endMean hO (k rr.1) t q rr.2) s =
                  avg w (endMean hO (k 0) t q) s := by
              intro q; rw [avg_none hx, avg_none hx, lockHost_read_none r hx, mean_pure]
            rw [e, e]; exact ih 0 t s
          · have e : ∀ q : LState F V Ix → ℝ≥0∞,
                avg w (fun s' => mean (lockHost (.read w r) s') fun rr => endMean hO (k rr.1) t q rr.2) s =
                  mean (onCoset (s.seen w) x0) fun y => avg w (endMean hO (k (r y)) t q) ((s.addSeen w r).setv w y) := by
              intro q
              rw [avg_some hx]
              have h1 : ∀ y, mean (lockHost (.read w r) (s.setv w y)) (fun rr => endMean hO (k rr.1) t q rr.2) =
                  endMean hO (k (r y)) t q ((s.addSeen w r).setv w y) := fun y => by
                rw [lockHost_read_some r (setv_vec s w y), mean_pure, addSeen_setv]
              simp only [h1]
              rw [mean_onCoset_tower (s.seen w) r x0]
              refine mean_congr _ fun y _ => ?_
              rw [avg_some (setv_vec _ w y)]
              have hs : ((s.addSeen w r).setv w y).seen w = r :: s.seen w := by simp [LState.addSeen]
              rw [hs]
              refine mean_congr _ fun y' hy' => ?_
              have hm : y' ∈ coset (r :: s.seen w) y := (PMF.mem_support_uniformOfFinset_iff _ _).1 hy'
              have hr : r y' = r y := (mem_coset.1 hm) r List.mem_cons_self
              rw [hr, setv_setv]
            rw [e, e]
            calc mean (onCoset (s.seen w) x0) (fun y => avg w (endMean hO (k (r y)) t fun s' => Fintype.card F *
                  (s'.hits w : ℝ≥0∞)) ((s.addSeen w r).setv w y)) + s.guesses w
                = mean (onCoset (s.seen w) x0) (fun y => avg w (endMean hO (k (r y)) t fun s' => Fintype.card F *
                  (s'.hits w : ℝ≥0∞)) ((s.addSeen w r).setv w y) + s.guesses w) := by rw [mean_add, mean_const]
              _ ≤ mean (onCoset (s.seen w) x0) (fun y => avg w (endMean hO (k (r y)) t fun s' => (s'.guesses w : ℝ≥0∞))
                  ((s.addSeen w r).setv w y) + Fintype.card F * s.hits w) := mean_mono _ fun y _ => by
                    simpa [LState.addSeen] using ih (r y) t ((s.addSeen w r).setv w y)
              _ = _ := by rw [mean_add, mean_const]
        · rcases hx : s.vec w with _ | x0
          · have e : ∀ q : LState F V Ix → ℝ≥0∞,
                avg v (fun s' => mean (lockHost (.read w r) s') fun rr => endMean hO (k rr.1) t q rr.2) s =
                  avg v (endMean hO (k 0) t q) s := by
              intro q
              refine avg_congr (by rw [lockHost_read_none r hx, mean_pure]) fun y => ?_
              rw [lockHost_read_none r ((setv_vec_ne s hw y).trans hx), mean_pure]
            rw [e, e]; exact ih 0 t s
          · have e : ∀ q : LState F V Ix → ℝ≥0∞,
                avg v (fun s' => mean (lockHost (.read w r) s') fun rr => endMean hO (k rr.1) t q rr.2) s =
                  avg v (endMean hO (k (r x0)) t q) (s.addSeen w r) := by
              intro q
              rw [avg_congr (g' := fun s' => endMean hO (k (r x0)) t q (s'.addSeen w r))
                (by rw [lockHost_read_some r hx, mean_pure])
                (fun y => by rw [lockHost_read_some r ((setv_vec_ne s hw y).trans hx), mean_pure])]
              exact avg_after _ (fun s' => s'.addSeen w r) s (fun y => addSeen_setv s w v r y) rfl
                (by simp [LState.addSeen, Function.update_of_ne (Ne.symm hw)])
            rw [e, e]
            simpa [LState.addSeen] using ih (r x0) t (s.addSeen w r)
      | span w kk =>
        have e : ∀ q : LState F V Ix → ℝ≥0∞,
            avg v (fun s' => mean (lockHost (.span w kk) s') fun rr => endMean hO (k rr.1) t q rr.2) s =
              avg v (endMean hO (k (decide (kk ∈ spanOf (s.seen w)))) t q) s := by
          intro q
          refine avg_congr (by rw [lockHost_span, mean_pure]) fun y => ?_
          rw [lockHost_span, mean_pure]; rfl
        rw [e, e]; exact ih _ t s
      | guess w kk e =>
        have hW : ∀ (σ : LState F V Ix) (c : ℕ), endMean hO (k ()) t (fun s' => Fintype.card F * (s'.hits v : ℝ≥0∞))
            (σ.addHits w c) = endMean hO (k ()) t (fun s' => Fintype.card F * (s'.hits v : ℝ≥0∞)) σ +
              (if w = v then Fintype.card F * (c : ℝ≥0∞) else 0) := by
          intro σ c
          unfold endMean; rw [mean_addHits]
          by_cases hw : w = v
          · subst hw; simp [LState.addHits, mul_add, mean_add, mean_const]
          · simp [LState.addHits, Function.update_of_ne (Ne.symm hw), hw]
        have hG : ∀ (σ : LState F V Ix) (c : ℕ), endMean hO (k ()) t (fun s' => (s'.guesses v : ℝ≥0∞)) (σ.addHits w c) =
            endMean hO (k ()) t (fun s' => (s'.guesses v : ℝ≥0∞)) σ := by
          intro σ c; unfold endMean; rw [mean_addHits]; rfl
        have eW : ∀ s' : LState F V Ix, mean (lockHost (.guess w kk e) s') (fun rr => endMean hO (k rr.1) t
            (fun s'' => Fintype.card F * (s''.hits v : ℝ≥0∞)) rr.2) =
            endMean hO (k ()) t (fun s'' => Fintype.card F * (s''.hits v : ℝ≥0∞)) (s'.incG w) +
              (if w = v then Fintype.card F * ((if Hit s' w kk e then 1 else 0 : ℕ) : ℝ≥0∞) else 0) := fun s' => by
          rw [lockHost_guess, mean_pure, hW]
        have eG : ∀ s' : LState F V Ix, mean (lockHost (.guess w kk e) s') (fun rr => endMean hO (k rr.1) t
            (fun s'' => (s''.guesses v : ℝ≥0∞)) rr.2) = endMean hO (k ()) t (fun s'' => (s''.guesses v : ℝ≥0∞)) (s'.incG w) :=
          fun s' => by rw [lockHost_guess, mean_pure, hG]
        simp only [eW, eG]
        by_cases hw : w = v
        · subst hw
          simp only [if_true]
          have ihw := ih () t (s.incG w)
          have hg : ((s.incG w).guesses w : ℝ≥0∞) = s.guesses w + 1 := by simp [LState.incG]
          have hh : (s.incG w).hits w = s.hits w := rfl
          rw [hg, hh] at ihw
          rcases hx : s.vec w with _ | x0
          · rw [avg_none hx, avg_none hx]
            have hx' : (s.incG w).vec w = none := hx
            rw [avg_none hx', avg_none hx'] at ihw
            simp only [hit_none hx, if_false, Nat.cast_zero, mul_zero, add_zero]
            calc endMean hO (k ()) t (fun s'' => Fintype.card F * (s''.hits w : ℝ≥0∞)) (s.incG w) + s.guesses w
                ≤ endMean hO (k ()) t (fun s'' => Fintype.card F * (s''.hits w : ℝ≥0∞)) (s.incG w) + (s.guesses w + 1) :=
                  add_le_add le_rfl le_self_add
              _ ≤ _ := ihw
          · have hx' : (s.incG w).vec w = some x0 := hx
            rw [avg_some hx, avg_some hx]
            rw [avg_some hx', avg_some hx'] at ihw
            have L : mean (onCoset (s.seen w) x0) (fun y => endMean hO (k ()) t
                  (fun s'' => Fintype.card F * (s''.hits w : ℝ≥0∞)) ((s.setv w y).incG w) +
                  Fintype.card F * ((if Hit (s.setv w y) w kk e then 1 else 0 : ℕ) : ℝ≥0∞)) =
                mean (onCoset (s.seen w) x0) (fun y => endMean hO (k ()) t
                  (fun s'' => Fintype.card F * (s''.hits w : ℝ≥0∞)) ((s.incG w).setv w y)) +
                (Fintype.card F : ℝ≥0∞) * mean (onCoset (s.seen w) x0) (fun y => ind (kk ∉ spanOf (s.seen w) ∧ kk y = e)) := by
              rw [← mean_mul, ← mean_add]
              refine mean_congr _ fun y _ => ?_
              rw [incG_setv, cast_ite_ind]
              congr 3
              exact propext (hit_setv_self s w y kk e)
            have R : mean (onCoset (s.seen w) x0) (fun y => endMean hO (k ()) t (fun s'' => (s''.guesses w : ℝ≥0∞))
                  ((s.setv w y).incG w)) =
                mean (onCoset (s.seen w) x0) (fun y => endMean hO (k ()) t (fun s'' => (s''.guesses w : ℝ≥0∞))
                  ((s.incG w).setv w y)) := by
              simp only [incG_setv]
            rw [L, R]
            have hq : (Fintype.card F : ℝ≥0∞) * mean (onCoset (s.seen w) x0) (fun y => ind (kk ∉ spanOf (s.seen w) ∧ kk y = e))
                ≤ 1 := by
              by_cases hk : kk ∈ spanOf (s.seen w)
              · simp [hk, ind]
              · simp only [hk, not_false_eq_true, true_and]
                rw [mean_guess hk x0 e, ENNReal.mul_inv_cancel (by simp) (by simp)]
            have hsn : (s.incG w).seen w = s.seen w := rfl
            rw [hsn] at ihw
            calc mean (onCoset (s.seen w) x0) (fun y => endMean hO (k ()) t (fun s'' => Fintype.card F * (s''.hits w : ℝ≥0∞))
                  ((s.incG w).setv w y)) + (Fintype.card F : ℝ≥0∞) * mean (onCoset (s.seen w) x0)
                  (fun y => ind (kk ∉ spanOf (s.seen w) ∧ kk y = e)) + s.guesses w
                ≤ mean (onCoset (s.seen w) x0) (fun y => endMean hO (k ()) t (fun s'' => Fintype.card F * (s''.hits w : ℝ≥0∞))
                  ((s.incG w).setv w y)) + 1 + s.guesses w := by gcongr
              _ = mean (onCoset (s.seen w) x0) (fun y => endMean hO (k ()) t (fun s'' => Fintype.card F * (s''.hits w : ℝ≥0∞))
                  ((s.incG w).setv w y)) + (s.guesses w + 1) := by ring
              _ ≤ _ := ihw
        · simp only [hw, if_false, add_zero]
          have hH : ∀ y, Hit (s.setv v y) w kk e ↔ Hit s w kk e := fun y => hit_setv_ne s hw y kk e
          rw [avg_after _ (fun s' => s'.incG w) s (fun y => incG_setv s w v y) rfl rfl,
            avg_after _ (fun s' => s'.incG w) s (fun y => incG_setv s w v y) rfl rfl]
          simpa [LState.incG, Function.update_of_ne (Ne.symm hw)] using ih () t (s.incG w)
end Freshet.Lin

namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix] {Z τ α : Type} {W : Z → Type}
variable (hO : (z : Z) → τ → PMF (W z × τ))

/-- The guesses among the calls. -/
def isGuessCall : Z ⊕ LCall F V Ix → Bool | .inl _ => false | .inr c => c.isGuess

theorem tsum_update_succ (g : Ix → ℕ) (w : Ix) :
    ∑' v, ((update g w (g w + 1) v : ℕ) : ℝ≥0∞) = (∑' v, (g v : ℝ≥0∞)) + 1 := by
  have e : ∀ v, ((update g w (g w + 1) v : ℕ) : ℝ≥0∞) = (g v : ℝ≥0∞) + (if v = w then 1 else 0) := by
    intro v; by_cases h : v = w <;> simp [h]
  simp only [e]
  rw [ENNReal.tsum_add, tsum_ite_eq]

/-- On every run, the guesses at all indices add up to at most the count of guess calls. -/
theorem guesses_le {p : Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α} {n : ℕ} (hp : Law.Calls isGuessCall p n) (t : τ) :
    ∀ r ∈ (lawWith (both hO) p (t, LState.empty)).support, ∑' v, (r.2.2.guesses v : ℝ≥0∞) ≤ n := by
  intro r hr
  have step : ∀ (x : Z ⊕ LCall F V Ix) (u : τ × LState F V Ix) (m : ℕ), (isGuessCall x).toNat ≤ m →
      ∑' v, (u.2.guesses v : ℝ≥0∞) + m ≤ n → ∀ r ∈ (both hO x u).support,
        ∑' v, (r.2.2.guesses v : ℝ≥0∞) + ((m - (isGuessCall x).toNat : ℕ) : ℝ≥0∞) ≤ n := by
    intro x u m hm hI r hr
    rcases x with z | c
    · simp only [both, PMF.support_map, Set.mem_image] at hr
      obtain ⟨r', -, rfl⟩ := hr
      simpa [isGuessCall] using hI
    · simp only [both, PMF.support_map, Set.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      cases c with
      | deal w =>
        rcases h : u.2.vec w with _ | y
        · rw [lockHost_deal_none h, PMF.support_map] at hr'
          obtain ⟨x, -, rfl⟩ := hr'
          simpa [isGuessCall, LCall.isGuess, LState.setv] using hI
        · rw [lockHost_deal_some h, PMF.support_pure, Set.mem_singleton_iff] at hr'
          subst hr'; simpa [isGuessCall, LCall.isGuess] using hI
      | read w rr =>
        rcases h : u.2.vec w with _ | y
        · rw [lockHost_read_none rr h, PMF.support_pure, Set.mem_singleton_iff] at hr'
          subst hr'; simpa [isGuessCall, LCall.isGuess] using hI
        · rw [lockHost_read_some rr h, PMF.support_pure, Set.mem_singleton_iff] at hr'
          subst hr'; simpa [isGuessCall, LCall.isGuess, LState.addSeen] using hI
      | span w kk =>
        rw [lockHost_span, PMF.support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; simpa [isGuessCall, LCall.isGuess] using hI
      | guess w kk e =>
        rw [lockHost_guess, PMF.support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        simp only [isGuessCall, LCall.isGuess, Bool.toNat_true] at hm ⊢
        have h1 : (((m - 1 : ℕ)) : ℝ≥0∞) + 1 = m := by
          have e1 : ((m - 1 : ℕ) : ℝ≥0∞) + 1 = ((m - 1 + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
          rw [e1, Nat.sub_add_cancel hm]
        show ∑' v, ((((u.2.incG w).addHits w _).guesses v : ℕ) : ℝ≥0∞) + ((m - 1 : ℕ) : ℝ≥0∞) ≤ n
        simp only [LState.addHits, LState.incG]
        rw [tsum_update_succ, add_assoc, add_comm 1, h1]
        exact hI
  obtain ⟨m, hm⟩ := lawWith_inv_calls (h := both hO) (o := isGuessCall)
    (Inv := fun m u => ∑' v, (u.2.guesses v : ℝ≥0∞) + m ≤ n) (fun x u m hm hI r hr => step x u m hm hI r hr) hp
    (s := (t, LState.empty)) (by simp [LState.empty]) r hr
  exact le_trans le_self_add hm

/-- **Hits are rare.** The chance that some guess hits is at most the count of guess calls divided by `|F|`. -/
theorem hits_le {p : Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α} {n : ℕ} (hp : Law.Calls isGuessCall p n) (t : τ) :
    mean (lawWith (both hO) p (t, LState.empty)) (fun r => ind (∃ v, 0 < r.2.2.hits v)) ≤
      n * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  set L := lawWith (both hO) p (t, LState.empty)
  have hF0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by simp
  have hFt : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := by simp
  have mean_tsum : ∀ (h : Ix → α × (τ × LState F V Ix) → ℝ≥0∞), mean L (fun r => ∑' v, h v r) = ∑' v, mean L (h v) := by
    intro h; unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
  have per : ∀ v, mean L (fun r => (r.2.2.hits v : ℝ≥0∞)) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ * mean L (fun r => (r.2.2.guesses v : ℝ≥0∞)) := by
    intro v
    have h := avg_hits hO v p t LState.empty
    have hn : (LState.empty : LState F V Ix).vec v = none := rfl
    rw [avg_none hn, avg_none hn] at h
    simp only [endMean, LState.empty, Nat.cast_zero, mul_zero, add_zero] at h
    rw [mean_mul] at h
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hF0) (Or.inl hFt), mul_comm]
    exact h
  calc mean L (fun r => ind (∃ v, 0 < r.2.2.hits v))
      ≤ mean L (fun r => ∑' v, (r.2.2.hits v : ℝ≥0∞)) := mean_mono _ fun r _ => by
        unfold ind; split_ifs with h
        · obtain ⟨v, hv⟩ := h
          exact le_trans (by exact_mod_cast hv) (ENNReal.le_tsum v)
        · exact zero_le
    _ = ∑' v, mean L (fun r => (r.2.2.hits v : ℝ≥0∞)) := mean_tsum _
    _ ≤ ∑' v, (Fintype.card F : ℝ≥0∞)⁻¹ * mean L (fun r => (r.2.2.guesses v : ℝ≥0∞)) := ENNReal.tsum_le_tsum per
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ * mean L (fun r => ∑' v, (r.2.2.guesses v : ℝ≥0∞)) := by
        rw [ENNReal.tsum_mul_left, mean_tsum]
    _ ≤ (Fintype.card F : ℝ≥0∞)⁻¹ * n := by gcongr; exact mean_le _ fun r hr => guesses_le hO hp t r hr
    _ = _ := mul_comm _ _
end Freshet.Lin
