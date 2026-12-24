import GyreHelped.Engine.Statement.KeyCircuit
/-! # Key generation's premises can be met

The design's lock field has a slot structure: slot `p` is the `p`-th root of `X^256 + 1`, `Σ̂_p` is element `p` of
`pack (0, 8 s₁, 16 A s₁)`, which holds the values of `8 s₁` and `16 A s₁` at that root, and the weight of slot `p` in
coefficient `k` is the `k`-th power of the root. Evaluation at a root turns the product with `X^k` into the product with that
power, and the elements that hold packed digits are zero in each key column. Batch 1 has a result on the tape of ones, where
every opened square and cube is 1. -/
set_option maxRecDepth 4000
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Common.Slots GyreHelped.Witness
open scoped BigOperators

/-! ## The slot structure of the design's lock field -/

/-- The key part `(0, 8 s₁, 16 A s₁)` of a lock vector, as a linear map of `s₁`. -/
def keyPart (A : Mat) : Vec 5 Fq →ₗ[Fq] (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq :=
  LinearMap.prod 0 (LinearMap.prod ((8 : ℕ) • LinearMap.id) ((16 : ℕ) • A.lin))
theorem keyPart_apply (A : Mat) (v : Vec 5 Fq) : keyPart A v = (0, (8 : ℕ) • v, (16 : ℕ) • A.app v) := rfl
/-- The element of the lock vector at root `p`. -/
def rootPlace (p : Fin 256) : Fin 284 := ⟨p, by omega⟩
/-- `Σ̂`: element `p` of `pack (0, 8 s₁, 16 A s₁)` at each root `p`. -/
def designBase (A : Mat) : Vec 5 Fq →ₗ[Fq] (Fin 256 → F11) where
  toFun v p := pack284 (keyPart A v) (rootPlace p)
  map_add' u v := funext fun p => by rw [map_add, map_add]; rfl
  map_smul' c v := funext fun p => by rw [map_smul, map_smul]; rfl

theorem pack284_apply (x : (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) (a : Fin 284) :
    pack284 x a = basis11.equivFun.symm (coord x a) := rfl
theorem designBase_apply (A : Mat) (v : Vec 5 Fq) (p : Fin 256) :
    designBase A v p = basis11.equivFun.symm (coord (keyPart A v) (rootPlace p)) := rfl

theorem ev_nsmul {n : ℕ} (x : Fq) (m : ℕ) (w : Vec n Fq) (j : Fin n) : ev x (elt (m • w) j) = m * ev x (elt w j) := by
  simp only [ev, elt, Pi.smul_apply, nsmul_eq_mul, mul_sum, mul_assoc]
/-- At a root, the product with `X^k` is the product with the `k`-th power of the root. -/
theorem ev_monomial {n : ℕ} (p k : Fin 256) (w : Vec n Fq) (j : Fin n) :
    ev (rt p) (elt (scale (Pi.single k 1) w) j) = rt p ^ (k : ℕ) * ev (rt p) (elt w j) := by
  have e : elt (scale (Pi.single k (1 : ℤ)) w) j =
      fun e => ringMul (fun i => (((Pi.single k (1 : ℤ) : Fin 256 → ℤ) i : ℤ) : Fq)) w j e := by
    funext e; simp only [elt, scale, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  have e' : ev (rt p) (fun i => (((Pi.single k (1 : ℤ) : Fin 256 → ℤ) i : ℤ) : Fq)) = rt p ^ (k : ℕ) := by
    generalize rt p = x
    rw [ev, sum_eq_single k]
    · rw [Pi.single_eq_same, Int.cast_one, one_mul]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, Int.cast_zero, zero_mul]
    · intro h; exact absurd (mem_univ k) h
  have e'' := ev_ringMul (rt_pow p) (fun i => (((Pi.single k (1 : ℤ) : Fin 256 → ℤ) i : ℤ) : Fq)) w j
  rw [e'] at e''
  rw [e]
  exact e''

/-- A key column at a root is the power of the root times `Σ̂` there. -/
theorem coord_column (A : Mat) (v : Vec 5 Fq) (k p : Fin 256) :
    coord (0, (8 : ℕ) • scale (Pi.single k 1) v, (16 : ℕ) • A.app (scale (Pi.single k 1) v)) (rootPlace p) =
      rt p ^ (k : ℕ) • coord (keyPart A v) (rootPlace p) := by
  funext b
  have hp : (rootPlace p).val < 256 := p.2
  have ep : (⟨(rootPlace p).val, hp⟩ : Fin 256) = p := rfl
  rw [keyPart_apply, app_scale]
  simp only [coord, dif_pos hp, ep, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [ev_nsmul, ev_nsmul, ev_monomial]; ring
  · rw [ev_nsmul, ev_nsmul, ev_monomial]; ring
/-- A key column is zero at the elements that hold packed digits. -/
theorem coord_digits (x : Vec 5 Fq) (y : Vec 6 Fq) (a : Fin 284) (ha : ¬ a.val < 256) : coord (0, x, y) a = 0 := by
  funext b
  simp only [coord, dif_neg ha, Pi.zero_apply]

/-- `⟨K, Σₖ⟩` through the 256 products at the roots. -/
theorem dot_column (A : Mat) (v : Vec 5 Fq) (K : Fin 284 → F11) (k : Fin 256) :
    ∑ a, K a * pack284 (0, (8 : ℕ) • scale (Pi.single k 1) v, (16 : ℕ) • A.app (scale (Pi.single k 1) v)) a =
      ∑ p, rt p ^ (k : ℕ) • (K (rootPlace p) * designBase A v p) := by
  generalize hx : ((0 : Fin 308 → Fq), (8 : ℕ) • scale (Pi.single k (1 : ℤ)) v,
    (16 : ℕ) • A.app (scale (Pi.single k (1 : ℤ)) v)) = x
  have h := Fin.sum_univ_add (a := 256) (b := 28) fun a : Fin 284 => K a * pack284 x a
  refine h.trans ?_
  have h0 : ∑ i : Fin 28, K (Fin.natAdd 256 i) * pack284 x (Fin.natAdd 256 i) = 0 := sum_eq_zero fun i _ => by
    rw [pack284_apply, ← hx, coord_digits _ _ _ (by simp), map_zero, mul_zero]
  rw [h0, add_zero]
  refine sum_congr rfl fun p _ => ?_
  show K (rootPlace p) * pack284 x (rootPlace p) = _
  rw [pack284_apply, ← hx, coord_column, map_smul, designBase_apply, mul_smul_comm]

/-- **The design's slot structure**: the basis of eleven elements, slot `p` at root `p`, and the powers of the roots as weights. -/
def designSlots : Slots designLock where
  d := 11
  basis := basis11
  slot := rootPlace
  base := designBase
  weight k p := rt p ^ (k : ℕ)
  sigma_eq A s K k := dot_column A (modq s.1) K k

/-! ## A live batch 1 -/

theorem live_run_ask {κ : ℕ} {α : Type} (v : List (Show (Fin κ → Fq))) (k : List (Fin κ → Fq) → Circ κ (Fin κ → Fq) α) :
    (Circ.ask v k).run.2 = (k (v.map Show.value)).run.2 := rfl
theorem live_run_ret {κ : ℕ} {α : Type} (a : α) : (Circ.ret a : Circ κ (Fin κ → Fq) α).run.2 = a := rfl
theorem live_getD_left {β γ : Type} (f g : ℕ → β) (val : β → γ) {n i : ℕ} (m : ℕ) (hi : i < n) (z : γ) :
    ((((List.range n).map f) ++ (List.range m).map g).map val).getD i z = val (f i) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
theorem live_getD_right {β γ : Type} (f g : ℕ → β) (val : β → γ) (n : ℕ) {m i : ℕ} (hi : i < m) (z : γ) :
    ((((List.range n).map f) ++ (List.range m).map g).map val).getD (n + i) z = val (g i) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hi]
theorem live_getD_range {β γ : Type} (g : ℕ → β) (val : β → γ) {m i : ℕ} (hi : i < m) (z : γ) :
    (((List.range m).map g).map val).getD i z = val (g i) := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- If every place below `n` passes, the first `m ≤ n` are there. -/
theorem places_isSome {n m : ℕ} {p : ℕ → Prop} (h : ∀ i < n, p i) (hm : m ≤ n) : (Gyre.Circuit.places n m p).isSome := by
  have e : ((List.range n).filter fun i => decide (p i)) = List.range n :=
    List.filter_eq_self.2 fun i hi => decide_eq_true (h i (List.mem_range.1 hi))
  simp only [Gyre.Circuit.places, e, List.length_range, hm, if_true, Option.isSome_some]
theorem bits_isSome {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin 1 → Fq) →ₗ[Fq] S) {n m : ℕ} (a : ℕ → S)
    {o : ℕ → Fq} (h : ∀ i < n, o i = 1) (hm : m ≤ n) : (bits pub n m a o).isSome := by
  have hs : Gyre.Circuit.AllSquares n o := fun i hi => by rw [h i hi]; exact IsSquare.one
  rw [bits, if_pos hs, Option.isSome_map]
  exact places_isSome (fun i hi => by rw [h i hi]; exact one_ne_zero) hm
theorem trits_isSome {S : Type} [AddCommGroup S] [Module Fq S] {n m : ℕ} (t sq : ℕ → S)
    {o : ℕ → Fq} (h : ∀ i < n, o i = 1) (hm : m ≤ n) : (trits n m t sq o).isSome := by
  have hs : Gyre.Circuit.AllCubes n o := fun i hi => ⟨1, by rw [h i hi, one_pow]⟩
  rw [trits, if_pos hs, Option.isSome_map]
  exact places_isSome (fun i hi => by rw [h i hi]; exact one_ne_zero) hm
theorem bind_map_ne {α β γ : Type} {a : Option α} {b : Option β} (f : α → β → γ) (ha : a.isSome) (hb : b.isSome) :
    (a.bind fun x => b.map (f x)) ≠ none := by
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hb
  simp

attribute [local irreducible] List.range bits trits in
/-- On a tape of ones batch 1 has a result. -/
theorem live_of_ones (τ : ℕ → Fin 1 → Fq) (h : ∀ i < tapeLen, τ i = 1) : (circuit LinearMap.id τ).run.2 ≠ none := by
  have hb (i) (hi : i < 264) : τ (bitPlace i) = 1 := h _ (by unfold bitPlace tapeLen; omega)
  have ht (i) (hi : i < 5640) : τ (tritPlace i) = 1 := h _ (by unfold tritPlace tapeLen; omega)
  have hm (i) (hi : i < 5640) : τ (maskPlace i) = 1 := h _ (by unfold maskPlace tapeLen; omega)
  rw [circuit, live_run_ask]
  dsimp only
  rw [live_run_ask, live_run_ret]
  refine bind_map_ne _ (bits_isSome _ _ (fun i hi => ?_) (by norm_num)) (trits_isSome _ _ (fun i hi => ?_) (by norm_num))
  · rw [live_getD_left _ _ _ _ hi]
    simp [lane, Show.value, hb i hi]
  · rw [live_getD_range _ _ hi, live_getD_right _ _ _ _ hi]
    simp [lane, Show.value, kept, ht i hi, hm i hi]

/-- **The premises can be met.** -/
theorem premisesExist : Exists :=
  ⟨⟨designSlots, rfl⟩, fun _ => 1, live_of_ones _ fun i hi => funext fun _ => dif_pos hi⟩
end GyreHelped.Engine.Key
