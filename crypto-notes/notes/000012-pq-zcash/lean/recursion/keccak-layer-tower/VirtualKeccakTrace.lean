import KeccakChi
import AndLayer

/-! Virtual Keccak trace as a depth-j layered circuit, with operand counts. -/
open Finset
namespace VirtualKeccak
open LayeredSumcheck.KeccakChi LayeredSumcheck.AndLayerRounds
set_option linter.unusedSectionVars false
abbrev K := ZMod 2

section Quad
variable {U V W W' : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- one AND-layer with at most N left operands (bits, linear in the input) -/
def Quad (N : ℕ) (f : V → W) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (lin : V →ₗ[K] W) (l : T → V →ₗ[K] K) (r : T → V →ₗ[K] W),
    Fintype.card T ≤ N ∧ ∀ w, f w = lin w + ∑ t, l t w • r t w

lemma Quad.lin (N) (g : V →ₗ[K] W) : Quad N g := ⟨Empty, inferInstance, g, 0, 0, by simp, by simp⟩
lemma Quad.pre {N} {f : V → W} (h : Quad N f) (g : U →ₗ[K] V) : Quad N fun u => f (g u) := by
  obtain ⟨T, _, a, l, r, c, e⟩ := h
  exact ⟨T, _, a ∘ₗ g, fun t => l t ∘ₗ g, fun t => r t ∘ₗ g, c, fun u => e _⟩
lemma Quad.post {N} {f : V → W} (h : Quad N f) (g : W →ₗ[K] W') : Quad N fun u => g (f u) := by
  obtain ⟨T, _, a, l, r, c, e⟩ := h
  exact ⟨T, _, g ∘ₗ a, l, fun t => g ∘ₗ r t, c, fun u => by simp [e]⟩
lemma Quad.add {N N'} {f g : V → W} (h : Quad N f) (h' : Quad N' g) :
    Quad (N + N') fun u => f u + g u := by
  obtain ⟨T, _, a, l, r, c, e⟩ := h
  obtain ⟨T', _, a', l', r', c', e'⟩ := h'
  refine ⟨T ⊕ T', inferInstance, a + a', Sum.elim l l', Sum.elim r r', by simp; omega, fun u => ?_⟩
  simp [e, e']; abel
lemma Quad.prod {N N'} {f : V → W} {g : V → W'} (h : Quad N f) (h' : Quad N' g) :
    Quad (N + N') fun u => (f u, g u) := by
  simpa using (h.post (LinearMap.inl K W W')).add (h'.post (LinearMap.inr K W W'))
lemma Quad.pi {J : Type} [Fintype J] {N} {f : J → V → W} (h : ∀ j, Quad N (f j)) :
    Quad (Fintype.card J * N) fun u j => f j u := by
  classical
  choose T i a l r c e using h
  refine ⟨Σ j, T j, inferInstance, LinearMap.pi a, fun t => l t.1 t.2,
    fun t => LinearMap.single K (fun _ => W) t.1 ∘ₗ r t.1 t.2, ?_, fun u => ?_⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun j _ => c j).trans (by simp)
  · funext j
    simp [e, Fintype.sum_sigma, Finset.sum_apply, Pi.single_apply]

variable {I : Type} [Fintype I]
lemma Quad.layer {N} {f : V → W} (h : Quad N f) (n m2 : ℕ) (hn : N ≤ n * Fintype.card I) :
    ∃ l : Layer K I V W, l.n = n ∧ l.m2 = m2 ∧ ∀ w, l.eval w = f w := by
  classical
  obtain ⟨T, _, a, l, r, c, e⟩ := h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin n × I) (by simp; omega)
  let em : T → ℕ × I := fun t => ((i t).1, (i t).2)
  have hi : Function.Injective em := fun s t h => i.injective
    (Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :))
  refine ⟨⟨n, m2, a, fun u j => Function.extend em l 0 (u, j),
    fun u j => Function.extend em r 0 (u, j)⟩, rfl, rfl, fun w => ?_⟩
  rw [e, Layer.eval, ← sum_product']
  congr 1
  refine (sum_of_injOn em hi.injOn (fun t _ => by simp [em]) (fun p _ hp => ?_)
    fun t _ => by simp only [Prod.mk.eta, hi.extend_apply]).symm
  simp only [Prod.mk.eta]
  rw [Function.extend_apply' l _ _ (by simpa using hp)]; simp

def iter (s : ℕ → V → V) : ℕ → V → V
  | 0, v => v
  | j+1, v => s j (iter s j v)

lemma circ {a q : ℕ} (s : ℕ → V → V) (N n m2 : ℕ → ℕ) (h : ∀ t, Quad (N t) (s t))
    (hn : ∀ t, N t ≤ n t * Fintype.card I) (inp : (Fin a → K) →ₗ[K] V) (e : V ≃ₗ[K] (Fin q → K))
    (j : ℕ) : ∃ C : Circ K I a q, (∀ f, C.total f = ∑ t ∈ range (j+1), f (n t) (m2 t)) ∧
      ∀ w, C.eval w = e (iter s (j+1) (inp w)) := by
  induction j with
  | zero =>
    obtain ⟨l, a, b, c⟩ := (((h 0).pre inp).post e.toLinearMap).layer (n 0) (m2 0) (hn 0)
    exact ⟨.snoc .nil l, fun f => by simp [Circ.total, a, b], fun w => c w⟩
  | succ j ih =>
    obtain ⟨C, h1, h2⟩ := ih
    obtain ⟨l, a, b, c⟩ := (((h (j+1)).pre e.symm.toLinearMap).post e.toLinearMap).layer
      (n (j+1)) (m2 (j+1)) (hn _)
    exact ⟨.snoc C l, fun f => by rw [Circ.total, a, b, h1, sum_range_succ _ (j+1), add_comm],
      fun w => by rw [Circ.eval, c, h2]; simp [iter]⟩
end Quad

abbrev R5 := ZMod 5 → K
abbrev M5 := Fin 4 → R5
def mv (M : Fin 5 → Fin 5 → K) : R5 →ₗ[K] R5 := Matrix.mulVecLin (Matrix.of M)
def mm (M : Fin 4 → Fin 5 → Fin 5 → K) : R5 →ₗ[K] M5 := LinearMap.pi fun s => mv (M s)

/-- chi: left operands a0, a2, a4 -/
theorem chi_quad : Quad 3 chi :=
  ⟨Fin 3, inferInstance, mv fun i j => if j = i ∨ j = i + 2 then 1 else 0, fun t => .proj (![0, 2, 4] t),
    fun t => mv fun i j => if (i, j) ∈ (![[(4, 1), (3, 4)], [(0, 1), (1, 3)], [(2, 3)]] :
      Fin 3 → List (Fin 5 × Fin 5)) t then 1 else 0, by simp, by decide +kernel⟩

/-- chi^-1 as two layers with n1, n2 left operands -/
def Split (n1 n2 : ℕ) : Prop :=
  ∃ (A : R5 → M5) (B : M5 → R5), Quad n1 A ∧ Quad n2 B ∧ ∀ b, B (A b) = chiInv b

def T22 : Fin 3 → Fin 4 → Fin 5 → Fin 5 → K := ![
  ![![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]],![![1,0,1,0,1],![1,1,0,1,0],![0,1,1,0,1],![1,0,1,1,0],![0,1,0,1,1]],![![0,0,0,0,0],![0,0,0,0,1],![0,1,0,0,0],![0,0,0,0,1],![0,1,0,0,0]],![![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]],
  ![![![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]],![![0,1,0,0,0],![1,0,0,1,0],![0,0,0,0,0],![0,1,0,0,1],![0,0,0,1,0]],![![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0]],![![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0]]],
  ![![![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]],![![0,0,0,0,1],![0,0,0,0,0],![0,1,0,0,1],![0,0,0,0,0],![1,0,0,0,0]],![![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0]],![![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]]]

/-- chi^-1 = Q + b0 Q0 + b1 Q1, the Q quadratic over left operands b2, b3 -/
theorem split22 : Split 2 2 :=
  ⟨_, _, ⟨Fin 2, inferInstance, mm (T22 0), fun t => .proj (![2, 3] t), fun t => mm (T22 t.succ), by simp,
      fun _ => rfl⟩,
    ⟨Fin 2, inferInstance, .proj 1, fun t => LinearMap.proj (![0, 1] t) ∘ₗ .proj 0, fun t => .proj (![2, 3] t),
      by simp, fun _ => rfl⟩, by decide +kernel⟩

section Trace
variable {Row : Type} [Fintype Row] (Lin : (Row → R5) ≃ₗ[K] (Row → R5)) (rc : ℕ → Row → R5)

/-- round r = iota_r ∘ chi ∘ Lin -/
def rnd (r : ℕ) (a : Row → R5) : Row → R5 := (fun x => chi (Lin a x)) + rc r
def unr (r : ℕ) (b : Row → R5) : Row → R5 := Lin.symm fun x => chiInv ((b - rc r) x)
/-- rounds p, .., p+n-1 -/
def fwd (p : ℕ) : ℕ → (Row → R5) → Row → R5
  | 0, a => a
  | n+1, a => rnd Lin rc (p + n) (fwd p n a)
/-- undo rounds p-1, .., p-n -/
def bwd (p : ℕ) : ℕ → (Row → R5) → Row → R5
  | 0, a => a
  | n+1, a => unr Lin rc (p - 1 - n) (bwd p n a)

lemma unr_rnd (r a) : unr Lin rc r (rnd Lin rc r a) = a := by simp [unr, rnd, chiInv_chi]
lemma rnd_unr (r b) : rnd Lin rc r (unr Lin rc r b) = b := by
  simp only [unr, rnd, LinearEquiv.apply_symm_apply, chi_chiInv]; exact sub_add_cancel _ _
lemma fwd_bij (p) : ∀ n, Function.Bijective (fwd Lin rc p n)
  | 0 => Function.bijective_id
  | n+1 => (Function.bijective_iff_has_inverse.2 ⟨_, unr_rnd Lin rc _, rnd_unr Lin rc _⟩).comp
      (fwd_bij p n)
lemma fwd_add (m a) : ∀ n, fwd Lin rc m n (fwd Lin rc 0 m a) = fwd Lin rc 0 (m + n) a
  | 0 => rfl
  | n+1 => by rw [fwd, fwd_add m a n, ← add_assoc, fwd, zero_add]
lemma bwd_fwd (p a) : ∀ n ≤ p, bwd Lin rc p n (fwd Lin rc 0 p a) = fwd Lin rc 0 (p - n) a
  | 0, _ => rfl
  | n+1, h => by
    rw [bwd, bwd_fwd p a n (by omega), show p - n = (p - (n+1)) + 1 by omega, fwd, zero_add,
      show p - 1 - n = p - (n+1) by omega, unr_rnd]

/-- positions of c+1 checkpoints for R rounds at depth j -/
structure Geo (R j c : ℕ) where
  (p fw bw : Fin (c+1) → ℕ)
  hf : ∀ k, fw k ≤ j
  hb : ∀ k, bw k ≤ j / 2
  h0 : p 0 = bw 0
  hj : ∀ k : Fin c, p k.castSucc + fw k.castSucc + bw k.succ = p k.succ
  hR : p (Fin.last c) + fw (Fin.last c) = R

def geo {R j c : ℕ} (h : R ≤ (c + 1) * (j + j / 2)) : Geo R j c where
  p k := min R (k * (j + j / 2) + j / 2)
  bw k := min R (k * (j + j / 2) + j / 2) - min R (k * (j + j / 2))
  fw k := min R (k * (j + j / 2) + (j + j / 2)) - min R (k * (j + j / 2) + j / 2)
  hf k := by omega
  hb k := by omega
  h0 := by simp
  hj k := by simp only [Fin.val_castSucc, Fin.val_succ, add_mul, one_mul]; omega
  hR := by simp only [Fin.val_last, add_mul, one_mul] at h ⊢; omega

variable {R j c : ℕ} (g : Geo R j c)
def Jun (S : Fin (c+1) → Row → R5) : Prop := ∀ k : Fin c,
  fwd Lin rc (g.p k.castSucc) (g.fw k.castSucc) (S k.castSucc) =
    bwd Lin rc (g.p k.succ) (g.bw k.succ) (S k.succ)

lemma in_eq (a) : bwd Lin rc (g.p 0) (g.bw 0) (fwd Lin rc 0 (g.p 0) a) = a := by
  rw [bwd_fwd _ _ _ _ _ g.h0.ge, g.h0, Nat.sub_self]; rfl

/-- junctions hold iff the checkpoints are the true trace of the virtual input -/
theorem jun_iff (S) : Jun Lin rc g S ↔
    ∀ k, S k = fwd Lin rc 0 (g.p k) (bwd Lin rc (g.p 0) (g.bw 0) (S 0)) := by
  have key : ∀ (k : Fin c) a a', fwd Lin rc (g.p k.castSucc) (g.fw k.castSucc)
      (fwd Lin rc 0 (g.p k.castSucc) a) = bwd Lin rc (g.p k.succ) (g.bw k.succ)
      (fwd Lin rc 0 (g.p k.succ) a') ↔ a = a' := fun k a a' => by
    have := g.hj k
    rw [fwd_add, bwd_fwd _ _ _ _ _ (by omega), show g.p k.succ - g.bw k.succ =
      g.p k.castSucc + g.fw k.castSucc by omega, (fwd_bij Lin rc 0 _).1.eq_iff]
  refine ⟨fun h k => ?_, fun h k => by rw [h k.castSucc, h k.succ, key]⟩
  induction k using Fin.induction with
  | zero =>
    obtain ⟨a, e⟩ := (fwd_bij Lin rc 0 (g.p 0)).2 (S 0)
    rw [← e, in_eq]
  | succ k ih =>
    obtain ⟨a, e⟩ := (fwd_bij Lin rc 0 (g.p k.succ)).2 (S k.succ)
    have := h k
    rw [ih, ← e, key] at this
    rw [this, e]

variable {Ck : Type} [Fintype Ck] (p fw bw : Ck → ℕ) (A : R5 → M5) (B : M5 → R5)
/-- wires: the 1-wire; per checkpoint a forward state and a backward state -/
abbrev Wire (Ck Row : Type) := K × (Ck → (Row → R5) × (Row → M5))

def emb : (Row → R5) →ₗ[K] (Row → M5) := .pi fun x => .pi fun _ => .proj x
def prj : (Row → M5) →ₗ[K] (Row → R5) := .pi fun x => LinearMap.proj 0 ∘ₗ .proj x

def step (t : ℕ) (w : Wire Ck Row) : Wire Ck Row := (w.1, fun k =>
  (if t < fw k then (fun x => chi (Lin (w.2 k).1 x)) + w.1 • rc (p k + t) else (w.2 k).1,
   if t / 2 < bw k then
     if t % 2 = 0 then fun x => A ((prj (w.2 k).2 - w.1 • rc (p k - 1 - t / 2)) x)
     else emb (Lin.symm fun x => B ((w.2 k).2 x))
   else (w.2 k).2))

lemma step_quad {n1 n2} (hA : Quad n1 A) (hB : Quad n2 B) (t : ℕ) :
    Quad (Fintype.card Ck * Fintype.card Row * (3 + if t % 2 = 0 then n1 else n2))
      (step Lin rc p fw bw A B t) := by
  rw [← zero_add (_ * _), mul_assoc, mul_add]
  let f (k) : Wire Ck Row →ₗ[K] (Row → R5) := .fst K _ _ ∘ₗ .proj k ∘ₗ .snd K _ _
  let b (k) : Wire Ck Row →ₗ[K] (Row → M5) := .snd K _ _ ∘ₗ .proj k ∘ₗ .snd K _ _
  let o (r) : Wire Ck Row →ₗ[K] (Row → R5) := (LinearMap.fst K _ _).smulRight (rc r)
  refine (Quad.lin (V := Wire Ck Row) (W := K) 0 (.fst K _ _)).prod (Quad.pi fun k => Quad.prod ?_ ?_)
  · split_ifs
    · exact (Quad.pi fun x => chi_quad.pre (.proj x ∘ₗ Lin.toLinearMap ∘ₗ f k)).add
        (Quad.lin 0 (o _))
    · exact Quad.lin _ (f k)
  · by_cases h : t / 2 < bw k
    · simp only [h, ite_true]
      split_ifs
      · exact Quad.pi fun x => hA.pre (.proj x ∘ₗ (prj ∘ₗ b k - o _))
      · exact (Quad.pi fun x => hB.pre (.proj x ∘ₗ b k)).post (emb ∘ₗ Lin.symm.toLinearMap)
    · simp only [h, ite_false]
      exact Quad.lin _ (b k)

lemma iter_one (w) : ∀ t, (iter (step Lin rc p fw bw A B) t w).1 = w.1
  | 0 => rfl
  | t+1 => iter_one w t

lemma iter_val (hAB : ∀ b, B (A b) = chiInv b) (S : Ck → Row → R5) : ∀ t,
    iter (step Lin rc p fw bw A B) t (1, fun k => (S k, emb (S k))) = (1, fun k =>
      (fwd Lin rc (p k) (min t (fw k)) (S k), if t % 2 = 1 ∧ t / 2 < bw k then
        fun x => A ((bwd Lin rc (p k) (t / 2) (S k) - rc (p k - 1 - t / 2)) x)
        else emb (bwd Lin rc (p k) (min (t / 2) (bw k)) (S k))))
  | 0 => by simp [iter, fwd, bwd]
  | t+1 => by
    rw [iter, iter_val hAB S t]
    refine Prod.ext rfl (funext fun k => Prod.ext ?_ ?_) <;> simp only [step, one_smul]
    · split_ifs with h
      · rw [min_eq_left h.le, min_eq_left h]; rfl
      · rw [min_eq_right (by omega), min_eq_right (by omega)]
    · by_cases h : t / 2 < bw k
      · by_cases h2 : t % 2 = 0
        · rw [ite_eq_left h, ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega),
            min_eq_left h.le, show (t+1) / 2 = t / 2 by omega]; rfl
        · rw [ite_eq_left h, ite_eq_right h2, ite_eq_left (by omega), ite_eq_right (by omega),
            show (t+1) / 2 = t / 2 + 1 by omega, min_eq_left h]
          simp only [hAB]; rfl
      · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega),
          min_eq_right (by omega), min_eq_right (by omega)]

/-- Any set Cl of calls, c+1 checkpoints each, (c+1)(j+⌊j/2⌋) ≥ R. The witness is a
1-wire and the checkpoints.  There is a circuit of exactly j layers, layer t having n t words of left
operands (3+n1 or 3+n2 per committed 5-bit row), with linear read-outs one, jun, vin, vout. -/
theorem layer_circuit {Cl I : Type} [Fintype Cl] [Fintype I] {n1 n2 a : ℕ} (hs : Split n1 n2) (hj : 1 ≤ j)
    (hR : R ≤ (c + 1) * (j + j / 2)) (n m2 : ℕ → ℕ)
    (hn : ∀ t, Fintype.card Cl * (c + 1) * Fintype.card Row * (3 + if t % 2 = 0 then n1 else n2) ≤
      n t * Fintype.card I)
    (e : (Fin a → K) ≃ₗ[K] K × (Cl × Fin (c+1) → Row → R5)) :
    ∃ (q : ℕ) (C : Circ K I a q) (one : (Fin q → K) →ₗ[K] K)
      (jun : (Fin q → K) →ₗ[K] (Cl × Fin c → Row → R5)) (vin vout : (Fin q → K) →ₗ[K] (Cl → Row → R5)),
      (∀ f, C.total f = ∑ t ∈ range j, f (n t) (m2 t)) ∧
      (∀ w, one (C.eval w) = 1 → jun (C.eval w) = 0 →
        ∀ l, vout (C.eval w) l = fwd Lin rc 0 R (vin (C.eval w) l)) ∧
      (∀ x, ∃! w, one (C.eval w) = 1 ∧ jun (C.eval w) = 0 ∧ vin (C.eval w) = x) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hs
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have g := geo hR
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := (Module.finBasis K (Wire (Cl × Fin (c+1)) Row)).equivFun
  let inp : (K × (Cl × Fin (c+1) → Row → R5)) →ₗ[K] Wire (Cl × Fin (c+1)) Row :=
    LinearMap.prodMap .id (.pi fun k => (LinearMap.id.prod emb) ∘ₗ .proj k)
  obtain ⟨C, h1, h2⟩ := circ (I := I) _ _ n m2 (step_quad Lin rc (fun k : Cl × Fin (c+1) => g.p k.2)
    (fun k => g.fw k.2) (fun k => g.bw k.2) A B hA hB) (by simpa using hn)
    (inp ∘ₗ e.toLinearMap) E j
  let f (k) : _ →ₗ[K] (Row → R5) := .fst K _ _ ∘ₗ .proj k ∘ₗ .snd K _ _ ∘ₗ E.symm.toLinearMap
  let b (k) : _ →ₗ[K] (Row → R5) :=
    prj ∘ₗ .snd K _ _ ∘ₗ .proj k ∘ₗ .snd K _ _ ∘ₗ E.symm.toLinearMap
  have o1 : ∀ w, (E.symm (C.eval w)).1 = (e w).1 := fun w => by
    rw [h2, E.symm_apply_apply, iter_one]; rfl
  have val : ∀ w, (e w).1 = 1 → ∀ k,
      f k (C.eval w) = fwd Lin rc (g.p k.2) (g.fw k.2) ((e w).2 k) ∧
      b k (C.eval w) = bwd Lin rc (g.p k.2) (g.bw k.2) ((e w).2 k) := fun w hw k => by
    have : (inp ∘ₗ e.toLinearMap) w = (1, fun k => ((e w).2 k, emb ((e w).2 k))) := Prod.ext hw rfl
    show ((E.symm (C.eval w)).2 k).1 = _ ∧ prj ((E.symm (C.eval w)).2 k).2 = _
    rw [h2, E.symm_apply_apply, this, iter_val _ _ _ _ _ _ _ hAB]
    have := g.hb k.2
    simp only
    rw [ite_eq_right (by omega), min_eq_right (g.hf _), min_eq_right this]
    exact ⟨rfl, rfl⟩
  let jun : _ →ₗ[K] (Cl × Fin c → Row → R5) := .pi fun k => f (k.1, k.2.castSucc) - b (k.1, k.2.succ)
  have jn : ∀ w, (e w).1 = 1 → (jun (C.eval w) = 0 ↔
      ∀ l k, (e w).2 (l, k) = fwd Lin rc 0 (g.p k) (b (l, 0) (C.eval w))) := fun w hw => by
    rw [funext_iff, Prod.forall]
    refine forall_congr' fun l => ?_
    rw [(val w hw _).2]
    refine Iff.trans (forall_congr' fun k => ?_) (jun_iff Lin rc g fun k => (e w).2 (l, k))
    show f _ _ - b _ _ = 0 ↔ _
    rw [sub_eq_zero, (val w hw _).1, (val w hw _).2]
  refine ⟨_, C, .fst K _ _ ∘ₗ E.symm.toLinearMap, jun, .pi fun l => b (l, 0),
    .pi fun l => f (l, Fin.last c), h1, fun w hw hj l => ?_, fun x => ?_⟩
  · have hw' := (o1 w).symm.trans hw
    show f _ _ = fwd _ _ _ _ (b _ _)
    rw [(val w hw' _).1, (jn w hw').1 hj, fwd_add, g.hR]
  · set w := e.symm (1, fun k => fwd Lin rc 0 (g.p k.2) (x k.1)) with hw
    have ew : e w = (1, fun k => fwd Lin rc 0 (g.p k.2) (x k.1)) := e.apply_symm_apply _
    have w1 : (e w).1 = 1 := by rw [ew]
    have bx : ∀ l, b (l, 0) (C.eval w) = x l := fun l => by rw [(val w w1 _).2, ew]; exact in_eq ..
    refine ⟨w, ⟨(o1 w).trans w1, (jn w w1).2 fun l k => by rw [bx, ew], funext bx⟩, ?_⟩
    rintro w' ⟨a1, a2, rfl⟩
    have hw' := (o1 w').symm.trans a1
    apply e.injective
    rw [ew]
    exact Prod.ext hw' (funext fun k => (jn w' hw').1 a2 k.1 k.2)
end Trace

section Keccak
/-- state a (y,z) x, lanes of 64 bits -/
abbrev St := ZMod 5 × ZMod 64 → R5
def par (x : ZMod 5) (z : ZMod 64) : St →ₗ[K] K := ∑ y, LinearMap.proj x ∘ₗ .proj (y, z)
def theta : St →ₗ[K] St := .id + .pi fun r => .pi fun x => par (x - 1) r.2 + par (x + 1) (r.2 - 1)

lemma theta_inj : Function.Injective theta := by
  rw [injective_iff_map_eq_zero]
  intro a h
  have two : ∀ u v : K, u + v = 0 → u = v := by decide
  have h0 : ∀ y z x, a (y, z) x = par (x - 1) z a + par (x + 1) (z - 1) a := fun y z x =>
    two _ _ (congrFun (congrFun h (y, z)) x)
  have h1 : ∀ k : ℕ, ∀ x z, par x z a = par (x - 2 ^ k) z a + par (x + 2 ^ k) (z - 2 ^ k) a := by
    intro k
    induction k with
    | zero =>
      intro x z
      have : par x z a = ∑ y, a (y, z) x := by simp [par]
      have five : ∀ u : K, 5 • u = u := by decide
      rw [this, sum_congr rfl fun y _ => h0 y z x, sum_const, card_univ, ZMod.card, five]; simp
    | succ k ih =>
      intro x z
      have c : ∀ s u v : K, s + u + (u + v) = s + v := by decide
      rw [ih x z, ih (x - 2 ^ k), ih (x + 2 ^ k), sub_add_cancel, add_sub_cancel_right, c]
      congr 3 <;> ring
  have h2 : ∀ p : R5, (∀ x, p x = p (x - 2 ^ 6) + p (x + 2 ^ 6)) → ∀ x, p x = 0 := by decide +kernel
  have h3 : ∀ z x, par x z a = 0 := fun z => h2 _ fun x => by
    have := h1 6 x z
    rwa [show (2 : ZMod 64) ^ 6 = 0 by decide, sub_zero] at this
  funext r x
  rw [h0 r.1 r.2 x, h3, h3]; rfl

/-- pi ∘ rho: A'[x,y,z] = A[x+3y, x, z - off(x+3y, x)], any offsets -/
def rhopi (off : ZMod 5 → ZMod 5 → ZMod 64) : St →ₗ[K] St :=
  .pi fun r => .pi fun x => LinearMap.proj (x + 3 * r.1) ∘ₗ .proj (x, r.2 - off (x + 3 * r.1) x)

lemma rhopi_inj (off) : Function.Injective (rhopi off) := fun a b h => by
  funext r x
  have e : ∀ x y : ZMod 5, y + 3 * (2 * (x - y)) = x := by decide
  simpa [rhopi, e] using congrFun (congrFun h (2 * (x - r.1), r.2 + off x r.1)) r.1

/-- the linear layer of Keccak-f[1600] is a linear equivalence -/
noncomputable def keccakLin (off : ZMod 5 → ZMod 5 → ZMod 64) : St ≃ₗ[K] St :=
  .ofBijective (rhopi off ∘ₗ theta)
    (Finite.injective_iff_bijective.1 ((rhopi_inj off).comp theta_inj))
end Keccak
end VirtualKeccak
#print axioms VirtualKeccak.split22
#print axioms VirtualKeccak.layer_circuit
