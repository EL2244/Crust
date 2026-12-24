import IncrementalProofs.BlockCube
/-! Arithmetic circuits counted by multiplicative depth d and number s of non-scalar products
(affine maps are free). -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs

/-- f is computed from inp with depth ≤ d and ≤ s products -/
inductive Nx (K : Type) [Field K] {T : Type} : ∀ {A : Type} [AddCommGroup A] [Module K A]
    {M : Type} [AddCommGroup M] [Module K M], (T → A) → ℕ → ℕ → (T → M) → Prop
  | aff {A : Type} [AddCommGroup A] [Module K A] {M : Type} [AddCommGroup M] [Module K M]
      (inp : T → A) (φ : A →ₗ[K] M) (c : M) (d s : ℕ) : Nx K inp d s fun t => φ (inp t) + c
  | mul0 (f g : T → K) : Nx K (fun t => (f t, g t)) 1 1 fun t => f t * g t
  | pair {A : Type} [AddCommGroup A] [Module K A] {M : Type} [AddCommGroup M] [Module K M]
      {M' : Type} [AddCommGroup M'] [Module K M'] {inp : T → A} {d s s' : ℕ} {f : T → M} {g : T → M'} :
      Nx K inp d s f → Nx K inp d s' g → Nx K inp d (s + s') fun t => (f t, g t)
  | comp {A : Type} [AddCommGroup A] [Module K A] {M : Type} [AddCommGroup M] [Module K M]
      {M' : Type} [AddCommGroup M'] [Module K M'] {inp : T → A} {d s d' s' : ℕ} {f : T → M} {g : T → M'} :
      Nx K inp d s f → Nx K f d' s' g → Nx K inp (d + d') (s + s') g

variable {K : Type} [Field K] {T A M M' : Type} [AddCommGroup A] [Module K A] [AddCommGroup M]
  [Module K M] [AddCommGroup M'] [Module K M'] {inp : T → A} {d s d' s' : ℕ}
namespace Nx
theorem of_eq {f g : T → M} (h : Nx K inp d s f) (e : ∀ t, f t = g t) : Nx K inp d s g := funext e ▸ h
theorem lin (φ : A →ₗ[K] M) : Nx K inp d s fun t => φ (inp t) := (aff inp φ 0 d s).of_eq (by simp)
theorem refl : Nx K inp d s inp := lin LinearMap.id
theorem const (c : M) : Nx K inp d s fun _ => c := (aff inp 0 c d s).of_eq (by simp)
theorem mono {f : T → M} (h : Nx K inp d s f) (hd : d ≤ d') (hs : s ≤ s') : Nx K inp d' s' f := by
  have := h.comp (refl (d := d' - d) (s := s' - s))
  rwa [Nat.add_sub_cancel' hd, Nat.add_sub_cancel' hs] at this
theorem map {f : T → M} (h : Nx K inp d s f) (φ : M →ₗ[K] M') : Nx K inp d s fun t => φ (f t) :=
  h.comp (lin (d := 0) (s := 0) φ)
theorem pull {T' : Type} (e : T' → T) {f : T → M} (h : Nx K inp d s f) :
    Nx K (fun t => inp (e t)) d s fun t => f (e t) := by
  induction h with
  | aff inp φ c d s => exact aff (fun t => inp (e t)) φ c d s
  | mul0 f g => exact mul0 _ _
  | pair _ _ a b => exact pair a b
  | comp _ _ a b => exact comp a b
theorem add {f g : T → M} (h : Nx K inp d s f) (h' : Nx K inp d s' g) :
    Nx K inp d (s + s') fun t => f t + g t := (h.pair h').map (LinearMap.fst K M M + LinearMap.snd K M M)
theorem smul {f : T → M} (c : K) (h : Nx K inp d s f) : Nx K inp d s fun t => c • f t :=
  h.map (c • LinearMap.id)
theorem mul {f g : T → K} (h : Nx K inp d s f) (h' : Nx K inp d s' g) :
    Nx K inp (d+1) (s + s' + 1) fun t => f t * g t := (h.pair h').comp (mul0 f g)
theorem app {ι : Type} {f : T → ι → M} (h : Nx K inp d s f) (i : ι) : Nx K inp d s fun t => f t i :=
  h.map (LinearMap.proj i)
theorem sum {ι : Type} (S : Finset ι) {f : ι → T → M} (h : ∀ i ∈ S, Nx K inp d s (f i)) :
    Nx K inp d (S.card * s) fun t => ∑ i ∈ S, f i t := by
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | insert i S hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    exact ((h i (by simp)).add (ih fun j hj => h j (by simp [hj]))).mono le_rfl (by omega)
theorem pi {ι : Type} [Fintype ι] {f : T → ι → M} (h : ∀ i, Nx K inp d s fun t => f t i) :
    Nx K inp d (Fintype.card ι * s) f :=
  (sum univ fun i _ => (h i).map (LinearMap.single K (fun _ => M) i)).of_eq fun t => by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
theorem pi0 {ι : Type} [Fintype ι] {f : T → ι → M} (h : ∀ i, Nx K inp 0 0 fun t => f t i) :
    Nx K inp 0 0 f := pi h
theorem comp0 {f : T → M} {g : T → M'} (h : Nx K inp 0 0 f) (h' : Nx K f d s g) : Nx K inp d s g := by
  simpa using h.comp h'
end Nx

/-- a scalar times a product of at most k factors, each of depth d and size s -/
def PF (K : Type) [Field K] [Module K A] (inp : T → A) (d s k : ℕ) (f : T → K) : Prop :=
  ∃ (c : K) (l : List (T → K)), l.length ≤ k ∧ (∀ g ∈ l, Nx K inp d s g) ∧ ∀ t, f t = c * l.prod t
namespace PF
variable {k k' : ℕ} {f g : T → K}
theorem of_eq (h : PF K inp d s k f) (e : ∀ t, f t = g t) : PF K inp d s k g := funext e ▸ h
theorem const (c : K) : PF K inp d s k fun _ => c := ⟨c, [], by simp, by simp, by simp⟩
theorem one (h : Nx K inp d s f) : PF K inp d s 1 f := ⟨1, [f], by simp, by simpa using h, by simp⟩
theorem mul : PF K inp d s k f → PF K inp d s k' g → PF K inp d s (k + k') fun t => f t * g t
  | ⟨x, l, a, b, c⟩, ⟨y, l', a', b', c'⟩ => ⟨x * y, l ++ l', by simp; omega,
      fun g hg => (List.mem_append.1 hg).elim (b g) (b' g), fun t => by
        simp only [c, c', List.prod_append, Pi.mul_apply]; ring⟩
theorem mono (hd : d ≤ d') (hs : s ≤ s') (h : k ≤ k') : PF K inp d s k f → PF K inp d' s' k' f
  | ⟨x, l, a, b, c⟩ => ⟨x, l, a.trans h, fun g hg => (b g hg).mono hd hs, c⟩
theorem prod {ι : Type} (S : Finset ι) {f : ι → T → K} (h : ∀ i ∈ S, Nx K inp d s (f i)) :
    PF K inp d s S.card fun t => ∏ i ∈ S, f i t := by
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | insert i S hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    exact ((one (h i (by simp))).mul (ih fun j hj => h j (by simp [hj]))).mono le_rfl le_rfl (by omega)
theorem comp {T' : Type} {inp' : T' → M} (e : T' → T) (h : Nx K inp' d' s' fun t => inp (e t)) :
    PF K inp d s k f → PF K inp' (d' + d) (s' + s) k fun t => f (e t)
  | ⟨x, l, a, b, c⟩ => ⟨x, l.map fun g t => g (e t), by simpa using a, fun g hg => by
      obtain ⟨g', h1, rfl⟩ := List.mem_map.1 hg; exact h.comp ((b g' h1).pull e), fun t => by
      simp [c, Pi.list_prod_apply, Function.comp_def]⟩
theorem tree (c : ℕ) : ∀ l : List (T → K), l.length ≤ 2 ^ c → (∀ g ∈ l, Nx K inp d s g) →
    Nx K inp (d + c) (l.length * s + (l.length - 1)) l.prod := by
  induction c with
  | zero =>
    intro l h1 h2
    match l, h1, h2 with
    | [], _, _ => exact Nx.const 1
    | [g], _, h2 => simpa using h2
  | succ c ih =>
    intro l h1 h2
    by_cases h : l.length ≤ 2 ^ c
    · exact (ih l h h2).mono (by omega) le_rfl
    · have p : 0 < 2 ^ c := by positivity
      rw [pow_succ] at h1
      have a := ih (l.take (2^c)) (by simp) fun g hg => h2 g (List.mem_of_mem_take hg)
      have b := ih (l.drop (2^c)) (by simp; omega) fun g hg => h2 g (List.mem_of_mem_drop hg)
      have e : l.length = (l.take (2^c)).length + (l.drop (2^c)).length := by simp; omega
      have e1 : 0 < (l.take (2^c)).length := by simp only [List.length_take]; omega
      have e2 : 0 < (l.drop (2^c)).length := by simp only [List.length_drop]; omega
      refine ((a.mul b).mono le_rfl (by rw [e, add_mul]; omega)).of_eq fun t => ?_
      rw [← Pi.mul_apply, List.prod_take_mul_prod_drop]
/-- balanced product tree -/
theorem nx : PF K inp d s k f → Nx K inp (d + Nat.clog 2 k) (k * s + k) f
  | ⟨x, l, a, b, c⟩ => (((tree _ l (a.trans (Nat.le_pow_clog (by norm_num) k)) b).smul x).mono le_rfl
      (by have := Nat.mul_le_mul_right s a; omega)).of_eq fun t => (c t).symm
end PF

variable [Fintype K] {lam : ℕ}
/-- the extension has a circuit -/
def PM.X {dx n' n : ℕ} {f : Row lam n' → Row lam n} (φ : PM K dx f) (d s : ℕ) : Prop :=
  Nx K (toB n') d s fun p => toB n (φ.fx p)
def PH.X {dx n : ℕ} {h : Row lam n → Blk lam} (φ : PH K dx h) (d s : ℕ) : Prop := Nx K (toB n) d s φ.hx
theorem nx_fst {n : ℕ} : Nx K (toB (n+1)) 0 0 fun p : Pt K lam (n+1) => p.1 :=
  Nx.pi0 fun i => (Nx.refl.app (Fin.castAdd _ i)).of_eq fun _ => Fin.append_left _ _ i
theorem nx_snd {n : ℕ} : Nx K (toB (n+1)) 0 0 fun p : Pt K lam (n+1) => toB n p.2 :=
  Nx.pi0 fun i => (Nx.refl.app (Fin.natAdd lam i)).of_eq fun _ => Fin.append_right _ _ i
theorem nx_cons {n : ℕ} {a : T → Fin lam → K} {b : T → Pt K lam n} (ha : Nx K inp d s a)
    (hb : Nx K inp d s' fun t => toB n (b t)) : Nx K inp d (s + s') fun t => toB (n+1) (a t, b t) :=
  (ha.pair hb).comp (Nx.pi0 fun i => by
    refine Fin.addCases (m := lam) (n := bits lam n) (fun i => ?_) (fun i => ?_) i
    · exact ((Nx.lin (LinearMap.fst K _ _)).app i).of_eq fun t => (Fin.append_left _ _ i).symm
    · exact ((Nx.lin (LinearMap.snd K _ _)).app i).of_eq fun t => (Fin.append_right _ _ i).symm)
theorem PM.X.up {dx n' n : ℕ} {f : Row lam n' → Row lam n} {φ : PM K dx f} (h : φ.X d s) : φ.up.X d s := by
  have := nx_cons (b := fun p : Pt K lam (n'+1) => φ.fx p.2) (nx_fst.mono (Nat.zero_le d) le_rfl)
    (nx_snd.comp0 (Nx.pull (fun p : Pt K lam (n'+1) => p.2) h))
  rwa [zero_add] at this
theorem PH.X.graph {dx n : ℕ} {h : Row lam n → Blk lam} {φ : PH K dx h} (x : φ.X d s) : φ.graph.X d s :=
  nx_cons (s' := 0) x Nx.refl
theorem PH.X.shear [CharP K 2] {dx n : ℕ} {h : Row lam n → Blk lam} {φ : PH K dx h} (x : φ.X d s) :
    φ.shear.X d s := by
  have := nx_cons ((nx_fst.mono (Nat.zero_le d) le_rfl).add
    (nx_snd.comp0 (Nx.pull (fun p : Pt K lam (n+1) => p.2) x))) (nx_snd.mono (Nat.zero_le d) le_rfl)
  rwa [zero_add] at this

/-- a tensor weight -/
def Tens : ∀ n, (Row lam n → K) → Prop
  | 0, _ => True
  | n+1, W => ∃ (θ : Ten K lam) (W' : Row lam n → K), Tens n W' ∧ ∀ p, W p = tw θ p.1 * W' p.2
#print axioms PF.nx
end IncrementalProofs
