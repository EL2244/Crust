import Pingo.Relation.Statement.Equations
import Pingo.Relation.Proof.Entries

/-! # The claim commutes with ring maps, is affine in the shared values, and carries points -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores

section Maps
variable {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (r : Row) (P : Public) (s : Shared R)

theorem map_whole (κ : Fin 128 → R) (m : Fin 256) : whole (fun t => φ (κ t)) m = φ (whole κ m) := by
  unfold whole; split_ifs <;> simp

theorem map_spin (c : Fin 256 → ℤ) (x : Fin 256 → R) (k : Fin 256) : spin c (fun i => φ (x i)) k = φ (spin c x k) := by
  simp only [spin, map_sum, map_mul, map_intCast]

@[simp] theorem map_kappa (t) : (s.map φ).kappa t = φ (s.kappa t) := rfl
@[simp] theorem map_leaf (t) : (s.map φ).leaf t = φ (s.leaf t) := rfl
@[simp] theorem map_later (t) : (s.map φ).later t = φ (s.later t) := rfl
@[simp] theorem map_sums (t) : (s.map φ).sums t = φ (s.sums t) := rfl
theorem map_a (t) : (s.map φ).a t = φ (s.a t) := rfl
theorem map_e (l) : (s.map φ).e l = φ (s.e l) := by
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [Shared.e]
theorem map_rank : (s.map φ).rank P = φ (s.rank P) := by simp [Shared.rank, map_ofNat]
theorem map_kc (k) : (s.map φ).kc P k = φ (s.kc P k) := by
  rw [Shared.kc, Shared.kc, ← map_spin]; congr 1; exact funext (map_whole φ s.kappa)
theorem map_key (k) : (s.map φ).key P k = φ (s.key P k) := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [Shared.key, Fin.snoc_last, map_later]
  · simp only [Shared.key, Fin.snoc_castSucc, map_kc]
theorem map_form (k) : (s.map φ).form P k = φ (s.form P k) := by
  rw [Shared.form, Shared.form, ← map_spin]; congr 1; exact funext (map_kc φ P s)
theorem map_beta (l) : (s.map φ).beta l = φ (s.beta l) := by simp [Shared.beta, map_ofNat]
theorem map_score : (s.map φ).score P = φ (s.score P) := by
  simp only [Shared.score, map_beta, map_later, map_sub, map_add, map_sum, map_mul, map_pow, map_ofNat, map_natCast]
theorem map_lastRank : (s.map φ).lastRank = φ s.lastRank := by simp [Shared.lastRank, map_e]
theorem map_lastRadius : (s.map φ).lastRadius = φ s.lastRadius := by simp [Shared.lastRadius, map_e]

theorem map_left (ρ) : left r P (s.map φ) ρ = φ (left r P s ρ) := by
  cases ρ <;> simp only [left, map_a, map_rank, map_lastRank, map_lastRadius, map_key, map_e, map_beta, map_later, map_add,
    map_mul, map_sub, map_pow, map_sum, map_ofNat, map_one, map_natCast]

theorem map_right (ρ) : right r P (s.map φ) ρ = φ (right r P s ρ) := by
  cases ρ <;> simp only [right, map_a, map_score, map_key, map_e, map_beta, map_later, map_add,
    map_mul, map_pow, map_sum, map_ofNat, map_natCast, map_intCast]

theorem map_xs (last : R) : xs P (s.map φ) (φ last) = (xs P s last).map φ := by
  simp only [xs, List.map_append, List.map_ofFn, List.map_cons, List.map_nil, map_later, map_rank, Function.comp_def,
    ← map_e, ← map_beta]
  rfl

theorem map_ys (γ : Rule → R) : ys P (s.map φ) (φ ∘ γ) = (ys P s γ).map φ := by
  simp only [ys, List.map_append, List.map_ofFn, List.map_cons, List.map_nil, map_later, map_rank, Function.comp_def,
    map_e, map_beta, map_a, map_key, map_form, map_lastRank, map_lastRadius, map_add, map_mul, map_sub, map_sum, map_neg,
    map_ofNat, map_zero, map_intCast, apply_ite φ, map_one]

theorem getD_map (l : List R) (p : ℕ) : (l.map φ).getD p 0 = φ (l.getD p 0) := by
  rw [← map_zero φ, List.getD_map]

theorem map_Z (γ : Rule → R) : Z r P (s.map φ) (φ ∘ γ) = φ (Z r P s γ) := by
  simp only [Z, Function.comp_def, map_later, map_e, map_beta, map_score, map_add, map_mul, map_sub, map_sum, map_pow,
    map_ofNat, map_one, map_natCast]
end Maps

theorem maps_holds : Maps := fun R R' _ _ φ r P s γ last =>
  ⟨fun ρ => ⟨map_left φ r P s ρ, map_right φ r P s ρ⟩, map_score φ P s,
    fun p => ⟨by rw [X, X, map_xs, getD_map], by rw [Y, Y, map_ys, getD_map]⟩, map_Z φ r P s γ,
    fun v => by ext <;> simp [Sent.unmasked, Shared.map]⟩

theorem holds_iff_residue {R : Type} [CommRing R] (r : Row) (P : Public) (s : Shared R) :
    Holds r P s ↔ ∀ ρ, residue r P s ρ = 0 := forall_congr' fun _ => sub_eq_zero.symm

theorem Holds.map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {r : Row} {P : Public} {s : Shared R}
    (h : Holds r P s) : Holds r P (s.map φ) := fun ρ => by rw [map_left, map_right, h ρ]

section Affine
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {A : Submodule K R}

/-- The ring elements whose products keep a submodule. -/
def keeps (A : Submodule K R) : Subring R where
  carrier := {w | ∀ x ∈ A, w * x ∈ A}
  mul_mem' ha hb x hx := by rw [mul_assoc]; exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' ha hb x hx := by rw [add_mul]; exact A.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by rw [zero_mul]; exact A.zero_mem
  neg_mem' ha x hx := by rw [neg_mul]; exact A.neg_mem (ha x hx)

theorem keeps_mul {w x : R} (hw : w ∈ keeps A) (hx : x ∈ A) : w * x ∈ A := hw x hx
theorem mul_keeps {w x : R} (hx : x ∈ A) (hw : w ∈ keeps A) : x * w ∈ A := by rw [mul_comm]; exact hw x hx
theorem keeps_mem (h : 1 ∈ A) {w : R} (hw : w ∈ keeps A) : w ∈ A := by simpa using hw 1 h
theorem map_keeps (k : K) : algebraMap K R k ∈ keeps A := fun x hx => by
  rw [← Algebra.smul_def]; exact A.smul_mem k hx

theorem getD_mem {l : List R} (h : ∀ x ∈ l, x ∈ A) (p : ℕ) : l.getD p 0 ∈ A := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[p]? with
  | none => exact A.zero_mem
  | some x => exact h x (List.mem_of_getElem? e)

theorem spin_mem (c : Fin 256 → ℤ) {x : Fin 256 → R} (h : ∀ k, x k ∈ A) (k : Fin 256) : spin c x k ∈ A :=
  A.sum_mem fun e _ => keeps_mul (intCast_mem _ _) (h e)
end Affine

theorem affine_holds : Affine := fun K R _ _ _ A r P s γ last h1 ⟨hk, hl, ht, hs⟩ hlast => by
  have num (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R) ∈ keeps A := ofNat_mem _ n
  have w (ρ) : (algebraMap K R ∘ γ) ρ ∈ keeps A := map_keeps _
  generalize algebraMap K R ∘ γ = g at w
  have ha (t) : s.a t ∈ A := hl _
  have he (l) : s.e l ∈ A := by
    refine Fin.cases ?_ (fun l => ?_) l
    · exact A.sub_mem h1 (A.sum_mem fun l _ => ht _)
    · exact ht _
  have hr : s.rank P ∈ A := A.sub_mem (A.add_mem (hl _) (keeps_mem h1 (intCast_mem _ _)))
    (keeps_mul (pow_mem (num 2) _) (ht _))
  have hkc (k) : s.kc P k ∈ A := spin_mem _ (fun m => by
    unfold whole; split_ifs
    exacts [hk _, A.neg_mem (hk _), A.zero_mem]) k
  have hkey (k) : s.key P k ∈ A := by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa only [Shared.key, Fin.snoc_last] using ht _
    · simpa only [Shared.key, Fin.snoc_castSucc] using hkc k
  have hf (k) : s.form P k ∈ A := spin_mem _ hkc k
  have hb (l) : s.beta l ∈ A := A.sub_mem (hs l) (keeps_mul (num 2) (ht _))
  have hn : s.score P ∈ A := A.sub_mem (A.add_mem (keeps_mem h1 (natCast_mem _ _))
    (A.sum_mem fun l _ => keeps_mul (pow_mem (num 2) _) (hb l))) (keeps_mul (pow_mem (num 2) _) (ht _))
  have hR : s.lastRank ∈ A := A.sum_mem fun l _ => mul_keeps (he l) (sub_mem (natCast_mem _ _) (one_mem _))
  have hH : s.lastRadius ∈ A := A.sum_mem fun l _ => mul_keeps (he l) (natCast_mem _ _)
  have four (ρ) : 4 * g ρ ∈ keeps A := mul_mem (num 4) (w ρ)
  have pads : 4 * (g .r5 + g .r6) ∈ keeps A := mul_mem (num 4) (add_mem (w _) (w _))
  have bt : (4 * (r.Bt : R) ^ 2) ∈ keeps A := mul_mem (num 4) (pow_mem (natCast_mem _ _) _)
  refine ⟨fun p => ⟨getD_mem ?_ _, getD_mem ?_ _⟩, ?_⟩
  · simp only [xs, List.forall_mem_append, List.forall_mem_ofFn_iff, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hk⟩, ht _⟩, fun _ => ht _⟩, fun _ => ht _⟩, fun _ => ht _⟩, fun _ => ht _⟩, fun _ => ht _⟩,
      ht _, ht _, ht _⟩, he⟩, hb⟩, hr, ht _, hlast⟩
  · simp only [ys, List.forall_mem_append, List.forall_mem_ofFn_iff, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    have pos (ρ e) : g ρ * s.later e ∈ A := keeps_mul (w ρ) (ht e)
    have neg (ρ e) : -g ρ * s.later e ∈ A := keeps_mul (neg_mem (w ρ)) (ht e)
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun t => ?_, fun t => ?_⟩, keeps_mul pads (ht _)⟩, fun _ => pos _ _⟩, fun _ => neg _ _⟩,
      fun _ => neg _ _⟩, fun _ => pos _ _⟩, fun _ => neg _ _⟩, pos _ _, pos _ _, pos _ _⟩,
      fun l => keeps_mul (w _) (he l)⟩, fun l => keeps_mul (w _) (hb l)⟩, keeps_mul (four _) (A.sub_mem hR hr),
      A.add_mem (keeps_mul (four _) (A.sub_mem hH (ht _))) (pos _ _), A.zero_mem⟩
    · exact A.add_mem (keeps_mul (four _) (ha t))
        (keeps_mul (w _) (A.sum_mem fun i _ => keeps_mul (intCast_mem _ _) (hkey i)))
    · refine keeps_mul pads (keeps_mul ?_ (hf _))
      split_ifs
      exacts [one_mem _, num 2]
  · have m (ρ) : g ρ ∈ A := keeps_mem h1 (w ρ)
    refine A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.sub_mem (A.sub_mem
      (keeps_mul (w _) ?_) (m _)) (m _)) (keeps_mul (w _) ?_)) (keeps_mul (w _) ?_)) (keeps_mul (w _) (ht _)))
      (keeps_mul (w _) ?_)) (keeps_mul (w _) ?_)) (A.sum_mem fun l _ => keeps_mul (w _) (he l)))
      (A.sum_mem fun l _ => keeps_mul (w _) (hb l))
    · exact A.add_mem (keeps_mem h1 (mul_mem (num 4) (pow_mem (num 8200) _))) h1
    · exact A.add_mem (keeps_mem h1 bt) h1
    · exact A.sub_mem (A.sub_mem (keeps_mem h1 bt) (keeps_mul (num 8) (ht _))) h1
    · exact A.sub_mem (A.sub_mem (ht _) (keeps_mul (pow_mem (num 2) _) hn)) (keeps_mem h1 (natCast_mem _ _))
    · exact A.sub_mem (keeps_mem h1 (pow_mem (natCast_mem _ _) _)) (ht _)

/-- The families of points with a value that lie on one polynomial of degree at most `d`. -/
def sharing {T : ℕ} {F : Type} [Field F] (π : Places T F) (S : Finset (Fin T)) (d : ℕ) :
    Submodule F (Option (Fin T) → F) where
  carrier := {g | π.Shares S d (fun j => g (some j)) (g none)}
  add_mem' := fun ⟨g, a, b, c⟩ ⟨g', a', b', c'⟩ =>
    ⟨g + g', (Polynomial.degree_add_le _ _).trans (max_le a a'), by simp [b, b'], fun j hj => by simp [c j hj, c' j hj]⟩
  zero_mem' := shares_const π 0
  smul_mem' := fun k _ ⟨g, a, b, c⟩ =>
    ⟨k • g, (Polynomial.degree_smul_le _ _).trans a, by simp [b], fun j hj => by simp [c j hj]⟩

theorem carries_holds : Carries := fun T F _ π S d r P y s γ ly last h hl => by
  let all : Option (Fin T) → Shared F := fun o => o.elim s y
  let s' : Shared (Option (Fin T) → F) :=
    ⟨fun t o => (all o).kappa t, fun e o => (all o).leaf e, fun e o => (all o).later e, fun l o => (all o).sums l⟩
  let l' : Option (Fin T) → F := fun o => o.elim last ly
  have A := affine_holds F _ (sharing π S d) r P s' γ l' (shares_const π 1) ⟨h.kappa, h.leaf, h.later, h.sums⟩ hl
  have M (o) := maps_holds _ _ (Pi.evalRingHom (fun _ : Option (Fin T) => F) o) r P s'
    (algebraMap F (Option (Fin T) → F) ∘ γ) l'
  have es (o) : s'.map (Pi.evalRingHom (fun _ : Option (Fin T) => F) o) = all o := Shared.ext rfl rfl rfl rfl
  have eg (o) : Pi.evalRingHom (fun _ : Option (Fin T) => F) o ∘ (algebraMap F (Option (Fin T) → F) ∘ γ) = γ := rfl
  simp only [es, eg, Pi.evalRingHom_apply] at M
  have hx (o p) : X P (all o) (l' o) p = X P s' l' p o := ((M o).2.2.1 p).1
  have hy (o p) : Y P (all o) γ p = Y P s' (algebraMap F (Option (Fin T) → F) ∘ γ) p o := ((M o).2.2.1 p).2
  have hz (o) : Z r P (all o) γ = Z r P s' (algebraMap F (Option (Fin T) → F) ∘ γ) o := (M o).2.2.2.1
  refine ⟨fun p => ⟨?_, ?_⟩, ?_⟩
  · have := (A.1 p).1
    rw [show X P s last p = _ from hx none p, show (fun j => X P (y j) (ly j) p) = _ from funext fun j => hx (some j) p]
    exact this
  · have := (A.1 p).2
    rw [show Y P s γ p = _ from hy none p, show (fun j => Y P (y j) γ p) = _ from funext fun j => hy (some j) p]
    exact this
  · have := A.2
    rw [show Z r P s γ = _ from hz none, show (fun j => Z r P (y j) γ) = _ from funext fun j => hz (some j)]
    exact this

/-- The checkers' points of `X`, `Y` and `Z`, from sent values and pieces, share the claim on the integers behind the sent values. -/
theorem claim_points {T f : ℕ} {F : Type} [Field F] (π : Places T F) (r : Row) (P : Public) (i : Fin T)
    (p : Shared (Sets T f → ℤ)) (v : Sent) (γ : Rule → F) (q : Sets T f → F) :
    (∀ k, π.Shares univ f (fun j => X P (points π i p v j) (π.point q j) k) (X P ((values i p v).map Int.cast) (value q) k) ∧
      π.Shares univ f (fun j => Y P (points π i p v j) γ k) (Y P ((values i p v).map Int.cast) γ k)) ∧
    π.Shares univ f (fun j => Z r P (points π i p v j) γ) (Z r P ((values i p v).map Int.cast) γ) :=
  carries_holds T F π univ f r P _ _ γ _ _ (pointsShare_holds T f F π i p v) (shares_point π q)

end Pingo.Relation
