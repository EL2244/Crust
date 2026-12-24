import ExactSeeds.SlotRuns.Witness.ControlsBundles
/-! # Top coefficients of sharings

The points of a bundle with no cover lie on a polynomial of degree at most `2f + κ - 1`. Its top coefficient multiplies the top
coefficients of the factors of each product. A mask has degree `f` only and does not reach it. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine Polynomial
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open SeedEngine.Proof

section General
variable {H R : Type} [CommRing R] {π : Points H R} {n m : ℕ} {y y' : H → R} {v v' : R}
/-- The points `y` lie on a polynomial of degree at most `n` whose coefficient of degree `n` is `v`. -/
def Leads (π : Points H R) (n : ℕ) (y : H → R) (v : R) : Prop :=
  ∃ g : R[X], g.natDegree ≤ n ∧ g.coeff n = v ∧ ∀ j, g.eval (π.x j) = y j
theorem coeff_zeros {ι : Type} (x : ι → R) (a : R) (s : Finset ι) :
    (SeedEngine.Interp.zeros x a s).coeff #s = ∏ u ∈ s, Ring.inverse (a - x u) := by
  have := coeff_prod_of_natDegree_le (s := s) (fun u => (X - C (x u)) * C (Ring.inverse (a - x u))) 1
    fun u _ => (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)
  rw [mul_one] at this
  exact this.trans (prod_congr rfl fun u _ => by simp [coeff_mul_C])
namespace Leads
theorem congr (h : Leads π n y v) (hy : ∀ j, y j = y' j) (hv : v = v') : Leads π n y' v' := funext hy ▸ hv ▸ h
theorem low {a : R} (h : π.Shares a Set.univ m y v) (l : m < n) : Leads π n y 0 :=
  let ⟨g, h1, _, h3⟩ := h
  ⟨g, h1.trans l.le, coeff_eq_zero_of_natDegree_lt (h1.trans_lt l), fun j => h3 j trivial⟩
theorem zero : Leads π n (fun _ => 0) 0 := ⟨0, by simp, by simp, by simp⟩
theorem add (h : Leads π n y v) (h' : Leads π n y' v') : Leads π n (fun j => y j + y' j) (v + v') :=
  let ⟨g, h1, h2, h3⟩ := h
  let ⟨g', h1', h2', h3'⟩ := h'
  ⟨g + g', natDegree_add_le_of_degree_le h1 h1', by rw [coeff_add, h2, h2'], fun j => by rw [eval_add, h3, h3']⟩
theorem mul (h : Leads π n y v) (h' : Leads π m y' v') : Leads π (n + m) (fun j => y j * y' j) (v * v') :=
  let ⟨g, h1, h2, h3⟩ := h
  let ⟨g', h1', h2', h3'⟩ := h'
  ⟨g * g', natDegree_mul_le.trans (add_le_add h1 h1'), by rw [coeff_mul_add_eq_of_natDegree_le h1 h1', h2, h2'],
    fun j => by rw [eval_mul, h3, h3']⟩
theorem const_mul (c : R) (h : Leads π n y v) : Leads π n (fun j => c * y j) (c * v) :=
  let ⟨g, h1, h2, h3⟩ := h
  ⟨C c * g, (natDegree_C_mul_le _ _).trans h1, by rw [coeff_C_mul, h2], fun j => by rw [eval_mul, eval_C, h3]⟩
theorem sum {ι : Type} (t : Finset ι) {y : ι → H → R} {v : ι → R} (h : ∀ i ∈ t, Leads π n (y i) (v i)) :
    Leads π n (fun j => ∑ i ∈ t, y i j) (∑ i ∈ t, v i) := by
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem zeros {ι : Type} (x : ι → R) (a : R) (s : Finset ι) :
    Leads π #s (fun j => ∏ u ∈ s, (π.x j - x u) * Ring.inverse (a - x u)) (∏ u ∈ s, Ring.inverse (a - x u)) :=
  ⟨_, SeedEngine.Interp.natDegree_zeros x a s, coeff_zeros x a s, fun _ => SeedEngine.Interp.eval_zeros ..⟩
/-- The points of `n + 1` holders give the coefficient of degree `n`. -/
theorem read (h : Leads π n y v) {T : Finset H} (l : #T = n + 1) : ∑ j ∈ T, Across.top π T j * y j = v := by
  obtain ⟨g, h1, rfl, h3⟩ := h
  rw [SeedEngine.Interp.eq_through π.x T (π.apart_on T) g (by omega), SeedEngine.Interp.through, finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_mul_C, h3, show n = #(T.erase j) by rw [card_erase_of_mem hj]; omega, coeff_zeros, Across.top]
end Leads
/-- The top coefficient of the sharing at `a` with the value `v` and the points `y` on `B`. -/
def lead (π : Points H R) (a : R) (B : Finset H) (v : R) (y : H → R) : R :=
  (∏ u ∈ B, Ring.inverse (a - π.x u)) * v + ∑ l ∈ B, y l * (Ring.inverse (π.x l - a) * ∏ u ∈ B.erase l, Ring.inverse (π.x l - π.x u))
theorem leads_fill (a : R) (B : Finset H) (v : R) (y : H → R) : Leads π #B (π.fill a B v y) (lead π a B v y) := by
  refine (((Leads.zeros π.x a B).const_mul v).add (Leads.sum B fun l hl => Leads.const_mul (y l) (n := #B) ?_)).congr (fun _ => rfl)
    (congrArg (· + _) (mul_comm _ _))
  have := (Leads.zeros (π := π) (fun _ : Unit => a) (π.x l) univ).mul (Leads.zeros π.x (π.x l) (B.erase l))
  rw [card_univ, Fintype.card_unit, add_comm, card_erase_add_one hl] at this
  simpa [Points.phi] using this
end General

variable {Γ : Profile} {G : Engine Γ}
/-- The top coefficients of all sharings. They read the values and the points of `C⁺`. -/
def Dealt.lead (d : Dealt G) : G.Wires := fun c w s => Witness.lead (G.pts c) ((G.slots c).a s) G.plus.1 (G.up c (d.val c w)) (d.named · c w s)
/-- The top coefficient of `I_s`. -/
def slotLead (G : Engine Γ) (c : Rg) (s : G.Sl) : G.P c := ∏ t ∈ univ.erase s, Ring.inverse ((G.slots c).a s - (G.slots c).a t)
theorem slotLead_unit (c : Rg) (s : G.Sl) : IsUnit (slotLead G c s) :=
  IsUnit.prod_iff.2 fun _ h => ((G.slots c).apart _ _ (ne_of_mem_erase h).symm).ringInverse
section Fetch
variable {y : G.H → G.Hand} {v : G.Hand} (l : ∀ w, Leads G.ptsP Γ.f (fun j => (y j).wire .short w) (v.wire .short w)) (s : G.Seen)
include l
theorem leads_shifts (P h i) : Leads G.ptsP Γ.f (fun j => s.shifts (y j) P h i) (s.shifts v P h i) := by
  have one {m} (e : G.H → Vec m Fp) (e' : Vec m Fp) (l : ∀ k, Leads G.ptsP Γ.f (e · k) (e' k)) (w) :
      Leads G.ptsP Γ.f (fun j => pick (e j) w h i) (pick e' w h i) := by
    unfold pick; split_ifs
    exacts [l _, .zero]
  have lin {m} (e : G.H → Vec m Fp) (e' : Vec m Fp) (l : ∀ k, Leads G.ptsP Γ.f (e · k) (e' k)) (a b k) :
      Leads G.ptsP Γ.f (fun j => ringMul a (e j) b k) (ringMul a e' b k) := .sum _ fun _ _ => (l _).const_mul _
  have two (k) := lin _ _ (fun k => l (.key₂ k)) (fun e => (s.c e : Fp)) (Fin.divNat k) (Fin.modNat k)
  have one' (k) := lin _ _ (fun k => l (.key₁ k)) (fun e => (s.c e : Fp)) (Fin.divNat k) (Fin.modNat k)
  cases P
  exacts [one (fun j => scale s.c fun k => (y j).wire .short (.key₂ k)) (scale s.c fun k => v.wire .short (.key₂ k)) two 64,
    one (fun j => keptOf (scale s.c fun k => (y j).wire .short (.key₁ k))) (keptOf (scale s.c fun k => v.wire .short (.key₁ k)))
      (fun _ => one' _) 32,
    one (fun j => freshOf (scale s.c fun k => (y j).wire .short (.key₁ k))) (freshOf (scale s.c fun k => v.wire .short (.key₁ k)))
      (fun _ => one' _) 32]
theorem leads_inner (x h) : Leads G.ptsP (2 * Γ.f) (fun j => s.inner (y j) x h) (s.inner v x h) :=
  .sum _ fun _ _ => two_mul Γ.f ▸ (l _).mul (leads_shifts l s ..)
end Fetch

variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {n : Fin G.room}
variable (t₀ d u n) in
/-- The top coefficient of a bundle modulo `p` with no cover: the forms of Fetch on the top coefficients of their wires. It reads no
stream. -/
def leadForm : Fp :=
  ∑ s, slotLead G .short s * u.joined t₀ .short n (fun a x => (u.seen a).cross ⟨(d.lead · · s), 0⟩ false .short x) s
/-- The coefficient of degree `#T - 1` of the polynomial through the points `y` of `T`. -/
def topOf (T : Finset G.H) (y : G.H → Fp) : Fp := ∑ j ∈ T, Across.top G.ptsP T j * y j
/-- The bare points of `2f + κ` holders give this coefficient. -/
theorem top_bare (f : 1 ≤ Γ.f) (p : ∀ x, G.packs .short x → Packable Γ .short x) {T : Finset G.H} (l : #T = 2 * Γ.f + G.kappa) :
    topOf T (fun j => bare A t₀ (d.at (some j)) t u j .short n) = leadForm t₀ d u n := by
  have := kappa_pos (G := G)
  refine Leads.read (n := #(univ.erase G.base) + 2 * Γ.f) (.sum _ fun s _ => ?_)
    (by rw [card_erase_of_mem (mem_univ _), card_univ]; change _ = G.kappa - 1 + _ + 1; omega)
  rw [card_erase_of_mem (mem_univ _), ← card_erase_of_mem (mem_univ s)]
  refine (Leads.zeros (G.slots .short).a _ (univ.erase s)).mul (.sum _ fun y hy => .const_mul _ ?_)
  obtain ⟨hy, home⟩ := mem_filter.1 hy
  obtain ⟨a, x⟩ := y
  match x, p _ (mem_bundle.1 hy).1.2 with
  | .fetch x h, _ =>
    refine ((leads_inner (y := fun j => d.hand t (u.seen a).tag (some j) s) (v := ⟨(d.lead · · s), 0⟩)
      (fun w => G.plus.2 ▸ leads_fill ..) (u.seen a) x h).add (.low (lies_less (laid d t (u.seen a).tag s) A (u.seen a) .short (.fetch x h) 0)
      (by omega))).congr (fun j => ?_) (add_zero _)
    exact congrArg (· + _) (if_pos home).symm
end ExactSeeds.SlotRuns.Witness
