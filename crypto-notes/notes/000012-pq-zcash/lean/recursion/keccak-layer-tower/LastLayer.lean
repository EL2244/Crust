import CallSystem
import Instances
import StateRestoration
import ErrorTermCertificates

/-! The Keccak circuit inside the oracle proof, at the commitment parameters of the example in Section C. -/
open Finset Polynomial
namespace VirtualKeccak
open LayeredSumcheck.AndLayerRounds (Circ)
open StateRestoration

/-- a call system with M affine equations in blocks and outputs -/
structure Stmt (N M : ℕ) where
  S : Calls N St
  A : Fin M → ((Fin N → Fin 1344 → K) × (Fin N → St)) →ₗ[K] K
  o : Fin M → K

def Stmt.Solves {N M : ℕ} (st : Stmt N M) (m : Fin N → Fin 1344 → K) : Prop :=
  ∀ j, st.A j (m, st.S.out keccakF pad m) = st.o j

/-- linear read-outs from the q wires at the last depth -/
structure Reads (q N : ℕ) where
  one : (Fin q → K) →ₗ[K] K
  jun : (Fin q → K) →ₗ[K] (Fin N × Fin 1 → St)
  vin : (Fin q → K) →ₗ[K] (Fin N → St)
  vout : (Fin q → K) →ₗ[K] (Fin N → St)

/-- the equations: the constant wire, junctions, capacity bits, and those of the statement -/
abbrev Ix (N M : ℕ) := Unit ⊕ ((Fin N × Fin 1) × (ZMod 5 × ZMod 64) × ZMod 5) ⊕
  (Fin N × {p : (ZMod 5 × ZMod 64) × ZMod 5 // 1344 ≤ place p.1 p.2}) ⊕ Fin M

variable {q N M : ℕ} (ro : Reads q N) (st : Stmt N M)

/-- the input of call l minus its start state -/
def Reads.diff (l : Fin N) : (Fin q → K) →ₗ[K] St :=
  .proj l ∘ₗ ro.vin - (st.S.par l).elim (ro.one.smulRight (st.S.k l)) fun l' => .proj l' ∘ₗ ro.vout
/-- the blocks -/
def Reads.msg : (Fin q → K) →ₗ[K] (Fin N → Fin 1344 → K) := .pi fun l => .pi fun i =>
  LinearMap.proj ((i / 64 % 5 : ℕ) : ZMod 5) ∘ₗ .proj (((i / 320 : ℕ) : ZMod 5), ((i % 64 : ℕ) : ZMod 64)) ∘ₗ ro.diff st l
def Reads.eqn : Ix N M → (Fin q → K) →ₗ[K] K
  | .inl _ => ro.one
  | .inr (.inl (c, r, x)) => LinearMap.proj x ∘ₗ .proj r ∘ₗ .proj c ∘ₗ ro.jun
  | .inr (.inr (.inl (l, p))) => LinearMap.proj p.1.2 ∘ₗ .proj p.1.1 ∘ₗ ro.diff st l
  | .inr (.inr (.inr j)) => st.A j ∘ₗ (ro.msg st).prod ro.vout
def Stmt.rhs : Ix N M → K
  | .inl _ => 1
  | .inr (.inr (.inr j)) => st.o j
  | _ => 0
noncomputable def Reads.Λ (e : Fin (Fintype.card (Ix N M))) := ro.eqn st ((Fintype.equivFin _).symm e)
noncomputable def Stmt.d (e : Fin (Fintype.card (Ix N M))) := st.rhs ((Fintype.equivFin _).symm e)

lemma diff_eq {u} (h : ro.one u = 1) (l) : ro.diff st l u = ro.vin u l - st.S.start (ro.vout u) l := by
  unfold Reads.diff Calls.start
  cases st.S.par l <;> simp [h]

lemma eqs_iff (u) : (∀ e, ro.Λ st e u = st.d e) ↔ (ro.one u = 1 ∧ ro.jun u = 0) ∧
    (∀ l r x, 1344 ≤ place r x → ro.diff st l u r x = 0) ∧ ∀ j, st.A j (ro.msg st u, ro.vout u) = st.o j := by
  rw [show (∀ e, ro.Λ st e u = st.d e) ↔ ∀ i, ro.eqn st i u = st.rhs i from
    (Fintype.equivFin _).symm.forall_congr_right (q := fun i => ro.eqn st i u = st.rhs i)]
  refine ⟨fun h => ⟨⟨h (.inl ()), funext fun c => funext fun r => funext fun x => h (.inr (.inl (c, r, x)))⟩,
    fun l r x p => h (.inr (.inr (.inl (l, ⟨(r, x), p⟩)))), fun j => h (.inr (.inr (.inr j)))⟩, ?_⟩
  rintro ⟨⟨a, b⟩, c, d⟩ (_ | ⟨l, r, x⟩ | ⟨l, p⟩ | j)
  exacts [a, congrFun (congrFun (congrFun b l) r) x, c l _ _ p.2, d j]

/-- The circuit of keccak24_system, with the equations above: a witness reads out a solution, and every solution
is read out by a witness. -/
theorem keccak24_equations {I : Type} [Fintype I] (N M n : ℕ) (m2 : ℕ → ℕ) (hn : N * 3200 ≤ n * Fintype.card I) :
    ∃ (q : ℕ) (C : Circ K I (1 + 3200 * N) q) (ro : Reads q N), (∀ f, C.total f = ∑ t ∈ range 8, f n (m2 t)) ∧
      ∀ st : Stmt N M, (∀ w, (∀ e, ro.Λ st e (C.eval w) = st.d e) → st.Solves (ro.msg st (C.eval w))) ∧
        ∀ m, st.Solves m → ∃ w, (∀ e, ro.Λ st e (C.eval w) = st.d e) ∧ ro.msg st (C.eval w) = m := by
  obtain ⟨e⟩ := layout N
  obtain ⟨q, C, one, jun, vin, vout, h0, h⟩ := keccak24_system (I := I) n m2 hn e
  refine ⟨q, C, ⟨one, jun, vin, vout⟩, h0, fun st => ?_⟩
  have h := h st.S fun m o => ∀ j, st.A j (m, o) = st.o j
  have hm : ∀ u, one u = 1 → Reads.msg ⟨one, jun, vin, vout⟩ st u =
      fun l => blk (vin u l - st.S.start (vout u) l) := fun u a => by
    funext l i
    rw [← diff_eq ⟨one, jun, vin, vout⟩ st a]; rfl
  refine ⟨fun w hw => ?_, fun m hm' => ?_⟩
  · obtain ⟨a, b, c⟩ := (eqs_iff _ _ _).1 hw
    rw [hm _ a.1] at c ⊢
    exact h.1 ⟨a, fun l r x p => by
      have := b l r x p; rwa [diff_eq _ st a.1] at this, c⟩
  · obtain ⟨w, ⟨a, b, c⟩, e⟩ := h.2.2 hm'
    exact ⟨w, (eqs_iff _ _ _).2 ⟨a, fun l r x p => by
      rw [diff_eq ⟨one, jun, vin, vout⟩ st a.1]; exact b l r x p, by rw [hm _ a.1]; exact c⟩, (hm _ a.1).trans e⟩

/-- **The last layer as an oracle proof.** 181 calls of Keccak-f[1600], depth 8, 145 rows of degree below 148 over a
field of 27 bits, 2^26 positions of which 6 are opened, e = 59, s0 = 116, two combinations, and challenge fields
of 108 bits. With 0, 24, 25, 24 and 29 bits of grinding, solvable statements are proved, and after t moves the
extracted blocks fail to solve an accepted statement with probability at most t 2^-132. -/
theorem last_layer {F L E I : Type} [Field F] [Fintype F] [Field L] [Fintype L] [Algebra F L] [Algebra K L]
    [Field E] [Fintype E] [Algebra K E] [Fintype I] (hF : Fintype.card F = 2 ^ 27) (hL : Fintype.card L = 2 ^ 108)
    (hd : Module.finrank F L = 4) (b : Module.Basis I K E) (hI : Fintype.card I = 108)
    (ζ : Fin 37 → L) (hD : ∀ j, (minpoly F (ζ j)).natDegree = 4) (hi : Function.Injective fun j => minpoly F (ζ j))
    (Dom : Finset F) (hDom : Dom.card = 2 ^ 26)
    (π : (Fin 145 → Fin 37 → L) →ₗ[K] (Fin (1 + 3200 * 181) → K)) (hπ : Function.Surjective π)
    (M : ℕ) (m2 : ℕ → ℕ) :
    ∃ (q : ℕ) (C : Circ K I (1 + 3200 * 181) q) (ro : Reads q 181)
      (pp : Par F L (Fin 145) (Fin 37) (Fin 145 → L) (powersetCard 6 Dom) 147)
      (Ext : (Dom → F) → (Dom → Fin 145 → F) → (Fin 145 → Fin 59 → F × F) → (Fin (147 + 59) → F × F) →
        Fin 145 → Fin 37 → L),
      (∀ f, C.total f = ∑ t ∈ range 8, f 5363 (m2 t)) ∧ pp.ζ = ζ ∧ (∀ Q, pp.pos Q = Q.1) ∧
      (∀ u i j, pp.ψ0 u i j = u i) ∧
      (∀ x v c z, ComposedSoundness.IsExt 147 116 x v ζ (LigeroProximity.agree x v c z) (Ext x v c z)) ∧
      ∀ De : Desc L (Fin 145 → Fin 37 → L) K,
        (∀ (st : Stmt 181 M) m, st.Solves m → Wins (rot (G := F × F) (ι := Dom) pp 59
          (gkr b 7 C π ro.Λ Stmt.d 24 25 24) De 0 24 29 fun st' _ _ _ _ => st' = st)) ∧
        ∀ t (Ad : Adv [rot pp 59 (gkr b 7 C π ro.Λ Stmt.d 24 25 24) De 0 24 29
          fun (st : Stmt 181 M) x v c z => ¬ st.Solves (ro.msg st (C.eval (π (Ext x v c z))))] t),
          win Ad ≤ t * (1 / 2 ^ 132) := by
  classical
  have : Module.Finite F L := Module.Finite.of_finite
  obtain ⟨q, C, ro, h0, h⟩ := keccak24_equations (I := I) 181 M 5363 m2 (by rw [hI]; norm_num)
  obtain ⟨hat, h1, h2⟩ := RationalOpening.hat_exists (R := Fin 145) (κ := 147) ζ (by simpa [hd] using hD) hi
    (by simp [hd])
  choose Ext hE using fun (x : Dom → F) (v : Dom → Fin 145 → F) (c : Fin 145 → Fin 59 → F × F)
    (z : Fin (147 + 59) → F × F) => ComposedSoundness.ext_exists 147 116 x v ζ (LigeroProximity.agree x v c z)
  have hm : Module.finrank K E ≤ 2 ^ 7 := by rw [Module.finrank_eq_card_basis b, hI]; norm_num
  have hE' : Fintype.card E = 2 ^ 108 := by rw [Module.card_fintype b, hI, ZMod.card]
  refine ⟨q, C, ro, ⟨ζ, hat, h1, h2, fun u i _ => u i, fun Q => Q.1⟩, Ext, h0, rfl, fun _ => rfl,
    fun _ _ _ => rfl, hE, fun De => ⟨fun st m hs => ?_, fun t Ad => ?_⟩⟩
  · obtain ⟨w, hw, -⟩ := (h st).2 m hs
    obtain ⟨s, rfl⟩ := hπ w
    exact rot_wins _ _ _ De _ (gkr_complete b 7 C π ro.Λ Stmt.d hm 24 25 24) 0 24 29 Subtype.val
      (fun Q a ha => ⟨⟨a, (mem_powersetCard.1 Q.2).1 ha⟩, rfl⟩) st s hw
  · have hs := gkr_sound (K := L) b 7 C π ro.Λ (Stmt.d (N := 181) (M := M)) hm (ε := 1 / 2 ^ 132)
      (g2 := 24) (g3 := 25) (g4 := 24) (by rw [hE']; norm_num) (by rw [hE']; norm_num) (by rw [hL]; norm_num)
    obtain ⟨εQ, hQ, h5⟩ : ∃ εQ : ℚ, (∀ A : Finset F, A.card ≤ 2 * 147 + 116 →
        ComposedSoundness.Pr (fun Q : powersetCard 6 Dom => Q.1 ⊆ A) ≤ εQ) ∧ εQ / 2 ^ 29 ≤ 1 / 2 ^ 132 := by
      refine ⟨_, ComposedSoundness.hQ_distinct Dom 6 _, ?_⟩
      rw [hDom, Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel
    refine sr_sound (by positivity) Ad fun T hT => ?_
    rw [List.mem_singleton.1 hT]
    refine rot_doomed (Ω := Fin 145 → L) (Qs := powersetCard 6 Dom)
      ⟨ζ, hat, h1, h2, fun u i _ => u i, fun Q => Q.1⟩ 59 _ De (fun st s => st.Solves (ro.msg st (C.eval (π s))))
      ⟨fun st s n => hs.doomed st s fun c => n ((h st).1 _ c), hs.triv⟩ 116 0 24 29 (by norm_num) (by norm_num)
      (εQ := εQ) ?_ (fun A hA => ?_) Ext hE ?_ (by rw [hL]; norm_num) h5
    · convert RationalOpening.killer_row (R := Fin 145) (J := Fin 37) (K := L)
    · convert hQ A hA using 1
    · rw [Fintype.card_coe, hDom, Fintype.card_fin, Fintype.card_prod, hF, pow_zero, div_one]
      exact (LigeroProximity.pinError_le_C _ _ _ _ _ (by norm_num) _ (by positivity)).trans (by decide +kernel)

/-- the witness of 181 calls fits into the array, so the packing map that last_layer takes exists -/
theorem packing {L : Type} [Field L] [Fintype L] [Algebra K L] (hL : Fintype.card L = 2 ^ 108) :
    ∃ π : (Fin 145 → Fin 37 → L) →ₗ[K] (Fin (1 + 3200 * 181) → K), Function.Surjective π := by
  have : Module.Finite K L := Module.Finite.of_finite
  have h : Module.finrank K L = 108 := by
    have := Module.card_eq_pow_finrank (K := K) (V := L)
    rw [hL, ZMod.card] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  obtain ⟨e⟩ : Nonempty ((Fin 145 → Fin 37 → L) ≃ₗ[K] (Fin 579420 → K)) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [Module.finrank_pi_fintype, h])
  have hle : 1 + 3200 * 181 ≤ 579420 := by norm_num
  refine ⟨LinearMap.funLeft K K (Fin.castLE hle) ∘ₗ e.toLinearMap, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := LinearMap.funLeft_surjective_of_injective K K _ (Fin.castLE_injective hle) y
  exact ⟨e.symm x, by simp⟩
end VirtualKeccak
#print axioms VirtualKeccak.keccak24_equations
#print axioms VirtualKeccak.last_layer
