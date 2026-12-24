import Indifferentiability.Main
import Indifferentiability.Witness
import Indifferentiability.SharpTheorem
import Indifferentiability.Fips
/-! Theorem 1, Corollary 2 and Theorem 4 on the quantum indifferentiability of the sponge.
Definitions used, in Indifferentiability/Model.lean: Dist, cost, real, ideal, idealWith, sim, ask, cmp, read, swp, Close, pr;
in Plan.lean Plan, world, atAddr, perm, query; in Main.lean simAt, mid; in Fips.lean size, onLists, padZero, roundTrip; for Theorem 4 Call, addCall, cpO, runP, runC; for the lemmas entries, Near, Gram, WF, Cl, CF, T, SX, HX, TA, zeta. -/
open Finset Matrix Classical SpongeIndiff Kronecker
open QueryEngine (pm UniM)
open QueryEngine.IdealPermModel (Bits Rc Mt)
noncomputable section
namespace SpongeIndiffResults
section main
variable {r c ℓ : ℕ} [NeZero ℓ] {W : Type} [Fintype W] (c1 : 1 ≤ c) (A : Dist W (Bits r) (Bits c) ℓ)
/-- The bound with the constant k on the capacity term. -/
def delta (k : ℝ) (r c s : ℕ) : ℝ := k * √s ^ 3 / √(2 ^ c) + 9 * √s ^ 3 / √(2 ^ (r + c))
include c1
/-- Theorem 1. -/
theorem sponge_indifferentiable : Close A.real A.ideal (delta 22 r c A.cost) ∧ (2 ^ 10 ≤ A.cost → Close A.real A.ideal (delta 12 r c A.cost)) := by
  have c2 : 2 ≤ Fintype.card (Bits c) := by simpa using Nat.pow_le_pow_right two_pos c1
  exact ⟨by simpa [delta, pow_add] using indiff c2 A (by norm_num) (sum_root _).1,
    fun s => by simpa [delta, pow_add] using indiff c2 A le_rfl ((sum_root _).2 s)⟩
/-- Corollary 2, for k = 22, and for k = 12 at cost 2^10 or more. -/
theorem sponge_probabilities {k : ℝ} (h : k = 22 ∨ k = 12 ∧ 2 ^ 10 ≤ A.cost) (E : Regs W (Bits r) (Bits c) ℓ → Prop) :
    |√(pr A.real E) - √(pr A.ideal E)| ≤ delta k r c A.cost ∧ |pr A.real E - pr A.ideal E| ≤ delta k r c A.cost := by
  have : Close A.real A.ideal (delta k r c A.cost) :=
    h.elim (fun e => e ▸ (sponge_indifferentiable c1 A).1) fun e => e.1 ▸ (sponge_indifferentiable c1 A).2 e.2
  exact ⟨this.sqrt E, this.adv (real_one A) (ideal_one A) E⟩
/-- Corollary 23, the advantage. -/
theorem sponge_by_size {t : ℕ} (h : A.size ≤ t ∨ A.cost ≤ 2 * t) (E : Regs W (Bits r) (Bits c) ℓ → Prop) :
    |pr A.real E - pr A.ideal E| ≤ 90 * √t ^ 3 / √(2 ^ c) :=
  (sponge_probabilities c1 A (Or.inl rfl) E).2.trans (by_size (h.elim (fun h => (cost_le A).trans (by omega)) id) r c)
/-- Theorem 1 and Corollaries 2 and 23, for distinguishers that may measure and choose the kind and length of each query from the outcomes.
One simulator serves them all.  It sees the address, the output register and its own tables, asks F twice, and is idle when the control is off. -/
theorem sponge_simulator : ∃ (K O : Type) (_ : Fintype K) (_ : Fintype O) (k : K) (o : O)
    (name : Addr (Bits r) (Bits c) → K → O → Option (Str (Bits r) ℓ))
    (V : Addr (Bits r) (Bits c) → Matrix ((Bits r × Bits c) × K × O × Bits r) ((Bits r × Bits c) × K × O × Bits r) ℂ),
    (∀ q, UniM (V q)) ∧ (name none = fun _ _ => none) ∧ V none = 1 ∧
    ∀ (W : Type) [Fintype W] (p : Plan (Regs W (Bits r) (Bits c) ℓ) (Query W (Bits r) (Bits c) ℓ)) i, nm i = 1 →
      let ρ := world p i sponge perm ()
      let ρ' := world p i (fun F => F) (fun F q => query F (name q) * V q * query F (name q)) (k, o, 0)
      let s := p.cost Query.cost
      (∀ κ, κ = 22 ∨ κ = 12 ∧ 2 ^ 10 ≤ s → Close ρ ρ' (delta κ r c s) ∧
        ∀ E, |√(pr ρ E) - √(pr ρ' E)| ≤ delta κ r c s ∧ |pr ρ E - pr ρ' E| ≤ delta κ r c s) ∧
      ∀ t : ℕ, p.cost Query.size ≤ t ∨ s ≤ 2 * t → ∀ E, |pr ρ E - pr ρ' E| ≤ 90 * √t ^ 3 / √(2 ^ c) := by
  have c2 : 2 ≤ Fintype.card (Bits c) := by simpa using Nat.pow_le_pow_right two_pos c1
  refine ⟨_, _, inferInstance, inferInstance, fun _ => none, fun _ => none, fun q K O => (case K O q).name, mid, mid_uni, rfl, ?_,
    fun W _ p i hi => ?_⟩
  · convert mid_none (R := Bits r) (C := Bits c) (ℓ := ℓ)
  intro ρ ρ' s
  have k : ∀ κ, κ = 22 ∨ κ = 12 ∧ 2 ^ 10 ≤ s → Close ρ ρ' (delta κ r c s) ∧
      ∀ E, |√(pr ρ E) - √(pr ρ' E)| ≤ delta κ r c s ∧ |pr ρ E - pr ρ' E| ≤ delta κ r c s := fun κ h => by
    obtain ⟨a, b, d⟩ := world_indiff (k := κ) c2 p hi (by rcases h with rfl | ⟨rfl, -⟩ <;> norm_num) rfl
      (by rcases h with rfl | ⟨rfl, h⟩; exacts [(sum_root _).1, (sum_root _).2 h])
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat] at a
    exact ⟨a, fun E => ⟨a.sqrt E, a.adv b d E⟩⟩
  exact ⟨k, fun t h E => ((k 22 (Or.inl rfl)).2 E).2.trans (by_size (h.elim (fun h => (Plan.cost_le (c' := Query.size)
    (fun q => by cases q <;> simp [Query.cost, Query.size]) p).trans (by omega)) id) r c)⟩
omit c1
/-- The sponge of FIPS 202 reads F_π at the strings pad(N) 0^j, which exist within the cap and are distinct. -/
theorem fips_instance (r0 : 0 < r) : (∀ (π : Equiv.Perm (Bits r × Bits c)) N d (w : ℕ → Str (Bits r) ℓ),
      (∀ j < (d + r - 1) / r, (w j).1 = padZero r N j) → Fips202.sponge (r + c) r (onLists π) N d
        = ((List.range ((d + r - 1) / r)).flatMap fun j => List.ofFn (sponge π (w j))).take d) ∧
    (∀ N j, N.length + 2 + j * r ≤ ℓ * r → ∃ w : Str (Bits r) ℓ, w.1 = padZero r N j) ∧
    ∀ N N' j j', padZero r N j = padZero r N' j' → N = N' ∧ j = j' :=
  ⟨fun π => fips_sponge π r0, fun N _ => padZero_str r0 N, fun _ _ _ _ => padZero_inj r0⟩
/-- The cost and the size of each query, and of a program. -/
theorem cost_form : (∀ ad, let q : Query W (Bits r) (Bits c) ℓ := .prim ad; q.cost = 1 ∧ q.size = 1) ∧
    (∀ k str (short : ∀ a, (str a).1.length ≤ k) sel, let q : Query W (Bits r) (Bits c) ℓ := .cons k str short sel; q.cost = 2 * k - 1 ∧ q.size = k) ∧
    A.cost = (A.prog.map (·.1.cost)).sum ∧ A.size = (A.prog.map (·.1.size)).sum :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
/-- A construction query on the blocks a, b that reads both prefixes. -/
theorem two_block_query (π : Equiv.Perm (Bits r × Bits c)) (a b : Bits r) (P) (z : Bits r × Bits c) (y : Fin 2 → Bits r) :
    (Query.cons 2 (fun _ => ⟨[b, a], by simp, le_rfl⟩) (fun _ => le_rfl) fun _ _ => true : Query Unit _ _ 2).mat (M := Unit) (sponge π) P *ᵥ
      dirac (((), z, y), ()) = dirac (((), z, ![y 0 + (π (a, 0)).1, y 1 + (π (π (a, 0) + (b, 0))).1]), ()) :=
  two_blocks π a b P z y
/-- A forward query at x and an inverse query at the answer return x. -/
theorem inverse_returns (x : Bits r × Bits c) :
    (roundTrip x : Dist _ _ _ ℓ).cost = 2 ∧ pr (roundTrip x : Dist _ _ _ ℓ).real (fun a => a.2.1 = x) = 1 :=
  round_trip x
/-- Every start state and list of queries and unitaries is a distinguisher; what a step, a construction query and a purification are. -/
theorem game_form : (∀ i : Regs W (Bits r) (Bits c) ℓ → ℂ, nm i = 1 → ∀ l, (∀ s ∈ l, UniM s.2) → ∃ A : Dist W _ _ ℓ, A.init = i ∧ A.prog = l) ∧
    (∀ {M : Type} [Fintype M] f P s l (ψ : Regs W (Bits r) (Bits c) ℓ × M → ℂ), run f P (s :: l) ψ = run f P l (lft s.2 *ᵥ (s.1.mat f P *ᵥ ψ))) ∧
    (∀ π str sel (a : Regs W (Bits r) (Bits c) ℓ) i, (addF (sponge π) str sel a).2.2 i = a.2.2 i +
      if sel a.1 i ∧ i < (str a.1).1.length then (absorb (C := Bits c) π ((str a.1).1.drop ((str a.1).1.length - (i + 1)))).1 else 0) ∧
    ∀ {P : Type} [Fintype P] (Ψ : W × P → ℂ) ρ, Purifies Ψ ρ ↔ ρ = of fun a a' => ∑ p, Ψ (a, p) * star (Ψ (a', p)) :=
  ⟨fun i u l v => ⟨⟨i, u, l, v⟩, rfl, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ => ⟨fun h => Matrix.ext fun a a' => (h a a').symm, fun h _ _ => h ▸ rfl⟩⟩
/-- What each query does, and where a plan's two worlds send it. -/
theorem query_form {M : Type} [Fintype M] (f : Str (Bits r) ℓ → Bits r) (P : _ → Matrix (Regs W (Bits r) (Bits c) ℓ × M) _ ℂ) :
    (∀ ad, (Query.prim ad).mat f P = P ad) ∧
    (∀ k str short sel w z y m, (Query.cons k str short sel).mat f P *ᵥ Pi.single ((w, z, y), m) 1 = Pi.single ((w, z, fun i => y i +
      if sel w i ∧ i < (str w).1.length then f ((str w).pre i) else 0), m) 1) ∧
    (∀ (ad : W → Addr (Bits r) (Bits c)) S w z (y : Fin ℓ → Bits r) (m : M) w' z' y' m', atAddr ad S ((w', (z' : Bits r × Bits c), y'), m') ((w, z, y), m)
      = if w' = w ∧ y' = y then S (ad w) (z', m') (z, m) else 0) ∧
    (∀ (π : Equiv.Perm (Bits r × Bits c)) x z, perm π none = 1 ∧ perm π (some (false, x)) *ᵥ Pi.single (z, ()) 1 = Pi.single (z + π x, ()) 1 ∧
      perm π (some (true, x)) *ᵥ Pi.single (z, ()) 1 = Pi.single (z + π⁻¹ x, ()) 1) ∧
    (∀ (name : W → M → _) (z : Bits r × Bits c) k o ρ, query f name *ᵥ Pi.single (z, k, o, ρ) 1 = Pi.single (z, k, o, ρ + (name k o).elim 0 f) 1) ∧
    ∀ {Ω : Type} [Fintype Ω] (p : Plan (Regs W (Bits r) (Bits c) ℓ) _) i (g : Ω → _) S (m : M),
      world p i g S m = p.state (fun ω q => q.mat (g ω) fun ad => atAddr ad (S ω)) fun _ => Function.extend (·, m) i 0 :=
  ⟨fun _ => rfl, fun _ _ _ _ _ _ _ _ => pm_single _ _, fun _ _ _ _ _ _ _ _ _ _ => by simp [atAddr],
    fun _ _ _ => ⟨by ext; simp [perm, pm, ans, one_apply], pm_single _ _, pm_single _ _⟩,
    fun name _ k o _ => (pm_single _ _).trans (by cases name k o <;> rfl), fun _ _ _ _ _ => congrArg _ (funext fun _ => start_eq _ _)⟩
/-- What a plan does and costs; any Kraus operators may be used; a distinguisher is a plan. -/
theorem plan_form {X M Q Ω : Type} [Fintype X] [Fintype M] [Fintype Ω] (O : Ω → Q → Matrix (X × M) (X × M) ℂ) (φ : Ω → X × M → ℂ) (d : Q → ℕ) :
    (Plan.stop.state O φ = (of fun a a' => (∑ ω, ∑ m, φ ω (a, m) * star (φ ω (a', m))) / Fintype.card Ω) ∧ (Plan.stop (A := X)).cost d = 0) ∧
    (∀ q p, (Plan.ask q p).state O φ = p.state O (fun ω => O ω q *ᵥ φ ω) ∧ (Plan.ask q p).cost d = d q + p.cost d) ∧
    (∀ n K (u : ∑ i, (K i)ᴴ * K i = 1) p, (Plan.act n K u p).state O φ = ∑ i, (p i).state O (fun ω => (K i ⊗ₖ 1) *ᵥ φ ω) ∧
      (Plan.act n K u p).cost d = univ.sup fun i => (p i).cost d) ∧
    A.real = world (.ofList A.prog A.uni) A.init sponge perm () ∧ A.ideal = world (.ofList A.prog A.uni) A.init (fun F => F) simAt mem0 ∧
    (∀ S (m : M), A.idealWith (fun F ad => atAddr ad (S F)) m = world (.ofList A.prog A.uni) A.init (fun F => F) S m) ∧
    A.cost = (Plan.ofList A.prog A.uni).cost Query.cost ∧
    ∀ (s : Q × Matrix X X ℂ) l u, ∃ u' u'', Plan.ofList (s :: l) u = .ask s.1 (.act 1 (fun _ => s.2) u' fun _ => .ofList l u'') :=
  ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨by simp only [Plan.state, lft_kron], rfl⟩, (world_ofList A).1, (world_ofList A).2.1, (world_ofList A).2.2,
    (ofList_cost _ _ _).symm, fun _ _ _ => ⟨_, _, rfl⟩⟩
/-- Unitary, length, closeness and probability, in Mathlib's terms. -/
theorem basics_form (ρ ρ' : Matrix W W ℂ) : (UniM ρ ↔ ρ ∈ unitaryGroup W ℂ) ∧ (∀ v : W → ℂ, nm v = √(∑ a, ‖v a‖ ^ 2)) ∧
    (∀ δ, Close ρ ρ' δ ↔ ∃ (P : Type) (_ : Fintype P) (Ψ Ψ' : Matrix W P ℂ), Ψ * Ψᴴ = ρ ∧ Ψ' * Ψ'ᴴ = ρ' ∧ √(∑ a, ∑ p, ‖Ψ a p - Ψ' a p‖ ^ 2) ≤ δ) ∧
    ∀ E, pr ρ E = (ρ * diagonal fun a => if E a then 1 else 0).trace.re :=
  ⟨uni_iff ρ, nm_eq, close_iff ρ ρ', pr_eq ρ⟩
/-- Both final states have trace 1. -/
theorem worlds_normalised : pr A.real (fun _ => True) = 1 ∧ pr A.ideal (fun _ => True) = 1 := ⟨real_one A, ideal_one A⟩
/-- A simulator that never asks F is caught with two queries. -/
theorem blind_simulator_fails {M : Type} [Fintype M] (S : (Unit → Addr (Bits r) (Bits c)) → Matrix (Regs Unit _ _ ℓ × M) (Regs Unit _ _ ℓ × M) ℂ)
    (u : ∀ ad, UniM (S ad)) (m : M) : ∃ (A : Dist Unit (Bits r) (Bits c) ℓ) (E : _ → Prop),
      A.cost = 2 ∧ pr A.real E = 1 ∧ pr (A.idealWith (fun _ => S) m) E = 1 / 2 ^ r :=
  ⟨_, _, by simpa using blind_caught S u m⟩
omit [NeZero ℓ] in
/-- Against every simulator, cost 4 gives an event of probability at least 2^-c in the real world and 2^-r in the ideal one. -/
theorem capacity_needed {M : Type} [Fintype M] (S) (m : M) : ∃ (A : Dist (Bits r) (Bits r) (Bits c) (ℓ + 2)) (E : _ → Prop),
    A.cost = 4 ∧ 1 / 2 ^ c ≤ pr A.real E ∧ pr (A.idealWith S m) E = 1 / 2 ^ r :=
  ⟨_, _, by simpa using extend_wins S m⟩
/-- The bound at rate 1088 and capacity 512; at cost 4 its term in N is below the advantage of capacity_needed. -/
theorem shake256_bound : delta 12 1088 512 (2 ^ 168) < 0.76 ∧ delta 12 1088 512 (2 ^ 128) < 1 / 2 ^ 60 ∧ delta 22 1088 512 (2 ^ 128) < 1 / 2 ^ 59 ∧
    delta 0 1088 512 4 < 1 / 2 ^ 512 - 1 / 2 ^ 1088 :=
  ⟨shake256_numbers.1, shake256_numbers.2.1, shake256_numbers.2.2, by
    have k : ∀ n : ℕ, √((2 : ℝ) ^ (2 * n)) = 2 ^ n := fun n => by rw [pow_mul', Real.sqrt_sq (by positivity)]
    rw [delta, show √((4 : ℕ) : ℝ) = 2 ^ 1 from (by norm_num : √((4 : ℕ) : ℝ) = √(2 ^ (2 * 1))).trans (k 1), show √((2 : ℝ) ^ (1088 + 512)) = _ from k 800,
      show (2 : ℝ) ^ 800 = 2 ^ 256 * 2 ^ 256 * 2 ^ 256 * 2 ^ 32 by rw [← pow_add, ← pow_add, ← pow_add],
      show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 by rw [← pow_add], show (2 : ℝ) ^ 1088 = 2 ^ 256 * 2 ^ 256 * 2 ^ 256 * 2 ^ 256 * 2 ^ 64 by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]]
    norm_num⟩
end main

/-- Theorem 4. Ordinary and marked queries are the calls addCall. -/
theorem records {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] {l : List (Call A X × Matrix A A ℂ)} (u : ∀ s ∈ l, UniM s.2)
    (N : 64 ≤ Fintype.card X) {i : A → ℂ} (hi : nm i = 1) :
    Close (dens fun π (z : A × Unit) => runP π l i z.1) (dens fun _ : Unit => runC l fun z => if z.2 = ∅ then i z.1 else 0)
      (4 * l.length / √(Fintype.card X)) ∧ ∀ Q : Call A X, UniM Q.cpO :=
  ⟨records_sharp u N hi, Call.cpO_uni⟩
/-- A call that adds g of the answer, with a permutation and with the compressed oracle; what a step is. -/
theorem records_form {X W Z : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Z] [AddGroup Z] (ad : W → Option (Bool × X)) (g : X → Z) :
    (∀ π w z, (addCall ad g).real π *ᵥ Pi.single (w, z) 1
      = Pi.single (w, z + (ad w).elim 0 fun q => g (if q.1 then π⁻¹ q.2 else π q.2)) 1) ∧
    (∃ (par : Option (Bool × X) → Rc X → Option (Rc X)) (P : W × Z → Rc X → W × Z),
      (addCall ad g).cpO = (bk fun a => swp (par (ad a.1))) * pm (fun x => (P x.1 x.2, x.2)) * (bk fun a => swp (par (ad a.1))) ∧
      (∀ D, par none D = none) ∧ (∀ b x D E, par (some (b, x)) D = some E ↔
        ∃ y, Mt univ univ D ∧ (if b then (y, x) else (x, y)) ∈ D ∧ E = D.erase (if b then (y, x) else (x, y))) ∧
      ∀ w z D, Mt univ univ D → (∀ b x y, ad w = some (b, x) → (if b then (y, x) else (x, y)) ∈ D → P (w, z) D = (w, z + g y)) ∧
        ((∀ b x y, ad w = some (b, x) → (if b then (y, x) else (x, y)) ∉ D) → P (w, z) D = (w, z))) ∧
    ∀ (s : Call W X × Matrix W W ℂ) l, (∀ π v, runP π [] v = (v : W → ℂ) ∧ runP π (s :: l) v = runP π l (s.2 *ᵥ (s.1.real π *ᵥ v))) ∧
      ∀ v, runC [] v = (v : W × Rc X → ℂ) ∧ runC (s :: l) v = runC l ((s.2 ⊗ₖ 1) *ᵥ (s.1.cpO *ᵥ v)) :=
  ⟨fun π w z => (pm_single _ _).trans (by rcases h : ad w with _ | q <;> simp [addCall, h, answer, Equiv.Perm.inv_def]),
    ⟨parX fun _ _ => True, (addCall ad g).find, rfl, fun _ => rfl, fun _ _ _ _ => by simp only [parX_iff, and_true]; rfl, fun w z D m =>
      ⟨fun b x y e h => by simp [Call.find, addCall, e, val_of m h], fun h => by
        rcases e : ad w with _ | ⟨b, x⟩ <;> simp [Call.find, addCall, e]
        rw [val_none.2 fun y => h b x y e]; rfl⟩⟩,
    fun _ _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, by rw [runC, lft_kron]⟩⟩⟩

section reflections
variable {B : Type} [Fintype B] {par par' : B → Option B}
/-- swp exchanges each state with the uniform superposition of its kids, and fixes the orthogonal complement. -/
theorem reflection_form (w : WF par) : (∀ e, (kids par e).Nonempty →
      (swp par *ᵥ fun b => if b = e then 1 else 0) = (fun b => if par b = some e then (((√(kids par e).card)⁻¹ : ℝ) : ℂ) else 0) ∧
      (swp par *ᵥ fun b => if par b = some e then (((√(kids par e).card)⁻¹ : ℝ) : ℂ) else 0) = fun b => if b = e then 1 else 0) ∧
    ∀ v : B → ℂ, (∀ e, (kids par e).Nonempty → v e = 0 ∧ ∑ b ∈ kids par e, v b = 0) → swp par *ᵥ v = v :=
  swp_pin w
/-- Lemma 10, for uniform superpositions: par keeps all but a fraction ζ of the kids under par'. -/
theorem leaving_out {ζ : ℝ} (w : WF par) (w' : WF par') (s : ∀ b e, par b = some e → par' b = some e)
    (h : ∀ e, (1 - ζ) * (kids par' e).card ≤ (kids par e).card) (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1 / 2) (v : B → ℂ) :
    nm (swp par *ᵥ v - swp par' *ᵥ v) ≤ 1.5 * √ζ * nm v := by
  have := swp_near (S := fun _ => True) (fun b => b) w w' (fun _ _ _ => Iff.rfl) (fun _ _ _ _ e => e) (fun b e _ => s b e)
    (fun _ e _ _ _ => ⟨e, trivial, rfl, h e⟩) z0 z1 v fun _ _ => trivial
  rwa [← mulVec_mulVec, ← mulVec_mulVec, pk_one, pk_one] at this
/-- Lemma 11, as an upper bound: v lives on at most a fraction σ of the kids of each state. -/
theorem moving_few {σ : ℝ} {S : B → Prop} (w : WF par) (σ0 : 0 ≤ σ) (r : ∀ b e, par b = some e → ¬ S e)
    (h : ∀ e, (((kids par e).filter S).card : ℝ) ≤ σ * (kids par e).card) {v : B → ℂ} (o : On S v) :
    nm (swp par *ᵥ v - v) ≤ √(2 * σ) * nm v :=
  swp_thin w σ0 r h o
end reflections

/- R and C are the groups of outer and inner parts. -/
variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
variable {t : ℕ} {A : Type} [Fintype A]
/-- The simulator is two queries to F around a unitary that does not depend on F, and has the form in sponge_simulator;
it returns ρ to 0 and adds at most one entry. -/
theorem simulator_form (F : Str R ℓ → R) (ad : A → Addr R C) :
    (sim F ad : Matrix (Regs A R C ℓ × _) _ ℂ) = ask F ad * (cmp ad * read ad * cmp ad) * ask F ad ∧
    (sim F ad : Matrix (Regs A R C ℓ × _) _ ℂ) = atAddr ad (simAt F) ∧
    (∀ q : Addr R C, simAt F q = query F (fun K O => (case K O q).name) * mid q * query F fun K O => (case K O q).name) ∧
    UniM (cmp ad : Matrix (Regs A R C ℓ × _) _ ℂ) ∧ UniM (read ad : Matrix (Regs A R C ℓ × _) _ ℂ) ∧ UniM (sim F ad : Matrix (Regs A R C ℓ × _) _ ℂ) ∧
    Keeps (·.2.2.2 = 0) (·.2.2.2 = 0) (sim F ad : Matrix (Regs A R C ℓ × _) _ ℂ) ∧
    ∀ n, Keeps (entries ·.2 ≤ n) (entries ·.2 ≤ n + 1) (sim F ad : Matrix (Regs A R C ℓ × _) _ ℂ) :=
  ⟨rfl, congrFun (sim_local F) ad, fun _ => rfl, cmp_uni ad, read_uni ad, sim_uni F ad, sim_zero F ad, sim_entries F ad⟩
/-- From Lemma 17: T, with ι or U at any strings, is an isometry on records. -/
theorem trees_distinct (ov : Str R ℓ → Option Bool) : Gram (Mt univ univ) (T ov : Matrix (Ideal R C ℓ) _ ℂ) := T_gram ov
/-- Proposition 20, on collision-free records of size at most t. -/
theorem primitive_query (Q : Call A (R × C)) (z : zeta C t ≤ 1 / 2) :
    Near (fun x => CF ℓ x.2 ∧ x.2.card ≤ t) (SX Q * TA : Matrix (A × Ideal R C ℓ) _ ℂ) (TA * HX Q ℓ)
      (6 * √2 * (√(Fintype.card C))⁻¹ * √(t + 1) + 3 * (√(Fintype.card C))⁻¹ + 3 * √(zeta C t)) :=
  prim_step Q z

end SpongeIndiffResults
#print axioms SpongeIndiffResults.sponge_indifferentiable
#print axioms SpongeIndiffResults.sponge_probabilities
#print axioms SpongeIndiffResults.sponge_by_size
#print axioms SpongeIndiffResults.sponge_simulator
#print axioms SpongeIndiffResults.fips_instance
#print axioms SpongeIndiffResults.cost_form
#print axioms SpongeIndiffResults.two_block_query
#print axioms SpongeIndiffResults.inverse_returns
#print axioms SpongeIndiffResults.game_form
#print axioms SpongeIndiffResults.query_form
#print axioms SpongeIndiffResults.plan_form
#print axioms SpongeIndiffResults.basics_form
#print axioms SpongeIndiffResults.worlds_normalised
#print axioms SpongeIndiffResults.simulator_form
#print axioms SpongeIndiffResults.blind_simulator_fails
#print axioms SpongeIndiffResults.capacity_needed
#print axioms SpongeIndiffResults.shake256_bound
#print axioms SpongeIndiffResults.records
#print axioms SpongeIndiffResults.records_form
#print axioms SpongeIndiffResults.reflection_form
#print axioms SpongeIndiffResults.leaving_out
#print axioms SpongeIndiffResults.moving_few
#print axioms SpongeIndiffResults.trees_distinct
#print axioms SpongeIndiffResults.primitive_query
