import Chains.Main
import Chains.Witness
/-! Theorem 25 on chains over a random function.
Definitions used, in Chains/Model.lean: Chain, u, hash, Query, Dist, cost, real, ideal, idealWith, sim, ask, cmp, read;
in Chains/Plan.lean world, query; in Indifferentiability Close, pr, swp, Plan, atAddr; in Chains/Witness.lean md, Calls, blake2b;
for the simulator simAt, mid, entries, Keeps. -/
open Finset Matrix Classical ChainIndiff
open SpongeIndiff (Close pr Keeps Plan atAddr nm)
open QueryEngine (UniM)
open QueryEngine.IdealPermModel (Bits)
noncomputable section
namespace ChainIndiffResults
/- A value has o bits outside its inner part and c bits in it, so n = o + c. -/
variable {o c J : ℕ} {M X W : Type} [Fintype X] [DecidableEq X] [Fintype W] {ch : Chain M X (Bits c)}
/-- Theorem 25. -/
theorem chain_indifferentiable (c1 : 1 ≤ c) (A : Dist ch W (Bits o) J) : Close A.real A.ideal (22 * √A.cost ^ 3 / √(2 ^ c)) := by
  simpa using indiff (by simpa using Nat.pow_le_pow_right two_pos c1) A
/-- Corollary 2 for chains. -/
theorem chain_probabilities (c1 : 1 ≤ c) (A : Dist ch W (Bits o) J) (E : Regs W (Bits o) (Bits c) J → Prop) :
    |√(pr A.real E) - √(pr A.ideal E)| ≤ 22 * √A.cost ^ 3 / √(2 ^ c) ∧ |pr A.real E - pr A.ideal E| ≤ 22 * √A.cost ^ 3 / √(2 ^ c) :=
  ⟨(chain_indifferentiable c1 A).sqrt E, (chain_indifferentiable c1 A).adv (real_one A) (ideal_one A) E⟩
/-- Both, for distinguishers that may measure and choose each query from the outcomes.  One simulator serves them all.
It sees the address, the output register and its own memory, asks F once, and is idle when the control is off. -/
theorem chain_simulator (c1 : 1 ≤ c) : ∃ (N : Type) (_ : Fintype N) (n : N) (name : Option X → N → Option ch.Inp)
    (V : Option X → Matrix ((Bits o × Bits c) × N) ((Bits o × Bits c) × N) ℂ), (∀ q, UniM (V q)) ∧ (name none = fun _ => none) ∧ V none = 1 ∧
    ∀ (W : Type) [Fintype W] (J : ℕ) (p : Plan (Regs W (Bits o) (Bits c) J) (Query ch W J)) i, nm i = 1 →
      let ρ := world p i ch.hash (fun h q => query h fun _ => q) ()
      let ρ' := world p i (fun F => F) (fun F q => query F (name q) * V q) n
      let δ := 22 * √(p.cost (Query.cost ch)) ^ 3 / √(2 ^ c)
      Close ρ ρ' δ ∧ ∀ E, |√(pr ρ E) - √(pr ρ' E)| ≤ δ ∧ |pr ρ E - pr ρ' E| ≤ δ := by
  refine ⟨Mem ch (Bits o), inferInstance, (fun _ => none, fun _ => none), fun q s => (case s.1 q).name, mid, mid_uni, rfl, ?_,
    fun W _ J p i hi => ?_⟩
  · convert mid_none (c := ch) (R := Bits o)
  obtain ⟨a, b, d⟩ := world_indiff (by simpa using Nat.pow_le_pow_right two_pos c1) p hi
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at a
  exact ⟨a, fun E => ⟨a.sqrt E, a.adv b d E⟩⟩
/-- The simulator is one query to F and a unitary that does not depend on F, and has the form in chain_simulator; it adds at most one entry. -/
theorem chain_simulator_form (F : ch.Inp → Bits o × Bits c) (ad : W → Option X) :
    (sim F ad : Matrix (Regs W _ _ J × _) _ ℂ) = ask F ad * (cmp ad * read ad * cmp ad) ∧
    (sim F ad : Matrix (Regs W _ _ J × _) _ ℂ) = atAddr ad (simAt F) ∧ (∀ q, simAt F q = query F (fun s => (case s.1 q).name) * mid q) ∧
    UniM (cmp ad : Matrix (Regs W (Bits o) _ J × Mem ch _) _ ℂ) ∧ UniM (read ad : Matrix (Regs W (Bits o) _ J × Mem ch _) _ ℂ) ∧
    UniM (sim F ad : Matrix (Regs W _ _ J × _) _ ℂ) ∧
    ∀ n, Keeps (entries ·.2 ≤ n) (entries ·.2 ≤ n + 1) (sim F ad : Matrix (Regs W _ _ J × _) _ ℂ) :=
  ⟨rfl, congrFun (sim_local F) ad, fun _ => rfl, cmp_uni ad, read_uni ad, sim_uni F ad, sim_entries F ad⟩
/-- The cost of each query; the width is j + 1. -/
theorem chain_cost_form : (∀ ad, Query.cost ch (Query.prim ad : Query ch W J) = 1) ∧
    ∀ k j on str (short : ∀ a i, (str a i).1.1.length ≤ k) (same : ∀ a i, (str a i).1.1.tail = (str a 0).1.1.tail),
      Query.cost ch (Query.cons k j on str short same : Query ch W J) = 2 * (k - 1) + (j + 1) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ _ => rfl⟩
/-- Every start state and list of queries and unitaries is a distinguisher; what a step and a construction query do; both final states have trace 1. -/
theorem chain_game_form : (∀ i : Regs W (Bits o) (Bits c) J → ℂ, SpongeIndiff.nm i = 1 → ∀ l, (∀ s ∈ l, UniM s.2) →
      ∃ A : Dist ch W _ J, A.init = i ∧ A.prog = l) ∧
    (∀ {N : Type} [Fintype N] (f : ch.Inp → _) P s l (ψ : Regs W (Bits o) (Bits c) J × N → ℂ),
      run f P (s :: l) ψ = run f P l (SpongeIndiff.lft s.2 *ᵥ (s.1.mat f P *ᵥ ψ))) ∧
    (∀ h j on (str : W → Fin (j + 1) → ch.Inp) (a : Regs W (Bits o) (Bits c) J) i (l : i.1 < j + 1),
      (addF (ch.hash h) on str a).2.2 i = a.2.2 i + if on a.1 then ch.u h (str a.1 ⟨i, l⟩).1.1 else 0) ∧
    ∀ A : Dist ch W (Bits o) J, A.cost = (A.prog.map fun s => Query.cost ch s.1).sum ∧ pr A.real (fun _ => True) = 1 ∧ pr A.ideal (fun _ => True) = 1 :=
  ⟨fun i u l v => ⟨⟨i, u, l, v⟩, rfl, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ on _ a _ l => by
    by_cases b : on a.1 <;> simp [addF, b, Nat.lt_succ_iff.1 l, Chain.hash], fun A => ⟨rfl, real_one A, ideal_one A⟩⟩
/-- What each query does, and where a plan's two worlds send it; a distinguisher is a plan. -/
theorem chain_query_form {N : Type} [Fintype N] (f : ch.Inp → Bits o × Bits c) (P : _ → Matrix (Regs W (Bits o) (Bits c) J × N) _ ℂ) :
    (∀ ad, (Query.prim ad).mat f P = P ad) ∧
    (∀ k j on str short same w z y n, (Query.cons k j on str short same).mat f P *ᵥ Pi.single ((w, z, y), n) 1 = Pi.single ((w, z, fun i => y i +
      if h : on w ∧ i < j + 1 then f (str w ⟨i, h.2⟩) else 0), n) 1) ∧
    (∀ {I : Type} (g : I → Bits o × Bits c) (name : N → _) z n, query g name *ᵥ Pi.single (z, n) 1 = Pi.single (z + (name n).elim 0 g, n) 1) ∧
    (∀ {Ω : Type} [Fintype Ω] (p : Plan (Regs W (Bits o) (Bits c) J) (Query ch W J)) i (g : Ω → _) S (n : N),
      world p i g S n = p.state (fun ω q => q.mat (g ω) fun ad => atAddr ad (S ω)) fun _ => Function.extend (·, n) i 0) ∧
    ∀ A : Dist ch W (Bits o) J, A.real = world (.ofList A.prog A.uni) A.init ch.hash (fun h q => query h fun _ => q) () ∧
      A.ideal = world (.ofList A.prog A.uni) A.init (fun F => F) simAt (fun _ => none, fun _ => none) ∧
      ∀ S (n : N), A.idealWith (fun F ad => atAddr ad (S F)) n = world (.ofList A.prog A.uni) A.init (fun F => F) S n :=
  ⟨fun _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => SpongeIndiff.pm_single _ _,
    fun _ name _ n => (SpongeIndiff.pm_single _ _).trans (by cases name n <;> rfl),
    fun _ _ _ _ _ => congrArg _ (funext fun _ => SpongeIndiff.start_eq _ _),
    fun A => ⟨(world_ofList A).1, (world_ofList A).2.1, (world_ofList A).2.2⟩⟩
/-- Every finite prefix-closed set, with inputs that have no extension and points that meet the three conditions, is a chain; its values. -/
theorem chain_form (S : Finset (List M)) (input : List M → Prop) (x : List M → Bits c → X) (ne : [] ∉ S)
    (closed : ∀ m v, m :: v ∈ S → v ≠ [] → v ∈ S) (last : ∀ m v, m :: v ∈ S → ¬ input v)
    (one : ∀ m m', [m] ∈ S → [m'] ∈ S → x [m] 0 = x [m'] 0 → m = m')
    (two : ∀ m v κ, m :: v ∈ S → v ≠ [] → κ ≠ 0 → (∀ m', [m'] ∈ S → x (m :: v) κ ≠ x [m'] 0) ∧
      ∀ m' v' κ', m' :: v' ∈ S → v' ≠ [] → κ' ≠ 0 → x (m :: v) κ = x (m' :: v') κ' → κ = κ' ∧ (v = v' → m = m')) :
    ∃ ch : Chain M X (Bits c), ch.S = S ∧ ch.input = input ∧ (∀ w ∈ S, input w → ∃ i : ch.Inp, i.1.1 = w) ∧
      ∀ h : X → Bits o × Bits c, (∀ i, ch.hash h i = ch.u h i.1.1) ∧ ∀ m v, ch.u h [m] = h (x [m] 0) ∧ ch.u h (m :: v) = h (x (m :: v) (ch.u h v).2) :=
  ⟨⟨S, ne, closed, input, last, x, one, fun m v κ m' a b d => (two m v κ a b d).1 m',
    fun m v κ m' v' κ' a b d a' b' d' e => ((two m v κ a b d).2 m' v' κ' a' b' d' e).1,
    fun m m' v κ a a' b d e => ((two m v κ a b d).2 m' v κ a' b d e).2 rfl⟩, rfl, rfl, fun w a b => ⟨⟨⟨w, a⟩, b⟩, rfl⟩,
    fun _ => ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩
/-- The well-formed calls of the BLAKE2b chain form a chain with n = 512 and c = 320.  It has inputs of two calls. -/
theorem blake2b_chain : (∀ w, w ∈ blake2b.S ↔ Calls w ∧ w.length ≤ 2 ^ 32) ∧ (∀ m v, blake2b.input (m :: v) ↔ 2 ≤ m.1.2.1) ∧
    (∀ (h : Call2b → Bits 192 × Bits 320) m m' v, blake2b.u h [m] = h m ∧
      blake2b.u h (m :: m' :: v) = h (m.1, (blake2b.u h (m' :: v)).2, m.2.2)) ∧
    Fintype.card Call2b = 2 ^ 1024 ∧ ∀ a j label d d', ∃ w : blake2b.Inp, w.1.1 = [((a, 2, 0, 0, j), 0, d'), ((a, 1, 80, 0, 0), label, d)] :=
  ⟨fun _ => calls_fin.mem_toFinset, fun _ _ => ⟨fun ⟨_, _, e, l⟩ => (List.cons.inj e).1 ▸ l, fun l => ⟨_, _, rfl, l⟩⟩, fun _ _ _ _ => ⟨rfl, rfl⟩,
    by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, show 256 = 2 ^ 8 from rfl, ← pow_add],
    fun a j label d d' => ⟨⟨⟨[((a, 2, 0, 0, j), 0, d'), ((a, 1, 80, 0, 0), label, d)], calls_fin.mem_toFinset.2 ⟨⟨Or.inl rfl, rfl, rfl, rfl, rfl,
      (by decide : (1 : Fin 256) < 2), Or.inr ⟨rfl, rfl, by decide⟩, le_rfl, rfl, fun i h => absurd i.2 (not_lt.2 h)⟩, by simp⟩⟩, _, _, rfl, le_rfl⟩, rfl⟩⟩
/-- Merkle–Damgård on a prefix-free set P is a chain: each nonempty message of P is an input, and its hash is the usual iteration. -/
theorem merkle_damgard [Inhabited M] {P : Finset (List M)} (free : ∀ p ∈ P, ∀ p' ∈ P, p <:+ p' → p = p') :
    (∀ p ∈ P, p ≠ [] → ∃ w : (md (Bits c) P free).Inp, w.1.1 = p) ∧ ∀ (h : Bits c × M → Bits o × Bits c) (w : (md (Bits c) P free).Inp),
      w.1.1 ∈ P ∧ (md (Bits c) P free).hash h w = w.1.1.reverse.foldl (fun s m => h (s.2, m)) 0 :=
  ⟨fun _ a n => ⟨⟨⟨_, md_mem free a n⟩, a⟩, rfl⟩, fun h w => ⟨w.2, md_u free h _⟩⟩
/-- A simulator that never asks F is caught with two queries, on an input of one block. -/
theorem chain_blind_simulator_fails {N : Type} [Fintype N] (S : (Unit → Option X) → Matrix (Regs Unit _ _ 1 × N) (Regs Unit _ _ 1 × N) ℂ)
    (u : ∀ ad, UniM (S ad)) (n : N) {m : M} (w : ch.Inp) (e : w.1.1 = [m]) : ∃ (A : Dist ch Unit (Bits o) 1) (E : _ → Prop),
      A.cost = 2 ∧ pr A.real E = 1 ∧ pr (A.idealWith (fun _ => S) n) E = 1 / 2 ^ (o + c) :=
  ⟨_, _, by simpa [pow_add] using blind_caught S u n w e⟩
/-- Against every simulator, cost 6 gives an event of probability at least 2^-c in the real world and 2^-n in the ideal one. -/
theorem chain_capacity_needed [Inhabited M] [Fintype M] [DecidableEq M] {m a b : M} (ne : a ≠ b) : ∃ (P : Finset (List M)) (free : _),
    ∀ {N : Type} [Fintype N] S (n : N), ∃ (A : Dist (md (Bits c) P free) Unit (Bits o) 1) (E : _ → Prop),
      A.cost = 6 ∧ 1 / 2 ^ c ≤ pr A.real E ∧ pr (A.idealWith S n) E = 1 / 2 ^ (o + c) :=
  have free : ∀ p ∈ ({[m, a], [m, b]} : Finset (List M)), ∀ p' ∈ ({[m, a], [m, b]} : Finset (List M)), p <:+ p' → p = p' := fun p h p' h' e =>
    e.eq_of_length (by simp only [mem_insert, mem_singleton] at h h'; rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> rfl)
  ⟨_, free, fun S n => ⟨_, _, by
    simpa [pow_add] using twice_wins free (w := ⟨⟨_, md_mem free (p := [m, a]) (by simp) (by simp)⟩, by simp [md]⟩)
      (w' := ⟨⟨_, md_mem free (p := [m, b]) (by simp) (by simp)⟩, by simp [md]⟩) ne rfl rfl S n⟩⟩
/-- The bound at c = 320. -/
theorem chain_numbers : 22 * √((2 ^ 80 : ℕ) : ℝ) ^ 3 / √(2 ^ 320) < 1 / 2 ^ 35 ∧ 22 * √((2 ^ 102 : ℕ) : ℝ) ^ 3 / √(2 ^ 320) < 0.18 := by
  have k : ∀ n : ℕ, √((2 : ℝ) ^ (2 * n)) = 2 ^ n := fun n => by rw [pow_mul', Real.sqrt_sq (by positivity)]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show √((2 : ℝ) ^ 80) = _ from k 40, show √((2 : ℝ) ^ 102) = _ from k 51,
    show √((2 : ℝ) ^ 320) = _ from k 160]
  norm_num

end ChainIndiffResults
#print axioms ChainIndiffResults.chain_indifferentiable
#print axioms ChainIndiffResults.chain_probabilities
#print axioms ChainIndiffResults.chain_simulator
#print axioms ChainIndiffResults.chain_simulator_form
#print axioms ChainIndiffResults.chain_cost_form
#print axioms ChainIndiffResults.chain_game_form
#print axioms ChainIndiffResults.chain_query_form
#print axioms ChainIndiffResults.chain_form
#print axioms ChainIndiffResults.blake2b_chain
#print axioms ChainIndiffResults.merkle_damgard
#print axioms ChainIndiffResults.chain_blind_simulator_fails
#print axioms ChainIndiffResults.chain_capacity_needed
#print axioms ChainIndiffResults.chain_numbers
