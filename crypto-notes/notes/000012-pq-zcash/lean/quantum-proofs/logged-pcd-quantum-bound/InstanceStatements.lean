import MainStatements
import QuantumRewinding.ForwardingNames
import QuantumRewinding.ForwardingMerkle
import QuantumRewinding.ModelTests
import QuantumRewinding.RoundedBounds
/-! Theorem 1 with one slack δ, from the concrete Definition 1; a system that meets all hypotheses at every depth;
a variant that provably loses; attackers that pin the oracle model and the collapsing game. -/
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults
open Classical
set_option synthInstance.maxSize 2048

/-- The form of Section 1.  ε̂ bounds s 2^(−b_i) ε_i and np the number of opened columns. -/
theorem main_extraction_rounded {S : Sig} {D : RoundNodeSpec S} (h : D.Hyp) (hb : ∀ τ i, D.b τ i ≤ S.bm)
    (hs : ∀ τ, (D.slots τ).Nonempty) {εh δ : ℝ} (h0 : 0 ≤ εh)
    (he : ∀ τ i, (D.slots τ).card * (1 / 2 ^ D.b τ i) * D.eps τ i ≤ εh) (δ0 : 0 < δ) (δ1 : δ ≤ 1) {np : ℕ}
    (p1 : ∀ nv, (D.pos nv).card ≤ np) (p2 : np ≤ Fintype.card S.Pos) (𝒜 : D.data.Adv) :
    let Λ := 2 * 𝒜.q + √(S.r * (S.d + 1))
    let J := ⌈Real.logb (5 / 4) (4 * S.r * (np + 1) / (δ / (3 * max (S.d : ℝ) 1)))⌉₊
    ∃ (hr : 0 < D.data.rb) (P : Par D.data) (hP : (P.on 𝒜 hr).Hyp) (Φ : FP D.data), Φ.Hyp P.ν ∧
      P.τ0 = δ / (7 * Λ ^ 2) ∧ P.εh = εh ∧ Φ.Jmax = J ∧
      ∀ Cdg Ctr Cnm Xdg Xtr, Par.AdvFinal hP h.data Φ D.tree 𝒜.φ Cdg Ctr Cnm Xdg Xtr →
        failure hP h.data Φ 𝒜.φ ≤ 1.03 * Λ ^ 2 * εh + δ + 2 * S.d / (Fintype.card S.K - 2)
          + (S.d + 1) * Hash J S.r S.lb (3 + S.r * (1 + εh / (δ / (7 * Λ ^ 2)))) Cdg Ctr Cnm Xdg Xtr := by
  have ne : Nonempty S.Slot := ⟨(hs default).choose⟩
  have hr := h.data.rb_pos default
  obtain ⟨P, Φ, hP, s, hΦ, e1, e2, e3, k⟩ := par_rounded h.data 𝒜 hr (pow_pos (Lam_pos 𝒜.q hr) 2) δ0 δ1 h0
    (sT := fun z => (D.slots z.1.1).card) (sR := fun _ => Fintype.card (S.Slot × Option (Fin S.L) × S.Slot))
    (fun z => by exact_mod_cast (hs _).card_pos) (fun z => by exact_mod_cast Fintype.card_pos)
    (fun z => by have := RoundNodeSpec.dens_ok z (hb _ _); simp only [this]; exact he _ _)
    (fun z => Nat.cast_le.2 (by convert h.sites z)) (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1) (fun _ => p1 _) p2
  refine ⟨hr, P, hP, Φ, hΦ, e1, e2, e3, fun _ _ _ _ _ a => (main_extraction_bound h.data 𝒜 hr hP s hΦ h.tree a).trans ?_⟩
  rw [e3]; nth_rw 2 [e1, e2]
  exact add_le_add k le_rfl

section chain
open Fwd
variable {s : Shape} {Nm A : Type} [Fintype Nm] [Fintype A] (F : Rules s Nm) (out : A → Path s Nm) (ev : A → Prop)
  (hK : 4 ≤ Fintype.card s.K) (ck : F.chk)
/-- The round error and Λ of the forwarding chain. -/
def chainEps (s : Shape) : ℝ := max ((1 / 2) ^ s.t) (1 / Fintype.card s.K)
def chainLam (s : Shape) (q qc : ℕ) : ℝ := 2 * q + √(qc + 2 * (s.d + 1))
theorem lam_eq (q qc : ℕ) : Lam q (qc + (F.model out ev).rb) = chainLam s q qc := by rw [Lam, F.rb_eq]; rfl
theorem lam_eq' (q : ℕ) : Lam q (F.model out ev).rb = chainLam s q 0 := by rw [← lam_eq F out ev, Nat.cast_zero, zero_add]
include hK ck
/-- At every depth, for all hashes, trees and column tests, and for Acc = (A1) to (A5) with any event ev,
the chain meets Definition 1, (L) and (N). -/
theorem chain_hypotheses : (F.spec out ev).Hyp := Rules.hyp hK ck ev

variable (nc : (F.model out ev).NoColl (F.tree out ev)) (𝒜 : (F.model out ev).Adv) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
include nc δ0 δ1
/-- Proposition 1 and Theorem 1 on the chain: without collisions, all hypotheses of main_extraction_bound hold
with Hash = 0, for every adversary.  At d = 0 they are the hypotheses of depth_zero_bound_form. -/
theorem chain_extraction :
    ∃ (h : (F.model out ev).Hyp) (hr : 0 < (F.model out ev).rb) (P : Par (F.model out ev)) (hP : (P.on 𝒜 hr).Hyp)
      (Φ : FP (F.model out ev)), (P.on 𝒜 hr).Sites ∧ Φ.Hyp P.ν ∧ (F.tree out ev).Hyp ∧
      Par.AdvFinal hP h Φ (F.tree out ev) 𝒜.φ 0 0 0 0 0 ∧
      failure hP h Φ 𝒜.φ ≤ 1.03 * chainLam s 𝒜.q 0 ^ 2 * chainEps s + δ + 2 * s.d / (Fintype.card s.K - 2) := by
  have H := Rules.hyp (out := out) hK ck ev
  have h : (F.model out ev).Hyp := H.data
  have hr := h.rb_pos (default : Rec s Nm).1
  obtain ⟨P, Φ, hP, st, hΦ, -, -, -, k⟩ := par_rounded h 𝒜 hr (pow_pos (Lam_pos 𝒜.q hr) 2) δ0 δ1 (εh := chainEps s)
    (le_max_of_le_left (by positivity))
    (fun _ => by exact_mod_cast Fintype.card_pos) (fun _ => by exact_mod_cast Fintype.card_pos) (F.eps_le out ev)
    (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1) (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1)
    (fun _ => card_le_univ _) le_rfl
  have a := Par.advFinal_seen h H.tree nc.dg nc.tr nc.nm 𝒜.φ hP hΦ
  refine ⟨h, hr, P, hP, Φ, st, hΦ, H.tree, a, (main_extraction_bound h 𝒜 hr hP st hΦ H.tree a).trans ?_⟩
  rw [← lam_eq' F out ev]
  simp only [Hash, mul_zero, add_zero]; exact k
/-- Soundness: if ev says that the leaf's statement has no witness, acceptance itself is bounded. -/
theorem chain_sound (no : ∀ a x w, ev a → (out a).ct 0 = .inl x → ¬ F.Rel x w) :
    (F.model out ev).accept 𝒜 ≤ 1.03 * chainLam s 𝒜.q 0 ^ 2 * chainEps s + δ + 2 * s.d / (Fintype.card s.K - 2) := by
  obtain ⟨h, hr, P, hP, Φ, -, -, -, -, k⟩ := chain_extraction F out ev hK ck nc 𝒜 δ0 δ1
  rwa [failure, Par.extractor_none hP h Φ (fun b a _ w ⟨x, e, r⟩ => no b.1 x w a.2 e r), sub_zero] at k
/-- Lemma 9 on the chain, for an adversary with q unset and q_c set flags. -/
theorem chain_classical {q qc : ℕ} (L : Flags 𝒜 q qc) :
    ∃ (h : (F.model out ev).Hyp) (hr : 0 < (F.model out ev).rb) (P : Par (F.model out ev)) (hP : (P.onF L hr).Hyp)
      (Φ : FP (F.model out ev)), (P.onF L hr).Sites ∧ Φ.Hyp P.ν ∧ (F.tree out ev).Hyp ∧
      Par.AdvFinal hP h Φ (F.tree out ev) 𝒜.φ 0 0 0 0 0 ∧
      failure hP h Φ 𝒜.φ ≤ 1.03 * chainLam s q qc ^ 2 * chainEps s + δ + 2 * s.d / (Fintype.card s.K - 2) := by
  have H := Rules.hyp (out := out) hK ck ev
  have h : (F.model out ev).Hyp := H.data
  have hr := h.rb_pos (default : Rec s Nm).1
  obtain ⟨P, Φ, hP, st, hΦ, -, -, -, k⟩ := par_rounded h 𝒜 hr (B := Lam q (qc + (F.model out ev).rb) ^ 2)
    (pow_pos (Lam_pos q (by positivity)) 2) δ0 δ1 (εh := chainEps s) (le_max_of_le_left (by positivity))
    (fun _ => by exact_mod_cast Fintype.card_pos) (fun _ => by exact_mod_cast Fintype.card_pos) (F.eps_le out ev)
    (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1) (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1)
    (fun _ => card_le_univ _) le_rfl
  have hP' : (P.onF L hr).Hyp := hP.onF L hr
  have a := Par.advFinal_seen h H.tree nc.dg nc.tr nc.nm 𝒜.φ hP' hΦ
  refine ⟨h, hr, P, hP', Φ, ⟨st.1, st.2⟩, hΦ, H.tree, a, (classical_main_extraction h L hr hP' ⟨st.1, st.2⟩ hΦ H.tree a).trans ?_⟩
  rw [← lam_eq F out ev]
  simp only [Hash, mul_zero, add_zero]; exact k
/-- Lemma 10 on the chain. -/
theorem chain_clock (d1 : 1 ≤ s.d) (q1 : 1 ≤ 𝒜.q) :
    ∃ (h : (F.model out ev).Hyp) (P : CPar (F.model out ev) 𝒜) (b : P.Hyp) (Φ : FP (F.model out ev)), Φ.Hyp P.apar.ν ∧
      Φ.ζ = P.δ / 4 ∧ Φ.ζ' = P.δ / 4 / s.d ∧ APar.AdvFinal (b.apar h) h Φ (F.tree out ev) 𝒜.φ 0 0 0 0 0 ∧
      (F.model out ev).accept 𝒜 - (APar.extractor (b.apar h) h Φ).pr (fun o => APar.wit o.1 o.2.1 o.2.2) 𝒜.φ
        ≤ 1.07 * chainLam s 𝒜.q 0 ^ 2 * chainEps s + δ + 5 * s.d / (Fintype.card s.K - 1) := by
  have H := Rules.hyp (out := out) hK ck ev
  have h : (F.model out ev).Hyp := H.data
  have k := clock_rounded h 𝒜 (h.rb_pos (default : Rec s Nm).1) (εh := chainEps s) (le_max_of_le_left (by positivity))
    (F.eps_le out ev) δ0 δ1 d1 q1 (by rw [F.rb_eq]; linarith [Nat.cast_nonneg (α := ℝ) s.d]) (F.dens_one out ev) H.tree nc
  rw [lam_eq'] at k
  exact ⟨h, k⟩
open WideBottomModel in
/-- Theorem 2 on the chain.  A node's Ext reads the word from its first message. -/
theorem chain_whole : let M := wide (F.model out ev); let e := F.nodeExt out ev; let nx := fun _ : M.Item => (some 0, ())
    ∃ h : M.Hyp, M.Chain nx ∧ e.Hyp ∧ (wideT (F.tree out ev)).Hyp ∧
    ∃ (hr : 0 < M.ext.rb) (P₀ : Par M.ext), let P := P₀.on 𝒜 hr; ∃ (hP : P.Hyp) (Φ : FP M.ext),
      Φ.Hyp ∧ 2 + (M.d + 1) * (M.r * (1 + P.εh / P.τ0) + 1) ≤ Φ.ν ∧
      Φ.ζ = Φ.ζ' ∧ P.Forks 𝒜.φ (chainLam s 𝒜.q 0 ^ 2) ∧ Par.AdvLevels hP h.ext Φ e.ext (wideT (F.tree out ev)).ext 𝒜.φ 0 0 0 0 ∧
      (∀ k, (P.keyT nx k).adv 𝒜.φ ≤ 0 ∧ (P.keyR nx k).adv 𝒜.φ ≤ 0) ∧
      (F.model out ev).accept 𝒜 - (Par.chainX hP h.ext Φ e.ext).pr (Par.okSuccess e.ext) 𝒜.φ
        ≤ 1.03 * chainLam s 𝒜.q 0 ^ 2 * chainEps s + δ + (s.d + 2) ^ 2 / (Fintype.card s.K - 2) := by
  have H := Rules.hyp (out := out) hK ck ev
  have h := wide_hyp (M := F.model out ev) H.data
  have ne : (F.nodeExt out ev).Hyp := fun ρ c R f m ch n g => ⟨(h.N ρ c R f m ch n g).1, rfl⟩
  have k := chain_rounded h 𝒜 (h.rb_pos (default : Rec s Nm).1) (εh := chainEps s) (le_max_of_le_left (by positivity))
    (F.eps_le out ev) δ0 δ1 (wideT_hyp (t := F.tree out ev) H.tree) nc.dg nc.tr nc.nm id (nx := fun _ => (some 0, ()))
    (fun _ _ _ _ => rfl) ne
  rw [show Lam 𝒜.q (wide (F.model out ev)).rb = _ from lam_eq' F out ev _] at k
  exact ⟨h, fun _ _ _ _ => rfl, ne, wideT_hyp H.tree, h.rb_pos (default : Rec s Nm).1, k⟩
open WideBottomModel in
/-- Corollary 1 on the chain without its leaf: one read gives a word in which the leaf's body passes Check. -/
theorem chain_one_read : let M := above (F.model out ev) none; let t := aboveT (F.tree out ev) none
    ∃ h : M.Hyp, M.bot ∧ t.Hyp ∧ ∃ (hr : 0 < M.rb) (P₀ : Par M), let P := P₀.on 𝒜 hr; ∃ (hP : P.Hyp) (Φ : FP M),
      Φ.Hyp ∧ 3 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧
      P.Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) ∧ Par.AdvF hP h Φ t (Par.md1 M) (Par.exper M) 𝒜.φ 0 0 0 0 ∧
      (P.nameG.adv 𝒜.φ ≤ 0 ∧ P.nameG1.adv 𝒜.φ ≤ 0 ∧ P.nameG2.adv 𝒜.φ ≤ 0) ∧
      ‖pj M.acc 𝒜.φ‖ ^ 2 - P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) 𝒜.φ
        ≤ 1.03 * Lam 𝒜.q M.rb ^ 2 * chainEps s + δ + 2 * (M.d + 1) / (Fintype.card s.K - 2) := by
  have H := Rules.hyp (out := out) hK ck ev
  have h := above_hyp (M := F.model out ev) (n₀ := none) H.data (by rintro (_ | _) k <;> exact k rfl)
  exact ⟨h, trivial, aboveT_hyp H.tree, _, read_rounded h 𝒜 (h.rb_pos (default : Rec s Nm).1) (εh := chainEps s)
    (le_max_of_le_left (by positivity)) (F.eps_le out ev) δ0 δ1 (aboveT_hyp (t := F.tree out ev) H.tree) nc.dg nc.tr
    (nc.nm.mono above_seen) trivial⟩
end chain

section prover
open Fwd
variable {s : Shape} {Nm : Type} [Fintype Nm] (F : Rules s Nm) (I : Input s)
/-- Completeness: a prover whose words hold passing bodies of the leaf builds a path of depth d with d + 1 classical
queries and is accepted with probability 1, for all hashes. -/
theorem chain_complete (o : F.Opens I) : (∀ a, (F.path I a).dep = Fin.last s.d) ∧
    (F.honest I fun _ => True).accept (F.prover I _) = 1 ∧ Nonempty (Flags (F.prover I fun _ => True) 0 (s.d + 1)) :=
  ⟨fun _ => rfl, Rules.accepted (fun _ => trivial) (.inl o), ⟨F.proverFlags I _⟩⟩
/-- A variant that loses: if nodes skip the leaf's Check, a statement without a witness is accepted with probability 1. -/
theorem chain_broken (nk : ¬ F.chk) (d : s.d ≠ 0) (no : ∀ w, ¬ F.Rel I.x w) :
    (F.honest I fun a => ∀ x w, (F.path I a).ct 0 = .inl x → ¬ F.Rel x w).accept (F.prover I _) = 1 :=
  Rules.accepted (fun _ _ w e => Sum.inl.inj e ▸ no w) (.inr ⟨nk, d⟩)

variable {K X : Type} [Field K] [Fintype K] [CharP K 2] [Fintype X] [Inhabited X] {k : ℕ} (t d : ℕ)
  (ok : X → Fin (k + 1) → K → Prop)
/-- Hashes without collisions exist at every depth, and so do honest provers. -/
theorem flat_instance {A : Type} [Fintype A] (out : A → Path (flatShape K X k t d) _) (ev : A → Prop) (chk : Prop) :
    ((flat t d ok chk).model out ev).NoColl ((flat t d ok chk).tree out ev) ∧
    ∀ x w, (∀ p, ok x p (w p)) → (flat t d ok chk).Opens (flatInput t d x w) :=
  ⟨⟨Sum.inl_injective, Sum.inl_injective, Rules.code_inj rfl ev⟩, fun _ _ => flat_opens t d ok chk⟩
/-- The round error is needed: if only the columns in G can be right, fewer than half, then x has no witness, and
the prover is accepted with probability at least (|G|/ℓ)^t. -/
theorem flat_cheat (x : X) (w : Fin (k + 1) → K) (G : Finset (Fin (k + 1))) (few : 2 * G.card < k + 1)
    (only : ∀ p v, ok x p v → p ∈ G) (good : ∀ p ∈ G, ok x p (w p)) : (∀ w', ¬ (flat t d ok True).Rel x w') ∧
    ((G.card : ℝ) / (k + 1)) ^ t ≤ ((flat t d ok True).honest (flatInput t d x w) fun _ => True).accept
      ((flat t d ok True).prover _ _) := flat_cheats t d ok x w G few only good
/-- With a binary Merkle tree over 2^n columns and arbitrary hashes, honest provers exist as soon as a word of k symbols can
hold a root and t openings. -/
theorem merkle_instance {Col D Nm : Type} [Fintype Col] [Fintype D] [Inhabited D] [Fintype Nm] {n k : ℕ}
    (e : Short Col D t n ↪ (Fin k → K)) (ok : X → (Fin n → Bool) → Col → Prop) (hdg htr : Nd Col D ⊕ (Fin k → K) → D)
    (hnm : ((merkleShape K X Col D k t n d).sig Nm Unit).Cont → Nm) (x : X) (f : (Fin n → Bool) → Col)
    (h : ∀ p, ok x p (f p)) : (merkle e ok hdg htr hnm).Opens (merkleInput e htr f x) := merkle_opens e ok hdg htr hnm f h
/-- A binary tree has more nodes than digests, so its hashes always collide. -/
theorem merkle_collides {Col D Nm A : Type} [Fintype Col] [Fintype D] [Inhabited D] [Fintype Nm] [Fintype A] {n k : ℕ}
    (e : Short Col D t n ↪ (Fin k → K)) (ok : X → (Fin n → Bool) → Col → Prop) (hdg htr : Nd Col D ⊕ (Fin k → K) → D)
    (hnm : ((merkleShape K X Col D k t n d).sig Nm Unit).Cont → Nm) (out : A → Path _ Nm) (ev : A → Prop) :
    ¬ ((merkle e ok hdg htr hnm).model out ev).NoColl ((merkle e ok hdg htr hnm).tree out ev) := fun nc => by
  have := Fintype.card_le_of_injective htr fun _ _ h => nc.tr (congrArg Sum.inl h)
  have p : 0 < Fintype.card (Fin k → K) := Fintype.card_pos
  simp only [Fintype.card_sum, Fintype.card_prod] at this
  nlinarith [Nat.le_mul_self (Fintype.card D)]
end prover

/-- A collision wins the collapsing game with advantage 1/2. -/
theorem game_collision {Str Dg : Type} [Fintype Str] {h : Str → Dg} {m₀ m₁ : Str} (ne : m₀ ≠ m₁) (e : h m₀ = h m₁) :
    (pairGame h m₀ m₁).Valid h ∧ ‖plus‖ ^ 2 = 1 ∧ (pairGame h m₀ m₁).adv plus = 1 / 2 := pairGame_wins ne e
/-- Queries may be in superposition: one query gives the parity of two cells with probability 1. -/
theorem superposition_query : deutsch.q = 1 ∧
    ‖pj (fun b : Bas Bool Bool Bool => b.1 = xor (b.2 false) (b.2 true)) deutsch.φ‖ ^ 2 = 1 := ⟨rfl, deutsch_wins⟩
/-- The setting of Fill can hold with a colliding hash: a qubit supplies either preimage at one place. -/
theorem fill_instance {ζ : ℝ} (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) :
    ∃ s : FillIn (Reg Bool ℂ) (Reg Bool ℂ) Bool Unit Bool Bool Unit, s.Ok (fun _ _ => ()) 1 ∧ s.ζ = ζ ∧ s.S.s = univ ∧
      ∀ ω, s.S.V ω = pj (· = ω) ∧ s.S.opens ω = univ ∧ s.S.val ω () = ω := by
  obtain ⟨n, C, p⟩ := fillPar_ex (ν := 0) (N := 1) le_rfl ζ0 ζ1 le_rfl le_rfl
  exact ⟨⟨⟨1, fun ω => pj (· = ω), univ, univ, fun _ => univ, fun ω _ => ω, fun _ => le_rfl,
      pj_orth fun _ _ _ a b => a.symm.trans b, fun _ => Subset.rfl⟩, ⟨fun v _ => v, fun _ => 1, default, default⟩, 0, 0, ζ, 1, 1,
      _, n, C⟩, ⟨Pos.zero, by simp, p, by simp, by simp, fun _ _ => le_rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ e => e 0 one_pos⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

attribute [local instance] Fintype.ofFinite in
open Fwd in
/-- Depth 64, ε̂ = 2^(−127), δ = 1/8 and q ≤ 2^60 as in Section 10, with |K| = 2^128.  The error is at most 0.16. -/
theorem chain_numbers {X A : Type} [Fintype X] [Inhabited X] [Fintype A] {k : ℕ}
    (ok : X → Fin (k + 1) → GaloisField 2 128 → Prop) (out : A → Path (flatShape (GaloisField 2 128) X k 127 64) _)
    (ev : A → Prop) (𝒜 : ((flat 127 64 ok True).model out ev).Adv) (hq : 𝒜.q ≤ 2 ^ 60) :
    ∃ (h : ((flat 127 64 ok True).model out ev).Hyp) (hr : _) (P : Par _) (hP : (P.on 𝒜 hr).Hyp) (Φ : FP _),
      Φ.Hyp P.ν ∧ failure hP h Φ 𝒜.φ ≤ 0.16 := by
  have c : Fintype.card (GaloisField 2 128) = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
  obtain ⟨h, hr, P, hP, Φ, -, hΦ, -, -, k⟩ := chain_extraction (flat 127 64 ok True) out ev (by rw [c]; norm_num) trivial
    (flat_instance 127 64 ok out ev True).1 𝒜 (δ := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨h, hr, P, hP, Φ, hΦ, k.trans ?_⟩
  have q : (𝒜.q : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
  have r : √(((0 : ℕ) : ℝ) + 2 * ((64 : ℕ) + 1)) ≤ 12 := Real.sqrt_le_iff.2 (by norm_num)
  have l : (2 * 𝒜.q + √(((0 : ℕ) : ℝ) + 2 * ((64 : ℕ) + 1))) ^ 2 ≤ (2 ^ 61 + 12) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  simp only [chainLam, chainEps, c]
  norm_num at l ⊢
  linarith
open Fwd in
/-- The same parameters with arbitrary hashes and a tree of depth h.  If every game and the finder have advantage at most ε,
the error is at most 0.16 + 65(75 + 32h)ε. -/
theorem chain_numbers_hash {s : Shape} {Nm A : Type} [Fintype Nm] [Fintype A] (F : Rules s Nm) (out : A → Path s Nm)
    (ev : A → Prop) (ck : F.chk) (c : Fintype.card s.K = 2 ^ 128) (t : s.t = 127) (d : s.d = 64) (p : 127 ≤ Fintype.card s.Pos)
    (𝒜 : (F.model out ev).Adv) (hq : 𝒜.q ≤ 2 ^ 60) :
    ∃ (h : (F.model out ev).Hyp) (hr : _) (P : Par _) (hP : (P.on 𝒜 hr).Hyp) (Φ : FP _), Φ.Hyp P.ν ∧
      ∀ ε, Par.AdvFinal hP h Φ (F.tree out ev) 𝒜.φ ε ε ε ε ε → failure hP h Φ 𝒜.φ ≤ 0.16 + 65 * (75 + 32 * s.h) * ε := by
  have H := Rules.hyp (out := out) (by rw [c]; norm_num) ck ev
  obtain ⟨hr, P, hP, Φ, hΦ, -, -, -, k⟩ := main_extraction_rounded H (fun _ _ => le_rfl) (fun _ => univ_nonempty)
    (εh := 1 / 2 ^ 127) (δ := 1 / 8) (by norm_num) (fun τ _ => by
      dsimp only; split_ifs <;> simp only [t, c] <;> norm_num) (by norm_num) (by norm_num) (np := 127)
    (fun _ => card_image_le.trans (by simp [t])) p 𝒜
  refine ⟨H.data, hr, P, hP, Φ, hΦ, fun ε a => (k _ _ _ _ _ a).trans ?_⟩
  have e := a.dg0
  have q : (𝒜.q : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
  have r : √((2 : ℝ) * (64 + 1)) ≤ 12 := Real.sqrt_le_iff.2 (by norm_num)
  have l : (2 * 𝒜.q + √((2 : ℝ) * (64 + 1))) ^ 2 ≤ (2 ^ 61 + 12) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have J : (⌈Real.logb (5 / 4) 1572864⌉₊ : ℝ) ≤ 64 := by
    exact_mod_cast Nat.ceil_le.2 ((Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).2 (by rw [Real.rpow_natCast _ 64]; norm_num))
  simp only [Hash, c, d, Nat.cast_ofNat, div_div_eq_mul_div]
  generalize (2 * 𝒜.q + √((2 : ℝ) * (64 + 1))) ^ 2 = B at l
  norm_num at l ⊢
  have := mul_le_mul_of_nonneg_right J (by positivity : 0 ≤ 2 * ε + s.h * ε)
  have := mul_le_mul_of_nonneg_right l e
  nlinarith

end LoggedPcdResults
