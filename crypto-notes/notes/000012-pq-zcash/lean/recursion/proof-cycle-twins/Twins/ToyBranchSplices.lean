import Twins.ToyBranchContent
import Twins.FullTwinHandles
import Twins.LightSimulatedExtraction
/-! Branches and splices in the toy: in the full twin a root is a ledger digest or a released root, and a splice is no empty event. -/
open Classical
noncomputable section
namespace LazyTwins.Joint
open Sys
variable {K : Type} [Fintype K] [Inhabited K] {a : Par K}
theorem plain (c : ∀ i, ¬ a.cm i) {q : Msg K → Prop} (h : ∀ y, q y → (stOf y).1.id = 1) : (S a).Plain (b a) q :=
  ⟨c, fun i t x a y e => by simp_all [b, S, mk, sOf], fun y m R => if_pos (h y m)⟩
/-- a splice: an object whose root is a handle and no released root -/
def Spl {n} (H : _root_.Fin n → K) (us : List (Node (T K))) (rl : List (ℕ × K)) : Prop :=
  ∃ u ∈ us, (∃ i, u.root = H i) ∧ ∀ e ∈ rl, e.2 ≠ u.root
/-- in the full twin: a root is the digest of a ledger call, or a released root -/
theorem root_cases (nl : ¬ a.ln) {n} {H : _root_.Fin n → K} {B rl us l} (g : (S a).GraphSim (brn a) rl B us l) (y : Spl H us rl) :
    (S a).Hit H B := by
  have k : ∀ {l}, (S a).LkSim (brn a) rl B l → ∀ r ∈ l, (∃ y, B (9, [], [y], none) = some r.root) ∨ ∃ e ∈ rl, e.2 = r.root := by
    intro l g
    induction l with
    | nil => nofun
    | cons r l ih =>
      refine List.forall_mem_cons.2 ⟨?_, ih g.2.2.2⟩
      have x : run _ (if _ then _ else _) = _ := g.1.2.2.2.2
      rw [if_neg fun q => g.2.1 q.2] at x
      unfold ap at x
      split at x
      · rw [if_neg nl] at x; exact .inl ⟨_, by simpa using x⟩
      · rename_i e
        obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
        exact Option.some.inj x ▸ (g.2.2.1 c m).elim (fun ⟨r', m', i⟩ => i.2.2 ▸ ih g.2.2.2 r' m') fun e => .inr ⟨_, e, rfl⟩
      · cases x
  obtain ⟨u, m, ⟨i, e⟩, n⟩ := y
  obtain ⟨r, m', j⟩ := (g.2 u m).resolve_right fun x => n _ x rfl
  obtain ⟨y, x⟩ := (k g.1 r m').resolve_right fun ⟨e, x, y⟩ => n e x (y.trans j.2.2)
  exact .inl ⟨_, _, i, ⟨nl, rfl⟩, x, j.2.2.trans e⟩
/-- the event is not empty: an honest object whose root is a handle is an accepted splice -/
theorem spl_run (nb : ∀ y, a.br y → a.fd) (c : ∀ i, ¬ a.cm i) {D y n s} (x : run (get D) (hon a y n) = some s) :
    (S a).AccBoth (b a) D (nd s.k) ∧ Spl (fun _ : _root_.Fin 1 => s.k.root) [nd s.k] [] :=
  ⟨((hon_ok nb x).1.settled c).1, _, List.mem_cons_self, ⟨0, rfl⟩, nofun⟩
/-- **The splice bound**, full twin less the gate of G, closed but for prg: any game with N salts, q calls, n handles. -/
theorem closed_splice {Sl Mu : Type} [Fintype Sl] [Nonempty Sl] [Fintype Mu] [Nonempty Mu] {N n q : ℕ} {η : ℝ} (η0 : 0 ≤ η)
    (G : K → K × K) (i : G.Injective) (Gm : K → (_root_.Fin n → K) × Mu → SG (T K) Sl N) (blocks : Pb (T K) → List (Node (T K))) :
    let c := fun τ => (⟨fun _ => False, False, id, (G · = τ), True⟩ : Par K)
    let g := fun x => avg fun ν : ((_root_.Fin n → K) × Mu) × (_root_.Fin N → Sl) =>
      (S (c x)).bBranch (brn (c x)) [] ((Gm (Function.invFun G x) ν.1).prog ν.2 0 [])
    (∀ s μ, (S (c (G s))).Salted η (Gm s μ) [] q) →
    (avg fun s => avg fun μ => avg fun ω => pr ((S (c (G s))).play ω (Gm s μ) (st0 [])) [] fun E =>
      let y := (S (c (G s))).held ω (Gm s μ) [] blocks E
      (S (c (G s))).Plain (b (c (G s))) (· ∈ y.1.rq) ∧ (∀ u ∈ blocks y.1, (S (c (G s))).AccBoth (b (c (G s))) y.1.Hs u) ∧
      Spl μ.1 (blocks y.1) y.2.2.1) ≤
      (q * (3 * q + 6) + 1 + n * q + n ^ 2) / Fintype.card K + N * q * η + ((avg fun s => g (G s)) - avg g) := by
  intro c g w
  refine (splice_full (δ := 0) (A := N) (s0 := 0) (D0 := []) G (fun x => S (c x)) (fun x => brn (c x)) Gm
    (fun x (ν : ((_root_.Fin n → K) × Mu) × (_root_.Fin N → Sl)) => (Gm (Function.invFun G x) ν.1).prog ν.2 0 [])
    (fun _ => ⟨(sound fun _ _ => trivial).sound fun _ => id, rare, keys, trivial, nofun, rfl⟩) η0 (fun _ => by simp)
    (fun s μ => ⟨w s μ, SG.tagged _ _⟩) (fun _ _ _ e => ⟨_, e⟩)
    (fun s => (zk_inv i (fun x => (S (c x)).bBranch (brn (c x)) []) Gm s).trans_le (add_zero _).ge) (fun x => b (c x))
    (fun x y e => ?_) blocks (fun _ μ p rl _ => Spl μ.1 (blocks p) rl) fun _ _ _ _ _ _ _ j _ => root_cases id j).trans ?_
  · refine dif_neg fun ⟨z, u⟩ => ?_
    have := un_cell u
    obtain ⟨y, y'⟩ := y
    cases e.2; subst this; cases u
  · have := kap_le (K := K) q
    have p : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    have : 0 ≤ q * (1 / (Fintype.card K : ℝ)) := by positivity
    have e : (Fintype.card K : ℝ) / Fintype.card (K × K) = 1 / Fintype.card K := by simp
    simp only [zero_add, List.length_nil, Nat.cast_zero, add_zero, e, add_div]
    rw [div_eq_mul_one_div ((n : ℝ) * q), div_eq_mul_one_div ((n : ℝ) ^ 2)]
    linarith
/-- the premises of beside_sim_light hold: light, hashed, the branch G(y) = τ, any game; closed but for prg -/
theorem closed_sim {U Sl Mu} [Fintype Sl] [Nonempty Sl] [Fintype Mu] [Nonempty Mu] {N q : ℕ} {η : ℝ} (η0 : 0 ≤ η) (F)
    (G : K → K × K) (i : G.Injective) (Gm : K → Mu → SG (T K) Sl N) :
    let c := fun τ => (⟨fun _ => False, True, F, (G · = τ), False⟩ : Par K)
    let S' := fun τ => (S (c τ)).withBr (brn (c τ))
    let g := fun x => avg fun ν : Mu × (_root_.Fin N → Sl) => (S' x).bRead (brn (c x)) [] ((Gm (Function.invFun G x) ν.1).prog ν.2 0 [])
    (∀ s μ, (S' (G s)).Salted η (Gm s μ) [] q) →
    (avg fun s => avg fun μ => avg fun ω => pr ((S' (G s)).play ω (Gm s μ) (st0 [])) [] fun E =>
      ¬ (S (c (G s))).WonL (U := U) [] (brn (c (G s))) ω (Gm s μ) [] E) ≤
      (q * (3 * q + 6) + 1) / Fintype.card K + N * q * η + ((avg fun s => g (G s)) - avg g) := by
  intro c S' g w
  have := beside_sim_light (U := U) (Hs := []) (δ := 0) (εh := 0) (A := N) (n0 := 0) (ix := fun _ => ()) (τ := fun _ => ()) G
    (fun _ w => (dc w : Tb K).2.1) (fun _ => .ret ()) (fun x _ => S (c x)) (fun x _ => b (c x)) (fun s _ => Gm s)
    (fun x _ (ν : Mu × (_root_.Fin N → Sl)) => (Gm (Function.invFun G x) ν.1).prog ν.2 0 []) le_rfl η0 le_rfl nofun
    (fun _ => by simp) (fun _ _ => ⟨light trivial id, fun _ => id, rare⟩) fun s _ _ x _ => by
      cases x
      exact ⟨le_rfl, nofun, fun _ _ _ _ => nofun, fun μ => ⟨w s μ, SG.tagged _ _⟩,
        (zk_inv i (fun x => (S' x).bRead (brn (c x)) []) Gm s).trans_le (add_zero _).ge⟩
  simp only [pr_zero fun _ _ _ => not_not.2 keys, avg_const, add_zero, ex, if_pos keys] at this
  refine this.trans ?_
  have := kap_le (K := K) q
  have : 0 ≤ (q : ℝ) ^ 2 / 2 * (1 / Fintype.card K) + q * (1 / Fintype.card K + (1 / Fintype.card K) ^ 2) := by positivity
  have e : (Fintype.card K : ℝ) / Fintype.card (K × K) = 1 / Fintype.card K := by simp
  simp only [kapLt, kapRows, List.length_nil, Nat.cast_zero, zero_mul, add_zero, zero_add, e, add_div _ (1 : ℝ) (Fintype.card K : ℝ)] at *
  change _ + _ + ((avg fun s => g (G s)) - avg g) + _ ≤ _
  linarith
end LazyTwins.Joint
