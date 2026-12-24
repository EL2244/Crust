import OneRound.Honest
import OneRound.Servers
import OneRound.SplitPins
import OneRound.TightPins

/-! Lemma 2 without the definitions of its proof, and the statements about the learner, redrawing and `masked` at
concrete parameters, including edges of their hypotheses. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Witness

variable {X : Type} {Y : X → Type} [Fintype X]

section Split

variable {q e : ℕ}

attribute [local irreducible] Split.g Split.learner

/-- Lemma 2 for a protocol and the parts `S` and `Sᶜ`, with the learner and `g` left unnamed. In part (b) the adversary
has sent the first move on `pw₀` with coins `c₀` to `S`; `F` and `c₂` are further coins. -/
theorem lemma_two [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server D K : Type} [Fintype Server]
    (P : Protocol Y Server D K) (S : Finset Server) (hq : P.Queries q) (q1 : 1 ≤ q) (e1 : 1 ≤ e) (pw pw₀ : D) :
    let n := 4 * q ^ 3 * e ^ 4 + 5 * q ^ 2 * e ^ 2
    ∃ (T : Type) (L : P.Pub → (S → P.Msg) → Alg Y T) (g : T → ℝ),
      (∀ pub m, (L pub m).Queries n) ∧ (∀ τ, 0 ≤ g τ ∧ g τ ≤ 1) ∧
      let mean (β : D) : ℝ := 𝔼 w : Oracle Y × P.Coins × P.Coins,
        let pub := ((P.setup pw w.2.1).run w.1).2.1
        g ((L pub fun k => ((P.first β pub w.2.2).run w.1).1 k).run w.1)
      Pr (P.Recovers pw) ≤ mean pw + 5 / e ∧
        ∃ cand : P.Pub → (↥Sᶜ → P.State) → P.Coins → (S → P.Reply) → Oracle Y → (↥Sᶜ → P.Coins) → Alg Y (Option K),
          (∀ pub st c₀ r F c₂, (cand pub st c₀ r F c₂).Queries (n + 2 * q)) ∧
          mean pw₀ - 3 / e ≤ Pr fun (((c₀, F, c₂), O, cu, c₁) :
              (P.Coins × Oracle Y × (↥Sᶜ → P.Coins)) × Oracle Y × P.Coins × (S → P.Coins)) =>
            let (key, pub, st) := (P.setup pw cu).run O
            let (m, _) := (P.first pw₀ pub c₀).run O
            (cand pub (fun k => st k) c₀ (fun k => (P.serve k (st k) (m k) (c₁ k)).run O) F c₂).run O = some key := by
  intro n
  have : n = Split.μ q e + Split.ν q e := by simp only [n, Split.μ, Split.ν]; ring
  obtain ⟨cand, queries, finds⟩ := Split.attack (hq.split S) q1 e1 pw pw₀
  rw [this, ← Protocol.Pr_split_recovers S pw]
  refine ⟨_, (P.split S).learner q e pw pw₀, (P.split S).g q e pw pw₀, (P.split S).learner_queries q e pw pw₀,
    fun τ => ⟨(P.split S).g_nonneg q e pw pw₀ τ, (P.split S).g_le_one q e pw pw₀ τ⟩,
    Split.honest (hq.split S) q1 e1 pw pw₀, cand, queries, finds.trans_eq (congrArg Pr (funext fun ω => ?_))⟩
  simp only [Split.Finds, Protocol.split, Protocol.serveAll, Alg.run_pi]

/-- `Split.honest` needs the bound on the queries once `e > 5`. If the set-up reads more than `μ` points, phase 1 runs out and `g` is 0,
while every recovery returns the key. -/
theorem runs_out {C : Type} [Fintype C] [Nonempty C] (q1 : 1 ≤ q) (e1 : 1 ≤ e) (many : Split.μ q e < Fintype.card X) (pw₀ α β : C → List X) :
    let P := Pins.Split.reads X C; let pw := fun _ => univ.toList
    Pr (P.Recovers pw) = 1 ∧ ∀ w, P.g q e pw pw₀ (P.W q e pw pw₀ α β w) = 0 := by
  intro P pw
  refine ⟨by simp [Pr, Split.Recovers, P, Alg.run], fun w => P.g_of_not_done q e pw pw₀ fun done => ?_⟩
  have all : Pins.Split.heavy₁ q e pw = univ := filter_true_of_mem fun x _ => by
    have : 1 ≤ e * (q + Split.ν q e) := Nat.mul_pos e1 (by omega)
    simpa [pw, Pr, Split.η, -mul_inv_rev] using inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ _ by exact_mod_cast this)
  have := card_le_card ((Pins.Split.reads_done ..).1 done).1
  rw [(Pins.Split.reads_W ..).1, all, card_univ] at this
  omega

/-- `g` is also 0 if phase 2 has left a point that only the first move on `pw₀` reads. -/
theorem phase_two (q1 : 1 ≤ q) (e1 : 1 ≤ e) (x : X) (τ) (left : x ∉ τ.E.dom) :
    (Pins.Split.reads X Unit).g q e (fun _ => []) (fun _ => [x]) τ = 0 := by
  refine Split.g_of_not_done _ q e _ _ fun done => left (((Pins.Split.reads_done ..).1 done).2 ?_)
  have : (2 : ℝ) ≤ 2 * q * e := by exact_mod_cast (show 2 ≤ 2 * q * e by nlinarith)
  simpa [Pins.Split.heavy₂, Pr, Split.θ, -mul_inv_rev] using inv_anti₀ two_pos this

end Split

section Learner

variable {Ω M : Type} [Fintype Ω] (s : Scene Y Ω M) {E : Part Y} (hE : ∀ ω, E.Agrees (s.oracle ω))
include hE

attribute [local irreducible] Scene.learn

/-- Three points in a view, `θ = 1 / 4` and 24 queries. -/
theorem not_done_three (hq : ∀ ω, #(s.asked ω) ≤ 3) : let t := s.history (1 / 4) 24 E
    Pr (fun ω => ¬ s.Done (1 / 4) (t ω).1 (t ω).2) ≤ 1 / 2 :=
  le_trans (s.Pr_not_done (1 / 4) (n := 24) (q := 3) (by norm_num) (by norm_num) hq hE) (by norm_num)

/-- Empty views and one query. -/
theorem not_done_none {θ : ℝ} (hθ : 0 < θ) (hq : ∀ ω, s.asked ω = ∅) : let t := s.history θ 1 E
    Pr (fun ω => ¬ s.Done θ (t ω).1 (t ω).2) ≤ 0 :=
  le_trans (s.Pr_not_done θ (n := 1) (q := 0) hθ (by norm_num) (by simp [hq]) hE) (by norm_num)

/-- Two points that were not learned, after 5 queries, for `θ = 1 / 8` and for `θ = 0`. -/
theorem meets_two (Z : M × Part Y → Finset X) (hZ : ∀ t, #(Z t \ t.2.dom) ≤ 2) :
    let p (θ : ℝ) := Pr fun ω => let t := s.history θ 5 E ω; s.Done θ t.1 t.2 ∧ ¬ Disjoint (Z t) (s.asked ω \ t.2.dom)
    p (1 / 8) ≤ 1 / 4 ∧ p 0 ≤ 0 :=
  ⟨le_trans (s.Pr_meets (1 / 8) (by norm_num) 5 hE Z hZ) (by norm_num),
    le_trans (s.Pr_meets 0 (by norm_num) 5 hE Z hZ) (by norm_num)⟩

end Learner

/-- The value at `true` is kept, and the value at `false` is kept if the first is `true`. -/
theorem redraw_read (f : (Bool → Bool) → ℝ) :
    𝔼 O : Bool → Bool, 𝔼 R : Bool → Bool, f (fun x => if x ∨ O true then O x else R x) = 𝔼 O, f O := by
  convert (expect_redraw Pins.stopping_read f).symm using 4 with O R
  funext x
  cases x <;> cases h : O true <;> simp [piecewise, h]

instance prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The elements from `a` on of the field with 7 elements. -/
def range (n a : ℕ) (h : Function.Injective fun k : Fin n => ((k + a : ℕ) : ZMod 7) := by decide) : Fin n ↪ ZMod 7 := ⟨_, h⟩

/-- Five servers at the points 1 to 5 with `f₀ = 2`, and one server with `f₀ = 0`, for the passwords 0 to 5. -/
theorem tight_five [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] :
    let P := masked Y 2 (range 6 0) (range 5 1); let P' := masked Y 0 (range 6 0) (range 1 1)
    P.Queries 0 ∧ (∀ pw ω, P.Recovers pw ω) ∧ (∀ A : P.Adversary ∅, A.advantage ≤ 1 / 6) ∧
      (∀ i k, ∀ A : P.Adversary {i, k}, A.advantage ≤ 1 / 6) ∧ ∀ A : P'.Adversary ∅, A.advantage ≤ 1 / 6 := by
  have ⟨queries, recovers, bound⟩ := tight Y (f₀ := 2) (by simp) (range 6 0) (range 5 1) (by decide)
  have ⟨_, _, bound'⟩ := tight Y (f₀ := 0) (by simp) (range 6 0) (range 1 1) (by decide)
  exact ⟨queries, recovers, fun A => le_trans (bound ∅ (by simp) A) (by norm_num),
    fun i k A => le_trans (bound {i, k} card_le_two A) (by norm_num), fun A => le_trans (bound' ∅ (by simp) A) (by norm_num)⟩

end OneRound.Witness
