import Gyre.Band.Reshare.Proof.Core
import Gyre.Reshare.Proof.KeyIs
/-! # Honest shares fit, and a resharing keeps the key -/
noncomputable section
namespace Gyre.Band.Reshare
open Common Classical Finset Polynomial Gyre.Reshare
open Gyre.Circuit (KeyDraw)
open Gyre.Engine (Setup Poly Coins Statement)
open Gyre.Band.Engine (band good)
open scoped ENNReal
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

/-- An event that needs luck is no likelier than luck. -/
theorem le_luck (𝒜 : Adversary p) {qG a : ℕ} (hb : Bounded 𝒜 qG a) (P : State p → Prop)
    (hP : ∀ ω s, Reached band H E ω s → P s → Lucky band H E ω s) : (World.plain H E).Pr (do
      let (_, s, _) ← play band H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
      pure (P s)) ≤ (qG + p.T * a) * luck p := by
  refine le_trans ?_ (luckBound p band H E 𝒜 qG a hb)
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  have luck_eq : ENNReal.ofReal (luckChance band H E 𝒜) =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real band H E 𝒜 ω)) fun y => Common.ind (Lucky band H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_map, mean_map]
  rw [luck_eq, ← mean_ind_true]
  refine (congrArg (mean · Common.ind) (Gyre.Engine.closed_law_bind _ _)).trans_le ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (Env.closed.law_sample_seq _ fun ω => real band H E 𝒜 ω)).trans_le ?_
  rw [mean_bind]
  refine mean_mono _ fun ω _ => mean_mono _ fun y hy => ?_
  refine ((congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)).trans_le (ind_mono ?_)
  exact hP ω _ (real_reached 𝒜 ω y hy)

theorem fits : Fits := by
  intro p H E 𝒜 qG a hb
  have := le_luck (H := H) (E := E) 𝒜 hb (fun s => ∃ sid : Sid p, ∃ V, sid.1.Fit ∧ ¬ ∃ P : List (Poly p), (∀ c ∈ P, sid.1.com.cut c = c) ∧
      ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (sid.1.com.at · j)) fun _ _ hs h => unfit_lucky good hs h
  convert this using 3

theorem keeps : Keeps := by
  intro p H E 𝒜 qG a hb
  refine le_luck 𝒜 hb (fun s => ∃ x ∈ s.disk, x.2.1.Fit ∧ ¬ ∃ key : Pair, Short key ∧ x.2.1.key.2 = image (E x.2.1.key.1) key ∧
      ∀ name : Name p, name.Fit → name.root = x.2.1.root → ∃ P : Fin (5 * 256) → Poly p, ∀ k,
      name.com.cut (P k) = P k ∧ ((∃ j, (s.stored j name).isSome) → P k 0 = modq key.1 k) ∧
        ∀ j v, (j, name, v) ∈ s.disk → v k = name.com.at (P k) j) ?_
  rintro ω s hs ⟨⟨j, name, v⟩, hd, fit, h⟩
  by_contra hL
  have B := (reaches p band good H E ω).2 s hs
  have I := B.inv good hL
  obtain ⟨k, a, b⟩ := B.line_key good hL hd fit
  obtain ⟨b₁, b₂⟩ := b k a
  refine h ⟨k.key, Gyre.Circuit.size_key k, by rw [(B.line_zero good hL hd fit ω).1, b₁], fun n nf e => ?_⟩
  by_cases hn : ∃ i u, (i, n, u) ∈ s.disk
  swap
  · refine ⟨0, fun k => ⟨n.com.cut_zero, fun ⟨i, hi⟩ => ?_, fun i u hu => (hn ⟨i, u, hu⟩).elim⟩⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hi
    exact (hn ⟨i, u, stored_mem hu⟩).elim
  obtain ⟨i, u, hu⟩ := hn
  obtain ⟨ok, -, -, -, deg, -⟩ := I.stored i n u hu nf
  refine ⟨fun k e => (keyPoly band H E ω n k).coeff e.val, fun c => ⟨(coeff_spec ok (deg c)).1, fun _ => ?_, fun i' u' hu' => ?_⟩⟩
  · show (keyPoly band H E ω n c).coeff 0 = _
    rw [coeff_zero_eq_eval_zero, (B.line_zero good hL hu nf ω).2, e]
    exact congrFun b₂ c
  · rw [(coeff_spec ok (deg c)).2, (I.stored i' n u' hu' nf).2.2.2.1]
end Gyre.Band.Reshare
