import Gyre.Unfiltered.NoMessage.End
import Gyre.Unfiltered.Proof.Calls
import Gyre.Unfiltered.Proof.Top
open Gyre.Unfiltered Common Common.Coin

noncomputable section
attribute [local irreducible] Coin.unif setup game box play
namespace Gyre.Unfiltered.NoMessage
open Classical Finset Gyre.Unfiltered.Ending
open scoped ENNReal

theorem calls_map {Q α β : Type} {R : Q → Type} {p : Coin.Prog Q R α} {c : Q → Bool} {m : ℕ} (f : α → β) (h : p.Calls c m) :
    (f <$> p).Calls c m := Calls.bind (m' := 0) h fun _ _ => trivial
theorem caps_limited {𝒜 : Attacker} {qH N : ℕ} (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) (rho A t v) :
    Caps (limited 𝒜 rho A t v) qH N := ⟨calls_map _ (hc ..).1, calls_map _ (hc ..).2⟩

theorem real_le_limited (𝒜 : Attacker) : Coin.Pr (real 𝒜) ≤ Coin.Pr (Unfiltered.real (limited 𝒜)) := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one _ _)) ?_
  show prob _ _ ≤ prob _ _
  rw [← add_zero (prob (Unfiltered.real _) _)]
  unfold real Unfiltered.real
  refine prob_bind_le fun A _ => ?_
  rw [game_eq, game_eq]
  refine prob_bind_le fun rho _ => prob_bind_le fun r _ => ?_
  cases r.1.2 with
  | none => exact le_self_add
  | some key =>
    rw [Option.elim_some, Option.elim_some, limited_eq, play_map]
    unfold play
    refine prob_bind_le fun o _ => prob_bind_le fun ⟨⟨f, s⟩, T⟩ _ => ?_
    by_cases h : Stock.hints f.h ≤ 55
    · simp only [limit, if_pos h, decide_eq_true h, bind_and_true]
      exact le_self_add
    · rw [prob_zero fun l => h (of_decide_eq_true (leaf_and l).2)]
      exact zero_le

theorem forges_eq (B : Stock.Seed → Mat → Vec 6 Fq → Coin.P Forgery) : forges B =
    Coin.Pr (Coin.unif Mat >>= fun A => box 5 (-4) 8 >>= fun s1 => box 6 (-4) 8 >>= fun s2 => Coin.unif Stock.Seed >>= fun rho =>
           B rho A (A.app s1 + s2) >>= Stock.verify rho A (A.app s1 + s2)) :=
  Eqv.Pr (Eqv.bind_right fun _ _ => (Eqv.comm _ _ _).trans (Eqv.bind_right fun _ _ => Eqv.comm _ _ _))

theorem end_le (henc : Encodings) {𝒜 : Attacker} {qH N : ℕ} (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) :
    Coin.Pr (do let A ← Coin.unif Mat; toKey (limited 𝒜) A (A.app (← box 5 (-4) 8) + (← box 6 (-4) 8))) ≤
           forges (toForger 𝒜) + (qH + 3 * N + 4) ^ 2 / 2 ^ 512 := by
  have hcost : cost (qH + 3 * N + 4) (qH + 3 * N + 4) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by simp))
  have hfin := fun (p : Coin.P Bool) => ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one p fun _ => none)
  have e : (cost (qH + 3 * N + 4) (qH + 3 * N + 4)).toReal = (qH + 3 * N + 4) ^ 2 / 2 ^ 512 := by
    rw [cost, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv, sq]
    push_cast; rfl
  rw [forges_eq, Pr_eq, Pr_eq, ← e, ← ENNReal.toReal_add (hfin _) hcost]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _, hcost⟩) ?_
  exact noAsk_le (NoAsk.unif _) fun A _ => noAsk_le (NoAsk.box ..) fun s1 _ => noAsk_le (NoAsk.box ..) fun s2 _ =>
    games_le henc hc A _

theorem toForger_calls {𝒜 : Attacker} {qH N : ℕ} (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) (rho A t) :
    (toForger 𝒜 rho A t).Calls (fun _ => true) (qH + 2 * N + 1) := by
  rw [toForger_eq, show qH + 2 * N + 1 = 1 + (qH + 2 * N + 0) by omega]
  refine Top.noAsk_bind_calls (NoAsk.setup A) fun r => ?_
  cases r.2 with
  | none => trivial
  | some key =>
    rw [Option.elim_some]
    exact Top.play_calls (m := 0) (hc rho A t r.1) A rho t (Top.oneCall_draw A 0 0 t _ _) fun f s => trivial

attribute [local irreducible] toForger in
theorem top : Entropy → HopAhead → HopMet → HopMask → HopAll → HopKey → Encodings → Unforgeable := by
  intro entropy ahead met mask all key henc 𝒜 qH N hc
  have hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N := hc
  refine ⟨?_, toForger_calls hc⟩
  have h0 := real_le_limited 𝒜
  have h1 := Top.real_le entropy ahead met (caps_limited hc)
  have h2 := Top.keyed_le mask (limited 𝒜) N
  have h3 := (all _ qH N (caps_limited hc)).trans (key _)
  have h4 := end_le henc hc
  rw [h3] at h2
  generalize (N * (qH + 3 * N + 4) / 2 ^ 1023 : ℝ) = c1 at h1 ⊢
  generalize ((qH + 3 * N + 4) ^ 2 / 2 ^ 512 : ℝ) = c2 at h4 ⊢
  linarith

end Gyre.Unfiltered.NoMessage
