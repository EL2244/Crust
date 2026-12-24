import Rime.Proof.Identity.Game.Closed
import Rime.Reasons.Proof.Bound.Room
import Rime.Reasons.Proof.Bound.Shown
open Common.Hop Rime.Model Rime.Model.Closed Rime.Model.Identity
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Reasons.Tops
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool Rime
open Rime.Model.Closed (Advantages eps size ch lin_counted entry one_le_side)
variable {ρ : Row} {W : World ρ.n}

theorem covers_named (T : Ties) (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld weak q N Q a} {m : Notion W.identity} (om : m.Ok) (f : Bound.Fit C' ld)
    (cap : W.qRun ≤ 2 ^ 64) (lo : 2 ^ 86 ≤ Q) (hf : (1 + 1) * q + (calls (setting ρ W) (Share.work ρ) (2 * N) + 1 * 0) ≤ Q)
    {w : Encoding.Wire (setting ρ W)} {A : Player (both (code w)) ShownValues (Output ρ W)} (b : (Gains.counted q).Bounds Sum.isLeft A)
    (n : Sends Sum.isLeft A N) (K : Covers m C' ld weak (Shown.fromBoth A) (eps Q) a) :
    Closed.Covers C' ld weak (Shown.fromBoth A) (eps Q) { a with identity := a.identity + added m N (eps Q) } := by
  cases m with
  | named => exact ⟨K.identity.trans (add_zero _).ge, K.kem, K.prf, K.mlwe, K.last⟩
  | hedged δ d =>
    refine ⟨?_, K.kem, K.prf, K.mlwe, K.last⟩
    obtain ⟨b₀, n₀, -⟩ := T.relayed ρ W _ _ A (Gains.counted q) N
    obtain ⟨b', n'⟩ := pass_mat (code w) _ (b₀ b) (n₀ n)
    exact both_keys (T := signer ρ W) (B := keyStage (Shown.fromBoth A)) Identity.hop (fitMasked hρ f) cap om
      ((lin_counted q).under (· + 1) 0) lo hf b' n' (hedged_mat (code w) (down_fresh A)) K.identity
theorem closed_of (T : Ties) (F : Follows) (K : Costs) : Closed := by
  intro ρ hρ W C' ld fit cap m x k weak q N w A om hx hk hw hq hN ε
  have ok : ch.Ok := ⟨by norm_num [ch], by norm_num [ch], by norm_num [ch], by norm_num [ch]⟩
  have few : #W.C < ρ.t := (card_le_card fit.sub).trans_lt (by
    have e : #C'.1 = ρ.t - 1 := C'.2; have := (entry ρ hρ).1.t.1; change #C'.1 < ρ.t; omega)
  have ε0 : 0 ≤ ε := by unfold ε eps; positivity
  obtain ⟨n, c, -⟩ := ((K ρ W).2 w hw).2.1 A N hN
  obtain ⟨room, hf⟩ := Closed.Roomy.room_size (W := W) hρ q N
  have b := (tools.meets _ _ _ _ _).1 _ _ (c q hq)
  obtain ⟨-, mv⟩ := T.least ρ hρ W w (explain (readBoth (code w)) A) hw
  have one (a) (k : Covers m C' ld weak (direct A) ε a) := covers_named T hρ om fit cap.1 (Nat.le_add_left _ _) hf b n k
  have each (h) (hh : h ∉ W.C) (a) (k : Covers (W := counting W h) m C' ld weak (innerAt h A) ε a) :
      Closed.Covers (W := counting W h) C' ld weak (innerAt h A) ε { a with identity := a.identity + added m N ε } := by
    rw [← show added (W := counting W h) m N ε = added m N ε by cases m <;> rfl]
    exact covers_named (W := counting W h) T hρ om (fit_counting fit hh) cap.1 (Nat.le_add_left _ _) hf ((mv h).1 _ b) ((mv h).2 N n) k
  simp only [chance_eq ((F ρ hρ W).2 w hw).2.1, ← side_add]
  by_cases hQ : Closed.size ρ q N ≤ 2 ^ 256
  · have p := pos_counted (q + own W 30 N)
    refine ⟨fun a k => (le_fewest (m := .named) T hρ fit ok trivial hx hk p hw _ b n).trans (sum_le_sum fun h hh => ?_),
      fun a k => (le_both (m := .named) T hρ fit ok trivial hx hk p hw _ b n).trans ?_⟩
    · exact Closed.Roomy.row_le (W := counting W h) Num.claims passes hρ cap few room hQ
        (each h (mem_sdiff.1 hh).2 _ (k h (mem_sdiff.1 hh).2))
    · exact Closed.Roomy.row_le Num.claims passes hρ cap few room hQ (one a k)
  · have ε1 : 1 ≤ ε := by
      have : (2 : ℝ) ^ 256 ≤ Closed.size ρ q N := by exact_mod_cast (not_le.1 hQ).le
      unfold ε eps; linarith only [this]
    refine ⟨fun a k => (chance_le_one _ _).trans (ε1.trans ?_),
      fun a k => (chance_le_one _ _).trans (ε1.trans (one_le_side ε0 (one a k)))⟩
    let s (h) := Closed.side ρ W weak ε { a h with identity := (a h).identity + added m N ε }
    have le (h) (hh : h ∈ univ \ W.C) : ε ≤ s h :=
      one_le_side (W := counting W h) ε0 (each h (mem_sdiff.1 hh).2 _ (k h (mem_sdiff.1 hh).2))
    have mem : W.h ∈ univ \ W.C := mem_sdiff.2 ⟨mem_univ _, fit.honest⟩
    exact (le _ mem).trans (single_le_sum (f := s) (fun h hh => ε0.trans (le h hh)) mem)
theorem claims_of (T : Ties) (sl : Shown.Lifts) (F : Follows) (K : Costs) (l : Lifts) (g : Forgets) (h : Host) (c : Cut) : Claims :=
  have S := shown_of T
  have E := each_of S F K
  ⟨⟨T.same, T.rare, T.relayed, T.least, S, sl⟩, F, K, l, g, h, E, printed_of E c, closed_of T F K⟩
end Rime.Reasons.Tops
