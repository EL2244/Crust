import Gyre.Party.Many.Witness.Sign
import Gyre.Party.Many.Witness.Signer
/-! # Witness and control for signing in the game on bytes with many records

Each run is a fixed list of moves with no call of the hash, as in `Win`, and its chance is very small. The list is that of an honest coordinator, and it names the
signature in advance. The KEM has one fixed secret, and each identity signature verifies. All seeds and the table are chosen. The table gives the first record the tape of
the key `k` and the second record a tape on which one attempt is accepted, it hides nothing from a member, and all formatted messages have one digest under it.
The standard's Assemble does not always answer, so it is no instance of `assemble` here. -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common
open Gyre.Party.Witness (toy decoder)
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop} (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
  (ha : ∀ pk ct z w, (assemble pk ct z w).isSome) (w : Bool) (k : Circuit.KeyDraw) (hE : Ends k.2.2) {ctx m : Bytes} (hc : ctx.length ≤ 255)
  (hm : m.length < 2 ^ 31)
include ha hE hc hm

/-- Witness, for either width, each key and each message. Four honest parties make the key at 3 of 4 and move it to a record at 5 of 6. The five honest members
of that record join a batch under the new name, approve the message and sign it. The verifier accepts, the game counts one attempt, and all clauses of a win hold
but one: the message is excused. -/
theorem signs_moved : ∃ τ old new P Q σ b l enc₀, let W := signer τ w; let M := formatted ctx m; let 𝒜 := script l (new.name, M, σ)
    l.length ≤ 296 ∧ Premises w (setup w) toy 16 decoder enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6 ∧
    0 < odds W w H E Ends 𝒜 fun y s => Signed W w H E Ends assemble l s k old new P Q (fun _ => (ctx, m)) M σ b ∧
      ∃ e, e.record = second old.name ∧ Lax W H E 1 1 y s e ∧ ¬ Lax W H E 1 0 y s e ∧ s.Excused W.κ W.ids W.O (·.sharing) e.root M ∧
        ∀ NG N, ¬ Won W H E Ends NG N y s e := by
  obtain ⟨τ, old, new, P, Q, σ, b, h⟩ := plot H E assemble ha w k hE (formatted ctx m)
  obtain ⟨pre, post, base, len, all⟩ := h.signs hc hm
  obtain ⟨s, r, sg⟩ := all _ (pass hc hm (fun _ => (ctx, m)) fun _ => ⟨hc, hm⟩)
  obtain ⟨e, rc, -, lax, no, ex, -⟩ := sg.judged h.apart.2.1
  replace len : (pre ++ (signer τ w).approvals base (fun _ => (ctx, m)) ++ post).length ≤ 296 := by
    have : pre.length + post.length ≤ 34 * 4 + 31 * 5 := len
    have : ((signer τ w).approvals base fun _ => (ctx, m)).length = 5 := rfl
    rw [List.length_append, List.length_append]; omega
  obtain ⟨enc₀, he⟩ := h.premises _ (script_bounded r.short (by omega) (new.name, formatted ctx m, σ))
  replace ex := ex.2 (by rw [(counts old).1, (counts old).2.1, Cast.votes, (counts old).2.2.1]; simp)
  exact ⟨τ, old, new, P, Q, σ, b, _, enc₀, len, he, r.odds_pos ⟨sg, e, rc, lax, no, ex, fun _ _ z => z.2.2.2.2.1 ex⟩⟩
/-- Control. The same moves stand before and after the approvals, and they end in the same signature, when `n` of the five members approve the message and the
others approve another one with the same digest. The game with no excuse is won for each `n`. With one foreign key and the threshold five, the run wins the game itself
at one attempt for `n ≤ 3`, and from `n = 4` on the excuse takes this win away. -/
theorem excuse_decides : ∃ τ old new P Q σ b pre post base, pre.length + post.length ≤ 291 ∧ ∀ n ≤ 5, ∀ other ≠ m, other.length < 2 ^ 31 →
    let W := signer τ w; let M := formatted ctx m; let ap (j : ℕ) := (ctx, if j ≤ n then m else other)
    let l := pre ++ W.approvals base ap ++ post; let 𝒜 := script l (new.name, M, σ); let machine g := machine (oracles toy g) H E Ends decoder
    (∃ enc₀, Premises w (setup w) toy 16 decoder enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6) ∧
    0 < odds W w H E Ends 𝒜 (fun y s => Signed W w H E Ends assemble l s k old new P Q ap M σ b ∧
      ∃ e, Lax W H E 1 1 y s e ∧ (s.Excused W.κ W.ids W.O (·.sharing) e.root M ↔ 4 ≤ n) ∧ (Won W H E Ends 1 1 y s e ↔ n ≤ 3) ∧ ¬ Lax W H E 1 0 y s e) ∧
    0 < laxGame (setup w) toy 16 machine w H E 1 1 𝒜 ∧ (n ≤ 3 → 0 < game (setup w) toy 16 machine w H E 1 1 𝒜) := by
  obtain ⟨τ, old, new, P, Q, σ, b, h⟩ := plot H E assemble ha w k hE (formatted ctx m)
  obtain ⟨pre, post, base, len, all⟩ := h.signs hc hm
  refine ⟨τ, old, new, P, Q, σ, b, pre, post, base, len, fun n hn other ne short => ?_⟩
  intro W M ap l 𝒜 machine
  obtain ⟨s, r, sg⟩ := all ap (pass hc hm ap fun j => ⟨hc, by dsimp only [ap]; split <;> assumption⟩)
  obtain ⟨e, -, -, lax, no, ex, won⟩ := sg.judged h.apart.2.1
  have votes : W.votes ap M = n := by
    rw [Cast.votes, (counts old).2.2.1]
    obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    all_goals simp [ap, M, formatted, ne]
  rw [(counts old).1, (counts old).2.1, votes] at ex won
  refine ⟨h.premises _ (script_bounded r.short ?_ _), r.odds_pos ⟨sg, e, lax, ex.trans (by omega), won.trans (by omega), no⟩,
    r.lax_pos lax, fun few => r.game_pos (won.2 (by omega))⟩
  have : pre.length + post.length ≤ 34 * 4 + 31 * 5 := len
  have : ((signer τ w).approvals base ap).length = 5 := rfl
  rw [List.length_append, List.length_append]; omega
end Gyre.Party.Many.Witness
