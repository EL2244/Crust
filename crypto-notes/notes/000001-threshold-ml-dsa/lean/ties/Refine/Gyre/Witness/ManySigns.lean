import Refine.Gyre.Witness.ManyRun
import Refine.Gyre.Witness.ManyWorld
/-! # Witness and control: the code makes a key, moves it and signs, in the game with many records

Each run is a fixed list of moves with no call of the hash, and its chance is very small. The list is that of the honest coordinator of the specification, and it names the
signature in advance. Members and newcomers are the translated calls, which `Tied` holds to the members of the specification. The identity keys are keys of ML-DSA-87, and the
public key is one that KeyGen of ML-DSA-65 gives. The KEM has one fixed secret. All seeds and the table are chosen. The table gives the tapes of this key and of an
accepted attempt with the nonce 0, it hides nothing from a member, all signed digests are zero, and all approvals have one digest. -/
noncomputable section
namespace Refine.Gyre.Witness.OnCode
open Aeneas Aeneas.Std Classical Common gyre Rust
open _root_.Gyre _root_.Gyre.Party.Many _root_.Gyre.Party.Many.Witness

variable (hW : Words64) (w : Bool) (X : Party.Table → Ext) (hA : ∀ g, Answers (X := X g) (Party.oracles stock g))
include hW hA
/-- Witness, for either width and each family of outside calls that answers by the tables. Three members of the code make the key at 3 of 3 and move it to a record at
3 of 4 with one foreign key. The three honest members of that record take their shares by `newcomer::receive`, join a batch under the new name, approve the empty
message and sign it. Verify_internal accepts the bytes, the game counts one attempt, and all clauses of a win hold but one: the message is excused. -/
theorem signs_moved : ∃ pts k old new P Q σ b l enc₀, let W := realCast pts w; let M := Party.formatted [] []; let 𝒜 := script l (new.name, M, σ)
    let pk := (PK.of (new.rho, E new.rho) new.t).encode
    Generated pk ∧ Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk M b = some true ∧ l.length ≤ 198 ∧
    Premises w W.p stock W.K Many.decoder enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6 ∧
    0 < odds W X w 𝒜 fun s => Tied W X s ∧ (∀ j ∈ [1, 2, 3], Took W X w l old new Q s j) ∧
      Party.Many.Witness.Signed W w H E Ends assemble l (seen W s) k old new P Q (fun _ => ([], [])) M σ b ∧
      ∃ e, e.record = W.c₂ old ∧ Lax W H E 1 1 (new.name, M, σ) (seen W s) e ∧ ¬ Lax W H E 1 0 (new.name, M, σ) (seen W s) e ∧
        (seen W s).Excused W.κ W.ids W.O (·.sharing) e.root M ∧ ∀ NG N, ¬ Won W H E Ends NG N (new.name, M, σ) (seen W s) e := by
  obtain ⟨pts, k, old, new, P, Q, σ, b, h, hG, hv⟩ := real_plot w
  obtain ⟨pre, post, base, len, all⟩ := h.signs (by simp) (by simp)
  obtain ⟨s, r, sg⟩ := all _ (real_pass pts w _ (fun _ => ([], [])) fun _ => by simp)
  obtain ⟨s, led, rfl, is⟩ := lift (X := X) hW (realCast_stock pts w) (hA _) rfl r
  obtain ⟨e, rc, -, lax, no, ex, -⟩ := sg.judged h.apart.2.1
  obtain ⟨c1, c2, c3, -⟩ := real_counts pts w old
  replace len : (pre ++ (realCast pts w).approvals base (fun _ => ([], [])) ++ post).length ≤ 198 := by
    have : pre.length + post.length ≤ 34 * 3 + 31 * 3 := len
    have : ((realCast pts w).approvals base fun _ => ([], [])).length = 3 := rfl
    rw [List.length_append, List.length_append]; omega
  obtain ⟨enc₀, he⟩ := h.premises _ (script_bounded r.short (by omega) (new.name, Party.formatted [] [], σ))
  replace ex := ex.2 (by rw [c1, c2, Cast.votes, c3]; simp)
  exact ⟨pts, k, old, new, P, Q, σ, b, _, enc₀, hG, hv, len, he,
    odds_pos led ⟨is, fun _ hj => took led is.2 sg (c3 ▸ hj), sg, e, rc, lax, no, ex, fun _ _ z => z.2.2.2.2.1 ex⟩⟩
/-- Control. The same moves stand before and after the approvals, and they end in the same signature, when `n` of the three members approve the empty message and the
others approve another one with the same digest. The game with no excuse is won on the code for each `n`. With one foreign key and the threshold three, the run wins the
game itself at one attempt for `n ≤ 1`, also with bytes before Verify_internal, and from `n = 2` on the excuse takes this win away. -/
theorem excuse_decides : ∃ pts k old new P Q σ b pre post base, Generated (PK.of (new.rho, E new.rho) new.t).encode ∧
    pre.length + post.length ≤ 195 ∧ ∀ n ≤ 3, ∀ other ≠ [], other.length < 2 ^ 31 →
    let W := realCast pts w; let M := Party.formatted [] []; let ap (j : ℕ) : Bytes × Bytes := ([], if j ≤ n then [] else other)
    let l := pre ++ W.approvals base ap ++ post; let 𝒜 := script l (new.name, M, σ)
    (∃ enc₀, Premises w W.p stock W.K Many.decoder enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6) ∧
    0 < odds W X w 𝒜 (fun s => Tied W X s ∧ (∀ j ∈ [1, 2, 3], Took W X w l old new Q s j) ∧
      Party.Many.Witness.Signed W w H E Ends assemble l (seen W s) k old new P Q ap M σ b ∧
      ∃ e, Lax W H E 1 1 (new.name, M, σ) (seen W s) e ∧ ((seen W s).Excused W.κ W.ids W.O (·.sharing) e.root M ↔ 2 ≤ n) ∧
        (Won W H E Ends 1 1 (new.name, M, σ) (seen W s) e ↔ n ≤ 1) ∧ ¬ Lax W H E 1 0 (new.name, M, σ) (seen W s) e) ∧
    0 < laxGame W.p stock W.K (machine W X) w H E 1 1 𝒜 ∧ (n ≤ 1 → 0 < game W.p stock W.K (machine W X) w H E 1 1 𝒜 ∧
      0 < Party.Many.onBytes W.p stock W.K (machine W X) w Fips204.real Mldsa.used 1 1 fun _ => plays l (.ret (new.name, M, b))) := by
  obtain ⟨pts, k, old, new, P, Q, σ, b, h, hG, hv⟩ := real_plot w
  obtain ⟨pre, post, base, len, all⟩ := h.signs (by simp) (by simp)
  obtain ⟨c1, c2, c3, c4⟩ := real_counts pts w old
  replace len : pre.length + post.length ≤ 195 := by rwa [c3, c4] at len
  refine ⟨pts, k, old, new, P, Q, σ, b, pre, post, base, hG, len, fun n hn other ne short => ?_⟩
  intro W M ap l 𝒜
  obtain ⟨s, r, sg⟩ := all ap (real_pass pts w _ ap fun j => ⟨by simp [ap], by dsimp only [ap]; split; exacts [by simp, short]⟩)
  obtain ⟨s, led, rfl, is⟩ := lift (X := X) hW (realCast_stock pts w) (hA _) rfl r
  obtain ⟨e, -, -, lax, no, ex, won⟩ := sg.judged h.apart.2.1
  have votes : W.votes ap M = n := by
    rw [Cast.votes, c3]
    obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    all_goals simp [ap, M, Party.formatted, ne]
  rw [c1, c2, votes] at ex won
  refine ⟨h.premises _ (script_bounded r.short ?_ _), odds_pos led ⟨is, fun _ hj => took led is.2 sg (c3 ▸ hj), sg, e, lax, ex.trans (by omega), won.trans (by omega), no⟩,
    lax_pos led lax, fun few =>
    ⟨game_pos hW (realCast_stock pts w) hA rfl r (won.2 (by omega)), bytes_pos led sg (won.2 (by omega)) hv⟩⟩
  have : ((realCast pts w).approvals base ap).length = 3 := rfl
  rw [List.length_append, List.length_append]; omega
end Refine.Gyre.Witness.OnCode
