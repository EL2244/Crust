import Rime.Mldsa87.Proof.Bound.Row
import Rime.Mldsa87.Proof.HashBytes.TopBound
import Rime.Mldsa87.Proof.HashBytes.WideRow
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Common.Hop (Flat weigh_once)
open Rime.Bound (even)
open Rime.Mldsa87.Bound (leads_box leads_tokens leads_ideal all_true all_true')
open Rime.Mldsa87.Streamed (flows leads_values)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (w : Wire (setting ρ W)) (whole : Bool)
  {C' : PieceSet (setting ρ W)} (O : Opener ρ Cn) (tl : Tools) (ls : Lasts) {ld : Fin ρ.n}
  (h : Keygen.Fit (Streamed.signer ρ W) C' ld (signerWork ρ)) (sh : Share.Shape) (bx : Box.Shape) (r : ℕ)
include tl ls h sh bx
omit O in
theorem rowsTokens (x : Bound.Choice ρ Cn) (tk : Tokens.Shape) : RowsTokens w whole C' ld x r := by
  unfold RowsTokens
  dsimp only
  refine Bound.named_of (n := W.qC) (x := x) fun M pre => ?_
  set O := x.O
  obtain ⟨⟨ans, a⟩, b, -⟩ := tk ρ W.qC Cn O M pre
  have m : Hop.Shaped (Tokens.solver (n := W.qC) O M pre) Tokens.Call.isOra (fun _ => false) (·.1) (fun _ => True) (fun _ => 2)
      (3 * ρ.K + 4) 1 False := ⟨ans, _, a, all_true ▸ b, fun _ _ => trivial, False.elim⟩
  refine behind (code w) whole tl ls ((Shaped.comp' tl ls le_rfl (leads_planted tl h r 1) (.comp' tl ls le_rfl (leads_values (flows ρ W) 1)
    (.comp' tl ls le_rfl (leads_box C' sh 1) (.comp' tl ls le_rfl (leads_tokens C' O bx 1) m)))).mono (le_of_eq ?_)
    fun _ d => ⟨d.1, d.2.2.1⟩) (fun A => ?_) rfl
  · simp only [Wide.atop, Share.profile]; norm_num; ring
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
theorem rowsEnd (id : Ideal.Shape) : RowsEnd w whole C' ld O r := by
  obtain ⟨a, b, c, d, -⟩ := id ρ W.qC Cn O
  have m : Hop.Shaped (Ideal.toKey W.qC O) Ideal.Call.isOra (fun _ => false) (·.slots) (fun _ => True) (fun _ => ρ.K + 8)
      (Ideal.work ρ) 1 False := ⟨_, _, a, all_true ▸ b, fun _ _ => trivial, False.elim⟩
  have m' : Hop.Shaped (Ideal.toSis W.qC O) Ideal.Call.isOra (fun _ => true) (·.slots) (fun _ => True) (fun k => (ρ.K + 1) * k + 7)
      (Ideal.work ρ) 1 False := ⟨_, _, c, all_true' ▸ d, fun _ _ => trivial, False.elim⟩
  have e₁ : max (ρ.K + 8) 1 = ρ.K + 8 := by omega
  have e₂ : max 1 (ρ.K + 8) = ρ.K + 8 := by omega
  have e₃ : Share.profile (ρ.K + 8) = ρ.K + 9 := by unfold Share.profile; omega
  have e₄ : max 1 (ρ.K + 9 + 1) = ρ.K + 10 := by omega
  have e₅ : (ρ.K + 1) * 1 + 7 = ρ.K + 8 := by omega
  have u := Shaped.comp' tl ls le_rfl (leads_planted tl h r 1) (.comp' tl ls le_rfl (leads_values (flows ρ W) 1)
    (.comp' tl ls le_rfl (leads_box C' sh 1) (.comp' tl ls le_rfl (leads_ideal C' O bx 1) m')))
  refine ⟨behind (code w) whole tl ls ((Shaped.comp' tl ls le_rfl (leads_planted tl h r 1) (.comp' tl ls le_rfl
      (leads_values (flows ρ W) 1) (.comp' tl ls le_rfl (leads_box C' sh 1) (.comp' tl ls le_rfl (leads_ideal C' O bx 1) m)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1⟩) (fun A => ?_) ?_,
    behind (code w) whole tl ls (u.mono (le_of_eq ?_) fun _ d => ⟨d.1, d.2.2.1⟩) (fun A => ?_) ?_, ?_⟩
  · simp only [Wide.atop, e₁, e₂, e₃, e₄]; ring
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
  · simp only [e₁, e₃]
  · simp only [Wide.atop, e₅, e₁, e₂, e₃, e₄]; ring
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
  · simp only [e₅, e₁, e₃]
  · obtain ⟨ans, _, p, -⟩ := made_behind (code w) whole tl ls u
    refine fun s x hx => p.host s x hx ▸ Law.calls_map.2 (weigh_once (p.weigh _ x (width (setting ρ W) + 11) hx) ?_)
    simp only [Share.profile, Wide.weight]
    generalize width (setting ρ W) = w
    have : (ρ.K + 1 + 1) * (w + 11) = (ρ.K + 1) * (w + 11) + (w + 11) := by ring
    have : w + 11 ≤ (ρ.K + 1) * (w + 11) := Nat.le_mul_of_pos_left _ (by omega)
    split_ifs <;> omega
omit h
theorem rows_of (key : Keygen.Claims) (tk : Tokens.Shape) (id : Ideal.Shape) : Rows := fun _ _ _ _ _ _ _ x h _ f _ _ w whole _ r =>
  ⟨rowsKey _ whole tl ls key.2.2.2.2.1 key.2.2.2.2.2 (fit h f) r, rowsTokens w whole tl ls (fit h f) sh bx r x tk,
    rowsEnd w whole x.O tl ls (fit h f) sh bx r id⟩
omit ls sh in
theorem sides_of (key : Keygen.Claims) (tk : Tokens.Shape) (id : Ideal.Shape) : Sides :=
  fun ρ W _ _ _ C' ld x h _ f _ _ _ whole _ r =>
  have l : Flat (Streamed.signer ρ W).law := fun u => by cases u <;> exact even fun _ => rfl
  ⟨Wide.sides _ whole tl l C' ld r, Bound.asksKey tl key.2.2.2.2.1 key.2.2.2.2.2 (fit h f) r, Bound.flatKey l C' ld r,
    fun u => by cases u <;> exact even fun _ => rfl, Bound.flatRest x.O bx tk id⟩
end Rime.Mldsa87.Joined
