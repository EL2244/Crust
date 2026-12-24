import Rime.Mldsa87.Proof.Bound.Bound
import Rime.Mldsa87.Proof.Bound.RowKey
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
open Common.Hop (Flat weigh_once lazy_of_fixed)
open Rime.Bound (even)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W)) (O : Opener ρ Cn)
theorem all_true {Z : Type} : (Sum.elim (fun _ => false) fun _ => true) = fun _ : Empty ⊕ Z => true :=
  funext fun | .inl e => e.elim | .inr _ => rfl
theorem all_true' {Y Z : Type} : (Sum.elim (fun _ => true) fun _ => true) = fun _ : Y ⊕ Z => true :=
  funext fun | .inl _ | .inr _ => rfl
theorem leads_box (sh : Share.Shape) (j : ℕ) : ShapedAbove (Share.toBox C') Dealt.Call.isOra Box.Call.isOra (·.book) (·.Small)
    Share.profile (Share.work ρ) 1 j False :=
  let ⟨a, Inv, b, c, _, d⟩ := sh.2 ρ W C'; ⟨_, Inv, a, c, d, b, False.elim⟩
include O in
theorem leads_tokens (sh : Box.Shape) (j : ℕ) : ShapedAbove (Box.toTokens C') Box.Call.isOra Tokens.Call.isOra
    (fun s tk => (s.book.slots tk).isSome) (fun _ => True) (max · 1) (4 * ρ.K + 4) 1 j False :=
  let ⟨⟨a, b, _, c⟩, _⟩ := sh ρ W C' Cn O; ⟨_, _, a, b, c, fun _ _ => trivial, False.elim⟩
theorem leads_ideal (sh : Box.Shape) (j : ℕ) : ShapedAbove (Box.toIdeal C' O) Box.Call.isOra Ideal.Call.isOra
    (fun s tk => (s.book.slots tk).isSome) (fun _ => True) (max · 1) (4 * ρ.K + 4) 1 j False :=
  let ⟨_, ⟨a, b, _, c⟩, _⟩ := sh ρ W C' Cn O; ⟨_, _, a, b, c, fun _ _ => trivial, False.elim⟩
variable (tl : Tools) (ls : Lasts) {C'} {ld : Fin ρ.n} (h : Keygen.Fit (signer ρ W) C' ld (signerWork ρ)) (sh : Share.Shape)
  (bx : Box.Shape) (r : ℕ)
include tl ls h sh bx
omit tl ls h sh bx in
theorem named_of {n : ℕ} {x : Choice ρ Cn} {P} (a : ∀ M pre, P (Tokens.solver (n := n) x.O M pre) Prod.fst) : Named n x P :=
  ⟨a _ _, a _ _, fun _ => a _ _, a _ _⟩
omit O in
theorem rowsTokens (x : Choice ρ Cn) (tk : Tokens.Shape) : RowsNamed C' ld x r := by
  unfold RowsNamed
  dsimp only
  refine named_of (n := W.qC) (x := x) fun M pre => ?_
  set O := x.O
  obtain ⟨⟨ans, a⟩, b, -⟩ := tk ρ W.qC Cn O M pre
  have m : Shaped (Tokens.solver (n := W.qC) O M pre) Tokens.Call.isOra (fun _ => false) (·.1) (fun _ => True) (fun _ => 2)
      (3 * ρ.K + 4) 1 False := ⟨ans, _, a, all_true ▸ b, fun _ _ => trivial, False.elim⟩
  refine ((Shaped.comp' tl ls le_rfl (leads_dealt tl h r 1) (.comp' tl ls le_rfl (leads_box C' sh 1) (.comp' tl ls le_rfl
    (leads_tokens C' O bx 1) m))).mono (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1⟩).solver'' tl ls (fun A => ?_) rfl
  · simp only [atop, Share.profile]; norm_num; ring
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
theorem rowsEnd (id : Ideal.Shape) : RowsEnd C' ld O r := by
  obtain ⟨a, b, c, d, -⟩ := id ρ W.qC Cn O
  have m : Shaped (Ideal.toKey W.qC O) Ideal.Call.isOra (fun _ => false) (·.slots) (fun _ => True) (fun _ => ρ.K + 8)
      (Ideal.work ρ) 1 False := ⟨_, _, a, all_true ▸ b, fun _ _ => trivial, False.elim⟩
  have m' : Shaped (Ideal.toSis W.qC O) Ideal.Call.isOra (fun _ => true) (·.slots) (fun _ => True) (fun k => (ρ.K + 1) * k + 7)
      (Ideal.work ρ) 1 False := ⟨_, _, c, all_true' ▸ d, fun _ _ => trivial, False.elim⟩
  have e₁ : max (ρ.K + 8) 1 = ρ.K + 8 := by omega
  have e₂ : max 1 (ρ.K + 8) = ρ.K + 8 := by omega
  have e₃ : Share.profile (ρ.K + 8) = ρ.K + 9 := by unfold Share.profile; omega
  have e₄ : max 1 (ρ.K + 9) = ρ.K + 9 := by omega
  have e₅ : (ρ.K + 1) * 1 + 7 = ρ.K + 8 := by omega
  have u := Shaped.comp' tl ls le_rfl (leads_dealt tl h r 1) (.comp' tl ls le_rfl (leads_box C' sh 1) (.comp' tl ls le_rfl
    (leads_ideal C' O bx 1) m'))
  refine ⟨((Shaped.comp' tl ls le_rfl (leads_dealt tl h r 1) (.comp' tl ls le_rfl (leads_box C' sh 1) (.comp' tl ls le_rfl
      (leads_ideal C' O bx 1) m))).mono (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1⟩).solver'' tl ls (fun A => ?_) ?_,
    (u.mono (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1⟩).solver'' tl ls (fun A => ?_) ?_, ?_⟩
  · simp only [atop, e₁, e₂, e₃, e₄]; ring
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
  · simp only [e₁, e₃]
  · simp only [atop, e₅, e₁, e₂, e₃, e₄]; ring
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
  · simp only [e₅, e₁, e₃]
  · obtain ⟨ans, _, p, -⟩ := u
    refine fun s x hx => p.host s x hx ▸ Law.calls_map.2 (weigh_once (p.weigh _ x (width (setting ρ W) + 9) hx) ?_)
    simp only [Share.profile]
    generalize width (setting ρ W) = w
    have : (ρ.K + 1 + 1) * (w + 9) = (ρ.K + 1) * (w + 9) + (w + 9) := by ring
    have : w + 9 ≤ (ρ.K + 1) * (w + 9) := Nat.le_mul_of_pos_left _ (by omega)
    omega
omit tl ls h sh in
theorem flatRest (tk : Tokens.Shape) (id : Ideal.Shape) : FlatRest C' O :=
  have e := (id ρ W.qC Cn O).2.2.2.2.2
  ⟨fun z => by
      cases z
      case s x => cases x <;> exact even fun _ => rfl
      all_goals exact even fun _ => rfl,
    (bx ρ W C' Cn O).2.2.2, fun _ => even fun _ => rfl, fun M pre => (tk ρ W.qC Cn O M pre).2.2, e, e⟩
omit ls h sh bx in
theorem unrolled : Unrolled := fun _ _ _ _ _ _ P m k q d enc i c => by
  obtain ⟨B, e, h1, h2, h3, h4⟩ := Quantum.unroll _ _ _ _ _ P m _ k q d 0 enc i c.1 c.2
  refine ⟨B, e, ⟨h1, h2⟩, h3 (), h4 (), fun ν K => lazy_of_fixed tl.tables ν fun g => ?_⟩
  exact (fixed_bind ..).trans (.trans (congrArg (PMF.bind · _) ((Quantum.fixed_eq_lawWith g _).trans (.trans
    (congrArg (PMF.map _) (h4 () _ _ _ fun y _ _ => ⟨g y, rfl⟩)) (Quantum.fixed_eq_lawWith g _).symm))) (fixed_bind ..).symm)
omit h r
theorem rows_of (key : Keygen.Claims) (tk : Tokens.Shape) (id : Ideal.Shape) : Rows := fun _ _ _ _ _ _ _ x h _ f _ r =>
  ⟨rowsKey tl ls key.2.2.2.2.1 key.2.2.2.2.2 (fit h f) r, rowsTokens tl ls (fit h f) sh bx r x tk,
    rowsEnd x.O tl ls (fit h f) sh bx r id⟩
omit ls sh in
theorem sides_of (key : Keygen.Claims) (tk : Tokens.Shape) (id : Ideal.Shape) : Sides := fun _ _ _ _ _ C' ld x h _ f _ r =>
  ⟨asksKey tl key.2.2.2.2.1 key.2.2.2.2.2 (fit h f) r, flatKey (fun u => by cases u <;> exact even fun _ => rfl) C' ld r,
    flatRest x.O bx tk id⟩
end Rime.Mldsa87.Bound
