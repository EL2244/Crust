import Rime.Mldsa87.Proof.Adaptive.Closed
import Rime.Mldsa87.Proof.Identity.Game.Flags
import Rime.Mldsa87.Proof.Wanted.All
import Rime.Mldsa87.Statement.IdentityMore
open Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Model.Adaptive Rime.Mldsa87.MaskedForm.Model.Wanted
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.Identity
variable {ρ : Row} {W : World ρ.n}
variable (H : Identity.Hop)
include H
theorem want_of (K : Closed) : Three WantEach ∧ WantPrinted ∧ WantClosed := by
  refine ⟨three (fun P P' h E ρ hρ W C' ld y f oy δ d x k v N u ok un => have b := E ρ hρ W C' ld y f oy δ d x k v N u ok un
      ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw whole A p => b.2 w hw whole A (h _ _ _ _ _ _ _ p)⟩)
      fun ρ hρ W C' ld y f oy δ d x k v N u ok un => ?_,
    fun ρ hρ W C' ld y f oy δ d x k N u ok un w hw whole A out m => (printed_eq ((steadies ρ W).2 w hw whole) ..).trans_le
      (printed_of H ρ hρ W C' ld y f oy δ d x k true N u ok un w hw whole _ out ((Wanted.passes ρ W _ _ A).2.1 N m)),
    fun ρ hρ W C' ld f cap δ d x k q N w whole A u ok un hw c n => ?_⟩
  · obtain ⟨a, b⟩ := bound_of H ρ hρ W C' ld y f oy δ d x k true v N u ok un
    have s := steadies ρ W
    have n (Φ A) := (Wanted.passes ρ W Φ (Output ρ W) A).2.1 N
    have g (Φ A) := (Wanted.passes ρ W Φ (Output ρ W) A).1 v
    refine ⟨fun A p m => ?_, fun w hw whole A p m => ?_⟩
    · exact (chance_eq s.1 ..).trans_le (a _ ⟨p.1, g _ A p.2⟩ (n _ A m))
    · have c := b w hw whole _ ⟨p.1, g _ A p.2⟩ (n _ A m)
      exact ⟨(chance_eq (s.2 w hw whole) ..).trans_le c.1, (chance_eq (s.2 w hw whole) ..).trans_le c.2⟩
  · have st := (steadies ρ W).2 w hw whole
    have p := Wanted.passes ρ W _ _ A
    simp only [chance_eq st]
    exact K ρ hρ W C' ld f cap δ d x k true q N w whole _ u ok un hw (p.2.2 q c) (p.2.1 N n)
omit H in
theorem Views.imp {δ d} {P P' : View ρ W → Prop} (h : Views δ d P) (i : ∀ V, P V → P' V) : Views δ d P' :=
  ⟨i _ h.1, fun w hw => let ⟨a, b⟩ := h.2 w hw; ⟨i _ a, i _ b⟩⟩
open Rime.Mldsa87.MaskedForm.Model.Adaptive in
theorem adapt_bound : AdaptEach fun o A v => Pos v ∧ v.Bounds o A := fun ρ hρ W δ d u => by
  have one (V : View ρ W) (s : (cs : Guess ρ) → PieceSet (setting ρ (recast W cs)) → Fin ρ.n → Choice → Bool →
        Player (V.low cs) (Output ρ (recast W cs)) → Gains → ℕ → ℝ) (h : (∀ x c k least weak A, (weak = true → c ≤ ρ.n) →
        Adaptive.chance V.face x c k least weak A ≤ ∑ cs ∈ pairs W c least weak, V.static x k False weak cs A) ∧ V.Costs)
      (hs : ∀ x k weak y (v : Gains) N cs B C' ld, Choice.Ok y → Tests.Ok x ρ → Counts.Under k W → Bound.Fit C' ld → Pos v →
        v.Bounds Sum.isLeft B → Sends Sum.isLeft B N → chance x (V.low cs) k False weak B ≤ s cs C' ld y weak B v N)
      (x : Tests) (k : Counts) (least weak) (y : Choice) (v : Gains) (N A) (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n)
      (oy : y.Ok) (ox : x.Ok ρ) (un : k.Under W) (f : ∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs))
      (p : Pos v ∧ v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) : Adaptive.chance V.face x ρ.t k least weak A ≤
        ∑ cs ∈ pairs W ρ.t least weak, s cs (C' cs) (ld cs) y weak (V.reduce x cs A) (v.under id (V.own N)) N :=
    (h.1 x ρ.t k least weak A fun _ => (Bound.row_sizes ρ hρ).2.1).trans (sum_le_sum fun cs m => have c := h.2 x cs A N n
      hs x k weak y _ N cs _ (C' cs) (ld cs) oy ox un (f cs m) (pos_under p.1 _ _) (c.2.2 v p.2) c.1)
  have h := (Adaptive.parties ρ W).and (costs ρ W)
  refine ⟨one _ _ h.1 fun x k weak y v N cs B C' ld oy ox un f p b n =>
    (bound_of H ρ hρ (recast W cs) C' ld y f oy δ d x k weak v N u ox un).1 B ⟨p, b⟩ n, fun w hw => ?_⟩
  have a x k weak y v N cs B C' ld oy ox un f p b n :=
    ((bound_of H ρ hρ (recast W cs) C' ld y f oy δ d x k weak v N u ox un).2 _ (Adaptive.Moves.wired_mv cs w hw) true B ⟨p, b⟩ n).1
  obtain ⟨h₁, h₂⟩ := h.2 w hw
  exact ⟨one _ _ h₁ a, one _ _ h₂ a⟩
theorem adapt_of : Three AdaptEach ∧ AdaptPrinted :=
  have T := three (E := AdaptEach) (fun _ _ h E ρ hρ W δ d u => (E ρ hρ W δ d u).imp fun _ b x k least weak y v N A C' ld oy ox un f p =>
    b x k least weak y v N A C' ld oy ox un f (h _ _ _ _ _ _ _ p)) (adapt_bound H)
  ⟨T, fun ρ hρ W δ d u => (T.2.1 ρ hρ W δ d u).imp fun V b x k least weak y N A out C' ld oy ox un f n =>
    (Adaptive.printed_le V.face x ρ.t k least weak out A).trans (b x k least weak y _ N (Adaptive.capped k out A) C' ld oy ox un f
      ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i))⟩
omit H in
open Rime.Mldsa87.MaskedForm.Model.Adaptive Rime.Mldsa87.MaskedForm.Model.Closed in
theorem adaptClosed_of (H : Closed) : AdaptClosed := by
  intro ρ hρ W cap δ d x k least weak q N w whole A C' ld r ok u hw f c n ε a K
  have whole_le (B : Adaptive.Player (both (code w) true) (Output ρ W)) (c : ∀ i, Law.Calls Sum.isLeft (B i) q) (n : Sends Sum.isLeft B N)
      (K : ∀ cs ∈ pairs W ρ.t least weak,
        Covers (W := recast W cs) d (C' cs) (ld cs) weak (guessedInner (whole := true) x cs B) ε (a cs)) :
      ∑ cs ∈ pairs W ρ.t least weak, (Adaptive.streams w).static x k False weak cs B ≤
        ∑ cs ∈ pairs W ρ.t least weak, (Closed.side ρ W weak ε (a cs) + added ρ W N δ ε) :=
    sum_le_sum fun cs m =>
      have z := costs_streams w x cs B N n
      (H ρ hρ (recast W cs) (C' cs) (ld cs) (f cs m) cap δ d x k weak (q + ownCalls ρ N) N (Moves.wire cs w) true _ r ok u
        (Adaptive.Moves.wired_mv cs w hw) (fun i => Law.calls_mono (z.2.1 q c i) (Nat.add_le_add_left (own_le hρ w N) q)) z.1).2 _ (K cs m)
  obtain ⟨p, p'⟩ := (Adaptive.parties ρ W).2 w hw
  cases whole
  · have s := Narrow.passes ρ W (code w) _ A
    exact (p' x ρ.t k least weak A fun _ => (Bound.row_sizes ρ hρ).2.1).trans (whole_le _ (s.2.2 q c) (s.2.1 N n) K)
  · exact (p x ρ.t k least weak A fun _ => (Bound.row_sizes ρ hρ).2.1).trans (whole_le A c n K)
theorem more_of (K : Closed) : More := ⟨want_of H K, (adapt_of H).1, (adapt_of H).2, adaptClosed_of K⟩
end Rime.Mldsa87.MaskedForm.Model.Identity
