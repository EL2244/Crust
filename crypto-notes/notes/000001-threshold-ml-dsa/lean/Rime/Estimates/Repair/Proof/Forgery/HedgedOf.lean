import Rime.Estimates.Repair.Proof.Forgery.All
import Rime.Estimates.Repair.Proof.Forgery.Hedge
import Rime.Estimates.Repair.Statement.ForgeryHedged
open Rime.Estimates.Bound Rime.Estimates.Repair.Identity
noncomputable section
namespace Rime.Estimates.Repair.Model.Hedged
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Bound (Choice Fit)
open Rime.Estimates.Keygen (Pos)
open Rime.Model.Identity (Rarely)
variable {p : ∀ [Caps], Wide.Route}
theorem faced : Faced := fun _ _ => ⟨typed_hedged, fun _ => both_hedged⟩
theorem bound_of (H : ∀ [Caps], Identity.Bound p) : Bound p := by
  intro ρ hρ W C' ld y f oy δ d k c v N r u
  let _ := k.caps
  have both' {W : World ρ.n} {C' : PieceSet (setting ρ W)} (f : Fit C' ld) (u : k.Under W) {d} (r : Rarely W.identity δ) {w : Encoding.Wire (setting ρ W)}
      (hw : Wired w) (A : Player (both (code w))) (b : Pos v ∧ v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
      chance (both (code w)) k False c A ≤ Identity.onBoth δ d C' ld y c p (inBoth A) v (2 * N) :=
    have s := pass_both relayed A
    (below_both ties u c hw A).trans
      ((H ρ hρ W C' ld y f oy δ d v _ r).2 w _ hw ⟨b.1, s.1 v b.2⟩ (s.2.1 N n) (both_hedged A) c)
  refine ⟨fun A b n => ?_, fun w hw A b n => ⟨both' f u r hw A b n, ?_⟩⟩
  · have s := pass_typed relayed A
    exact (below_typed ties u c A).trans
      (((H ρ hρ W C' ld y f oy δ d v _ r).1 _ ⟨b.1, s.1 v b.2⟩ (s.2.1 N n) (typed_hedged A)).1 c)
  · obtain ⟨l, m⟩ := least ρ hρ W w A hw
    exact (l k c).trans (sum_le_sum fun h hh => both' (W := counting W h) (fit_counting f (mem_sdiff.1 hh).2) u r (m h).1 _
      ⟨b.1, (m h).2.1 v b.2⟩ ((m h).2.2.1 N n))
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each p P) : Each p P' :=
  fun ρ hρ W C' ld y f oy δ d k c v N r u => have b := H ρ hρ W C' ld y f oy δ d k c v N r u
    ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw A p => b.2 w hw A (h _ _ _ _ _ _ _ p)⟩
theorem sized_of (H : ∀ [Caps], Identity.Sized (p).toRoute) : Sized p := by
  intro δ g hδ hg ρ hρ W C' ld k A q d h N s f u cap mv w c n r x hard
  let _ := k.caps
  obtain ⟨σ, inp, s₀, host, fin, -, -, l⟩ := (lifts ρ W).1
  obtain ⟨e, c', -⟩ := l A q d h c
  have t := H δ g hδ hg ρ hρ W C' ld _ q d h (2 * N) s f cap mv ⟨w, c', e ▸ (pass_typed relayed A.shadow).2.1 N n⟩
    (e ▸ typed_hedged _) r x (e ▸ hard)
  exact (below_typed ties u x _).trans (e ▸ t.1.2)
theorem through_of (H : ∀ [Caps], Identity.Through p) : Through p :=
  have b := bound_of (p := p) H.1
  ⟨b, each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) b,
    each_mono (by
      rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) b,
    sized_of H.2.2.2⟩
theorem closedForm_of (H : ∀ [Caps], Identity.Closed) : ClosedForm := by
  intro ρ hρ W C' ld k f cap u δ d c q N w A ε r hw hq hN e
  let _ := k.caps
  refine ⟨fun a cov => ?_, fun a cov => ?_⟩
  · obtain ⟨l, m⟩ := least ρ hρ W w A hw
    refine (l k c).trans (sum_le_sum fun h hh => ?_)
    have s := pass_both relayed (moved h A)
    exact (below_both (W := counting W h) ties u c (m h).1 _).trans (H ρ hρ (counting W h) C' ld (fit_counting f (mem_sdiff.1 hh).2) cap δ d c q _ _
      _ ε _ r (m h).1 (s.2.2 q ((m h).2.2.2 q hq)) (s.2.1 N ((m h).2.2.1 N hN)) (both_hedged _) e (cov h (mem_sdiff.1 hh).2))
  · have s := pass_both relayed A
    exact (below_both ties u c hw _).trans
      (H ρ hρ W C' ld f cap δ d c q _ _ _ ε _ r hw (s.2.2 q hq) (s.2.1 N hN) (both_hedged _) e cov)
theorem claims_of (H : ∀ [Caps], Identity.Claims) (H' : ∀ [Caps], Identity.Closed) : Claims :=
  ⟨faced, through_of H.2.2.1, through_of H.2.2.2.1, closedForm_of H'⟩
end Rime.Estimates.Repair.Model.Hedged
