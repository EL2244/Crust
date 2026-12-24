import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Proof.Whole.Committees.ToldBase
import MoulinUnaided.Proof.Whole.Committees.ToldPartKept
open Common.Hop Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Cross wide widen apart Shares)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ} {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P} {keep : Bool}
open MoulinUnaided.Whole.DigestLayer.Handed.Side (start spare kept_tab left_tab whole_start)

abbrev lines (u : (P × All G It Λ) × Tab Λ.V) : (P × Side.St G It Λ) × Tab Λ.V := ((u.1.1, u.1.2.lines), u.2)
variable (A Y nb route S Good view Has) in
structure Kept (u : (P × All G It Λ) × Tab Λ.V) : Prop where
  whole : Side.Whole A Y nb (placed route u.1.2.born) S Good view Has (lines u)
  born : Born u.1.2.born u.1.2.lines
variable (hG : G.Ok) (hA : ∀ p, (A p).Ok ∧ Splits (A p) B) (hY : Y.Ok B)
  (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hG hA hY hB
theorem Kept.step {u} (h : Kept A Y nb route S Good view Has u) (y) :
    ∀ r ∈ ((starting B A Y nb route Λ keep p).law y u).support, Kept A Y nb route S Good view Has r.2 := by
  obtain ⟨⟨q, s⟩, T⟩ := u
  intro r hr
  rcases law_cases (A := A) (Y := Y) (nb := nb) (route := route) (keep := keep) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
  · obtain ⟨a, z, T'⟩ := r
    obtain ⟨_, -, e⟩ := e _ hr
    cases e
    exact ⟨⟨fun x => kept_tab (Γ := Λ.at x) T' (h.whole.kept x), h.whole.split⟩, h.born⟩
  obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨r, hr, rfl⟩)
  rw [← e']
  have h1 := h.whole.step hG hA hY hB _ r' hr'
  have h2 := h.born.step hB r' hr'
  exact ⟨⟨h1.kept, fun x z hz ρ e => (placed_births (h2 x z hz ρ e)).trans (h1.split.routed x z hz ρ e), h1.split.apart⟩, h2⟩
theorem spare_falls (y u) : avg ((starting B A Y nb route Λ keep p).law y u) (fun r => spare A Y nb S Good view Has (lines r.2)) ≤
    spare A Y nb S Good view Has (lines u) := by
  obtain ⟨⟨q, s⟩, T⟩ := u
  rcases law_cases (A := A) (Y := Y) (nb := nb) (route := route) (keep := keep) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
  · refine (avg_le_avg fun r hr => ?_).trans (avg_const _ _).le
    obtain ⟨a, z, T'⟩ := r
    obtain ⟨_, -, e⟩ := e _ hr
    cases e
    exact (sum_congr rfl fun x _ => left_tab ..).le
  rw [← Tool.Hyb.avg_map _ Prod.snd (fun u => spare A Y nb S Good view Has (lines u)), e, Tool.Hyb.avg_map]
  exact Side.spare_falls hG hA hY hB _ _

end MoulinUnaided.Whole.DigestLayer.Handed
