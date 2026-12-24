import Common.Hops.Proof.LawVal
import MoulinUnaided.Proof.Whole.Committees.EndsOthers
import MoulinUnaided.Proof.Whole.Committees.ToldBase
import MoulinUnaided.Proof.Whole.Committees.ToldPartOthers
import MoulinUnaided.Whole.Digest.OnKeys
open Common Common.Hop MoulinUnaided.Whole.DigestLayer.Handed
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.OnKeys
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Layer Nothing onBelow)
open Common.Hop (val)
open Shared.Gauss.Tool
open MoulinUnaided.Whole.DigestLayer.Lines (Many Shares under)
open MoulinUnaided.Whole.DigestLayer.Lines.Ends (val_until)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {p₀ : P}
variable {last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool}

variable (p₀) in
abbrev seen (u : (Option P × All G It Λ) × Tab Λ.V) : (P × All G It Λ) × Tab Λ.V := ((u.1.1.getD p₀, u.1.2), u.2)
theorem law_taken (keep p) {y : Handed.Call B Λ} {u : (Option P × All G It Λ) × Tab Λ.V} (h : u.1.1.isSome ∨ y.isOra) :
    (atop B A Y nb route Λ p₀ last).law (.inl y) u =
      ((starting B A Y nb route Λ keep p).law y (seen p₀ u)).map fun r => (r.1, (u.1.1, r.2.1.2), r.2.2) := by
  rw [Game.law, Game.law]
  dsimp only [host]
  rw [if_pos h]
  simp only [raise_map, lazyT_map, PMF.map_comp]; rfl
theorem law_idle {y : Handed.Call B Λ} {u : (Option P × All G It Λ) × Tab Λ.V} (h : ¬ (u.1.1.isSome ∨ y.isOra)) :
    (atop B A Y nb route Λ p₀ last).law (.inl y) u = .pure (idle B Λ y, u) := by
  rw [Game.law]
  dsimp only [host]
  rw [if_neg h]
  exact PMF.pure_map ..
theorem law_name (p : P) (u : (Option P × All G It Λ) × Tab Λ.V) :
    (atop B A Y nb route Λ p₀ last).law (.inr p) u = .pure ((), (u.1.1.or (some p), u.1.2), u.2) := PMF.pure_map ..
theorem member_stays {keep p} {y : Handed.Call B Λ} {u} : ∀ r ∈ ((starting B A Y nb route Λ keep p).law y u).support, r.2.1.1 = u.1.1 := by
  intro r hr
  rw [Game.law] at hr
  simp only [raise_map, lazyT_map, PMF.map_comp] at hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl

variable {ask : (z : Λ.Z) → Prog Q R (Λ.V z)} {x : Fin (n + 1)} {Inv : ∀ x, Λ.σ x → Prop}
variable (keeps : ∀ x q s, Inv x s → Leaves (Inv x ·.2) (Λ.host x q s))
  (asks : ∀ x z s, Inv x s → (ask z).serve (Λ.host x) s = (·, s) <$> call (Sum.inr z))
  (same : ∀ q, B.free q → ∃ f, ∀ x s, Inv x s → Λ.host x q s = (·, s) <$> f)
theorem moved {s : P × All G It Λ} {t u} (h : Handed.Joined x Inv s t u) (p : P) : Handed.Joined x Inv (p, s.2) t ((p, u.1.2), u.2) :=
  ⟨⟨rfl, h.lines.tab, h.lines.own, h.lines.rest, h.lines.inv⟩, h.born, h.ended⟩
variable (p₀ x Inv) in
def Tied (s : Option P × All G It Λ) (t : (Λ.σ x × Tab Λ.V) × Tab Nothing) (u : (Option P × All G It Λ) × Tab Λ.V) : Prop :=
  u.1.1 = s.1 ∧ Handed.Joined x Inv (p₀, s.2) t ((p₀, u.1.2), u.2)
include keeps asks same in
theorem host_sim (y : Handed.Call B Λ ⊕ P) (s t u F F') (h : Tied p₀ x Inv s t u)
    (fin : ∀ r s' t' u', Tied p₀ x Inv s' t' u' → F' (r, u') ≤ F (r, s') t')
    (flat : ∀ r r' u', x ∈ u'.1.2.ended → F' (r, u') = F' (r', u')) :
    avg ((atop B A Y nb route Λ p₀ last).law y u) F' ≤ Hop.val (under Λ x) F ((others B A Y nb route Λ p₀ ask x).host y s) t := by
  obtain ⟨o, l, e, s⟩ := s
  obtain ⟨⟨o', l', e', u⟩, T⟩ := u
  obtain ⟨rfl, h⟩ : o' = o ∧ _ := h
  obtain rfl : l' = l := h.born
  obtain rfl : e' = e := h.ended
  rcases y with y | p
  · by_cases c : o'.isSome ∨ y.isOra
    · have := call_sim (A := A) (Y := Y) (nb := nb) (route := route) keeps asks same (moved h (o'.getD p₀)).lines y
        (l := l') (e := e') (F := fun r => F (r.1, o', r.2.2)) (F' := fun r => F' (r.1, (o', r.2.1.2), r.2.2))
        (fun r s' t' u' j => fin _ _ _ _ ⟨rfl, moved j p₀⟩) fun r r' u' j => flat _ _ _ j
      rw [law_taken false p₀ c, Hyb.avg_map]
      refine (Hyb.avg_map ..).trans_le (this.trans (le_of_eq ?_))
      simp only [others, host]
      rw [if_pos c, Hyb.val_map]
      exact (Hyb.val_map ..).symm
    · rw [law_idle c]
      simp only [others, host]
      rw [if_neg c]
      exact (avg_pure ..).trans_le ((fin _ (o', ⟨l', e', s⟩) t ((o', ⟨l', e', u⟩), T) ⟨rfl, h⟩).trans (val_ret (under Λ x) F _ t).ge)
  · rw [law_name]
    exact (avg_pure ..).trans_le ((fin () (o'.or (some p), ⟨l', e', s⟩) t ((o'.or (some p), ⟨l', e', u⟩), T) ⟨rfl, h⟩).trans (val_ret (under Λ x) F _ t).ge)
omit keeps asks same
theorem others_le (h : Shares B Λ ask) (x) {keep : Bool} (hk : keep → ∀ a a' s, Λ.last x a s = Λ.last x a' s)
    (stay : ∀ y u, x ∈ u.1.2.ended → ∀ r ∈ ((atop B A Y nb route Λ p₀ last).law y u).support,
      x ∈ r.2.1.2.ended ∧ r.2.1.2.lines x = u.1.2.lines x) (X) :
    Hop.val (atop B A Y nb route Λ p₀ last).law
      (fun a u => if keep ∨ x ∉ u.1.2.ended then (Λ.at x).fin a ((u.1.2.lines x).2, u.2) else 0) (X ())
      ((none, ⟨[], ∅, Side.start Λ⟩), fun _ => none) ≤
    ENNReal.ofReal ((Λ.at x).chance ((others B A Y nb route Λ p₀ ask x).run X)) := by
  obtain ⟨Inv, init, keeps, asks, same⟩ := h
  obtain ⟨c, hc⟩ : ∃ c : Λ.σ x → Prog Λ.Z Λ.V Bool, ∀ a w T,
      (if keep then (Λ.at x).fin a (w, T) else 0) = lazy Λ.ν (c w) T true := by
    by_cases e : keep ∧ Nonempty α
    · exact ⟨fun w => raise (Λ.last x e.2.some w), fun a w T => by simp only [Game.fin, if_pos e.1, hk e.1 a e.2.some]⟩
    · exact ⟨fun _ => pure false, fun a w T => (if_neg fun h => e ⟨h, ⟨a⟩⟩).trans (PMF.pure_apply_of_ne false true nofun).symm⟩
  rw [Hop.valued]
  refine le_trans ?_ (Eq.ge (avg_pure ..))
  refine le_trans ?_ (Hyb.val_aside ..).ge
  show _ ≤ Hop.val (under Λ x) _ ((X ()).serve (others B A Y nb route Λ p₀ ask x).host (none, ⟨[], ∅, Side.start Λ⟩) >>=
    fun r => pure r.1) ((Λ.init x, fun _ => none), fun _ => none)
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine val_until (Tied p₀ x Inv) (c := fun u => lazy Λ.ν (c (u.1.2.lines x).2) u.2 true)
    (fun y u e => ⟨fun r hr => (stay y u e r hr).1, ?_⟩)
    (host_sim keeps asks same) _ (fun a s t u e => ?_) (fun a u e => ?_)
    (none, ⟨[], ∅, Side.start Λ⟩) ((Λ.init x, fun _ => none), fun _ => none) ((none, ⟨[], ∅, Side.start Λ⟩), fun _ => none)
    ⟨rfl, ⟨rfl, rfl, rfl, fun _ _ => rfl, init⟩, rfl, rfl⟩
  · have h (r) (hr : r ∈ ((atop B A Y nb route Λ p₀ last).law y u).support) :
        lazy Λ.ν (c (r.2.1.2.lines x).2) r.2.2 true = lazy Λ.ν (c (u.1.2.lines x).2) r.2.2 true := by
      rw [(stay y u e r hr).2]
    refine (le_antisymm (avg_le_avg fun r hr => (h r hr).le) (avg_le_avg fun r hr => (h r hr).ge)).trans ?_
    exact (Hyb.avg_map ..).trans ((PMF.bind_apply ..).symm.trans (congrArg (· true) (extraT ..)))
  · split_ifs
    swap; · exact zero_le
    rw [show u.1.2.lines x = _ from e.2.lines.own, show u.2 = _ from e.2.lines.tab]
    exact (Eq.ge (val_ret ..))
  · exact (if_congr (or_iff_left (not_not.2 e)) rfl rfl).trans (hc ..)
end MoulinUnaided.Whole.DigestLayer.OnKeys
