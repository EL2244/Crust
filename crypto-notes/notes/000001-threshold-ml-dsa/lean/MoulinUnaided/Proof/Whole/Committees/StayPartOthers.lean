import Common.Hops.Proof.LawVal
import Shared.Games.Base.Mean
import MoulinUnaided.Proof.Whole.Committees.LinesPartOthers
import MoulinUnaided.Proof.Whole.Committees.Stay
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Stay
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Layer Nothing onBelow)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
open Common.Hop (val)
open Shared.Gauss.Tool

variable {ask : (z : Λ.Z) → Prog Q R (Λ.V z)} {x : Fin (n + 1)} {Inv : ∀ x, Λ.σ x → Prop}
variable (keeps : ∀ x q s, Inv x s → Leaves (Inv x ·.2) (Λ.host x q s))
  (asks : ∀ x z s, Inv x s → (ask z).serve (Λ.host x) s = (·, s) <$> call (Sum.inr z))
  (same : ∀ q, B.free q → ∃ f, ∀ x s, Inv x s → Λ.host x q s = (·, s) <$> f)
variable (x Inv) in
structure Joined (s : P × All G It Λ) (t : (Λ.σ x × Tab Λ.V) × Tab Nothing) (u : (P × All G It Λ) × Tab Λ.V) : Prop where
  (lines : Joins x Inv (s.1, s.2.lines) t ((u.1.1, u.1.2.lines), u.2)) (born : u.1.2.born = s.2.born)
include keeps asks same in
theorem step_sim {p l s u t T} (h : Joins x Inv (p, s) t ((p, u), T)) (x') (y : DigestLayer.Call B) (g : y.Reply → β) (b : y.Reply → List ℕ)
    {F : β × P × All G It Λ → _ → ℝ≥0∞} {F' : β × (P × All G It Λ) × Tab Λ.V → ℝ≥0∞}
    (fin : ∀ r s' t' u', Joined x Inv s' t' u' → F' (r, u') ≤ F (r, s') t') :
    avg (lazyT Λ.ν (raise ((fun r => (g r.1, p, ⟨b r.1, r.2.lines⟩)) <$> (fun r => (r.1, (⟨l, r.2⟩ : All G It Λ))) <$>
      line B A nb Λ Λ.host p x' y u)) T) (fun r => F' (r.1.1, r.1.2, r.2)) ≤
      Hop.val (under Λ x) F ((fun r => (g r.1, p, ⟨b r.1, r.2.lines⟩)) <$> (fun r => (r.1, (⟨l, r.2⟩ : All G It Λ))) <$>
        line B A nb Λ (relay B ask x) p x' y s) t := by
  rw [line, line, Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, avg_line, Hyb.val_map,
    show (u x').1 = (s x').1 from h.book x']
  exact line_sim keeps asks same h x' _ (F := fun r => F (g r.1, r.2.1, ⟨b r.1, r.2.2⟩))
    (F' := fun r => F' (g r.1, (r.2.1.1, ⟨b r.1, r.2.1.2⟩), r.2.2)) fun _ _ _ _ e => fin _ _ _ _ ⟨e, rfl⟩
include keeps asks same in
theorem call_sim {p l s u t T} (h : Joins x Inv (p, s) t ((p, u), T)) (y : Call n B)
    {F : y.Reply × P × All G It Λ → _ → ℝ≥0∞} {F' : y.Reply × (P × All G It Λ) × Tab Λ.V → ℝ≥0∞}
    (fin : ∀ r s' t' u', Joined x Inv s' t' u' → F' (r, u') ≤ F (r, s') t') :
    avg (lazyT Λ.ν (raise ((fun r => (r.1, p, r.2)) <$> host B A nb route Λ Λ.host p y ⟨l, u⟩)) T) (fun r => F' (r.1.1, r.1.2, r.2)) ≤
      Hop.val (under Λ x) F ((fun r => (r.1, p, r.2)) <$> host B A nb route Λ (relay B ask x) p y ⟨l, s⟩) t := by
  have plain {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (x' y v) :
      (fun r => (r.1, p, (⟨l, r.2.lines⟩ : All G It Λ))) <$> (fun r => (r.1, (⟨l, r.2⟩ : All G It Λ))) <$> line B A nb Λ serve p x' y v =
      (fun r => (r.1, p, r.2)) <$> (fun r => (r.1.1, (⟨l, Function.update v x' (r.1.2, r.2)⟩ : All G It Λ))) <$>
        (ofCoins (layer (A p) B nb y (v x').1)).serve (serve x') (v x').2 := by
    simp only [line, Functor.map_map]
  cases y with
  | pass x' y off =>
    have shape {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (v) :
        (fun r => (r.1, p, r.2)) <$> host B A nb route Λ serve p (.pass x' y off) ⟨l, v⟩ = if Admits B A route Λ p ⟨l, v⟩ x' y then
          (fun r => ((r.1.1, widen x' r.1.2), p, ⟨births B l y r.1.2, r.2.lines⟩)) <$> (fun r => (r.1, (⟨l, r.2⟩ : All G It Λ))) <$>
            line B A nb Λ serve p x' (.pass y off) v
        else pure (((none, (v x').1), .nothing), p, ⟨l, v⟩) := by
      simp only [host]
      split_ifs
      exacts [by simp only [line, Functor.map_map], rfl]
    have ad : Admits B A route Λ p ⟨l, u⟩ x' y ↔ Admits B A route Λ p ⟨l, s⟩ x' y := by
      have e : ∀ x, (u x).1 = (s x).1 := h.book
      simp only [Admits, e]
    rw [shape, shape, show (u x').1 = (s x').1 from h.book x', if_congr ad rfl rfl]
    split_ifs
    · exact step_sim keeps asks same h x' (.pass y off) (fun r => (r.1, widen x' r.2)) (fun r => births B l y r.2) fin
    · exact (avg_pure ..).trans_le ((fin _ (p, ⟨l, s⟩) t ((p, ⟨l, u⟩), T) ⟨h, rfl⟩).trans (val_ret (under Λ x) F _ t).ge)
  | book x' =>
    simp only [host]
    rw [← plain Λ.host x' .book, ← plain (relay B ask x) x' .book]
    exact step_sim keeps asks same h x' .book id (fun _ => l) fin
  | free y =>
    simp only [host]
    rw [← plain Λ.host 0 (.free y), ← plain (relay B ask x) 0 (.free y)]
    exact step_sim keeps asks same h 0 (.free y) id (fun _ => l) fin
variable {μ : PMF κ} {par : κ → P} (last)
include keeps asks same in
theorem host_sim (y : Call n B) (s t u F F') (h : Joined x Inv s t u) (fin : ∀ r s' t' u', Joined x Inv s' t' u' → F' (r, u') ≤ F (r, s') t') :
    avg ((drawn B μ par (atop B A nb route Λ last)).law y u) F' ≤ Hop.val (under Λ x) F ((others B A nb route Λ μ par ask x).host y s) t := by
  obtain ⟨p, l, s⟩ := s
  obtain ⟨⟨q, l', u⟩, T⟩ := u
  obtain rfl : q = p := h.lines.par
  obtain rfl : l' = l := h.born
  exact (Hyb.avg_map ..).trans_le (call_sim keeps asks same h.lines y fin)
omit last in
theorem chance_drawn (last) (X) : ENNReal.ofReal ((drawn B μ par (atop B A nb route Λ last)).chance X) = avg μ fun k =>
    Hop.val (drawn B μ par (atop B A nb route Λ last)).law (drawn B μ par (atop B A nb route Λ last)).fin (X ((par k, ()), k))
      ((par k, ⟨[], start Λ⟩), fun _ => none) := by
  rw [Hop.valued]
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun k => avg_pure ..))
theorem others_le (h : Shares B Λ ask) (x) (X) : (avg μ fun k => Hop.val (drawn B μ par (atop B A nb route Λ last)).law
      (fun a u => (Λ.at x).fin a ((u.1.2.lines x).2, u.2)) (X ((par k, ()), k)) ((par k, ⟨[], start Λ⟩), fun _ => none)) ≤
    ENNReal.ofReal ((Λ.at x).chance ((others B A nb route Λ μ par ask x).run X)) := by
  obtain ⟨Inv, init, keeps, asks, same⟩ := h
  rw [Hop.valued]
  refine le_trans ?_ (Eq.ge (avg_pure ..))
  refine le_trans ?_ (Hyb.val_aside ..).ge
  refine le_trans (Hyb.avg_mono _ fun k => ?_) (val_draw ..).ge
  show _ ≤ Hop.val (under Λ x) _ ((X ((par k, ()), k)).serve (others B A nb route Λ μ par ask x).host (par k, ⟨[], start Λ⟩) >>=
    fun r => pure r.1) ((Λ.init x, fun _ => none), fun _ => none)
  refine le_trans ?_ (Hyb.val_bind ..).ge
  refine val_sim (Joined x Inv) (host_sim keeps asks same last) _ (fun a s t u e => ?_) (par k, ⟨[], start Λ⟩)
    ((Λ.init x, fun _ => none), fun _ => none) ((par k, ⟨[], start Λ⟩), fun _ => none)
    ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, init⟩, rfl⟩
  rw [show u.1.2.lines x = _ from e.lines.own, show u.2 = _ from e.lines.tab]
  exact (Eq.ge (val_ret ..))
end MoulinUnaided.Whole.DigestLayer.Lines.Stay
