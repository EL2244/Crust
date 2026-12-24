import MoulinUnaided.Proof.Shared.SaidRingBook
import MoulinUnaided.Proof.Whole.Committees.MarkRingKeys
import MoulinUnaided.Proof.Whole.Committees.MarkRingLines
import MoulinUnaided.Proof.Whole.Committees.ToldBase
import MoulinUnaided.Proof.Whole.Committees.ToldNetWent
open Moulin.Engine MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Ring
open Classical MoulinUnaided.Whole.Pairwise
open Function (update update_self update_of_ne)
open MoulinUnaided.Whole.Pairwise.OnHosts.Ring (Went Eye Aimed)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on Cross widen chain_on lost_on)
open MoulinUnaided.Whole.DigestLayer.Lines.Ring (Sure see join went_join see_update born_join rid_join)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {Y : Seeded.Says G It}
  {nb : ℕ} {rt : ℕ → Fin (n + 1)} {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {S : ∀ x, Lines.Reach B (Λ.σ x)}
  {view : ∀ x, Λ.σ x → View G It} {Tie : ∀ x, List (Moulin.Engine.Task G) → Λ.σ x → Prop} {q : P} {s : Side.St G It Λ} {x : Fin (n + 1)}

def thin (s : Side.St G It Λ) : Lines.St G It Λ := fun x => ((s x).1.1, (s x).2)
theorem thin_update (t : Seeded.Book G It × Λ.σ x) : thin (update s x t) = update (thin s) x (t.1.1, t.2) := by
  funext x'
  by_cases e : x' = x
  · subst e; rw [thin, update_self, update_self]
  · rw [thin, update_of_ne e, update_of_ne e, thin]
variable (A Y nb route S view Tie) in
def eye : Eye (net B A Y Λ) (P × P × All G It Λ) where
  Good z := (z.1 = z.2.1 ∧ Sure A nb (placed route z.2.2.born) S view Tie z.2.1 (thin z.2.2.lines)) ∧ Born z.2.2.born z.2.2.lines
  lost z := Cross B A z.2.1 (z.2.2.lines · |>.1.1) ∨ ∃ x, (z.2.2.lines x).1.1.Lost (A z.2.1) B
  see z := see Pad Share Long (thin z.2.2.lines)
  aim z y := y.2.bind fun c => (aim (A z.1) B Y (z.2.2.lines y.1).1
    (if y.1 ∈ z.2.2.ended then ⟨[], fun _ _ => [], []⟩ else view y.1 (z.2.2.lines y.1).2) c).map (Lines.spread y.1)
  head d := d.1
theorem sure_births {t : Side.St G It Λ} {l y} {d : Done (chained G It Pad Share Long)}
    (h : Sure A nb (placed route l) S view Tie q (thin t)) (hb : Born (births B l y d) t) :
    Sure A nb (placed route (births B l y d)) S view Tie q (thin t) :=
  ⟨h.good, fun x z hz ρ e => (placed_births (hb x z hz ρ e)).trans (h.routed x z hz ρ e), h.apart⟩
theorem lost_mono {m m' : P} {s s' : All G It Λ} (le : ∀ x, (s.lines x).1.1.Le (s'.lines x).1.1)
    (h : (eye A Y nb route S view Tie).lost (m, q, s)) :
    (eye A Y nb route S view Tie).lost (m', q, s') := h.imp (Side.cross_mono le) fun ⟨x, h⟩ => ⟨x, (le x).lost h⟩
variable (hG : G.Ok)
include hG
theorem aimed_lines (h : Sure A nb rt S view Tie q (thin s)) {y a} (ha : aim (A q) B Y (s x).1 (view x (s x).2) y = some a) :
    Aimed (T := chained G It Pad Share Long) (·.1) (see Pad Share Long (thin s)) (Lines.spread x a) := by
  have := Seeded.Ring.aimed_at (Λ := Λ.at x) (view := view x) hG (h.good x).2.1 (h.good x).1 ((Side.aim_on ..).trans ha)
  exact ⟨fun e => (born_join x _ a.run).trans (congrArg (Option.map _) (this.1 e)), fun d y e r hr => this.2 d y e r ((rid_join x _ a.run).symm.trans hr)⟩
theorem pass_lines (hT : Ring.Ties (Λ := Λ.at x) (on B (S x)) (view x) (Tie x)) (h : Sure A nb rt S view Tie q (thin s)) {y off T r}
    (ha : Side.Admits B A rt q (s · |>.1.1) x y)
    (hr : r ∈ (Seeded.passing (Λ := Λ.at x) (B := on B (S x)) (A q) Y nb (view x) y off (s x, T)).support) :
    let s' := update s x r.2.1
    (Cross B A q (s' · |>.1.1) ∨ ∃ x, (s' x).1.1.Lost (A q) B) ∨ Sure A nb rt S view Tie q (thin s') ∧
      Went (see Pad Share Long (thin s)) ((aim (A q) B Y (s x).1 (view x (s x).2) y).map (Lines.spread x)) (widen x r.1.2)
        (see Pad Share Long (thin s')) := by
  refine (Classical.em _).imp_right fun hl => ?_
  obtain ⟨hg, hw⟩ := (Seeded.Ring.pass_step (I := Unit) hG hT hr (h.good x)).resolve_left fun l =>
    hl (.inr ⟨x, by simpa only [update_self] using (lost_on _ _ _).1 l⟩)
  have hn := Side.moved_of_passing hr
  have sure : Sure A nb rt S view Tie q (update (thin s) x (r.2.1.1.1, r.2.1.2)) := by
    refine h.put hg (fun y hy ρ e => ?_) fun c => hl (.inl (by rw [← thin_update] at c; exact c))
    rcases hn.runs y hy with h' | ⟨-, j, name, e', -⟩
    exacts [h.routed x y h' ρ e, by simpa only [Side.Admits, Lines.Admits, e', e] using ha]
  rw [thin_update]
  refine ⟨sure, ?_⟩
  rw [Side.aim_on] at hw
  have := went_join (m := fun x => Ring.see Pad Share Long (thin s x).1) hw fun k ρ h1 x' k' h2 => by_contra fun e =>
    e (sure.sole (x := x) ⟨k, by rw [update_self]; exact h1⟩ x' ⟨k', by rw [update_of_ne e]; exact h2⟩)
  rwa [see_update]
end MoulinUnaided.Whole.DigestLayer.Handed.Ring
