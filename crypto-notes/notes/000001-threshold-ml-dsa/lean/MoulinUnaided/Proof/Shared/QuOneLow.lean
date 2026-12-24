import MoulinUnaided.Proof.Shared.QuLow
import MoulinUnaided.Proof.Shared.QuMoreKemLow
import MoulinUnaided.Proof.Shared.QuMoreKemWit
import MoulinUnaided.Proof.Shared.RowAfter
import MoulinUnaided.Proof.Whole.Coins.RealFourLow
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Parts.Shapes MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Parts.Quit.Keeping
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open MoulinUnaided.Whole.SeedLayer (pulled Taking)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (upper text naming Supply)
open MoulinUnaided.Whole.CrsLayer.Rows (textT stepG readG)
open MoulinUnaided.Whole.Parts.Solvers (acts moves plainly)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind)
open Moulin.Proof.Joint (via_leaves around_kept learning_zero)
open Moulin.Proof.Late.Quit (top)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 600
variable {G : Box.Setup} {α : Type} {a : α} {k : Kit G} {K : Taking (ProtocolLayer.face G) α} {P : K.σ → Prop}
attribute [local irreducible] crs trapdoors comKeys layoutOf placing
def Still (K : Taking (ProtocolLayer.face G) α) : Prop :=
  ∀ y s, Join.Ask.isOra y.1 → ∃ g : Prog K.Z K.V ((ProtocolLayer.face G).R y.1), K.answer y s = (·, s) <$> g
theorem still_bound (pads) (last : α → State G → X Bool) : Still (ProtocolLayer.bound pads last) := by
  rintro ⟨⟨x, hx⟩ | _ | _, i⟩ s h <;> try cases h
  cases x <;> try cases h
  cases i <;> exact ⟨plainly _, rfl⟩
variable (hK : Still K)
include hK
theorem text_keeps {ι : Type} (D ρ n) (c : ι → M (Option (Supply D (eng G)))) (x s) (hx : acts G x) :
    Leaves (·.2 = s) ((CrsLayer.text D sidOf (fun no => (recOf no).run) K ρ n c).host x s) := by
  rcases x with ((y | y) | _ | _ | _ | _ | _ | _) | p <;> try (cases hx; done)
  · show Leaves _ (_ <$> Prog.serve _ (_ <$> Prog.bind (textT D K ρ n (.move (.base (y, none))) s.1.2) _) _)
    rw [textT, stepG, answer_base, Moulin.Engine.answer, if_pos (Solvers.open_lower.outer (y, none) hx)]
    show Leaves _ (_ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> K.beside (Prog.bind (K.answer (y, none) s.1.2.2.1) _)) _) _)
    obtain ⟨g, e⟩ := hK (y, none) s.1.2.2.1 hx
    rw [e]
    clear e
    induction g with
    | ret b => rfl
    | draw q f ih => exact ih
    | ask z f ih => exact ih
  · show Leaves _ (_ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> readG K y s.1.2.2.2.2) _) _)
    simp only [readG]
    cases s.1.2.2.2.2.1 y
    exacts [fun _ => rfl, rfl]
  · exact fun _ => rfl
theorem under_keeps {ι β : Type} (pre : ι → M β) (post acc x s) (hx : moves k x) : Leaves (·.2 = s)
    ((Engine.Shared.under (naming k.D (eng G)) (rules G k.nb) (coordinated (pulled K Store.ring (withTrapdoors k.D))) pre post acc).host x s) := by
  rcases x with (y | _) | _ | _ | _ | _ | _ | _ <;> try cases hx
  simp only [Engine.Shared.under, answer_base, Moulin.Engine.answer]
  rw [if_pos (Solvers.open_hub.outer (.inl y) hx)]
  show Leaves _ (Hop.lower (_ <$> Prog.bind (_ <$> _ <$> K.answer (y.1, _) s.2.2.1.2) _))
  obtain ⟨g, e⟩ := hK (y.1, y.2.map (Store.ring s.2.2.1.1 · |>.1)) s.2.2.1.2 hx
  rw [e]
  clear e
  induction g with
  | ret b => rfl
  | draw q f ih => exact ih
  | ask z f ih => exact ih
variable {C : Unit → Prog (Act (upper (ProtocolLayer.face G))) (Reply (F := upper (ProtocolLayer.face G))) α}
  (hB : ∀ i, Only (acts G ·) (· = a) (C i)) (h0 : Loses K P a)
include hB h0
theorem plant_eq (D nb) : trapdoorTerm D sidOf (fun no => (recOf no).run) K (rules G nb) C = (G.coins + 1) * (256 / 2 ^ 431) := by
  have z {ι : Type} (n) (c : ι → M (Option (Supply D (eng G)))) (i) : Leaves (· = false)
      ((CrsLayer.text D sidOf (fun no => (recOf no).run) K (rules G nb) n c).run C i) :=
    (run_kept (ok' := fun _ => True) (CrsLayer.text D sidOf (fun no => (recOf no).run) K (rules G nb) n c) hB (Inv := (P ·.1.2.2.1)) (fun x s hx e => (top (text_keeps hK D _ n c x s hx)).mono
      (fun _ h => h) fun _ u => u ▸ e) i (top (text_first D nb n c h0 i))
      fun _ s e h => top (e ▸ text_last D nb n c h0 s h)).leaves
  unfold trapdoorTerm
  rw [sum_eq_zero fun _ _ => learning_zero (z _ _), sum_congr rfl fun _ _ => congrArg (· + _) (sum_eq_zero fun _ _ => learning_zero (z _ _))]
  simp only [zero_add, sum_const, card_range, nsmul_eq_mul]
  show _ + (G.coins : ℝ) * _ = _
  ring
theorem under_false {ι β : Type} (pre : ι → M β)
    (f : β → Trapdoor (naming k.D (eng G)).N → Crs (naming k.D (eng G)).N × Mode (coordinator (Keyed G k.D))) (acc i) :
    Leaves (· = false) ((Engine.Shared.under (naming k.D (eng G)) (rules G k.nb) (coordinated (pulled K Store.ring (withTrapdoors k.D)))
      pre (fun b => trapdoors _ >>= fun π => pure (f b π)) acc).run ((toCoins k).run C) i) := by
  have j : Leaves (P ·.2.2) (pulled K Store.ring (withTrapdoors (G := eng G) k.D)).init :=
    leaves_any _ fun _ => leaves_bind h0.1 fun _ e => e
  have j' : Leaves (P ·.2.1.2) (coordinated (pulled K Store.ring (withTrapdoors (G := eng G) k.D))).init := leaves_bind j fun _ e => e
  refine (run_kept (ok' := fun _ => True) (Engine.Shared.under (naming k.D (eng G)) (rules G k.nb)
    (coordinated (pulled K Store.ring (withTrapdoors k.D))) pre (fun b => trapdoors _ >>= fun π => pure (f b π)) acc)
    (Acting.coinless_only (k := k) hB) (Inv := (P ·.2.2.1.2)) (fun x s hx e => (top (under_keeps hK pre _ acc x s hx)).mono
      (fun _ h => h) fun _ u => u ▸ e) i (top (via_leaves ?_ _)) fun b s e h => top (via_leaves ?_ _)).leaves
  · exact leaves_any _ fun b => leaves_bind j' fun y e =>
      leaves_bind (around_kept _ ((cnt_planting _).bind (m := 0) (f := fun π => pure (f b π)) fun _ => trivial) y.2)
        fun r e' => by rw [← e'] at e; exact e
  · subst e
    exact leaves_bind (h0.2 _ h) fun _ e => by subst e; rfl
theorem engine_zero : let E := coordinated (pulled K Store.ring (withTrapdoors k.D)); let ν := naming k.D (eng G)
    trapdoorTerms ν (rules G k.nb) E ((toCoins k).run C) - 128 * ν.cover.card / 2 ^ 294 +
      (hidingTerms ν (rules G k.nb) E ((toCoins k).run C) - k.nb * 2 ^ (-135 : ℝ)) = 0 := by
  intro E ν
  have x (n) : learning _ _ _ _ ((forTrapdoor ν (rules G k.nb) E n).run ((toCoins k).run C)) = 0 :=
    learning_zero (d := 16) (N := Q0) (under_false hK hB h0 _ _ _)
  have y {d N j m : ℕ} (i back pre) :
      learning d N j m ((solving ν (rules G k.nb) E i back pre).run ((toCoins k).run C)) = 0 :=
    learning_zero (under_false hK hB h0 _ _ _)
  simp only [trapdoorTerms, hidingTerms, x, y, add_zero, sum_const_zero, zero_add]
  exact (congrArg₂ _ (sub_self _) (sub_self _)).trans (add_zero _)
end MoulinUnaided.Whole.Parts.Quit.Keeping
