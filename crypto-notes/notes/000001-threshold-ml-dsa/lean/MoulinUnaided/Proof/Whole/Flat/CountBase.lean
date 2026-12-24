import MoulinUnaided.Proof.Whole.Committees.WorldCount
import MoulinUnaided.Proof.Whole.Crs.Count
import MoulinUnaided.Whole.CrsGame
open Common Common.Hop MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Any
open Classical Finset
open Common (ofCoins Two)
open Common.Law (Calls)
open Common (onBelow)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Reply reader calls_call calls_serve)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map spends_true)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α ι κ X : Type} {strict : Bool} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {whole early : ℕ → Prop} {nb : ℕ}
  {o : F.Q → Bool} {a b l z : Bool}

theorem layer_costs {g : Bool} {c : Tell F ι X → Bool} {μ} (ha : ∀ p, c (.ask p) = a) (hl : c (.move .look) = l)
    (hb : ∀ y : Moulin.Engine.Move (SeedLayer.lower F ι X), low ι X o y = false → y ≠ .look → c (.move y) = b) (hs : ∀ j t s, c (.start j t s) = b)
    (hz : ∀ d l, c (.last d l) = z)
    (hf : ∀ e d v, c (.fix e d v) = false) (hr : ∀ s, c (.ring s) = g) (hm : ∀ m, c (.lead m) = false)
    {x : Moulin.Engine.Act (upper F)} (hx : ¬ marks o x) (u : Book G ι) :
    Calls c (layer strict name gate whole early nb μ x u) (max a.toNat (2 * g.toNat) + 2 * l.toNat + b.toNat + z.toNat) := by
  have look : Calls c look l.toNat := LatticeCommit.calls_call _ hl
  have other (y : Moulin.Engine.Move (SeedLayer.lower F ι X)) (hy : low ι X o y = false) {γ : Type} (g : y.Reply → γ) {n} (l : b.toNat ≤ n)
      (h : y ≠ .look := by nofun) :
      Calls c (g <$> (call (Tell.move y) : Telling F ι X y.Reply)) n := Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ (LatticeCommit.calls_call _ (hb y hy h))) l
  have opens (n : ℕ) (u : Book G ι) : Calls c (opens n u) (l.toNat + z.toNat) := by
    refine Moulin.Engine.Toss.calls_bind look fun s => ?_
    split
    · dsimp only
      split
      · trivial
      split
      swap
      · trivial
      have fin {p : Prop} {i : Decidable p} (d l) : Calls c (if p then call (Tell.last d l) else pure () : Telling F ι X Unit)
          z.toNat := by
        split
        exacts [LatticeCommit.calls_call _ (hz ..), trivial]
      split
      · split
        · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call _ (hm _)) fun y => Moulin.Engine.Toss.calls_map _ (fin ..)) (Nat.zero_add _).le
        · exact Moulin.Engine.Toss.calls_map _ (fin ..)
      · exact Moulin.Engine.Toss.calls_map _ (fin ..)
    · trivial
  rcases x with ((y | s) | ⟨j, t⟩ | n | d | ⟨n, v⟩ | ⟨n, r, q, f⟩ | _) | p
  · exact other (.base (y, none)) (Bool.eq_false_iff.2 hx) _ (by omega)
  · exact absurd rfl hx
  · simp only [layer]
    split
    · trivial
    split
    swap
    · trivial
    refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind look fun s => Moulin.Engine.Toss.calls_bind (m := g.toNat + (g.toNat + 0)) (LatticeCommit.calls_call _ (hs ..)) fun y => ?_)
      (by omega)
    cases y
    · trivial
    exact Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call _ (hr _)) fun _ => Moulin.Engine.Toss.calls_bind (m := 0) (LatticeCommit.calls_call _ (hr _))
      fun _ _ _ => trivial
  · exact other (.audit n) rfl _ (by omega)
  · trivial
  · refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (m := b.toNat) look fun s => ?_) (by omega)
    split
    · split
      · exact Moulin.Engine.Toss.calls_bind (m := 0) (LatticeCommit.calls_call (Tell.move (.pass ..)) (hb _ rfl nofun)) fun _ => trivial
      · trivial
    · trivial
  · have go (u : Book G ι) : Calls c (call (Tell.move (.reply n r q f)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> CrsLayer.opens n u) (b.toNat + (l.toNat + z.toNat)) :=
      Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call (Tell.move (.reply n r q f)) (hb _ rfl nofun)) fun _ => Moulin.Engine.Toss.calls_map _ (opens n u)
    refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (m := a.toNat + l.toNat + b.toNat + z.toNat) look fun s => ?_) (by omega)
    repeat' split
    all_goals first
      | exact other (.audit n) rfl _ (by omega)
      | exact Moulin.Engine.Toss.calls_mono (go _) (by omega)
      | exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call _ (ha _)) fun _ => Moulin.Engine.Toss.calls_bind (m := b.toNat + (l.toNat + z.toNat))
          (LatticeCommit.calls_call _ (hf ..)) fun _ => go _)
          (by simp; omega)
  · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ look) (by omega)
  · exact absurd rfl hx
end MoulinUnaided.Whole.CrsLayer.Any

namespace MoulinUnaided.Whole.ProtocolView.Flat
open Classical Finset MoulinUnaided.Whole.DigestLayer
open Common (ofCoins Two Tab lazyT Leaves laws)
open Common.Law (Calls)
open Common (Nothing)
open Common.Hop (calls_le leaves_bind leaves_map)
open MoulinUnaided.Whole.BaseView (Side Later Sighted Can left)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks Block Supply Tell Cell2 Telling)
open MoulinUnaided.Whole.CrsLayer.Any (layer_costs)
open MoulinUnaided.Whole.Parts.Layouts (Cnt asks serve_calls)
open MoulinUnaided.Whole.ProtocolView (St Ground server step read flip raise_inner flip_beside engine serve_both calls_of_raise stirs looksUp)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β : Type}

variable (V : Taking F α) (strict : Bool) (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (gate : ℕ → ℕ) (whole early : ℕ → Prop) (ρ : Moulin.Engine.Rules G)
def steps (z : St ∅ V) (x : Moulin.Engine.Act (upper F)) := Any.layer (X := Unit) strict name gate whole early ρ.nb CrsLayer.pledges x z.1.1
def host (x : Moulin.Engine.Act (upper F)) (z : St ∅ V) : Code V (Reply x × St ∅ V) :=
  (fun r : (Reply x × CrsLayer.Book G (ComKeys G)) × Ground ∅ V => (r.1.1, (r.1.2, r.2), ())) <$>
    (steps V strict name gate whole early ρ z x).serve (server ∅ V ρ) z.1.2
attribute [local irreducible] answer Any.layer
theorem host_eq (x) (z : St ∅ V) :
    raise ((Any.entire strict name gate whole early V ρ).host x z) = host V strict name gate whole early ρ x z := by
  refine (raise_map _ _).trans ((congrArg (_ <$> ·) (raise_inner V _)).trans ?_)
  refine (Functor.map_map _ _ _).trans ?_
  refine (congrArg (_ <$> ·) ((Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (Hop.via_serve _ _ _ _)))).trans ?_
  refine (Functor.map_map _ _ _).trans (congrArg₂ (· <$> ·) rfl ?_)
  refine congrArg (fun h => Prog.serve h (steps V strict name gate whole early ρ z x) z.1.2) ?_
  funext y w
  have rd (s) : ((w.2.2.2.1 s).elim (call (R := Two (Cell2 G) V.V) (Sum.inl (Sum.inr s))) pure).via (flip V) =
      read V s w.2.2.2 := by unfold read; cases w.2.2.2.1 s <;> rfl
  have st (s) (y : Moulin.Engine.Move (Low F)) : ((fun r : (y.Reply × Moulin.Engine.World G) × V.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
      V.beside ((ofCoins (answer ρ (fun _ => s) (real ρ) y w.1)).serve V.around w.2.1)).via (flip V) = step ∅ V ρ s y w := by
    refine (Hop.via_map _ _ _).trans ((congrArg (_ <$> ·) (flip_beside V _)).trans ?_)
    simp only [step, engine, left, Hop.via_map, Functor.map_map]
  cases y with
  | move y => exact st _ y
  | start j t s =>
    refine (Hop.via_bind ..).trans (congrArg₂ (· >>= ·) (rd none) (funext fun c => ?_))
    cases s
    · exact st _ _
    · exact (Hop.via_bind ..).trans (congrArg₂ (· >>= ·) (rd _) (funext fun b => st _ _))
  | block s => exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd s))
  | ring s => cases s <;> exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd _))
  | lead m =>
    obtain ⟨w, k, _ | s, T⟩ := w
    · rfl
    · exact congrArg (Prog.via (flip V)) (if_neg fun h : m.Keys ∧ m.n < 0 => Nat.not_lt_zero _ h.2)
  | _ => rfl
variable {V strict name gate whole early ρ} {o : F.Q → Bool} {w : ℕ}
section
variable (hK : ∀ x s, Calls (fun _ => true) (V.around x s) (w * (Parts.Layouts.asks x).toNat))
  (hs : ∀ s (y : Moulin.Engine.Move (Low F)) v, Cnt Parts.Layouts.asks (answer ρ (fun _ => s) (real ρ) y v) 1)
include hK hs
theorem host_calls {x} (hx : ¬ marks o x) (z : St ∅ V) :
    Calls (fun _ => true) ((Any.entire strict name gate whole early V ρ).host x z) ((w + 2) * 1 + 1 * 2) := by
  refine calls_of_raise ?_
  rw [host_eq]
  exact Moulin.Engine.Toss.calls_map _ (serve_both (server_calls (D := ∅) hK hs)
    (layer_costs (a := false) (l := false) (b := true) (z := false) (g := false) (fun _ => rfl) rfl
      (fun y _ h => by cases y <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) hx _)
    (layer_costs (a := true) (l := false) (b := false) (z := false) (g := true) (fun _ => rfl) rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hx _) _)
end
theorem host_keeps (x) (z : St ∅ V) : Leaves (fun r => r.2.1.2.2.2 = z.1.2.2.2) ((Any.entire strict name gate whole early V ρ).host x z) := by
  refine leaves_of_raise ?_
  rw [host_eq]
  refine leaves_bind (serve_keeps (fun s : Ground ∅ V => s.2.2) (fun y s => ?_) _ z.1.2) fun _ e => e
  have st (u y) : Leaves (fun r => r.2.2.2 = s.2.2) (step ∅ V ρ u y s) := leaves_map _ fun _ => rfl
  rcases y with y | ⟨j, t, _ | _⟩ | p | _ | _ | _ | (_ | _) | m
  · exact st ..
  · exact leaves_bind (leaves_any _) fun c _ => st (c.str c) (.start j t)
  · exact leaves_bind (leaves_any _) fun c _ => leaves_bind (leaves_any _) fun b _ => st (c.str b) (.start j t)
  all_goals first | exact rfl | exact leaves_map _ fun _ => rfl
end MoulinUnaided.Whole.ProtocolView.Flat
