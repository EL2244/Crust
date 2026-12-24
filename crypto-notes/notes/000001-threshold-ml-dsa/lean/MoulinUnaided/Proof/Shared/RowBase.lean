import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Proof.Whole.Channels.ComCoinCount
import MoulinUnaided.Whole.Crs
open Common MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Rows
open Classical Finset
open Common (ofCoins Two)
open Common.Law (Calls)
open Common (onBelow)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Reply reader calls_call calls_serve)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open MoulinUnaided.Whole.KeyStore (Store Suits)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map spends_true)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α ι κ X : Type} {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ}
  {o : F.Q → Bool} {a b l z : Bool}

section
variable (D name gate) (K : Taking F α) (ρ : Moulin.Engine.Rules G) (n : ℕ)
abbrev Low := Prog ((Moulin.Engine.Point G ⊕ Option Moulin.Engine.Piece) ⊕ K.Z) (Two (Cell2 G) K.V)
abbrev Under := Moulin.Engine.World G × K.σ × Option (Supply D G) × Written
def readG (s : Option Moulin.Engine.Piece) (T : Written) : Low K Block :=
  (T.1 s).elim (call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inr s))) pure
def stepG (s : Moulin.Engine.Crs G) (y : Moulin.Engine.Move (lower F (ComKeys G) Unit)) (w : Under D K) : Low K (y.Reply × Under D K) :=
  (fun r : (y.Reply × Moulin.Engine.World G) × K.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
    K.beside ((ofCoins (answer ρ (fun _ => s) (real ρ) y w.1)).serve K.around w.2.1)
def textT : (x : Tell F (ComKeys G) Unit) → Under D K → Low K (x.Reply × Under D K)
  | .move y, w => stepG D K ρ noStr y w
  | .start j t (.fixed _), w => do let c ← readG K none w.2.2.2; stepG D K ρ (c.str c) (.start j t) w
  | .start j t (.string s _), w => do
    let c ← readG K none w.2.2.2; let b ← readG K (some s) w.2.2.2; stepG D K ρ (c.str b) (.start j t) w
  | .ask p, w => (·, w) <$> call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inl p))
  | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
  | .last .., w => pure ((), w)
  | .block s, w => (·, w) <$> readG K s w.2.2.2
  | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> readG K none w.2.2.2
  | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> readG K (some s) w.2.2.2
  | .lead m, w => match w.2.2.1 with
    | some s => if m.Keys ∧ m.n < n then (fun T => (m.y, w.1, w.2.1, w.2.2.1, T)) <$> sample (s.write m w.2.2.2) else pure (m.y, w)
    | none => pure (m.y, w)
theorem host_eq (k : κ → Moulin.Engine.M (Option (Supply D G))) (x u w) : (layered D name gate K ρ n k).host x (u, w) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (layer (X := Unit) D name gate ρ.nb pledges x u).serve (textT D K ρ n) w := by
  refine congrArg (fun h => _ <$> Prog.serve h _ w) (funext fun y => funext fun z => ?_)
  rcases y with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | _ <;> rfl
end
abbrev Named (F : Moulin.Engine.Face G) (D : Finset (Fin 256)) := lower F (Slot G) (Store D G)
variable (name) in
def plainT (k : Supply D G) : (x : Tell F (Slot G) (Store D G)) → (Moulin.Engine.Point G → Option (Moulin.Engine.Val G)) × Written →
    Prog (Moulin.Engine.Move (coordinator (Named F D)) ⊕ Moulin.Engine.Point G ⊕ Option Moulin.Engine.Piece) (Two Moulin.Engine.Move.Reply (Cell2 G))
      (x.Reply × (Moulin.Engine.Point G → Option (Moulin.Engine.Val G)) × Written)
  | .move (.pass c v), T => do
    let y : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo) ← call (Sum.inl Moulin.Engine.Move.look)
    if ∃ z ∈ y[c]?, Suits z.2.1.1 v.2 then (·, T) <$> (coordinatorMove (.pass c v)).via fun z => call (Sum.inl z)
    else pure (none, T)
  | .move y, T => (·, T) <$> (coordinatorMove y).via fun z => call (Sum.inl z)
  | .start j t _, T => (·, T) <$> call (R := Two Moulin.Engine.Move.Reply (Cell2 G)) (Sum.inl (Moulin.Engine.Move.start j t))
  | .ask p, T => (·, T) <$> (T.1 p).elim (call (R := Two Moulin.Engine.Move.Reply (Cell2 G)) (Sum.inr (Sum.inl p))) pure
  | .fix e _ v, T => if e = .four then (fun _ => ((), T)) <$>
      call (R := Two Moulin.Engine.Move.Reply (Cell2 G)) (Sum.inl (Moulin.Engine.Move.base (F := coordinator (Named F D)) (Sum.inr (some v.2)))) else pure ((), T)
  | .last .., T => pure ((), T)
  | .block s, T => (·, T) <$> (T.2.1 s).elim (call (R := Two Moulin.Engine.Move.Reply (Cell2 G)) (Sum.inr (Sum.inr s))) pure
  | .ring s, T => pure (((k.1.ring s.slot).1, s.slot), T)
  | .lead m, T => do
    let v : Option (Moulin.Engine.Val G) ← call (R := Two Moulin.Engine.Move.Reply (Cell2 G)) (Sum.inl (Moulin.Engine.Move.coin m.e m.d))
    let z ← sample (unif (Moulin.Engine.Val G))
    let W ← if m.Keys then sample (k.write m T.2) else pure T.2
    pure (m.y, v.elim T.1 fun v => Function.update T.1 (name m.d.near, m.e, k.total m) (some (m.e.mix v z)), W)
theorem plain_host (x t) : (plain (F := F) (α := α) D name gate nb).host x t = (fun r => (r.1.1, t.1, r.1.2, r.2)) <$>
    (layer (X := Store D G) D name gate nb pledges x t.2.1).serve (plainT name t.1) t.2.2 :=
  congrArg (fun h => _ <$> Prog.serve h _ _) (funext fun y => funext fun _ => by
    rcases y with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)

abbrev low (ι X : Type) (o : F.Q → Bool) : Moulin.Engine.Move (lower F ι X) → Bool := Moulin.Engine.Move.isOra (F := lower F ι X) (o ·.1)
theorem layer_costs {g : Bool} {c : Tell F ι X → Bool} {μ} (ha : ∀ p, c (.ask p) = a) (hl : c (.move .look) = l)
    (hb : ∀ y : Moulin.Engine.Move (lower F ι X), low ι X o y = false → y ≠ .look → c (.move y) = b) (hs : ∀ j t s, c (.start j t s) = b)
    (hz : ∀ d l, c (.last d l) = z)
    (hf : ∀ e d v, c (.fix e d v) = false) (hr : ∀ s, c (.ring s) = g) (hm : ∀ m, c (.lead m) = false)
    {x : Moulin.Engine.Act (upper F)} (hx : ¬ marks o x) (u : Book G ι) :
    Calls c (layer D name gate nb μ x u) (max a.toNat (2 * g.toNat) + 2 * l.toNat + b.toNat + z.toNat) := by
  have look : Calls c look l.toNat := calls_call _ hl
  have other (y : Moulin.Engine.Move (lower F ι X)) (hy : low ι X o y = false) {γ : Type} (g : y.Reply → γ) {n} (l : b.toNat ≤ n)
      (h : y ≠ .look := by nofun) :
      Calls c (g <$> (call (Tell.move y) : Telling F ι X y.Reply)) n := Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ (calls_call _ (hb y hy h))) l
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
        exacts [calls_call _ (hz ..), trivial]
      split
      · split
        · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (calls_call _ (hm _)) fun y => Moulin.Engine.Toss.calls_map _ (fin ..)) (Nat.zero_add _).le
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
    refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind look fun s => Moulin.Engine.Toss.calls_bind (m := g.toNat + (g.toNat + 0)) (calls_call _ (hs ..)) fun y => ?_)
      (by omega)
    cases y
    · trivial
    exact Moulin.Engine.Toss.calls_bind (calls_call _ (hr _)) fun _ => Moulin.Engine.Toss.calls_bind (m := 0) (calls_call _ (hr _))
      fun _ _ _ => trivial
  · exact other (.audit n) rfl _ (by omega)
  · trivial
  · refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (m := b.toNat) look fun s => ?_) (by omega)
    split
    · split
      · exact Moulin.Engine.Toss.calls_bind (m := 0) (calls_call (Tell.move (.pass ..)) (hb _ rfl nofun)) fun _ => trivial
      · trivial
    · trivial
  · have go (u : Book G ι) : Calls c (call (Tell.move (.reply n r q f)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> CrsLayer.opens n u) (b.toNat + (l.toNat + z.toNat)) :=
      Moulin.Engine.Toss.calls_bind (calls_call (Tell.move (.reply n r q f)) (hb _ rfl nofun)) fun _ => Moulin.Engine.Toss.calls_map _ (opens n u)
    refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (m := a.toNat + l.toNat + b.toNat + z.toNat) look fun s => ?_) (by omega)
    repeat' split
    all_goals first
      | exact other (.audit n) rfl _ (by omega)
      | exact Moulin.Engine.Toss.calls_mono (go _) (by omega)
      | exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (calls_call _ (ha _)) fun _ => Moulin.Engine.Toss.calls_bind (m := b.toNat + (l.toNat + z.toNat))
          (calls_call _ (hf ..)) fun _ => go _)
          (by simp; omega)
  · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ look) (by omega)
  · exact absurd rfl hx
end MoulinUnaided.Whole.CrsLayer.Rows
