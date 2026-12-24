import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Layout.Join
import MoulinUnaided.Whole.Coins.Marking
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace Moulin.Proof.Mark
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Move World answer real)
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β ι σ Z Q : Type} {V : Z → Type} {R : Q → Type}

def under (c : Option ι) (p : PMF β) : Keyed ι Unit V β :=
  c.elim (sample p) fun c => .ask (.inl (c, (), p.map (code p))) fun n : ℕ => .ret (MoulinUnaided.Whole.Draws.value p n)
def plain (p : Prog Z V β) : Keyed ι Unit V β := p.via fun z => call (Sum.inr z)
def apart : (n : ℕ) → (Fin n → Option ι) → PMF β → Keyed ι Unit V (Fin n → β)
  | 0, _, p => sample (each 0 fun _ => p)
  | n + 1, c, p => do let a ← under (c 0) p; let b ← apart n (fun i => c i.succ) p; pure (Fin.cons a b)
def coined (c : Option ι) (h : (x : Q) → σ → Keyed ι Unit V (R x × σ)) : Coin.Prog Q R β → σ → Keyed ι Unit V (β × σ)
  | .ret a, s => pure (a, s)
  | .coin n k, s => under c (unif (Fin (n + 1))) >>= fun i => coined c h (k i) s
  | .ask x k, s => h x s >>= fun r => coined c h (k r.1) r.2

def enter (c : Party G → Option ι) (rid : Dig) (e : Entered G) (s : State G) : Keyed ι Unit Ora.Ans (Firsts G × State G) :=
  match e.t.kind with
  | .batch P home no K => if Takes e.t s then do
      let key := recOf no; let row := (G.cls home).row
      let A ← plain (call (Ora.a key.rho)); let (π, π') ← sample (unif _)
      let dth ← apart G.n c (Function.uncurry <$> each 8 fun _ => each 4 fun _ => dither row)
      pure (s.addBatch P key A π π' (batchOf (K / 4) e) fun j i y => y.third row A (dth j i))
    else pure (none, s)
  | _ => plain (MoulinUnaided.Join.enter rid e s)

def outside (c : Set ι) : Draw ι Unit ⊕ Z → Bool | .inl d => decide (d.1 ∉ c) | .inr _ => false
def Dithers : Prop := ∀ (G : Setup) (ι : Type) (c : Party G → Option ι) rid (e : Entered G) s, (e.t.kind matches .batch ..) →
  Takes e.t s → (∃ j, (c j).isSome) → ¬ Law.Calls (outside ∅) (enter c rid e s) 0
end Moulin.Proof.Mark
