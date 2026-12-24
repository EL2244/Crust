import Common.Hops.Statement.Layers
import Moulin.Proof.Gauss.Key.Plan
import Moulin.Proof.Gauss.Key.Up
noncomputable section
namespace Shared.Gauss.Keygen
open Classical Finset Function Common
variable {G : Setting} {T : Signer G} {α : Type}
abbrev End (T : Signer G) := Prog (Dealt.Call T ⊕ (Ora T ⊕ Cell G)) (Two Dealt.Call.Reply (Below T))
def side (p : Low T α) : End T α := p.via fun z => call (Sum.inr z)
def down (x : Dealt.Call T) : End T x.Reply := call (Sum.inl x)
variable (C' : Part G) (ld : Seat G)
def imageAt (l : Listing G) (pad : Seat G → List Wide) (C : Part G) : Option (Vec 6 Fq) := do
  let j ← lead C; let k := (led j).idxOf C; Wide.read (Wide.xor (← (← l j).2[k]?) (← (pad j)[k]?))
def padsOf (V : Dig) (l : Listing G) : Low T (Seat G → List Wide) :=
  each G.n fun j => (l j).elim (pure []) fun d => List.ofFn <$> cell (.pad V j d.1)
structure Data (G : Setting) where
  (rho₀ : Key) (sid₀ : Dig) (A₀ : Mat) (pid : Option Dig) (toss : Option (Key × Dig × (Seat G → Key) × (Seat G → Dig)))
  (shown : List (ℕ × Key)) (image : Option (Dig × List (Vec 6 Fq) × Dig × List Wide)) (si : Option Seed)
def Box'.data (s : Box' T) : Data G := ⟨s.rho₀, s.sid₀, s.A₀, s.pid, s.toss, s.shown, s.image, s.si⟩
def Data.box (T : Signer G) (d : Data G) : Box' T := ⟨d.rho₀, d.sid₀, d.A₀, d.pid, [], fun _ => none, [], none, [], none,
  fun _ => none, d.toss, none, fun _ _ => none, [], [], d.shown, none, d.image, d.si, none, none, fun _ => none, [], [], [], none,
  fun _ => T.empty, [], false, false⟩
def answerOf (d : Data G) : (z : Ora T) → End T z.Ans
  | .s x => down (.s x) | .f y => down (.f y) | z => side (ask C' ld 13 (d.box T) z)
abbrev Last (T : Signer G) := Box' T × (Seat G → G.W.L.VK)
def finish : (x : Op T) → Last T → End T (x.Reply × Last T)
  | .pub z, s => (·, s) <$> answerOf C' ld s.1.data z
  | .vs a, s => pure (some (s.2 a), s)
  | .tries, s => (fun r => (some r, { s.1 with piece := some (r.map (·, 0)) }, s.2)) <$> down .tries
  | .showSi l, s => match s.1.image with
    | some (V, ims, r) => do
      let x ← side (cell .si); let pad ← side (padsOf V l)
      let t ← down (.deal fun C => if lead C = some ld then ims.getD ((led ld).idxOf C) 0 else (imageAt l pad C).getD 0)
      pure (some x, { s.1 with si := x, listed := l, image := some (V, ims.set ((led ld).idxOf C') (t.getD 0), r) }, s.2)
    | none => pure (none, s)
  | .load i E k, s => (fun r => (some r, s)) <$> down (.load i E k)
  | .name gid vs, s => (fun r => (some r, s)) <$> down (.name gid vs)
  | .request i l free x, s => (fun r => (some r, s)) <$> down (.request i l free x)
  | x, s => (fun r => (r.1, r.2, s.2)) <$> side (answer C' ld 13 x s.1)
def bottom {G : Setting} (T : Signer G) (C' : Part G) (ld : Seat G) : Bottom T where
  σ := Last T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first i := (fun sid => ((), (⟨i.1, sid, i.2.1, none, none, [], none, none⟩ : Data G).box T, i.2.2)) <$> sample (unif Dig)
  host := finish C' ld
  last o _ := pure (o.getD ([], [], [], []))
abbrev toDealt (T : Signer G) (C' : Part G) (ld : Seat G) (r : ℕ) := (upper C' ld T r).comp (bottom T C' ld)
end Shared.Gauss.Keygen
