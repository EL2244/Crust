import Common.Hops.Game
import Graupel.Proof.Gauss.Game
noncomputable section
namespace Graupel.Proof.Hops
open Classical Function Common
abbrev Signed := Bytes × Bytes
abbrev Forger (L : Scheme) := L.VK → Prog (Signed × Key) (fun _ => Option L.Sig) (Option (Signed × L.Sig))
def euf (L : Scheme) (B : Forger L) : ℝ := odds do
  let k := L.gen (← sample (unif Key))
  let r ← (B k.1).serve (fun x l => let s := L.sign k.2 x.1.1 x.1.2 x.2; pure (s, if s.isSome then x.1 :: l else l)) []
  pure (decide (∃ y ∈ r.1, L.verify k.1 y.1.1 y.1.2 y.2 ∧ y.1 ∉ r.2))
def cca (K : Kem) (D : K.EK × K.CT × Key → Prog K.CT (fun _ => Option Key) Bool) : ℝ :=
  let game (real : Bool) := odds do
    let k := K.gen (← sample (unif Dig)); let c := K.enc k.1 (← sample (unif Key)); let u ← sample (unif Key)
    (D (k.1, c.1, if real then c.2 else u)).via fun y => pure (if y = c.1 then none else some (K.dec k.2 y))
  |game true - game false|
def Use.law : (u : Use) → PMF u.Ans
  | id .. | nonce _ | mask .. | sd _ | rnd _ | coins _ | piece _ | seeds _ | dither _ => unif _
def prf (F : Prf) (D : Prog Use Use.Ans Bool) : ℝ :=
  |odds (do let K ← sample (unif Key); D.via fun u => pure (F.use K u)) - (lazy Use.law D (fun _ => none) true).toReal|
def streams (F : Prf) (D : Prog Unit (fun _ => Strings) Bool) : ℝ :=
  |odds (D.via fun _ => (fun x : Key × Dig => F.use x.1 (.nonce x.2)) <$> sample (unif _)) - odds (D.via fun _ => sample (unif _))|
end Graupel.Proof.Hops
