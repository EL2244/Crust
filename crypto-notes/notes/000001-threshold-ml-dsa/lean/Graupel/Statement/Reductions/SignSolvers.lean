import Graupel.Statement.Reductions.IdealSigner
/-! # Graupel's reductions: from the table to fresh blocks

The file gives two layers below the calls of the ideal signer. `toCore` shows its caller a uniform table, so that the
public data below it are (ρ, A, t) alone. `toInner` answers the oracles that give blocks, so that the code below it
draws fresh blocks. The file also gives the code `planted` and `marking`, which the solvers on the table and on the
generator run. A caller is the adversary with the layers above, and each layer runs it once. To write a value means to
fix an oracle's answer at a point, ahead of the oracle. -/
noncomputable section
namespace Graupel.Proof.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Layer Nothing)
variable {Q β γ ρ σ : Type} {R : Q → Type} (C : Caps) (E : Engine)

/-- Values written into the oracles that expand seeds: `A` at `rho`, and the halves `main` under sk and `sub` under ok at
the table's `seed`. -/
structure Plant where (rho seed : Key) (A : Mat) (main : E.main.R) (sub : E.sub.R)
/-- The written value at its point, and `other` at all other points. -/
def Plant.read {E : Engine} (P : Plant E) (other : (z : Fixed) → Prog Q R (z.Ans E)) : (z : Fixed) → Prog Q R (z.Ans E)
  | .a rho => if rho = P.rho then pure P.A else other (.a rho)
  | .main seed => if seed = P.seed then pure P.main else other (.main seed)
  | .sub seed => if seed = P.seed then pure P.sub else other (.sub seed)
/-- Rows (a, c0) for the secret `x` and the payload `m`, or uniform rows. Used in the proof alone. -/
def _root_.Graupel.Rows.drawn (T : Rows) (real : Bool) (x : T.Sec) (m : T.R) : PMF (T.R × T.R) :=
  if real then (unif T.R).bind fun a => (T.body a x m).map (a, ·) else unif _
/-- The generator's seed, with the rows (a, c0) under sk and the rows (a, c0) under ok. -/
abbrev Rowed := GeneratorSeed × (E.main.R × E.main.R) × E.sub.R × E.sub.R
/-- The real steps on a holder and a generator's seed. All oracles are private ones, and the written values answer first
for A and for the halves of the rows. -/
def planted (k : Plant E × Holder × GeneratorSeed) : Code (Two R (Top.Ans E)) (Top.Ans E) E.Block Batch Dig Unit :=
  real C E (fun z => call (Sum.inr (Sum.inl (Sum.inl z))))
    (fun _ => fun | .inl z => call (Sum.inr (Sum.inl z)) | .inr z => k.1.read (fun z => call (Sum.inr (Sum.inr z))) z)
    (batch C E (fun z => call (Sum.inr (Sum.inl (Sum.inr z)))) k.2.2) k.2.1
/-- The public data (ρ, A, t), once the table is gone. -/
abbrev Given := Key × Mat × Vec 6 Fq
/-- The replies once the table is gone: the oracles are those of `Mid`, and a request for blocks gets the drawn piece of
the coin. -/
abbrev MidReply : Call Mid Batch → Type := Call.Reply Mid.Ans Dig
/-- The replies on fresh blocks: the oracles are those of `Inner`, and a request for blocks is granted or refused. -/
abbrev InReply : Call Inner (Fin 8) → Type := Call.Reply Inner.Ans Unit
/-- **The table becomes uniform.** The caller expects ρ, t (the code's `T`), the table's seed and the halves c0 of the
rows under sk and under ok, and it reads A and the halves a from the oracles `Fixed`. The layer gets (ρ, A, t) from
below. It draws the table's seed and all rows (a, c0) uniformly, once, and shows the caller ρ, t, that seed and the
halves c0. It answers the oracles `Fixed` itself: A at ρ is the A that it was given, the halves a at the seed are its
own draws, and any other point comes from its own uniform oracle. Every other call goes below unchanged, and the
output passes through. An oracle call costs at most one call, and each other step sends at most one message below. The
bound pays for this change with the advantages of `toOpening` and `toCircular`, a factor (1 + 2 ^ -126) ^ 2, and the
small distance of the generator's seed from uniform. -/
def _root_.Graupel.Reductions.toCore : Layer (Public E) (Reply E) Output Given MidReply Output where
  σ := Plant E
  Z := Fixed
  V := Fixed.Ans E
  ν := Fixed.dist E
  first i := (fun x : Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R =>
    (⟨i.1, i.2.2, x.1, x.2.1.2, x.2.2.2⟩, ⟨i.1, x.1, i.2.1, x.2.1.1, x.2.2.1⟩)) <$> sample (unif _)
  host
    | .ora (.inl z), P => .ask (.inl (.ora z)) fun v => .ret (v, P)
    | .ora (.inr z), P => (·, P) <$> P.read (fun z => call (Sum.inr z)) z
    | .more x, P => .ask (.inl (.more x)) fun v => .ret (v, P)
    | .use u, P => .ask (.inl (.use u)) fun v => .ret (v, P)
  last o _ := pure o

/-- Values written into the oracles `Label`. -/
abbrev Marks := Tab Label.Ans
/-- The written value if there is one, and `other` otherwise. -/
def Marks.read (T : Marks) (other : (z : Label) → Prog Q R z.Ans) (z : Label) : Prog Q R z.Ans := (T z).elim (other z) pure
/-- Draws the piece u and the coin, and for each of the `nb + 1` blocks a uniform identifier, with streams and a block
from `make`. It writes the coin at `pre ++ u ++ post`, each identifier at the coin and the block's number, and the
streams at the identifier. -/
def rewrite (make : Prog Q R (Streams × β)) (x : Batch) (T : Marks) : Prog Q R (Dig × List β × Marks) := do
  let (u, tau) ← sample (unif (Dig × Dig)); let r ← each (x.nb + 1) fun _ => sample (unif Seed) >>= fun n => (n, ·) <$> make
  pure (u, List.ofFn fun b => (r b).2.2, (List.finRange _).foldl (fun T b =>
    update (update T (.name tau (b.castLE x.nb.2)) (some (r b).1)) (.gen (r b).1) (some (r b).2.1))
    (update T (.tau (x.pre ++ List.ofFn u ++ x.post)) (some tau)))
/-- The real steps on a holder, with private oracles. Within the cap, a batch takes its streams and blocks from `make` and
writes the values by `rewrite`. Written values answer first for the oracles `Label`. -/
def marking (make : GeneratorSeed → Prog Q R (Streams × E.Block)) (k : Holder × GeneratorSeed) :
    Code (Two R Mid.Ans) Mid.Ans E.Block Batch Dig Marks :=
  real C E (fun z => call (Sum.inr (Sum.inl z)))
    (fun T => fun | .inl z => call (Sum.inr (Sum.inl z)) | .inr z => T.read (fun z => call (Sum.inr (Sum.inr z))) z)
    (fun x n T => if n + x.nb < C.blocks then some <$> rewrite ((make k.2).via fun y => call (Sum.inl y)) x T else pure none) k.1
/-- The public data (ρ, A, t) of a holder. -/
def Holder.given (k : Holder) : Given := (k.pk.rho, k.pk.A, k.T)
/-- **Blocks become fresh.** The caller expects the oracles `Label`, which give a batch's coin, an identifier for each
block and the generator's streams, and its request for blocks names the bytes around the piece of the coin that the
signer draws. Below, a request names only a number of blocks, which the code there draws and keeps. The layer sends
each request below as that number. If it is granted, the layer draws the piece u, the coin, the identifiers and the
streams uniformly, writes them at their points (`rewrite`), and replies with u. So the blocks below do not depend on
the streams. A call of `Label` reads the written values first, and otherwise the layer's own uniform oracle. Every
other call goes below unchanged, and the output passes through. An oracle call costs at most one call, and each other
step sends at most one message below. The layer keeps the streams of each block, about 2 ^ 20.6 residues. The bound
pays for this change with the advantage of `toBlocks` and with a term in the number of oracle calls. -/
def _root_.Graupel.Reductions.toInner : Layer Given MidReply Output Given InReply Output where
  σ := Marks
  Z := Label
  V := Label.Ans
  ν := Label.dist
  first i := pure (i, fun _ => none)
  host
    | .ora (.inl z), T => .ask (.inl (.ora z)) fun v => .ret (v, T)
    | .ora (.inr z), T => (·, T) <$> T.read (fun z => call (Sum.inr z)) z
    | .more x, T => .ask (.inl (.more x.nb)) fun
      | some _ => (fun r => (some r.1, r.2.2)) <$> rewrite ((·, ()) <$> sample (unif Streams)) x T
      | none => .ret (none, T)
    | .use u, T => .ask (.inl (.use u)) fun v => .ret (v, T)
  last o _ := pure o
end Graupel.Proof.Sign
