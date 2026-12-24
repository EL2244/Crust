import Seed.Statement.LazySession
import Seed.Statement.Epoch
/-! # The epoch's reduction is local

The reduction of Seed.Statement.Epoch keeps the states of session and phase. At its start it reads the offset, the coin
that it answers with if the game has no key, and a sign and a fresh value for each shared value. Then a round of the
session or the phase reads 3 roundReads cells at most, and any other call four. The bound counts all points of F and is
not tight: at 1,960 rows a round reads fewer than 2^33 cells, and 2^64 calls fewer than 2^76 if at most 2^43 of them,
refused ones too, ask for a round. At the specification's types the largest cells are streams. The frame's fixed seeds,
secrets and coins are no cells and are read free, so the reduction is a machine only if these tables are. Steps of
computation are not counted. The reduction passes on the adversary's verdicts and hashes one for one. Adversaries are
classical. -/
noncomputable section
namespace Seed
open Classical Common Cells Keys
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Phase.Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} [Fintype Pr] [Fintype R] [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G']
  [Fintype I] [Fintype C] [Fintype Lb]
/-- One cell for each input of a hash, each draw of a process under the name of a run, and each value that stands in
for a seed or a tail. -/
def sessionCells {F : Type} [Field F] [Fintype F] {p : Setup F S U V P} (w : Session.Frame p Pr A K G Col k) (Y : Type)
    [Fintype Y] [Nonempty Y] : Cells (w.Draws Y) :=
  .of ⟨fun z => (z.part, z.blind, z.key, z.pad, z.stream, z.weigh, z.seed, z.freshSeed, z.freshTail),
      fun (a, b, c, d, e, f, g, h, i) => ⟨a, b, c, d, e, f, g, h, i⟩, fun _ => rfl, fun _ => rfl⟩ <|
    (table w.τ.Run (table F (one p.Coin))).prod <| (table w.τ.Run (table F (one (Fin k → F)))).prod <|
    (table w.τ.Run (table V (table F (table F (table K (one K)))))).prod <|
    (table w.τ.Run (pi fun v => table F (table F (table K (one (p.Pair v)))))).prod <|
    (table w.τ.Run (table F (table F (table K (one (Session.Point p w.τ)))))).prod <|
    (table w.τ.Run (table F (table (F → w.τ.PartD) (one G)))).prod <|
    (table w.τ.Run (table U (table p.Head (one Y)))).prod <|
    (table w.τ.Run (table U (one Y))).prod (table w.τ.Run (pi fun v => one (p.Tail v)))
/-- One cell for each input of the four hashes that are drawn, each sign and each fresh value. -/
def phaseCells (w : Phase.KeyCore A' K' G' Col' I Root R k' f) : Cells w.Draws :=
  .of ⟨fun z => (z.values, z.blind, z.stream, z.weigh, z.flip, z.fresh), fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩,
      fun _ => rfl, fun _ => rfl⟩ <|
    (table w.τ.Run (table Zp (table A'.Bs (one (I → Zp))))).prod <|
    (table w.τ.Run (table Zp (table A'.Bs (one (Fin k' → Zp))))).prod <|
    (table w.τ.Run (table Bool (table Zp (table Zp (table K' (one (Phase.Point Zp w.τ))))))).prod <|
    (table w.τ.Run (table Bool (table Zp (table (Zp → w.τ.PartD) (one G'))))).prod <|
    (table (Phase.KeyV R) (one Bool)).prod (table (Phase.KeyV R) (one Zp))

variable (Y Lb) in
def EpochLazy (w : Epoch.Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) : Prop :=
  Local ((sessionCells w.seed Y).prod <| (phaseCells w.keys).prod <| (one (Fin 205 → Zp)).prod (one Bool))
    (whole (w.seed.Draws Y × w.keys.Draws × (Fin 205 → Zp) × Bool))
    (cost (w.on (· matches .round ..) (· matches .round ..) fun _ => false) (3 * Session.Real.roundReads V Zp) 4)
    (2 * Fintype.card (Phase.KeyV R) + 3) (Epoch.Frame.toKey (w := w) (Y := Y) (Lb := Lb)) ∧
  ∀ (o : Timelock.Call Lb C → Bool) (𝒜 : w.Adversary Y Lb) n, o .start = false →
    𝒜.Calls (w.on (fun _ => false) (fun _ => false) o) n → (Epoch.Frame.toKey 𝒜).Calls o n
end Seed
