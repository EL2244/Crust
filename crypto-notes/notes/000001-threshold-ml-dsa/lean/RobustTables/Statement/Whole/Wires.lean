import RobustTables.Statement.Chain.Translator
import RobustTables.Statement.Both.Game

/-! # Robust Frazil with accounts over real batches: descriptions and wires

In step 4 of an account a holder computes its points from its seeds and from *descriptions*. Here the description of a batch is its name, its request and the strings that the
coordinator has returned. Each holder, a preparer or not, evaluates the outputs of the program on its streams and on these replies, true or not. The description of `û` holds
the reply `e_u`. A *seeded* wire is any rule on the stream of sources and masks under the name of a listed batch, in any slot, so it covers these sources, pieces in other slots and
pieces at other offsets, in the four rings of `Sworn/Wires`. All other wires are those of `Sworn/Wires` and `Both/Wires`, and so are the statements of honest provers. A point reads only streams of sets without its holder. -/
noncomputable section
namespace RobustTables.Whole
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Claim Checks Accounting holding)
open Firm Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} (J : Y.firm.Joint) [Fintype F.R.Slot] [Fintype F.R.R₁]

/-- The description of a batch. -/
structure Told (F : Frame p) where (rid : F.Dg) (order : Request F) (replies : List F.Str)
/-- What a summary reads: batches, attempts with their replies `e_u`, disputes, and batches whose runs for `u` it reads. -/
structure Sources (Y : Yard F) where
  (batches : List (Told F)) (attempts : List (Name × (Fin 256 → Short))) (disputes : List Y.firm.Dispute) (runs : List Name)
/-- A rule on the streams under the name of the listed batch `n`, in a slot. The slot may be the point of a holder `j`, which reads the value at `j`. -/
structure Seeded (c : Ring) where (n : ℕ) (slot : J.Y.carrier c) (rule : Sets p.Party p.f → F.Sources × F.Values → J.Y.carrier c)
@[reducible] def WireOf (c : Ring) : Type := J.WireOf c ⊕ Seeded J c
/-- What the points read: the values of `Both` beside items, the streams under each listed batch, and the pieces of the masks `r`. -/
structure World (C : Finset p.Party) where
  (rest : J.World C) (streams : ℕ → F.Streams) (pieces : Name → Sets p.Party p.f → Fin 256 → Short)
variable {J} (X : Rules F C C')
/-- The replies at the places of the program, from the strings. -/
def Told.values (d : Told F) : (F.setting C C').Replies := let P := d.order.program (X.layout d.order)
  fun x => let r := P.when (.prog x); (((d.replies[r - 1]?).bind (X.read P r)).map fun m => P.keep r m (.prog x)).getD 0
/-- The outputs at holder `l`, from the streams `t`. -/
def Told.result (d : Told F) (t : F.Streams) (l : p.Party) : (F.setting C C').Result :=
  let P := d.order.program (X.layout d.order); let e := d.values X; let h : (F.setting C C').Hand := ⟨t, fun _ _ => none, 0, 0⟩
  ⟨d.rid, e, fun s o => (P.out s o).map fun u => ⟨none, P.wire u.wire (some l) h e, if l ∈ u.knows then some (P.wire u.wire none (P.mine l h) e) else none⟩⟩
/-- The points of holder `l` for the items of the listed batches, with `û` for the listed attempts. -/
def holdings (src : Sources Y) (W : World J C) (l : p.Party) : Mine F :=
  let m := src.batches.zipIdx.foldl (fun (m : Mine F) d => learn Y m d.1.rid d.1.order.crew (d.1.result X (W.streams d.2) l)) fun _ => {}
  src.attempts.foldl (fun m y => update m (some (.attempt y.1)) { m (some (.attempt y.1)) with second := fun c _ => lifted (W.pieces y.1) y.2 c l }) m
/-- The wires whose points come from a batch or from `e_u`. The others are the key, noise keys, term keys, pair keys and masks of sketches. -/
def OfItem : (c : Ring) → Y.firm.WireOf c → Prop
  | .key, .owner .. | .key, .pair _ | .key, .mask .. | .wide, .gram _ | .wide, .mask .. | .lane, .key .. => False
  | _, _ => True
/-- The points of holder `l` on all wires. On a wire of an item, `Sworn/Wires` is read with `{l}` for `C⁺` and the points of `l` as named points, so no value is read. -/
def hand (src : Sources Y) (W : World J C) (l : p.Party) : (c : Ring) → WireOf J c → J.Y.carrier c :=
  let old (c : Ring) (y : Y.firm.WireOf c) : J.Y.carrier c := if OfItem c y then
    Firm.World.hand {l} J.Y.away J.Y.toWords { named := holdings X src W l, points := 0, side := {} } l c y else Joint.hand C' W.rest l c (J.old c y)
  fun
  | c, .inr y => (J.Y.points c).point y.slot (fun U => y.rule U (W.streams y.n U)) l
  | .key, .inl y => old .key y | .wide, .inl y => old .wide y | .lane, .inl y => old .lane y | .word, .inl (.inl y) => old .word y
  | .word, .inl (.inr (.cover a c)) => J.ι (J.R.emb (Chain.coverAt J.R W.pieces a c l))
  | .word, .inl (.inr y) => Joint.hand C' W.rest l .word (.inr y)
variable (J) in
/-- The setting of `RobustTools.Accounts` on these wires. -/
@[reducible] def accountingOn (C : Finset p.Party) (hid : Finset (Sets p.Party p.f)) : Accounting p.Party p.f :=
  { J.Y.accountingOn C hid with η c := WireOf J c → J.Y.carrier c, forms _ := Submodule.span _ (insert 1 (Set.range fun y u => u y)) }
variable (J) in
abbrev accounting (C : Finset p.Party) := accountingOn J C (holding p.f C)
abbrev Statement (J : Y.firm.Joint) := (c : Ring) → Claim (WireOf J c → J.Y.carrier c) (J.Y.carrier c)
/-- A statement of `Both/Wires`, on the larger hand. -/
def wider (S : J.Statement) : Statement J := fun c =>
  let f (u : WireOf J c → J.Y.carrier c) := u ∘ Sum.inl
  let g (v : (WireOf J c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) := (f v.1, v.2)
  ⟨(S c).inner.map fun q => ⟨q.prods.map fun y => (y.1 ∘ f, y.2 ∘ f), q.rest ∘ f⟩, (S c).small,
    (S c).rows.map fun q => ⟨q.prods.map fun y => (y.1 ∘ g, y.2 ∘ g), q.rest ∘ g⟩, (S c).blocks⟩

end RobustTables.Whole
