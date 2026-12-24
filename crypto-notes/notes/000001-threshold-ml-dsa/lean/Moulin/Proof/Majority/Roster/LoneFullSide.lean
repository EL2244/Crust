import Moulin.Proof.Majority.Link.FullSide
import MoulinUnaided.Whole.Commit.Store
open Common.Coin MoulinUnaided.Whole.KeyStore
noncomputable section
namespace Moulin.Engine.Maj.Full.Strung.Lone
open Classical Finset Moulin.Engine.Maj.Dig
open MoulinUnaided.Whole.SeedLayer (upper Taking marks)
open MoulinUnaided.Whole.KeyStore (Store)
variable {G : Setup} {F : Face G} {It Pad Share Long σ α : Type}

variable (D : Finset (Fin 256)) (V : Taking F α) (S : Side F It Pad Share Long V.σ) (ρ : Rules G)
abbrev Out := ((Body G × (Party G → Engine.Dealt)) × List ℕ) ⊕ F.T ⊕ S.Shown
abbrev Below (F : Face G) := Prog (Act (upper F)) Com.Reply
def move (x : Move (upper F)) : Below F (x.Reply × List ℕ) := call (Act.move x)
def flown (y : Seen G × List ℕ) : Option (Out V S) := y.1.map fun b => .inl (b, y.2)
def later (y : Later G It) : Below F (Option (Out V S)) :=
  (fun r => (r.1.bind (S.shown y)).map (.inr ∘ .inr)) <$> move (.base (.inl (S.step y)))
abbrev St := (Book G (MoulinUnaided.Whole.LatticeCommit.ComKeys G) × World G × V.σ × Option (Store D G) × Written) × Unit
abbrev world (z : St D V) : World G := z.1.2.1
abbrev post (z : St D V) : V.σ := z.1.2.2.1
abbrev put (z : St D V) (k : V.σ) : St D V := ((z.1.1, z.1.2.1, k, z.1.2.2.2), z.2)
abbrev stack : Stack G It Pad Share Long (St D V) (Com.Reply (F := upper F)) where
  Out := Out V S
  Other := Empty
  free := marks S.free
  act
    | .start j t => flown V S <$> move (.start j t)
    | .reply c r p => flown V S <$> move (.reply c r p)
    | .gate c l rid => (·.1.map (.inr ∘ .inl)) <$> move (.gate c l (S.rid rid))
    | .net r j x => later V S (.net r j x)
    | .relay r j L => later V S (.relay r j L)
    | .turn c x => later V S (.turn c x)
    | .other e => e.elim
  look := do
    let l ← move .look; let v ← move (.base (.inl S.look))
    let y := v.1.elim (fun _ _ => [], []) S.seen
    pure ⟨l.1, y.1, y.2⟩
  said | .inl y => y.2 | .inr (.inl _) => [] | .inr (.inr s) => S.said s
  last | .inl y => y.1.1.last | _ => 0
  padded | .inr (.inr s) => S.padded s | _ => false
  near := S.near
  wave := S.wave
  listed := S.listed
  len := S.len
  made := S.made
  ring := S.ring
  key := S.key
  sealed z d i j := (world D V z).seals ρ d i (some j)
  regate P π z := let y := S.regate P π (post D V z); (.inr (.inl y.1), put D V z y.2)
  pads z := S.pads (post D V z)
  repad g L j π z := let y := S.repad g L j π (post D V z); (.inr (.inr y.1), put D V z y.2)
  redeal c π o := let y := (world D V o.2).redeal ρ c π
    (match o.1, y.1 with | .inl m, some s => .inl (s, m.2) | m, _ => m, (o.2.1.1, y.2, o.2.1.2.2), o.2.2)
end Moulin.Engine.Maj.Full.Strung.Lone
