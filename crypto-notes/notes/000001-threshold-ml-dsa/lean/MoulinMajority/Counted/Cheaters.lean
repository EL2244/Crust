import MoulinMajority.Counted.Library
import MoulinMajority.Model.Bytes.Combined
/-! # Majority Moulin: the replies of cheaters, and the searches that the library lends

The cheaters give their messages as a list, and pick the search of each selection by a number, from a family of
searches. The reductions call a search as a subroutine, at ψ steps for each bit of the parties and pairs that it reads
and one step for each bit of its number. ψ is one price for the whole family, read at its true value on pairs of one
committee and sizes up to e, the parties of that committee above its threshold. An exact search costs about 1.47^e
steps, so the example price 2^24 fits e up to 42, and the bound 2^140 fails for ψ above 2^30.5 at g = 2^18. The text of the family
is not counted in the length of a reduction, so the claim says something only where it is short. A question to the
cheaters lists the coordinator's links newest first. -/
open Cost MoulinMajority.Approvals
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority Cost.Val
open Cost.Data (code)
open Common (Layer Nothing Sends)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.OnBytes (Play Question Aim)
open MoulinMajority.Approvals (Report)
open MoulinMajority.Counted (Caps lent)
variable {G : Setup}

/-- The reply of the cheaters to the coordinator, with the number of a search. -/
structure CorruptReply (G : Setup) where
  (said : List (Party G × Bytes)) (mute : Finset (Party G)) (key : KeyInfo) (committee name : Bytes) (attempts : ℕ)
  (request : Option (List ℕ × Bytes)) (signed : Bool) (search : ℕ)
variable (z : ℕ → Search G)
/-- The reply as a move of the game. A party that the list leaves out sends no bytes. -/
def CorruptReply.up (a : CorruptReply G) : ByteBlame.CorruptReply G :=
  ⟨fun j => (a.said.lookup j).getD [], a.mute, a.key, a.committee, a.name, a.attempts, a.request, a.signed, z a.search⟩
/-- The calls by blocks beside operators and cheaters. Witnesses alone use this form, with Reply, Adversary, rival and
Wide. -/
abbrev Call (G : Setup) := Counted.BlockCall G ⊕ OperatorCall G ⊕ CorruptReply G
abbrev Reply : Call G → Type := Two BlockCall.Reply (Two (fun _ => Option Unit) fun _ => Option (Question G))
def Call.read : (x : Call G) → Prog (Play G) Play.Reply (Reply x)
  | .inl x => x.read.via fun y => call (R := Play.Reply) (.inl (.inr y)) | .inr (.inl w) => call (R := Play.Reply) (.inl (.inl w))
  | .inr (.inr a) => call (R := Play.Reply) (.inr (a.up z))
abbrev Adversary (G : Setup) := (Party G → Bytes) → Prog (Call G) Reply Aim
def rival (A : Adversary G) : OnBytes.CombinedAdversary G := fun pk => (A pk).via (Call.read z)

instance : Data (Finset (Party G)) := ⟨fun s => code (s.sort (· ≤ ·))⟩
instance : Data KeyInfo := ⟨fun x => code (x.runNo, x.keyNo, x.committee, x.rho, x.t)⟩
instance : Data Report := ⟨fun r => code (r.committee, r.name, r.rho, r.t, r.origin)⟩
instance : Data (OperatorCall G) := ⟨fun
  | .key h y => code (0, h, y) | .approve h f m => code (1, h, f, m) | .vouch h r => code (2, h, r) | .withdraw h m => code (3, h, m)
  | .reshare h b f old new n => code (4, h, b, f, old, new, n) | .restart h => code (5, h)⟩
instance : Data (CorruptReply G) := ⟨fun a => code (a.said, a.mute, a.key, a.committee, a.name, a.attempts, a.request, a.signed, a.search)⟩
instance : Data (Question G) := ⟨fun q => code (q.1.1.reverse, q.1.2, q.2.common, q.2.own, q.2.said)⟩

/-- ψ is the price of a search, for each bit of its input. -/
structure Prices extends Counted.Prices where ψ : ℕ
/-- Sets of at most two parties of one committee, as the coordinator's pairs are. -/
def Near (l : List (Finset (Party G))) : Prop := ∃ ρ, ∀ e ∈ l, #e ≤ 2 ∧ e ⊆ G.members ρ
/-- Such sets, and a size of at most the parties of that committee above its threshold. -/
def Spare (l : List (Finset (Party G))) (n : ℤ) : Prop := ∃ ρ, (∀ e ∈ l, #e ≤ 2 ∧ e ⊆ G.members ρ) ∧ n ≤ #(G.members ρ) - G.threshold ρ
/-- The library with the two parts of each search, which answer on pairs of one committee alone, the first within the
spare size. -/
def searching (E : Library) (ψ : ℕ) : Library := { E with
  box := fun | 14 => lent fun x : ℕ × _ × ℤ => if Spare x.2.1 x.2.2 then (z x.1).cover x.2.1 x.2.2 else none
             | 15 => lent fun x : ℕ × _ × _ => if Near x.2.2 then (z x.1).pairs x.2.1 x.2.2 else [] | j => E.box j
  fee := fun | 14, v | 15, v => ψ * v.snd.size + v.fst.size | j, v => E.fee j v }
variable (x : Caps) (y : Prices)
def Wide : Call G → Prop | .inr (.inr a) => 2 ^ 256 ≤ a.key.runNo + a.key.keyNo + a.key.committee | _ => False
section
variable (c : ℕ → ℕ)
/-- The own steps of Library, and for each message a price for each party and for searches. -/
def ownSteps (G : Setup) : ℕ := Counted.ownSteps x y.toPrices c G + (x.M + 1) * (c 43 * G.n + (c 44 + c 45 * x.B) * y.ψ)
end

/-- kem serves each level, and mlwe and sis serve each key number. -/
structure Family where (kem mlwe sis : ℕ → Reduction)
end MoulinMajority.Counted.Cheaters
