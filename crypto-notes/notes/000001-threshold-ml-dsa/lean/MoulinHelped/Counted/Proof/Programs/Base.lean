import Cost.Proof.BoxDraw
import Quantum.Proof.BaseServe
import Moulin.Counted.IntPad
import Moulin.Counted.ShapeRecMore
import Moulin.Counted.ShapeStore
import MoulinHelped.Counted.Codes
open Common Cost Moulin Moulin.Proof MoulinMajority MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {α β : Type}

class Lends (E : Library) (G : outParam Setup) (k : outParam (Kit G)) (β π : outParam ℕ) : Prop extends Dice E, Flips E where
  ok : k.Ok
  large : 2 ^ 20 ≤ β ∧ β ≤ π ∧ β < 2 ^ 257
  caps : G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + k.m < 2 ^ 256
  mat : ∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 2 ^ 18
  seat : ∀ j : Party G, Ev E (code j) (G.committee j, G.point j, j ∈ G.corrupt, k.host j) (sized 1024) (.box 7) π
  roster : ∀ ρ : ℕ, (code ρ).size ≤ β → Ev E (code ρ) (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·)) (sized (2 ^ 16)) (.box 8) π
  bears : ∀ ρ : ℕ, (code ρ).size ≤ β → Ev E (code ρ) (G.f ρ % 256) (sized 9) (.box 6) π
  small : ∀ j : Party G, G.committee j < 2 ^ 256
  gen : ∀ x : Dig, Ev E (code x) (k.K.gen x) (sized (2 ^ 17)) (.box 9) π
  short : ∀ x, (k.K.gen x).1.length ≤ 4096 ∧ (k.K.gen x).2.length ≤ 4096
  enc : ∀ (y : Bytes) (m : Coins), (code y).size ≤ 32770 → Ev E (code (y, m)) (k.K.enc y m) (sized (2 ^ 14)) (.box 10) π
  dec : ∀ y ct : Bytes, (code y).size ≤ 32770 → (code ct).size ≤ 2 ^ 14 → Ev E (code (y, ct)) (k.K.dec y ct) (sized 258) (.box 11) π
  key : ∀ y : Bytes, (code y).size ≤ 2 ^ 14 → Ev E (code y) (k.K.key y) (sized 2) (.box 12) π
  ct : ∀ y : Bytes, (code y).size ≤ 2 ^ 14 → Ev E (code y) (k.K.ct y) (sized 2) (.box 13) π

class Gauss (E : Library) (δ : ENNReal) (π : outParam ℕ) : Prop where
  slack : 1 / 2 ^ 1000 ≤ δ
  wide : ∀ (Q : Type) (R : Q → Type) (J : Port Q R), _root_.Cost.Ex E δ J (code (0, (0 : ℤ))) (sample (gauss sW)) (sized 64) (.draw 4) π
  near : ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (c : Proof.Class) (two : Bool) (u : ℤ), |u| < 2 ^ 80 →
    _root_.Cost.Ex E δ J (code (1 + 2 * (code c).nat + two.toNat, u))
                  (sample (gauss (Chain.width (if two then c.row.d2 else c.row.d1)) (u / Moulin.P))) (sized 64) (.draw 4) π
  full : ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (c : Proof.Class) (two : Bool),
    _root_.Cost.Ex E δ J (code (5 + 2 * (code c).nat + two.toNat, (0 : ℤ)))
                  (sample (gauss (dev (if two then c.row.d2 else c.row.d1)))) (sized 70) (.draw 4) π
  excess : ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (f : ℕ) (two : Bool), 1 ≤ f → f ≤ 63 →
    let d := if two then Class.c32.row.d2 else Class.c32.row.d1
    _root_.Cost.Ex E δ J (code (7 + 2 * f + two.toNat, (0 : ℤ)))
                  (sample (gauss √((f + 1) * dev (narrowChain f d) ^ 2 - dev d ^ 2))) (sized 70) (.draw 4) π

abbrev cnt [Data α] : _root_.Cost.Rep α := sized 301
abbrev fp : _root_.Cost.Rep Fp := sized 45
abbrev fq : _root_.Cost.Rep Fq := sized 24
abbrev twin : _root_.Cost.Rep Twin := _root_.Cost.both fp fq
abbrev long : ℕ := 2 ^ 22
def fits (b : ℕ) (r : _root_.Cost.Rep α) : _root_.Cost.Rep α := fun a w => r a w ∧ w.size ≤ b
instance {b : ℕ} {r : _root_.Cost.Rep α} : _root_.Cost.Sub (fits b r) r := ⟨fun _ _ h => h.1⟩
instance {b : ℕ} {r : _root_.Cost.Rep α} : Narrow' (fits b r) b := ⟨fun _ _ h => h.2⟩
instance (priority := 430) {E v c b m} {_ : Data α} {f : α → β} {r : _root_.Cost.Rep β} [h : Ev E v f (fits b (table r)) c m] :
    Ev E v f (table r) c m := h.as fun _ g => g.1
abbrev vecP : _root_.Cost.Rep (ℕ → Fp) := fits (2 ^ 30) (table fp)
def vals : _root_.Cost.Rep Vals := fun v w => fits (2 ^ 30) (table twin) v w ∧ ∀ i, long ≤ i → v i = 0
def canon [Data β] (n : ℕ) (f : ℕ → β) : Val := (List.range n).foldl (fun t i => t.put (num i).path (code (f i))) (num 0)
def exact : _root_.Cost.Rep Vals := fun v w => w = canon long v ∧ ∀ i, long ≤ i → v i = 0
abbrev pairs (b : ℕ) : _root_.Cost.Rep Pair := fits (2 ^ 12 * (b + 64)) (_root_.Cost.both (table (sized b)) (table (sized b)))
def stream : _root_.Cost.Rep Stream := fun s w => w.size ≤ 2 ^ 30 ∧ ∀ j < 2 ^ 19, w.get (num j).path = code (s.read (64 * j) 64)
abbrev drawn : _root_.Cost.Rep Drawn := fits (2 ^ 30) (table (sized 45))
abbrev matrix : _root_.Cost.Rep Mat := fits (2 ^ 20) (table (table (table fq)))

instance : Data (Finset (Party G)) := ⟨fun s => code (s.sort (· ≤ ·))⟩
instance : Data (Finset ℕ) := ⟨fun s => code (s.sort (· ≤ ·))⟩
instance : Data KeyInfo := ⟨fun x => code (x.runNo, x.keyNo, x.committee, x.rho, x.t)⟩
instance : Data Size := ⟨fun K => code (K.attempts, K.slots, K.holderCount, K.signers)⟩
instance : Data (Task G) := ⟨fun
  | .keygen ρ => code (0, ρ) | .batch S key K => code (1, S, key, K) | .reshare S key ρ => code (2, S, key, ρ)⟩
def seatSet : _root_.Cost.Rep (Finset (Party G)) := fun s w => w = code s ∧ #s ≤ 256
def Slim (x : KeyInfo) : Prop := x.runNo < 2 ^ 300 ∧ x.keyNo < 2 ^ 300
def record : _root_.Cost.Rep KeyInfo := fun x w => sized (2 ^ 16) x w ∧ Slim x
instance (priority := 430) {E v c m} {x : KeyInfo} [h : Ev E v x record c m] : Ev E v x (sized (2 ^ 16)) c m := h.as fun _ g => g.1
def keyed : Task G → Prop | .keygen _ => True | .batch _ key _ | .reshare _ key _ => record key (code key)
def task : _root_.Cost.Rep (Task G) := fun t w => sized (2 ^ 17) t w ∧ t.Ok ∧ keyed t
def seats (t : Task G) : List (Party G) := t.partyList ++ t.receiverList
def atSeats (t : Task G) (r : _root_.Cost.Rep β) : _root_.Cost.Rep (Party G → β) := fun f w => ∀ j ∈ seats t, r (f j) (w.get (code j).path)
end MoulinHelped.Counted.Programs
