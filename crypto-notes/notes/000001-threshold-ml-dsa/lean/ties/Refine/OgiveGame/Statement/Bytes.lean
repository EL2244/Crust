import Refine.Ogive.Statement.Making
import Refine.Ogive.Statement.Once
import Ogive.Statement.Rows
/-! # The model's values as bytes, and hashes that read the model's tables

The model numbers parties from 0 and the text from 1. A table holds one value for each point of the model's oracles. -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common
open Rust (le number fix)
open Refine.Mldsa (read)
open _root_.Ogive (Setting Point Keyed Use Ora Bits Hash Key Salt Word Counts Bodies Seats Seated below padsOf)

/-! ## Rows and settings -/
abbrev Shape := _root_.Ogive.Form
def formOf : Shape → Form | .three => .three | .pairs false => .pairs | .pairs true => .slots
/-- A row of the text as a row of the model. -/
def model (ρ : Row) : _root_.Ogive.Row :=
  ⟨if ρ.vp1 = 0 then .uniform else .gauss ρ.vp1 ρ.vp2, ρ.V, ρ.hid, ρ.L, if ρ.L = 0 then 0 else ρ.c, ρ.g, ρ.bits, ρ.a, ρ.bnd, ρ.level,
    ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off, ρ.nb⟩
def setOf {N : ℕ} (G : Finset (Fin N)) : ℕ := ∑ i ∈ G, 2 ^ i.val
/-- A row, the parties, the count of approvers, the team, the corrupt party, the cap on attempts and the names of the key. -/
structure Setup (f : Shape) where (ρ : Row) (N T : ℕ) (team : Finset (Fin N)) (u : Fin N) (Qa : ℕ) (did gid sid : Bytes)
variable {f : Shape} (Y : Setup f)
namespace Setup
def τ : Terms := ⟨formOf f, Y.ρ, Y.T, Y.N, setOf Y.team⟩
/-- The terms pass (V1), and gid has 64 bytes. -/
def Fit : Prop := Y.τ.Fit ∧ Y.gid.length = 64
abbrev Γ : Setting := ⟨model Y.ρ, (model Y.ρ).draws, Y.N, Y.T, Y.team, Y.u, Y.Qa⟩
abbrev Party := Y.Γ.Party
abbrev Tables := (z : Ora f Y.Γ) → z.Ans
/-- The group of a key with the seed and matrix a and the vector t. -/
def group (a : Rho × Mat) (t : Vec 6 Fq) : Group := ⟨Y.τ, Y.did, Y.gid, List.ofFn a.1, Y.sid, [], [t], a.2⟩
end Setup
variable {Y}
/-- Each entry is a value that the oracle can give. -/
def Drawn (g : Y.Tables) : Prop := ∀ z, g z ∈ z.law.support

/-! ## Encodings -/
def bits {n : ℕ} (x : Bits n) : Bytes := bitString (List.ofFn (x · = 1))
def joined {m n : ℕ} (x : Fin m → Bits n) : Bytes := (List.ofFn fun l => bits (x l)).flatten
def wordNat (w : Word) : ℕ := ∑ e, (w e).val * 2 ^ e.val
def vals {m n : ℕ} (x : Fin n → ZMod m) : List ℕ := List.ofFn (x · |>.val)
/-- The entries of a table of 64 that lie below n. -/
def first {α : Type} {m : ℕ} (n : ℕ) (x : Fin m → α) : List α := (List.ofFn x).take n
def seats (S : Seats f Y.Γ) : ℕ := setOf (univ.image S)
/-- The values and the bytes of the sums of K attempts. -/
def sumVals (K : ℕ) (x : Fin 64 → Y.Γ.ρ.Wrap) : List ℕ := (first K x).flatMap fun y => vals y.1 ++ vals y.2
def sumBytes (K : ℕ) (x : Fin 64 → Y.Γ.ρ.Wrap) : Bytes := (first K x).flatMap fun y => Y.ρ.enc (vals y.1) ++ Y.ρ.enc (vals y.2)
/-- The values told for a stage of s places. -/
def toldBytes (s : ℕ) (x : Counts Y.Γ) : Bytes := pack Y.ρ.bits (first s (x · |>.val))
/-- The flags and keys of s bodies, and w slots. -/
def bodyBytes (s w : ℕ) (x : Bodies) : Bytes :=
  bitString (first s (x.1 · = 1)) ++ (first s x.2.1).flatMap bits ++ (first w x.2.2).flatMap bits
/-- The bytes of a request of three signers after the name of its list, for a last stage of s places. n is 1 at Release and else 0. -/
def Asks (n s : ℕ) : Ogive.Request Y.Γ → Bytes → Prop
  | .first m kit coin, b => n = 0 ∧ m < 2 ^ 8 ∧ kit < 2 ^ 16 ∧ b = le 1 m ++ le 2 kit ++ joined coin
  | .later m kit told, b => n = 0 ∧ m < 2 ^ 8 ∧ kit < 2 ^ 16 ∧ told = below s told ∧ b = le 1 m ++ le 2 kit ++ toldBytes s told
  | .release k told, b => n = 1 ∧ k < 2 ^ 8 ∧ told = below s told ∧ b = le 1 k ++ toldBytes s told
/-- Names stand for the key of F that two parties share, or one party owns, and for the seed of a block. -/
def keyName (i l : ℕ) : Bytes := le 2 (min i l) ++ le 2 (max i l) ++ zeros 28
def seedName (U : ℕ) : Bytes := le 32 U
def link (key : Key) (pid : Hash) (G : Finset Y.Party) : Link := ⟨formOf f, bits key, bits pid, setOf G⟩

/-! ## What a hash gives -/
section
variable (φ : Fns) (n : ℕ)
/-- The streams of a group give the value v. A nonce, a noise and a veil are compared by what the text makes of their bytes. -/
def Streams (G : Link) : (x : Use Y.Γ) → x.Ans → Prop
  | .nonce toss j, v => j < 2 ^ 16 → ∀ A, (nonce φ Y.ρ A G (bits toss) j).map (fun x => (x.y, fun p : Fin (6 * 256) => x.w p)) =
      (Y.Γ.D.nonce A v).map fun y => (y, fun p => (Y.Γ.ρ.value (image A y) p).val)
  | .noise toss j, v => f = .three → j < 2 ^ 16 →
      Option.Rel (fun e ξ => ∀ y c X, Y.ρ.count y c X e = Y.Γ.D.count ξ y c X) (noise φ G (bits toss) j) v
  | .accept j, v => j < 2 ^ 16 → coins φ G j = v
  | .half d i, v => half φ G (bits d) (i + 1) = bits v
  | .link j, v => G.H φ "link" [le 2 (j + 1)] 32 = bits v
  | .stage d, v => ∀ k : Fin 64, G.word φ "hide" (bits d) k = wordNat (v.1 k) ∧ G.word φ "cancel" (bits d) k = wordNat (v.2.1 k) ∧
      (∀ x, G.word φ "zero" (bits d) ((Y.ρ.G + 1) * k + x.elim Y.ρ.G ZMod.val) = wordNat (v.2.2.1 k x)) ∧
      ∀ x, G.word φ "row" (bits d) (Y.ρ.G * k + x.val) = wordNat (v.2.2.2 k x)
  | .veil d place kit, v => place < 2 ^ 16 → kit < 2 ^ 16 → number (G.H φ "veil" [bits d, le 2 place, le 2 kit] 1) % Y.ρ.G = v.val
  | .cover lb, v => G.H φ "cover" [bits lb] 32 = bits v
  | .mate d j, v => G.H φ "mate" [bits d, le 2 (j + 1)] 32 = bits v
  | .fill d j x, v => n ≤ 64 → ∀ w ≤ 8,
      trimBits (G.H φ "fill" [bits d, le 2 (j + 1), bits x] ((n + 7) / 8 + 32 * n + 1600 * w)) n = bodyBytes n w v
/-- The hash gives the value v on the byte form of the point. The points of the model leave out gid and the name in a request. -/
def Gives : (z : Point f Y.Γ) → z.Ans → Prop :=
  let g := Y.group 0 0; let form := formOf f
  fun
  | .pool S J r, v => Seated f S → J < 2 ^ 16 → Order.pid φ ⟨form, Y.gid, seats S, J, 0⟩ [] (joined r) = bits v
  | .token pid a K i, v => a < 2 ^ 16 → K < 2 ^ 16 → φ.H form "token" [Y.gid, bits pid, le 2 a, le 2 K, le 2 (i + 1)] = bits v
  | .commit pid a K i sd, v => a < 2 ^ 16 → K ≤ 64 →
      commitment φ g (bits pid) a K (i + 1) (bits sd) = (bits v.1, (padsOf K v.2).map fun x => (first K x).map vals)
  | .content pid S a K cm sum, v => Seated f S → a < 2 ^ 16 → K ≤ 64 → sum = below K sum →
      content φ g (bits pid) (seats S) a K (joined cm) (sumBytes K sum) = bits v
  | .list pid S approvers w mu places, v => Seated f S → w < 2 ^ 8 → mu.length = 64 → (∀ x ∈ places, x.1 < 2 ^ 16) →
      φ.H form "list" ([Y.gid, bits pid, le 2 (seats S), le 2 (setOf approvers), le 2 w, mu] ++
        places.flatMap fun x => [le 2 x.1, bits x.2]) = bits v
  | .shift coin d k, v => k < 2 ^ 16 → lateShift φ g (joined coin) (bits d) k = v
  | .opened d coin, v => withCoin φ g (bits d) (joined coin) = bits v
  | .stream key pid G x, v => Streams φ n (link key pid G) x v
  | .asked pb r, v => ∀ id b : Bytes, ∀ s ≤ 64, id.length = 16 → Asks n s r b → asked φ (bits pb) (id ++ b) = bits v
  | .stage d m kit cts, v => m < 2 ^ 16 → kit < 2 ^ 16 → cts.length ≤ 64 → (∀ c ∈ cts, c.length = 48) →
      φ.H .three "stage" [bits d, le 2 m, le 2 kit, cts.flatten] = bits v
  | .claim d o count claimed pc, v => count < 2 ^ 16 → ∀ s ≤ 64, (∀ e, o e = below s (o e)) →
      let os (e : Fin 3) : Bytes := (first s (o e)).flatMap (le 1 ·.val)
      φ.H .three "claim" [bits d, os 0, os 1, os 2, le 2 count, le 8 (wordNat claimed), le 8 (wordNat (pc 0)), le 8 (wordNat (pc 1)),
        le 8 (wordNat (pc 2))] = bits v
  | .call d k, v => k < 2 ^ 16 → φ.H .three "call" [bits d, le 2 k] = bits v
  | .blind common lb, v => mask (φ.flow .three "blind" [bits common, bits lb]) = vals v
  | .mask pb i sealed, v => sealing φ (bits pb) (i + 1) (bits sealed) = vals v
  | .across lk d, v => across φ form (bits lk) (bits d) = bits v
  | .key lk d k b, v => k < 2 ^ 16 → chainKey φ form (bits lk) (bits d) k b.toNat = bits v
  | .start lk d, v => chainStart φ g (bits lk) (bits d) = bits v
  | .begin d G x y, v => chainBegin φ form (bits d) (setOf G) (bits x.1 ++ bits x.2 ++ bits y.1 ++ bits y.2) = bits v
  | .chain ch flag x, v => chainNext φ form (bits ch) flag.toNat (bits x.1 ++ bits x.2) = bits v
  | .shows ch x, v => showing φ form (bits ch) (bits x.1 ++ bits x.2) = bits v
  | .body ch i x, v => let y := bodyPad φ form (bits ch) (i + 1) (bits x); (bitAt y 0 ↔ v.1 = 1) ∧ y.drop 1 = bits v.2
  | .slot ch shown i x, v => slotPad φ form (bits ch) (bits shown) (i + 1) (bits x) = bits v
/-- F under the names of keys, and the hash of the names of seeds, give the value v of a keyed cell. The text reads kits from its pool. -/
def Opens : (z : Keyed Y.Γ) → z.Ans → Prop
  | .tag i label, v => φ.F (keyName (i + 1) (i + 1)) TAG 0 (bits label) 48 = bits v
  | .pool G pid, v => ∀ i l, i ≠ l → G = {i, l} → φ.F (keyName (i + 1) (l + 1)) POOL 0 (bits pid) 32 = bits v
  | .gate l m ct, v => φ.F (keyName (l + 1) (m + 1)) GATE (l + 1) (bits ct) 48 = bits v
  | .seal l m lb, v => φ.F (keyName (l + 1) (m + 1)) SEAL (l + 1) (bits lb) 32 = bits v
  | .link l m pid, v => φ.F (keyName (l + 1) (m + 1)) LINK (l + 1) (bits pid) 32 = bits v
  | .common S pid, v =>
      φ.H (formOf f) "common" (bits pid :: (Y.τ.parties.filter (¬ has (setOf S) ·)).map fun u => seedName (single u)) 32 = bits v
  | .mask .., _ | .number .., _ | .piece .., _ => True
/-- The functions φ read the table g. -/
def Reads (g : Y.Tables) : Prop := (∀ z, Gives φ n z (g (.inr (.inl z)))) ∧ ∀ z, Opens φ z (g (.inr (.inr z)))
end
/-- Functions that read each table. A request to Release can have the bytes of one to Score, and the places in a fill move with the
count of bodies, so there is one hash for each table and number n: 1 at Release, the count of bodies at Flags, and else 0. -/
structure Calls (Y : Setup f) where
  φ : Y.Tables → ℕ → Fns
  reads : ∀ g n, Drawn g → Reads (φ g n) n g
/-- The hash of FIPS 204 on a table, of which the text reads 256 bytes at most. -/
@[reducible] def shake (g : Y.Tables) : Shake := ⟨fun x i => if h : i < 256 then g (.inl x) ⟨i, h⟩ else 0⟩
end Refine.Ogive.Play
