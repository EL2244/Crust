import Sylvanite.Spec.Tokens.DeskClaims
/-! Ways to meet the hypothesis `Consistent` of Spec/Tokens/DeskClaims.lean, and the test of dates in desk.rs. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Impl Impl.Tok Impl.Tok.Cl Keys
open Engine (completed)
open Visits (reading)

/-- One list for life, in files with any date. -/
def oneList (w : U64) : Feed (fixed w) where
  tick := none
  file h _ x := x.length ≤ 65536 ∧ ∃ d δ rest, h = some d ∧ bytes.get64 x.deref = ok (some (δ, rest)) ∧ json.read_directory rest = ok (.Ok d)

/-- One honest publisher runs mirror.rs on the texts that the adversary sends, without losing its state, and refuses what would
be too long for a list. Its clock leads the time of the game by `L`, so clients may lag behind it by `L`. -/
noncomputable def checked (w : U64) (k : U16) (D L : ℕ) : Lists :=
  { updated w k (D + 300) (L + 3600) (w.val + (L + 3600)) with
    X := Option Str
    init := (L, [])
    next := fun x t => (updated w k (D + 300) (L + 3600) (w.val + (L + 3600))).next (x.bind fun y => match val (json.read_directory y) with
      | some (.Ok d) => if (Directory.json ⟨bytesV d.uri.val, d.keys.val.map entryV⟩).length + 8 ≤ 65536 then some d else none
      | _ => none) (t + L) }

/-- **Bundled lists.** A file is a version of the publisher, however old, with a past date at which it was in service. -/
def published (w : U64) (k : U16) (D L : ℕ) : Feed (checked w k D L) where
  tick := some none
  file h t x := ∃ δ : U64, ∃ y later m earlier, δ.val ≤ t + L ∧ h.2 = later ++ m :: earlier ∧ m.at ≤ δ ∧ (∀ z ∈ later, δ ≤ z.at) ∧
    json.write_directory m.served = ok y ∧ lists.dated δ y.deref = ok x

/-- What the list step of a refill that began at `n` gives, as in `refill`: key and address, or an error. -/
noncomputable def listing (c : accept.Config) (i n : ℕ) (x : Reply) : Except Client.Err (Option Entry × Tok.Bytes) :=
  let c' := cfgV (completed c)
  match (Client.step c' {} (.list (Client.plan c' 1 i n) [] []) (handed c n x) : Client.Next L Unit Unit Ind.Stock) with
  | (_, .dueSwap p, _) => .ok (p.key, p.url)
  | (_, _, .fail e) => .error e
  | _ => .error .store

/-- At time `p` a refill that began at the reading `n` is given a file, and desk.rs accepts its date. -/
def Feed.Timely {Λ} (F : Feed Λ) (D : ℕ) (c : accept.Config) (p : ℕ × Λ.H) (n : ℕ) (x : Reply) : Prop :=
  p.1 ≤ n + 3600 ∧ n ≤ p.1 + D + 300 ∧ n % c.period.val < c.period.val - 7200 ∧ n < 2 ^ 63 ∧ ∃ y, x.ev = .Bytes y ∧ F.file p.2 p.1 y ∧
    desk.filed (completed c) (reading n 0 0) (.Bytes y) = ok (.Bytes y)

/-- **Builds look alike**: within a period, all files in date give the same result. -/
def Feed.Alike {Λ} (F : Feed Λ) (D P : ℕ) (k : Kind) (ok : accept.Config → Prop) : Prop :=
  ∀ p p', F.Reached p → Relation.ReflTransGen (fun a b => ∃ x, b = F.pass x a) p p' → ∀ c, ok c → c.period.val = P → P ≤ 2 ^ 32 →
    k ∈ kinds → kindV (completed c).kind = k → ∀ i i' n n' x x', n / P = n' / P → F.Timely D c p n x → F.Timely D c p' n' x' →
    listing c i n x = listing c i' n' x'

def LawfulAlike : Prop := ∀ {Λ} (F : Feed Λ) D P k ok w o, Consistent F D P k ok w o → F.Lawful w → F.Alike D P k ok

def OneListSound : Prop := ∀ w D P k ok, 86400 ≤ P → (∀ c : accept.Config, ok c → c.window = w) →
  Consistent (oneList w) D P k ok w.val 0 ∧ (oneList w).Lawful w.val

/-- Clients have the publisher's window, which is over `L` and an hour; lead and lag together stay below 82,500 seconds. -/
def PublishedSound : Prop := ∀ w D L P k ok, 86400 ≤ P → (∀ c : accept.Config, ok c → c.window = w) → L + 3600 < w.val → D + L < 82500 →
  Consistent (published w (typ k) D L) D P k ok w.val (L + 3600) ∧ (published w (typ k) D L).Lawful w.val

/-- A file passes if it is in date. So the verdict is the same at all readings in one period. -/
def Dates : Prop := ∀ (c : accept.Config) (began : U64) (x : Cl.V), 7200 ≤ c.period.val →
  began.val - began.val % c.period.val + c.period.val + 86400 < 2 ^ 64 →
  ∃ b : Bool, desk.filed c began (.Bytes x) = ok (if b then .Bytes x else .Failed .Directory) ∧ (b ↔ InDate c.period.val c.window.val began.val x)

/-- For any date there are two files, each a list that keeps the rules at the window of a week, that select different keys: no
source that admits both within its window of that date is consistent. -/
def CheckNeeded : Prop := ∀ δ : U64, ∃ x x' : Cl.V, ∃ rest rest' d d' e e', ∃ a : U64, let w := 604800#u64
  bytes.get64 x.deref = ok (some (δ, rest)) ∧ json.read_directory rest = ok (.Ok d) ∧ directory.shipped d w = ok (.Ok ⟨d⟩) ∧
  bytes.get64 x'.deref = ok (some (δ, rest')) ∧ json.read_directory rest' = ok (.Ok d') ∧ directory.shipped d' w = ok (.Ok ⟨d'⟩) ∧
  picks d 0x5303#u16 a = ok (some e) ∧ picks d' 0x5303#u16 a = ok (some e') ∧ e.key ≠ e'.key ∧
  ∀ Λ (F : Feed Λ) D P k ok v o p, F.Reached p → p.1 ≤ δ.val + v → F.file p.2 p.1 x → F.file p.2 p.1 x' → ¬ Consistent F D P k ok v o

/-- The reply is a file that holds the list `d` after its date. -/
def Reply.Holds (x : Reply) (d : directory.Directory) : Prop :=
  ∃ y δ rest, x.ev = .Bytes y ∧ bytes.get64 y.deref = ok (some (δ, rest)) ∧ json.read_directory rest = ok (.Ok d)

/-- With the defaults and a publisher an hour ahead that has served two different versions, a file of each is admitted and in
date, and a key is selected. -/
def Admitted : Prop := ∃ p : ℕ × (checked 604800#u64 (typ kinds[0]) 3000 3600).H, ∃ x x' : Reply, ∃ ref,
  let F := published 604800#u64 (typ kinds[0]) 3000 3600
  F.Reached p ∧ (∃ m m', p.2.2 = [m', m] ∧ m.served ≠ m'.served ∧ x.Holds m.served ∧ x'.Holds m'.served) ∧ Selects 86400 kinds[0] p.2 (p.1 / 86400) ref ∧
    ∀ c : accept.Config, c.period.val = 86400 → c.window.val = 604800 → F.Timely 3000 c p p.1 x ∧ F.Timely 3000 c p p.1 x'

end Sylvanite.Tok.Desk
