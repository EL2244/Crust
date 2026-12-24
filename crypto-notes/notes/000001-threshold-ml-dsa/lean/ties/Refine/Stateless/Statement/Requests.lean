import Refine.Stateless.Statement.Messages
/-!
# Sessions, facts and requests on bytes

The readings of src/link.rs, the rules of a session, and the facts that an evaluator needs before a session for attempts, with
their cookies and directed MACs. The MAC is any function.
-/
noncomputable section
namespace Refine.Stateless
open Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open Refine.Nunatak (bitsAt)
open nunatak_stateless (Abort)

/-! ## Sessions -/

/-- A session as the coordinator names it: its kind, the plan of its adder, the parties D, E₁ and E₂, the formatted message
and the items. -/
structure Listing where (attempts : Bool) (plan D E₁ E₂ : ℕ) (msg : Bytes) (items : List (ℕ × ℕ))
namespace Listing
variable (s : Listing)
def nonces : List ℕ := (s.items.map (·.1)).dedup
/-- The rules of a session. -/
def Valid : Prop := s.D < 4 ∧ s.E₁ < 4 ∧ s.E₂ < 4 ∧ s.D ≠ s.E₁ ∧ s.D ≠ s.E₂ ∧ s.E₁ ≠ s.E₂ ∧ s.plan ≤ 1 ∧ s.items ≠ [] ∧
  s.items.Pairwise (fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) ∧
  if s.attempts then (∀ x ∈ s.items, x.1 < 1024 ∧ x.2 < 1024 ∧ x.1 < s.items.head!.1 + 4) ∧
    s.items.IsChain (fun x y => x.1 = y.1 → x.2 + 1 = y.2) ∧ ∀ ν, (s.items.filter (·.1 = ν)).length ≤ 16
  else s.items.length ≤ 8 ∧ ∀ x ∈ s.items, x.1 < 1024 ∧ x.2 = 0
/-- The items, read below 1024. -/
def listed : List Item := s.items.map fun x => (.ofNat _ x.1, .ofNat _ x.2)
/-- The least attempt that the session lists on a nonce. -/
def least (ν : ℕ) : ℕ := (((s.items.filter (·.1 = ν)).map (·.2)).min?).getD 1024
/-- The session of the model: each listed nonce has the interval of its attempts. -/
def model : Session := ⟨s.msg, .ofNat _ s.D, .ofNat _ s.E₁, .ofNat _ s.E₂, fun ν =>
  if ν.val ∈ s.nonces then some (s.least ν, s.least ν + (s.items.filter (·.1 = ν.val)).length) else none⟩
/-- The two members other than e, in the order of their roles. -/
def others (e : ℕ) : List ℕ := [s.D, s.E₁, s.E₂].filter (· ≠ e)
end Listing

/-! ## Reading requests -/

abbrev Reader := StateT Bytes Option
def take (n : ℕ) : Reader Bytes := cut n
def byte : Reader ℕ := number <$> take 1
def word : Reader ℕ := number <$> take 4
def string (cap : ℕ) : Reader Bytes := do let n ← word; if cap < n then failure else take n
def times {α : Type} (cap : ℕ) (r : Reader α) : Reader (List α) := do
  let n ← word; if cap < n then failure else (List.range n).mapM fun _ => r
/-- A flag 0, or a flag 1 and a value. -/
def option {α : Type} (r : Reader α) : Reader (Option α) := do
  match ← byte with | 0 => pure none | 1 => some <$> r | _ => failure
/-- The reader uses all bytes. -/
def whole {α : Type} (r : Reader α) (x : Bytes) : Option α := (r.run x).bind fun y => if y.2 = [] then some y.1 else none
def readListing : Reader Listing := do
  let kind ← byte
  if 1 < kind then failure else
  pure ⟨kind = 1, ← byte, ← byte, ← byte, ← byte, ← string (2 ^ 16), ← times 64 do pure (← word, ← word)⟩
def readTold : Reader Told := do
  let kind ← byte; let ν ← word
  match kind with
  | 0 => (fun x => .rounding ν fun i => (bitsAt 3 x 0 i : ZMod 8)) <$> take 480
  | 1 => .low ν <$> word
  | 2 => pure (.high ν)
  | _ => failure
/-- A fact with the evaluator's own cookie, or with the MACs of the two other members. -/
structure Offered where (fact : Told) (proof : Bytes ⊕ Bytes × Bytes)
def readOffered : Reader Offered := do
  let f ← readTold
  match ← byte with
  | 0 => (⟨f, .inl ·⟩) <$> take 32
  | 1 => pure ⟨f, .inr (← take 32, ← take 32)⟩
  | _ => failure
/-- The message from each role, and the six slots. -/
abbrev Carried := List (Option Bytes) × List (Option Bytes)
def readCarried : Reader Carried := do
  pure (← (List.range 3).mapM fun _ => option (string (2 ^ 19)), ← (List.range 6).mapM fun _ => option (take 64))
inductive Asked
  | start (s : Listing) (l : List Offered) | next (view : Bytes) (d : Carried)
  | replay (s : Listing) (l : List Offered) (ds : List Carried)
def readSession : Reader Listing := do monadLift (whole readListing (← string (2 ^ 17)))
/-- A request after its stamp of 32 bytes, whatever these hold, or none if it is malformed. -/
def readAsked : Bytes → Option Asked := whole do
  let _ ← take 32
  match ← byte with
  | 0 => pure (.start (← readSession) (← times 5120 readOffered))
  | 1 => pure (.next (← take 64) (← readCarried))
  | 2 => pure (.replay (← readSession) (← times 5120 readOffered) (← times 12 readCarried))
  | _ => failure

/-- The formatted message M' of FIPS 204 (Algorithm 2), if the context has at most 255 bytes and M' at most 2^16. -/
def formed (ctx msg : Bytes) : Option Bytes :=
  if ctx.length ≤ 255 ∧ 2 + ctx.length + msg.length ≤ 2 ^ 16 then some (0 :: .ofNat 256 ctx.length :: (ctx ++ msg)) else none

/-! ## Cookies and the rule on lists -/

/-- A MAC of 32 bytes, from a key, a purpose and an input. -/
abbrev Mac := Bytes → Bytes → Bytes → Fin 32 → Fin 256
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- The MAC, the key's digest, and each party's cookie key and pair keys. -/
structure Seals where (mac : Mac) (kd : Bytes) (cookie : ℕ → Bytes) (pair : ℕ → ℕ → Bytes)
namespace Seals
variable (Z : Seals) (mu : Bytes)
def code (f : Told) : Bytes := Z.kd ++ mu ++ le 8 f.bytes.length ++ f.bytes
def cookieOf (e : ℕ) (f : Told) : Bytes := .ofFn (Z.mac (Z.cookie e) (ascii "cookie") (Z.code mu f))
/-- The MAC that the party o directs to e, under the pair key as the party by holds it. -/
def directed («by» o e : ℕ) (f : Told) : Bytes :=
  .ofFn (Z.mac (Z.pair «by» (if «by» = o then e else o)) (ascii "fact") (Z.code mu f ++ le 4 o ++ le 4 e))
/-- An offered fact holds at the evaluator e. -/
def Holds (s : Listing) (e : ℕ) (x : Offered) : Prop := match x.proof with
  | .inl c => c = Z.cookieOf mu e x.fact
  | .inr (a, b) => [a, b] = (s.others e).map fun o => Z.directed mu e o e x.fact
/-- The first offered rounding of a nonce. -/
def rounding (l : List Offered) (ν : ℕ) : Option (Vec 5 (ZMod 8)) :=
  l.findSome? fun x => match x.fact with | .rounding n g => if n = ν then some g else none | _ => none
/-- The rule on lists. Every offered fact holds. They give g of each listed nonce, the failure of the attempts below its
interval, and the failure of each unlisted nonce below a listed one. The result is g of the listed nonces. -/
def needed (s : Listing) (e : ℕ) (l : List Offered) : Except Abort (List (Vec 5 (ZMod 8))) :=
  if (∀ x ∈ l, Z.Holds mu s e x) ∧
    (∀ ν ∈ s.nonces, (rounding l ν).isSome ∧ ∀ a < s.least ν, .low ν a ∈ l.map (·.fact)) ∧
    ∀ ν < s.nonces.getLast!, ν ∉ s.nonces → .high ν ∈ l.map (·.fact)
  then .ok (s.nonces.filterMap (rounding l)) else .error .Fact
/-- The report of e on a fact: the fact, its cookie, and a MAC for each other party, with zeros at its own place. -/
def report (e : ℕ) (f : Told) : Bytes := f.bytes ++ Z.cookieOf mu e f ++
  (List.range 4).flatMap fun x => if x = e then List.replicate 32 0 else Z.directed mu e e x f
end Seals

end Refine.Stateless
