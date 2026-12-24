import Refine.SeedEngine.Statement.Name
/-! # Sealed keys, the process and sealed salts

Section 12 of specs/seed-engine.md, but for the set-up (Statement/SealedSetup) and for tags and seals (Statement/Tags). -/
noncomputable section
namespace Refine.SeedEngine.Seal
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (read)

/-! ## The stored form -/
/-- Each bit turned. -/
def turned (b : Bytes) : Bytes := b.map Fin.rev
/-- The number of the holder and the name of the set-up, which start each input under the key of a seal. -/
def who (k : keys.Keys) : Bytes := le 1 k.me.val ++ bytes k.«name».val
/-- The marks of all other holders. -/
def marks (k : keys.Keys) (s : sealed.Hedge) : Bytes := ((s.marks.val.map (bytes ·.val)).eraseIdx k.me.val).flatten
/-- The digest that ends the stored form of keys of either kind. On sealed keys it is δ. -/
def delta (k : keys.Keys) : Bytes := k.«seal».elim (sealOf k) fun s =>
  digest "seed-engine/sealed-form" (sealOf k ++ short (bytes s.key.val) "seed-engine/print-mark" (who k) ++ marks k s)
/-- The stored form of keys of either kind. -/
def form (k : keys.Keys) : Bytes := k.«seal».elim (stored k) fun s =>
  storedBody k ++ turned (sealOf k) ++ bytes s.key.val ++ marks k s ++ delta k
/-- Sealed keys on all sets. -/
def Sealed (k : keys.Keys) : Prop := Either k ∧ k.«seal».isSome
/-- The keys have the print under this build, and this count. -/
def Printed (k : keys.Keys) (build : Bytes) (count : ℕ) : Prop :=
  ∀ s ∈ k.«seal», bytes s.print.val = digest "seed-engine/print-keys" (build ++ delta k) ∧ s.drawn.val = count
/-- The key of the seal comes from this lasting key. -/
def Under (k : keys.Keys) (lasting : Bytes) : Prop := ∀ s ∈ k.«seal», bytes s.key.val = short lasting "seed-engine/kept" (who k)

/-- The writers, on keys of either kind. The form fixes sealed keys but for print and count, and no stored form of keys with no seal starts it.
sent gives the string of the dealer on dealt keys with no seal, and nothing on sealed keys. By the definitions, the first part of the form with the digest turned back is still a stored form with no seal, and on dealt keys read from it sent gives the string. -/
def Forms : Prop := Words64 →
  (∀ k, Either k → keys.Keys.encode k ⦃ r => bytes r.val.val = form k ⦄ ∧ keys.Keys.stored_bytes k ⦃ r => r.val = (form k).length ⦄ ∧
    keys.Keys.digest k ⦃ r => bytes r.val.val = delta k ⦄ ∧
    keys.Keys.sent k ⦃ r => r.map (bytes ·.val.val) = if k.origin = .Run ∨ k.«seal».isSome then none else some (sentForm k) ⦄) ∧
  (∀ k k' build count, Sealed k → Sealed k' → form k = form k' → Printed k build count → Printed k' build count → k = k') ∧
  ∀ k k', Sealed k → Fit k' → ¬ stored k' <+: form k

/-! ## The process -/
/-- A process: its build, the count of numbers that it gave, and the name, holder and digest of all keys that it read or sealed. -/
structure Process where
  build : Bytes
  made : ℕ
  held : List ((Bytes × ℕ) × Bytes)
def Process.names (q : Process) : List (Bytes × ℕ) := q.held.map (·.1)
/-- No number is left. -/
def Process.Spent (q : Process) : Prop := q.made = 2 ^ 32 - 1
def Process.next (q : Process) : Process := { q with made := q.made + 1 }
/-- p is this process. It holds no more keys than it gave numbers. -/
structure Lives (p : sealed.Process) (q : Process) : Prop where
  build : bytes p.build.val = q.build
  made : p.made.val = q.made
  names : p.names.val.map (fun a => (bytes a.1.val, a.2.val)) = q.names
  digests : p.digests.val.val.map (bytes ·.val) = q.held.map (·.2)
  few : q.held.length ≤ q.made
/-- The keys take the next number, and the process notes them, unless it holds another digest under their name and holder. -/
def Process.takes (q : Process) (k : keys.Keys) : Except Abort keys.Keys × Process :=
  let id := (bytes k.«name».val, k.me.val)
  if q.Spent then (.error .Order, q)
  else if ∃ x ∈ q.held, x.1 = id ∧ x.2 ≠ delta k then (.error .Used, q.next)
  else (.ok k, { q.next with held := if id ∈ q.names then q.held else q.held ++ [(id, delta k)] })
/-- The call gave r and left p. Sealed keys k with the print and the first count of the next number went to the process q. -/
def Gave (r : core.result.Result keys.Keys Abort) (p : sealed.Process) (q : Process) (k : keys.Keys) : Prop :=
  Sealed k ∧ Printed k q.build (2 ^ 32 * q.made) ∧ Matches (· = ·) r (q.takes k).1 ∧ Lives p (q.takes k).2

/-- A new process has given no number. -/
def Starts : Prop := ∀ build, sealed.Process.new build ⦃ p => Lives p ⟨bytes build.val, 0, []⟩ ⦄
/-- load returns on all bytes. It refuses those that are not the form of sealed keys, and these take no number. -/
def Loads : Prop := Words64 → ∀ p q, Lives p q → ∀ b : Slice U8, sealed.load b p ⦃ r p' =>
  if ∃ k, Sealed k ∧ form k = bytes b.val then ∃ k, form k = bytes b.val ∧ Gave r p' q k else r = .Err .Malformed ∧ p' = p ⦄
/-- attach seals dealt keys on all sets, with zeros as marks. Its first refusals take no number. -/
def Attaches : Prop := Words64 → ∀ p q, Lives p q → ∀ k (lasting : Array U8 32#usize), (Either k ∨ ∃ F, FitOn F k) →
  sealed.attach k lasting p ⦃ r p' =>
    if k.origin = .Run ∨ k.tag.digest.val ≠ [] ∨ k.«seal».isSome ∨ bytes lasting.val = List.replicate 32 0 then r = .Err .Order ∧ p' = p
    else ∃ s, let k' := { k with «seal» := some s }
      Under k' (bytes lasting.val) ∧ (∀ l < k.terms.n.val, markOf k' l = List.replicate 64 0) ∧ Gave r p' q k' ⦄

/-! ## Values under the key of a seal -/
/-- own and private, on all keys. Keys with no seal give nothing. -/
def Derives : Prop := ∀ (k : keys.Keys) (g : Array U8 64#usize),
  sealed.Keys.own k g ⦃ r => r.map (bytes ·.val.val) =
    k.«seal».map fun s => short (bytes s.key.val) "seed-engine/own" (who k ++ bytes g.val) ⦄ ∧
  ∀ place out : Slice U8, sealed.Keys.private k g place out ⦃ r out' => match k.«seal» with
    | none => r = .Err .Order ∧ out' = out
    | some s => r = .Ok () ∧
        bytes out'.val = read (prf (bytes s.key.val) "seed-engine/private" (who k ++ bytes g.val ++ bytes place.val)) 0 out.val.length ⦄
/-- The salt at the count of the seal s. -/
def saltAt (k : keys.Keys) (s : sealed.Hedge) (kid share fresh : Bytes) : Bytes :=
  read (prf (bytes s.key.val) "seed-engine/sealed-salt"
    (who k ++ digest "seed-engine/print" (bytes s.print.val ++ kid ++ share) ++ le 8 s.drawn.val ++ fresh)) 0 64
/-- A sealed salt holds the print of the keys, whose count rises by one and stays within their number. Keys with no seal and the
last count of a number are refused, and the keys then stay as they are. That a count serves once rests on the single use of values, which is outside. -/
def Salts : Prop := ∀ (k : keys.Keys) (kid share fresh : Array U8 64#usize), name.Salt.sealed k kid share fresh ⦃ r k' =>
  match k.«seal».filter fun s => s.drawn.val % 2 ^ 32 ≠ 2 ^ 32 - 1 with
  | none => r = .Err .Order ∧ k' = k
  | some s => ∃ x z, r = .Ok x ∧ k' = { k with «seal» := some { s with drawn := z } } ∧ z.val = s.drawn.val + 1 ∧
      z.val / 2 ^ 32 = s.drawn.val / 2 ^ 32 ∧ x.kid = kid ∧ x.setup = k.«name» ∧ saltPrint x = printOf k ∧
      bytes x.bytes.val = saltAt k s (bytes kid.val) (bytes share.val) (bytes fresh.val) ⦄

/-- On all valid terms a new process seals some dealt keys, which draw a salt. A second new process reads the same value from their
stored form, and some process refuses this form as used. -/
def Met : Prop := Words64 → ∀ t, Valid t → ∀ j < t.n.val, ∀ build kid share fresh, ∃ k lasting p k' p' b,
  Fit k ∧ k.terms = t ∧ k.me.val = j ∧ sealed.Process.new build = .ok p ∧ sealed.attach k lasting p = .ok (.Ok k', p') ∧
  (∃ x k'', name.Salt.sealed k' kid share fresh = .ok (.Ok x, k'')) ∧ keys.Keys.encode k' = .ok b ∧
  sealed.load b.val.deref p = .ok (.Ok k', p') ∧ ∃ o q o', Lives o q ∧ sealed.load b.val.deref o = .ok (.Err .Used, o')

end Refine.SeedEngine.Seal
