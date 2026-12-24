import Refine.SeedEngine.Statement.Sealed
import Refine.SeedEngine.Statement.Setup
/-! # The start and the end of a sealed set-up, and the start on firm terms

Section 12 of specs/seed-engine.md, and for firm terms section 1 of specs/exact-robust.md. The steps between are those of Statement/Setup. -/
noncomputable section
namespace Refine.SeedEngine.Seal
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (read)

/-- The bytes s_j, from the lasting key, the build, the next number and 64 bytes that need not be secret. -/
def drawn (lasting : Bytes) (t : keys.Terms) (j : ℕ) (q : Process) (fresh : Bytes) : Bytes :=
  read (prf lasting "seed-engine/sealed-setup" (le 1 j ++ termBytes t ++ q.build ++ le 4 q.made ++ fresh)) 0 64
/-- Step 1, and the process after it. A refusal of the plain step takes a number too. No test on zeros reads the fresh or the drawn bytes. -/
def begin (κ : Kem) (t : keys.Terms) (j : ℕ) (kems : List Bytes) (d lasting : Bytes) (q : Process) (fresh : Bytes) :
    Except Abort (Holder × Bytes) × Process :=
  if lasting = zeros 32 ∨ q.Spent then (.error .Order, q)
  else ((start κ t j kems d (drawn lasting t j q fresh)).map fun x =>
    ({ x.1 with mark := fun _ => zeros 64, sealing := some ⟨lasting, q.build, q.made, q.names, fun _ => zeros 64⟩ }, x.2), q.next)
/-- The digest of the holders in firm terms, from the digests of the keys for claims and of the ML-KEM keys. -/
def firmHolders (claims kems : Bytes) : Bytes := digest "seed-engine/firm-holders" (kems ++ claims)

/-- Setup::sealed, for all terms, places and lists of strings under 2^32 bytes each. Setup::beside refuses sealed keys. -/
def Begins : Prop := Words64 →
  (∀ [Ext] (κ : Kem), κ.Serves → ∀ p q, Lives p q → ∀ (t : keys.Terms) (j : Usize) (kems : Slice (alloc.vec.Vec U8))
    (d fresh : Array U8 64#usize) (lasting : Array U8 32#usize), (∀ k ∈ kems.val, k.val.length < 2 ^ 32) →
    let x := begin κ t j.val (owned kems.val) (bytes d.val) (bytes lasting.val) q (bytes fresh.val)
    setup.sealed.Setup.sealed t j kems d (lasting, p) fresh ⦃ r p' => Matches Sent r x.1 ∧ Lives p' x.2 ⦄) ∧
  ∀ first F s, first.«seal».isSome → setup.Setup.beside first F s ⦃ r => r = .Err .Order ⦄
/-- In a sealed run finish returns on all bytes. The keys are sealed under the lasting key, and their count is the last one, so they
draw no salt. -/
def Ends : Prop := Words64 → ∀ s h, Is s h → ∀ z ∈ h.sealing, ∀ reply : Slice U8, setup.Setup.finish s reply ⦃ r =>
  Matches (fun k g => Carries k g ∧ Sealed k ∧ Under k z.lasting ∧ Printed k z.build (2 ^ 64 - 1)) r (h.finish (bytes reply.val)) ⦄
/-- Setup::firm is step 1 on terms that hold the digest of both digests, for lists of under 2^31 strings under 2^32 bytes each. It refuses fresh
bytes that are all zero. -/
def BeginsFirm : Prop :=
  (∀ kems claims : Array U8 64#usize, firm.claims.holders kems claims ⦃ r => bytes r.val = firmHolders (bytes claims.val) (bytes kems.val) ⦄) ∧
  (Words64 → ∀ [Ext] (κ : Kem), κ.Serves → ∀ (t : keys.Terms) (j : Usize) (kems : Slice (alloc.vec.Vec U8))
    (claims d s : Array U8 64#usize), kems.val.length < 2 ^ 31 → (∀ k ∈ kems.val, k.val.length < 2 ^ 32) →
    setup.Setup.firm t j (kems, claims) d s ⦃ r => Matches Sent r (onFresh (bytes s.val) (start κ t j.val (owned kems.val) (bytes d.val)
      (bytes s.val) (firmHolders (bytes claims.val) (holdersOf (owned kems.val))))) ⦄)

/-- All finish under one name. Two holders hold the same pair key and mark, and the same key for each set that both hold. -/
def Agreed (t : keys.Terms) (run : Except Abort (List Stock)) : Prop := ∃ (sid : Bytes) (k : ℕ → Stock),
  run = .ok ((List.range t.n.val).map k) ∧ ∀ j < t.n.val, (k j).terms = t ∧ (k j).me = j ∧ (k j).sid = sid ∧ ∀ l ∈ others t.n.val j,
    (k j).pair l = (k l).pair j ∧ (k j).mark l = (k l).mark j ∧ ∀ u ∈ heldBy t j, u ∈ heldBy t l → (k j).key u = (k l).key u
/-- An honest sealed run passes if no lasting key is zero, each process has a number left, and none holds the name of the run for
its holder. An honest run on firm terms passes too, from step 1, which the call reaches on fresh bytes that are not all zero. -/
def Honest : Prop := ∀ (κ : Kem) (t : keys.Terms) (d fresh : ℕ → Bytes), κ.Sized →
  let kems := (List.range t.n.val).map fun l => κ.key (d l)
  (∀ (lasting : ℕ → Bytes) (q : ℕ → Process), let s j := drawn (lasting j) t j (q j) (fresh j)
    Sound κ t d s id sealedName → (∀ j < t.n.val, lasting j ≠ zeros 32 ∧ ¬ (q j).Spent ∧
      (sealedName (nameOf t kems ((List.range t.n.val).flatMap fun l => saltOf (s l))), j) ∉ (q j).names) →
    Agreed t (played κ t fun j => (begin κ t j kems (d j) (lasting j) (q j) (fresh j)).1)) ∧
  ∀ claims, Sound κ t d fresh (firmHolders claims) →
    Agreed t (played κ t fun j => start κ t j kems (d j) (fresh j) (firmHolders claims (holdersOf kems)))
/-- The premise Sound of both runs can be met on all valid terms, given the digest of the holders. -/
def SetupMet : Prop := ∃ (X : Ext) (κ : Kem) (d : ℕ → Bytes), @Kem.Serves κ X ∧ (∀ j, (d j).length = 64) ∧
  ∀ t : keys.Terms, Valid t → ∀ claims, (∃ h, ∀ s, Sound κ { t with holders := h : keys.Terms } d s id sealedName) ∧
    ∃ h, ∀ s, Sound κ { t with holders := h : keys.Terms } d s (firmHolders claims)

end Refine.SeedEngine.Seal
