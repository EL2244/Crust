import Refine.Nilas.Witness.Control
import Refine.Nilas.Witness.Run
/-!
# An honest run through the host of the game on the code

The program below is an adversary of the game that plays an honest coordinator. It leads two parties through key generation
and one signing session, by the moves of the game alone, and then corrupts the first. So each arm of `Code.host` that runs a
step of a party is passed with a reply, the log records the approvals, and a corruption shows the draws.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Common Rust nilas
variable {Y : Setting}

def move (x : Move Y) : Prog (Move Y) Move.Reply x.Reply := call x
/-- The bytes of a reply. -/
def got : Said → Bytes | some (.Ok v) => v | _ => []
/-- The coordinator for a list of two keys with threshold two, the empty message and salts of zeros. It returns the twelve
replies of the parties and what the corruption shows. -/
def honest (Y : Setting) (i : (Rho × Mat) × List Bytes) :
    Prog (Move Y) Move.Reply (List Said × Option (Kept × List Coins × List (Drawn × (ℕ → Option Drawn)))) := do
  let L : Nilas.Committee Bytes := ⟨2, 2, 0, i.2⟩; let list := slice (encodeList Y.set L); let τ := terms Witness.plainTerms
  let o₁ ← move (.offer 0 list 1#u8); let o₂ ← move (.offer 1 list 2#u8)
  let offers := [offerOf (got o₁), offerOf (got o₂)]; let ds := offers.map (·.1)
  let h ← move (.point (.list L)); let kid ← move (.point (.key h [1, 2] ds 0 τ)); let r ← move (.point (.turn kid))
  let sum := Nilas.turned r (offers.map (·.2))
  let opening := slice (τ.bytes ++ (byteList [1, 2] ++ (joined ds ++ (List.ofFn (0 : Nilas.Salt) ++ bodyBytes sum))))
  let p₁ ← move (.open 0 opening Witness.plainTerms); let p₂ ← move (.open 1 opening Witness.plainTerms)
  let f₁ ← move (.finish 0 (slice (got p₁ ++ got p₂))); let f₂ ← move (.finish 1 (slice (got p₁ ++ got p₂)))
  let c₁ ← move (.commit 0); let c₂ ← move (.commit 1)
  let u₁ ← move (.point (.share h 1 (fix 48 (got p₁)))); let u₂ ← move (.point (.share h 2 (fix 48 (got p₂))))
  let mu ← digest (fun x => move (.point (.h x))) (PK.of i.1 (sum - Nilas.turned r [u₁.2, u₂.2])) (Nilas.formatted [] [])
  let nonces := [commitmentOf Y.row.b (got c₁), commitmentOf Y.row.b (got c₂)]; let ds' := nonces.map (·.1)
  let g ← move (.point (.spin kid mu 0 ds'))
  let message := slice (List.ofFn (0 : Nilas.Salt) ++ joined ds' ++ padBytes (Nilas.turned g (nonces.map (·.2))) ++ [0])
  let v₁ ← move (.reveal 0 0 message (slice []) (slice [])); let v₂ ← move (.reveal 1 0 message (slice []) (slice []))
  let z₁ ← move (.answer 0 0 (slice (got v₁ ++ got v₂))); let z₂ ← move (.answer 1 0 (slice (got v₁ ++ got v₂)))
  let shown ← move (.corrupt 0)
  pure ([o₁, o₂, p₁, p₂, f₁, f₂, c₁, c₂, v₁, v₂, z₁, z₂], shown)

/-- A key that holds its seed, and the scheme that binds nothing with such keys. -/
def seedKey (s : Coins) : Bytes := List.ofFn (0 : Rho) ++ (List.ofFn s ++ .replicate 2528 0)
def laxApart : Keys := { lax with keygen := fun s => pure (some (seedKey s, [])) }
/-- **A run through the host.** Under keys that bind nothing, calls that meet the laws exist. For all of them, all tables, each seed
of the matrix other than that of the keys, two seeds that differ and all draws, both parties get an identity and reply at each step. No call
fails, the log holds two approvals, and the corruption shows the coins of one vouch and one run with the draw of its one nonce. -/
def HostRuns : Prop := ∀ row, let Y : Setting := ⟨2, row, laxApart, .MlDsa87⟩
  Y.Ok → Nonempty (Calls Y) ∧ ∀ (C : Calls Y) g (a : Rho × Mat) c₀ c₁, a.1 ≠ 0 → c₀.1 ≠ c₁.1 →
    ∃ ps, [c₀, c₁].mapM (@enrol (C.X (C.O g a)) Y.ids) = some ps ∧
      ∀ r ∈ (Common.fixed g ((honest Y (a, ps.map Party.key)).serve (host C.X (C.O g a))
        ⟨ps, [], fun _ => none, 0, [], false, []⟩)).support,
        (∀ x ∈ r.1.1, ∃ v, x = some (.Ok v)) ∧ r.2.broke = false ∧ r.2.log.length = 2 ∧
        ∃ kept coins share nonces, r.1.2 = some (kept, [coins], [(share, nonces)]) ∧ (nonces 0).isSome ∧ nonces 1 = none
end Refine.Nilas.Code
