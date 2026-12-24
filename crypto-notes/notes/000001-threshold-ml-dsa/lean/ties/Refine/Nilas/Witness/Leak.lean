import Refine.Nilas.Statement.Leak
import Refine.Nilas.Witness.SeedControl
/-!
# The game with leaks can be played and won, and leaked runs must be left out of the win

An honest session passes while one of its runs leaks before each move. A forger under keys that bind nothing wins after a Leak of a
run that did not finish. And two Leaks before Open give a forgery under each identity scheme that serves, with nobody corrupted.
-/
noncomputable section
namespace Refine.Nilas.Leaky
open Aeneas Aeneas.Std Common Rust nilas ShortLived.Witness
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few forger mainTerms
open Refine.Nilas.Seeded (Paired vouching)
variable {Y : Setting}

def act (x : Code.Move Y) : Prog (Move Y) Reply x.Reply := call (R := Reply) (.inl x)
def leak (ℓ : ℕ) : Prog (Move Y) Reply (Option (Dig × Draws)) := call (R := Reply) (.inr ℓ)
/-- The program `p`, with a Leak of run 0 before each move and at the end. -/
def leaking {α : Type} (p : Prog (Code.Move Y) Code.Move.Reply α) : Prog (Move Y) Reply (α × Option (Dig × Draws)) := do
  let r ← p.via fun x => leak 0 >>= fun _ => act x
  pure (r, ← leak 0)
/-- **A run through the host.** As `Code.HostRuns`, with these Leaks. Both parties reply at each step, and the last Leak shows the lasting
secret and the draws that the corruption showed. -/
def LeakRuns : Prop := ∀ row, let Y : Setting := ⟨2, row, laxApart, .MlDsa87⟩
  Y.Ok → Nonempty (Calls Y) ∧ ∀ (C : Calls Y) g (a : Rho × Mat) c₀ c₁, a.1 ≠ 0 → c₀.1 ≠ c₁.1 →
    ∃ ps, [c₀, c₁].mapM (@enrol (C.X (C.O g a)) Y.ids) = some ps ∧
      ∀ r ∈ (Common.fixed g ((leaking (honest Y (a, ps.map Party.key))).serve (host C.X (C.O g a))
        (⟨ps, [], fun _ => none, 0, [], false, []⟩, []))).support,
        (∀ x ∈ r.1.1.1, ∃ v, x = some (.Ok v)) ∧ r.2.1.broke = false ∧ r.2.1.log.length = 2 ∧ 0 ∈ r.2.2 ∧
        ∃ kept coins share nonces, r.1.1.2 = some (kept, [coins], [(share, nonces)]) ∧
          r.1.2 = some (kept.lasting, share, nonces) ∧ (nonces 0).isSome

/-- The forger of `Witness/Control.lean`, after an Offer of party 0 and a Leak of that run. -/
def afterLeak (T : ℕ) (row : ShortLived.Row) : Adversary (laxly T row) := fun i => do
  let _ ← act (.offer 0 (slice (listBytes T)) 1#u8); let _ ← leak 0
  (laxForger T row i).via act
/-- **The game can be won after a Leak.** Under keys that bind nothing this forger has the first win for sure. In this game of one
party it never has the second, which counts the leaked party as corrupt. On each path its Leak is answered, all calls return, nobody is corrupted and the verifier
passes the forgery. -/
def WinsAfterLeak : Prop := ∀ (T : ℕ) (row : ShortLived.Row), let Y : Setting := ⟨T, row, lax, .MlDsa87⟩
  2 ≤ T → Y.Ok → Moves (afterLeak T row) 2 1 1 ∧ ∃ C : Calls Y, chance false C.toOutside 1 (afterLeak T row) = 1 ∧
    chance true C.toOutside 1 (afterLeak T row) = 0 ∧
    ∀ g a c, ∃ x, @enrol (C.X (C.O g a)) Y.ids c = some x ∧ ∀ r ∈ (Common.fixed g ((afterLeak T row (a, [x.key])).serve
      (host C.X (C.O g a)) (⟨[x], [], fun _ => none, 0, [], false, []⟩, []))).support,
      r.2.2 = [0] ∧ r.2.1.broke = false ∧ r.2.1.corrupt = [] ∧ ∃ v, @verdict (C.X (C.O g a)) r.1 = some (some v)

/-- The adversary that leaks both runs after Offer, reads the openings, and sends the sum of the turned pads as the sum of Open. -/
def burglar (Y : Setting) : Adversary Y := fun i => do
  let L : Nilas.Committee Bytes := ⟨2, 2, 0, [i.2.getD 0 [], i.2.getD 1 []]⟩
  let list := slice (encodeList Y.set L); let τ := terms Witness.plainTerms
  let h ← act (.point (.list L))
  let _ ← act (.offer 0 list 1#u8); let _ ← act (.offer 1 list 2#u8)
  let l₁ ← leak 0; let l₂ ← leak 1
  let u₁ := (Y.shareFrom (l₁.elim 0 (·.2.1.2))).2; let u₂ := (Y.shareFrom (l₂.elim 0 (·.2.1.2))).2
  let c₁ ← act (.point (.share h 1 u₁)); let c₂ ← act (.point (.share h 2 u₂)); let ds := [c₁.1, c₂.1]
  let kid ← act (.point (.key h [1, 2] ds 0 τ)); let r ← act (.point (.turn kid))
  let opening := slice (τ.bytes ++ (byteList [1, 2] ++ (joined ds ++ (List.ofFn (0 : Nilas.Salt) ++
    bodyBytes (Nilas.turned r [c₁.2, c₂.2])))))
  let _ ← act (.open 0 opening Witness.plainTerms); let _ ← act (.open 1 opening Witness.plainTerms)
  let f₁ ← act (.finish 0 (slice (List.ofFn u₁ ++ List.ofFn u₂))); let f₂ ← act (.finish 1 (slice (List.ofFn u₁ ++ List.ofFn u₂)))
  let σ ← zeroSig (fun x => act (.point (.h x))) i.1 (Nilas.formatted [] [])
  pure ⟨list, slice (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of i.1 0).encode ++ τ.bytes ++ [got f₁, got f₂].flatten), 0#u64,
    slice [], slice [], [slice (Fips204.encodeSig σ)]⟩
/-- **Leaked runs must be left out.** Under each identity scheme that serves (`Seeded.ControlLives` meets the premises), on each path where
the two keys differ, all calls return, nobody is corrupted and nothing is approved. Where both vouches are given, the
crate's verifier passes the forgery, and it wins by the test that counts corruptions alone. Both are given with the chance that Sign returns
on this one string under both keys, on fresh coins. No claim bounds this chance for FIPS 204 with bounded loops on random tables. -/
def LeaksMustCount : Prop := ∀ (Y : Setting) (C : Outside Y), Y.T = 2 → Y.Ok → Y.ids ≠ .MlDsa44 → Moves (burglar Y) 8 2 1 ∧
  ∀ g a s₀ s₁ l₀ l₁ i₀ i₁, let O := C.O g a; let x₀ : Party := ⟨s₀, l₀, some i₀⟩; let x₁ : Party := ⟨s₁, l₁, some i₁⟩
    let played := Common.fixed g ((burglar Y (a, [x₀.key, x₁.key])).serve (host C.X O)
      (⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩, []))
    Paired C g a s₀ s₁ i₀ i₁ →
    (∀ r ∈ played.support, r.2.1.broke = false ∧ r.2.1.corrupt = [] ∧ r.2.1.log = [] ∧ r.2.2 = [1, 0] ∧
      (r.2.1.coins.length = 2 → (∃ v, @verdict (C.X O) r.1 = some (some v)) ∧ @wins Y (C.X O) r.1 r.2.1)) ∧
    played.map (·.2.1.coins.length = 2) = vouching C g a i₀ i₁
end Refine.Nilas.Leaky
