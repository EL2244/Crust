import Sylvanite.Spec.Final.RedPassword
import Sylvanite.Spec.Final.RedSlim
/-!
Password guessing when all stolen outputs are under one key, and the adversary that corrupts all
keys but one at the start. Its keys come from fresh seeds, and it refuses to corrupt the remaining
key.
-/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- The stolen outputs of keys that exist are all under one key number. -/
def OneKey (b : Book) (stolen : List (ℕ × Bytes)) : Prop :=
  ∀ k ∈ stolen, ∀ k' ∈ stolen, k.1 < b.keys → k'.1 < b.keys → k.1 = k'.1

open Classical in
noncomputable def named₁ (g : ℕ) (p : ℝ≥0∞) (o : Bytes × S.Victim) : Bool :=
  S.named g p o && decide (OneKey o.2.book o.2.stolen)

/-- The game `pw`, won only if `OneKey` holds at the end. -/
noncomputable def pwAdv₁ (g : ℕ) (p : ℝ≥0∞) (A : M.Adv Pw (Pw.Ans Leak) Bytes) : ℝ≥0∞ :=
  S.real (S.named₁ g p <$> wrap S.victim A {}) true

/-- The adversary of the simulation game. -/
noncomputable def pwEnv₁ (g : ℕ) (p : ℝ≥0∞) (A : M.Adv Pw (Pw.Ans Leak) Bytes) : Env M Leak Bool :=
  (fun o => S.named₁ g p (o.1, o.2.1)) <$> wrap S.outerVictim A ({}, {})

/-- Which key numbers were announced with a key, and the labels used. -/
structure Focus where
  live : List Bool := []
  labels : List (ℕ × Bytes) := []

section
variable {G : Type} {RG : G → Type} (c : ∀ q : Srv, M.Adv G RG (q.Ans Leak))

/-- Runs `a` if key `i` was announced, and answers `d` otherwise. -/
def Focus.on {β} (s : Focus) (i : ℕ) (a : M.Adv G RG β) (d : β) : M.Adv G RG (β × Focus) :=
  if s.live.getD i false then (·, s) <$> a else pure (d, s)

/-- The number to use for key `i`; `u` is absent. -/
def Focus.at (s : Focus) (u i : ℕ) : ℕ := if s.live.getD i false then i else u

/-- Calls at the servers, made by `c`. `made` holds the keys and `secs` the secrets of the corrupt
ones. -/
def focusSrv (u : ℕ) (made : List (Given Leak)) (secs : List (ℕ × Option Bytes)) :
    ∀ q : Srv, Focus → M.Adv G RG (q.Ans Leak × Focus)
  | .key src, s =>
    let r := if src.any (· ∈ s.labels) then ([], none) else made.getD s.live.length ([], none)
    pure (r, ⟨s.live ++ [r.2.isSome], src.toList ++ s.labels⟩)
  | .corrupt i, s => pure (if s.live.getD i false then (secs.lookup i).join else none, s)
  | .upkeep i, s => s.on i (c (.upkeep i)) ([], none)
  | .eval i t r, s => s.on i (c (.eval i t r)) ([], none)
  | .value i t x, s => s.on i (c (.value i t x)) ([], none)
  | .check i t x y, s => s.on i (c (.check i t x y)) ([], false)
  | .session i t xs b, s => s.on i (c (.session i t xs b)) ([], none, none, none)
  | .start i t xs, s => (·, s) <$> c (.start (s.at u i) t xs)
  | .finish j r, s => (·, s) <$> c (.finish j r)

def keysBy : ℕ → M.Adv G RG (List (Given Leak))
  | 0 => pure []
  | u + 1 => do let ks ← keysBy u; (fun r => ks ++ [r]) <$> c (.key none)

/-- The key numbers below `u` other than `n`. -/
def butOne (u n : ℕ) : List ℕ := (List.range u).filter (· ≠ n)

/-- Makes `u` keys, corrupts all but number `n`, and goes on with the keys and secrets. -/
def opening {β} (u n : ℕ) (k : List (Given Leak) → List (ℕ × Option Bytes) → M.Adv G RG β) :
    M.Adv G RG β := do
  let made ← keysBy c u
  let secs ← (butOne u n).mapM fun j => c (.corrupt j)
  k made ((butOne u n).zip secs)
end

def pwCall (q : Pw) : M.Adv Pw (Pw.Ans Leak) (q.Ans Leak) := call (RG := Pw.Ans Leak) q

def focusStep (u : ℕ) (made : List (Given Leak)) (secs : List (ℕ × Option Bytes)) :
    ∀ q : Pw, Focus → M.Adv Pw (Pw.Ans Leak) (q.Ans Leak × Focus)
  | .srv q, s => focusSrv (fun q => pwCall (.srv q)) u made secs q s
  | .steal i t, s => s.on i (pwCall (.steal i t)) ([], none)
  | .watch i t, s => s.on i (pwCall (.watch i t)) ([], none, none, none)
  | .start i t, s => (·, s) <$> pwCall (.start (s.at u i) t)
  | q, s => (·, s) <$> pwCall q

/-- The guesser `B` with all keys but number `n` corrupt from the start. -/
def focus (u n : ℕ) (B : M.Adv Pw (Pw.Ans Leak) Bytes) : M.Adv Pw (Pw.Ans Leak) Bytes :=
  opening (fun q => pwCall (.srv q)) u n fun made secs =>
    Prod.fst <$> wrap (focusStep u made secs) B {}

/-- The same for an adversary at the servers. -/
def focusS {α} (u n : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) : M.Adv Srv (Srv.Ans Leak) α :=
  opening srv u n fun made secs => Prod.fst <$> wrap (focusSrv srv u made secs) A {}

end Sylvanite.Final.Scheme
