import Ogive.Statement.Adaptive.Base
/-! # Three signers under adaptive corruption: the game and the reduction

*The key.* Each piece is one draw, and Deal shows the images of all pieces. If a party is corrupt at Deal, the adversary names the pieces that it holds, as in the
static game. *The pool.* The second toss deals all kits, and a party keeps the masks and pieces of its own groups. If a party is corrupt at this toss, the adversary names
those of its groups. *The cap* counts the attempts of all tossed pools, as in the static game. For real pools it must count each pool on which two parties have sent Show. A party
that is corrupted before the second toss counts as corrupt for the whole making of this pool, and one that is corrupted after it as honest there. -/
noncomputable section
namespace Ogive.Three.Adaptive
open Classical Finset Function Common Ogive.Adaptive
variable {Γ : Setting}

/-! ## One party -/
/-- The party that a request addresses. The first three moves address none. -/
def party : Move Γ → Γ.Party
  | .deal _ | .pool .. | .toss .. => Γ.u
  | .keep i _ | .commit i .. | .open i .. | .take i .. | .list i _ | .score i .. | .release i .. | .reclaim i .. => i
/-- The moves that a single party answers on its keeper. -/
def Asks : Move Γ → Prop | .deal _ | .pool .. | .toss .. | .keep .. => False | _ => True
/-- What the party i holds of the key. -/
def held (A : Mat) (i : Γ.Party) (s : Γ.Party → Pair) : Γ.Party → Pair := update s i (standIn (image A (s i)))
/-- The masks and pieces of the groups of i, and zero for the others. -/
def mine (i : Γ.Party) (S : Seats Γ) (x : Named Γ) : Named Γ :=
  ⟨fun n g => if i ∈ S.group g then x.mask n g else 0, fun n g => if i ∈ S.group g then x.piece n g else 0⟩
/-- Keep, at the party i. -/
def keep (i : Γ.Party) (pid : Hash) (k : Keeper (Γ.beside i)) : Option (Making Γ) → Keeper (Γ.beside i)
  | some ⟨S, J, J', some (toss, x)⟩ => if h : ∃ p, S p = i then k.keep pid ⟨S, h.choose, toss, J, 0, J', 0, (mine i S x).recast i⟩ else k
  | _ => k
/-- The answer of the static game to a request for the party u, on what u holds of the key and on its keeper. It gives the reply, the keeper and the List that
was answered, if any. -/
def alone (a : Rho × Mat) (key : Option (Γ.Party → Pair)) (k : Keeper Γ) (m : Move Γ) : Code Γ (m.Reply × Keeper Γ × List (Entry .three Γ)) :=
  (fun r => (r.1, r.2.keepers Γ.u, r.2.log)) <$> Three.answer a none m ⟨true, key, fun _ => none, 0, fun _ => k, []⟩
/-- What a corruption shows: what the party holds of the key, its keeper, and its masks and pieces in all tossed pools. -/
structure Secret (i : Γ.Party) where (key : Option (Γ.Party → Pair)) (keeper : Keeper (Γ.beside i)) (kits : Hash → Option (Named Γ))
def kitsOf (i : Γ.Party) (making : Hash → Option (Making Γ)) (pid : Hash) : Option (Named Γ) :=
  (making pid).bind fun P => P.tossed.map fun y => mine i P.S y.2

/-! ## Kits -/
/-- The masks and the pieces of one kit, by group. -/
abbrev Kit (Γ : Setting) := (Fin 3 → Γ.ρ.Circle) × (Fin 3 → Γ.ρ.Circle → ZMod 2)
/-- 4,096 kits, the most that a pool holds. -/
def listed (y : Fin 4096 → Kit Γ) : Named Γ :=
  ⟨fun n => if h : n < 4096 then (y ⟨n, h⟩).1 else 0, fun n => if h : n < 4096 then (y ⟨n, h⟩).2 else 0⟩
/-- One kit. The groups that hid marks take uniform values and the others those of x, and the first marked group completes the sums. -/
def kit (hid : Fin 3 → Prop) (x : Kit Γ) : PMF (Kit Γ) := do
  let E ← Γ.D.kit; let y ← unif (Kit Γ)
  let r (g : Fin 3) := if hid g then y.1 g else x.1 g
  let b (g : Fin 3) := if hid g then y.2 g else x.2 g
  let l : Fin 3 := if hid 0 then 0 else if hid 1 then 1 else 2
  pure (r, update b l fun v => Γ.ρ.verdict E (∑ g, r g) v + b (l + 1) v + b (l + 2) v)
def kits (bad : Option Γ.Party) (S : Seats Γ) (x : Named Γ) : PMF (Named Γ) :=
  listed <$> each 4096 fun n => kit (fun g => ∀ v ∈ bad, v ∉ S.group g) (x.mask n, x.piece n)

/-! ## The game -/
/-- Deal, the other moves of the static game, and a corruption. -/
inductive Act (Γ : Setting) | deal (rest : Γ.Party → Pair) | move (m : Move Γ) | corrupt (i : Γ.Party)
abbrev Act.Reply : Act Γ → Type | deal _ => Option (Γ.Party → Vec 6 Fq) | move m => m.Reply | corrupt i => Option (Secret i)
abbrev Reply (Γ : Setting) : Ora .three Γ ⊕ Act Γ → Type := Two Ora.Reply Act.Reply
abbrev Adversary (Γ : Setting) := Rho × Mat → Prog (Ora .three Γ ⊕ Act Γ) (Reply Γ) Forgery
/-- The state of the static game with the corrupt party. A tossed pool holds its whole kits. The keeper of the corrupt party is empty. -/
structure State (Γ : Setting) where
  (bad : Option Γ.Party) (dealt : Bool) (key : Option (Γ.Party → Pair)) (making : Hash → Option (Making Γ)) (attempts : ℕ)
  (keepers : (i : Γ.Party) → Keeper (Γ.beside i)) (log : List (Entry .three Γ))
def State.start : State Γ := ⟨none, false, none, fun _ => none, 0, fun _ => .empty, []⟩
/-- The answers, for the seed and matrix a and the drawn pieces x. A second corruption is refused. -/
def answer (a : Rho × Mat) (x : Γ.Party → Option Pair) : (c : Act Γ) → State Γ → Code Γ (c.Reply × State Γ)
  | .deal rest, σ => pure <| if σ.dealt then (none, σ) else
    let s (v : Γ.Party) := if ∀ u ∈ σ.bad, u = v then x v else some (rest v)
    let key := if ∀ v, (s v).isSome then some fun v => (s v).getD 0 else none
    (key.map fun s v => image a.2 (s v), { σ with dealt := true, key := key.filter (Checked ·) })
  | .corrupt i, σ => pure <| if σ.bad.isSome then (none, σ) else
    (some ⟨σ.key.map (held a.2 i), σ.keepers i, kitsOf i σ.making⟩, { σ with bad := some i, keepers := update σ.keepers i .empty })
  | .move (.deal _), σ => pure (none, σ)
  | .move (.pool S J J'), σ => if σ.key.isSome ∧ Sized S J J' then
      (fun pid => (some pid, { σ with making := update σ.making pid (σ.making pid <|> some ⟨S, J, J', none⟩) })) <$> sample (unif Hash)
    else pure (none, σ)
  | .move (.toss pid named), σ => ((σ.making pid).filter fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa).elim (pure (none, σ)) fun P => do
    let y ← sample (kits σ.bad P.S named); let toss ← sample (unif Hash)
    pure (some toss, { σ with making := update σ.making pid (some { P with tossed := some (toss, y) }), attempts := σ.attempts + P.J })
  | .move (.keep i pid), σ => pure ((), if i ∈ σ.bad then σ else { σ with keepers := update σ.keepers i (keep i pid (σ.keepers i) (σ.making pid)) })
  | .move m, σ => let i := party m
    (fun r => (m.back i r.1, { σ with keepers := update σ.keepers i r.2.1, log := r.2.2.map (Entry.recast (Γ := Γ.beside i) Γ.u) ++ σ.log })) <$>
      byParty i (alone (Γ := Γ.beside i) a (σ.key.map (held a.2 i)) (σ.keepers i) (m.recast i))
/-- **The adaptive game.** The party u of the setting is not read. -/
def game (new : Aim .three Γ) : Game (Rho × Mat) (Reply Γ) Forgery :=
  .on Ora.law (do let a ← sample (unif (Rho × Mat)); let x ← sample (each Γ.N fun _ => Γ.D.piece); pure (a, a, x, (State.start : State Γ)))
    (fun | .inl z, (a, x, σ) => (·, a, x, σ) <$> shown σ.bad z
         | .inr c, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x c σ)
    fun o (a, _, σ) => σ.key.elim (pure false) fun s => wins (new σ.bad) (.of a (vector a.2 s)) σ.log o

/-! ## The reduction -/
section Guess
variable (u : Γ.Party)
/-- Whether u is corrupted, what it holds of the key, the pools in the making with the values named below, and its keeper. -/
structure Kept where (gone : Bool) (key : Option (Γ.Party → Pair)) (making : Hash → Option (Making Γ)) (keeper : Keeper (Γ.beside u))
abbrev Below := Prog (Ora .three (Γ.beside u) ⊕ Move (Γ.beside u)) (Three.Reply (Γ.beside u))
def down (m : Move Γ) : Below u m.Reply := m.back u <$> call (R := Three.Reply _) (.inr (m.recast u))
/-- Until u is corrupted, the reduction names drawn pieces at Deal and uniform masks and pieces at a toss, and it runs the steps of u. It passes all else down. It answers
none to the corruption of another party and goes on, and the proof reads nothing of such a run. -/
def reach (a : Rho × Mat) (x : Γ.Party → Option Pair) : (c : Act Γ) → Kept u → Below u (c.Reply × Kept u)
  | .deal rest, k => let rest := if k.gone then rest else fun v => (x v).getD 0
    (fun t => let key := t.map fun t => update rest u (standIn t)
      (key.map fun s v => image a.2 (s v), { k with key := k.key <|> key })) <$> down u (.deal rest)
  | .corrupt i, k => pure <| if h : i = u ∧ ¬ k.gone then (some ⟨k.key, h.1 ▸ k.keeper, kitsOf i k.making⟩, { k with gone := true }) else (none, k)
  | .move (.deal _), k => pure (none, k)
  | .move (.pool S J J'), k => (fun r => (r, r.elim k fun pid =>
      { k with making := update k.making pid (k.making pid <|> some ⟨S, J, J', none⟩) })) <$> down u (.pool S J J')
  | .move (.toss pid named), k => do
    let y ← if k.gone then pure named else listed <$> sample (unif _)
    (fun r => (r, r.elim k fun toss => { k with making := update k.making pid ((k.making pid).map ({ · with tossed := some (toss, y) })) })) <$>
      down u (.toss pid y)
  | .move (.keep i pid), k => if i = u ∧ ¬ k.gone then pure ((), { k with keeper := keep u pid k.keeper (k.making pid) }) else (·, k) <$> down u (.keep i pid)
  | .move m, k => if party m = u ∧ ¬ k.gone then (fun r => (m.back u r.1, { k with keeper := r.2.1 })) <$> here (alone (Γ := Γ.beside u) a k.key k.keeper (m.recast u))
    else (·, k) <$> down u m
/-- **The reduction for the guess u.** It runs the adversary once. -/
def guess (𝒜 : Adversary Γ) : Three.Adversary (Γ.beside u) := fun a => do
  let x ← sample (each Γ.N fun _ => Γ.D.piece)
  Prod.fst <$> (𝒜 a).serve (fun | .inl z, (k : Kept u) => (·, k) <$> passed u k.gone z | .inr c, k => reach u a x c k) ⟨false, none, fun _ => none, .empty⟩
end Guess
end Ogive.Three.Adaptive
