import Ogive.Statement.Adaptive.Base
/-! # Two pairs under adaptive corruption: the game and the reduction

*The key.* The piece of each team is one draw, and Deal shows both images. If a party is corrupt at Deal, the adversary names the piece of its team, as in the static
game. *The cap* counts the attempts of blocks on which a party sent Open while it was honest. So it also counts those that only u opened. The static game below the reduction
does not count these. The reduction keeps the larger count, and it refuses an Open that would pass the cap. -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Ogive.Adaptive
variable {slots : Bool} {Γ : Setting}

/-! ## One party -/
/-- The party that a request addresses. Deal and Keep name none. -/
def party : Move slots Γ → Γ.Party
  | .deal _ | .keep .. => Γ.u
  | .toss i .. | .commit i .. | .open i .. | .take i .. | .list i _ | .flags i .. | .call i .. => i
/-- The moves that a single party answers on its keeper. -/
def Asks : Move slots Γ → Prop | .deal _ | .toss .. | .keep .. => False | _ => True
/-- The group whose piece the party i lacks, and what i holds of the key. -/
abbrev lacked (i : Γ.Party) : Fin 2 := hidden (Γ.beside i)
def held (A : Mat) (i : Γ.Party) (s : Fin 2 → Pair) : Fin 2 → Pair := update s (lacked i) (standIn (image A (s (lacked i))))
/-- The party of a run of Toss, and the pool that it keeps from this run. -/
abbrev owner (x : Tossed slots Γ) : Γ.Party := x.S x.p
def kept (i : Γ.Party) (x : Tossed slots Γ) (pid : Hash) : Pool slots (Γ.beside i) := ⟨x.S, x.p, pid, x.J, 0, ⟨none⟩⟩
/-- The answer of the static game to a request for the party u, on what u holds of the key, the attempts counted so far and its keeper. It gives the reply, the keeper,
the List that was answered, if any, and the attempts. -/
def alone (a : Rho × Mat) (key : Option (Fin 2 → Pair)) (count : Finset (Hash × ℕ)) (k : Keeper slots Γ) (m : Move slots Γ) :
    Code slots Γ (m.Reply × Keeper slots Γ × List (Entry (.pairs slots) Γ) × Finset (Hash × ℕ)) :=
  (fun r => (r.1, r.2.keepers Γ.u, r.2.log, r.2.attempts)) <$> Pairs.answer a none m ⟨true, key, [], count, fun _ => k, []⟩
/-- What a corruption shows: what the party holds of the key, its keeper, and its open runs of Toss by number. -/
structure Secret (slots : Bool) (i : Γ.Party) where
  (key : Option (Fin 2 → Pair)) (keeper : Keeper slots (Γ.beside i)) (runs : List (Option (Tossed slots Γ)))
def runsOf (i : Γ.Party) (runs : List (Option (Tossed slots Γ))) : List (Option (Tossed slots Γ)) := runs.map (·.filter (owner · = i))

/-! ## The game -/
/-- Deal, the other moves of the static game, and a corruption. -/
inductive Act (slots : Bool) (Γ : Setting) | deal (rest : Pair) | move (m : Move slots Γ) | corrupt (i : Γ.Party)
abbrev Act.Reply : Act slots Γ → Type | deal _ => Option (Fin 2 → Vec 6 Fq) | move m => m.Reply | corrupt i => Option (Secret slots i)
abbrev Reply (slots : Bool) (Γ : Setting) : Ora (.pairs slots) Γ ⊕ Act slots Γ → Type := Two Ora.Reply Act.Reply
abbrev Adversary (slots : Bool) (Γ : Setting) := Rho × Mat → Prog (Ora (.pairs slots) Γ ⊕ Act slots Γ) (Reply slots Γ) Forgery
/-- The state of the static game with the corrupt party, whose keeper is empty. -/
structure State (slots : Bool) (Γ : Setting) where
  (bad : Option Γ.Party) (dealt : Bool) (key : Option (Fin 2 → Pair)) (runs : List (Option (Tossed slots Γ))) (attempts : Finset (Hash × ℕ))
  (keepers : (i : Γ.Party) → Keeper slots (Γ.beside i)) (log : List (Entry (.pairs slots) Γ))
def State.start : State slots Γ := ⟨none, false, none, [], ∅, fun _ => .empty, []⟩
/-- The answers, for the seed and matrix a and the drawn pieces x. A second corruption is refused. -/
def answer (a : Rho × Mat) (x : Fin 2 → Option Pair) : (c : Act slots Γ) → State slots Γ → Code slots Γ (c.Reply × State slots Γ)
  | .deal rest, σ => pure <| if σ.dealt then (none, σ) else
    let s (g : Fin 2) := if ∀ u ∈ σ.bad, lacked u = g then x g else some rest
    let key := if ∀ g, (s g).isSome then some fun g => (s g).getD 0 else none
    (key.map fun s g => image a.2 (s g), { σ with dealt := true, key := key.filter fun s => ∀ g, Γ.ρ.Checked (s g) })
  | .corrupt i, σ => pure <| if σ.bad.isSome then (none, σ) else
    (some ⟨σ.key.map (held a.2 i), σ.keepers i, runsOf i σ.runs⟩, { σ with bad := some i, keepers := update σ.keepers i .empty })
  | .move (.deal _), σ => pure (none, σ)
  | .move (.toss i S J), σ => if h : σ.key.isSome ∧ i ∉ σ.bad ∧ Seated _ S ∧ 1 ≤ J ∧ J ≤ 4096 ∧ ∃ p, S p = i then
      (fun r => (some r, { σ with runs := σ.runs ++ [some ⟨S, h.2.2.2.2.2.choose, J, r⟩] })) <$> sample (unif Salt)
    else pure (none, σ)
  | .move (.keep h r), σ => let σ' := { σ with runs := σ.runs.set h none }
    ((σ.runs[h]?.join).filter fun y => r y.p = y.r ∧ owner y ∉ σ.bad).elim (pure ((), σ')) fun y =>
      (fun pid => ((), { σ' with keepers := update σ.keepers (owner y) ((σ.keepers _).keep pid (kept _ y pid)) })) <$> H (.pool y.S y.J r)
  | .move m, σ => let i := party m
    (fun r => (m.back i r.1, { σ with
        keepers := update σ.keepers i r.2.1, log := r.2.2.1.map (Entry.recast (Γ := Γ.beside i) Γ.u) ++ σ.log, attempts := r.2.2.2 })) <$>
      byParty i (alone (Γ := Γ.beside i) a (σ.key.map (held a.2 i)) σ.attempts (σ.keepers i) (m.recast i))
/-- **The adaptive game.** The party u of the setting is not read. -/
def game (new : Aim (.pairs slots) Γ) : Game (Rho × Mat) (Reply slots Γ) Forgery :=
  .on Ora.law (do let a ← sample (unif (Rho × Mat)); let x ← sample (each 2 fun _ => Γ.D.piece); pure (a, a, x, (State.start : State slots Γ)))
    (fun | .inl z, (a, x, σ) => (·, a, x, σ) <$> shown σ.bad z
         | .inr c, (a, x, σ) => (fun r => (r.1, a, x, r.2)) <$> answer a x c σ)
    fun o (a, _, σ) => σ.key.elim (pure false) fun s => wins (new σ.bad) (.of a (vector a.2 s)) σ.log o

/-! ## The reduction -/
section Guess
variable (u : Γ.Party)
/-- Whether u is corrupted, what it holds of the key, the runs of Toss and the count of attempts of the adaptive game, which the replies show, and the keeper of u. -/
structure Kept (slots : Bool) where
  (gone : Bool) (key : Option (Fin 2 → Pair)) (runs : List (Option (Tossed slots Γ))) (attempts : Finset (Hash × ℕ)) (keeper : Keeper slots (Γ.beside u))
abbrev Below (slots : Bool) := Prog (Ora (.pairs slots) (Γ.beside u) ⊕ Move slots (Γ.beside u)) (Pairs.Reply slots (Γ.beside u))
def down (m : Move slots Γ) : Below u slots m.Reply := m.back u <$> Common.call (R := Pairs.Reply slots _) (.inr (m.recast u))
/-- A request that the reduction passes down. It counts the attempts of an Open. -/
def passOn (k : Kept u slots) : (m : Move slots Γ) → Below u slots (m.Reply × Kept u slots)
  | .open i pid b K cm sum link => if #(k.attempts ∪ block pid b K) ≤ Γ.Qa then
      (fun r => (r, if r.isSome then { k with attempts := k.attempts ∪ block pid b K } else k)) <$> down u (.open i pid b K cm sum link)
    else pure (none, k)
  | m => (·, k) <$> down u m
/-- Until u is corrupted, the reduction names a drawn piece at Deal and runs the steps of u. It passes all else down. The fresh bytes of a Toss of u come from a run of
its mate below, which is never kept, so that runs have the same numbers in both games. It answers none to the corruption of
another party and goes on, and the proof reads nothing of such a run. -/
def reach (a : Rho × Mat) (x : Fin 2 → Option Pair) : (c : Act slots Γ) → Kept u slots → Below u slots (c.Reply × Kept u slots)
  | .deal rest, k => let rest := if k.gone then rest else (x (lacked u + 1)).getD 0
    (fun t => let key := t.map fun t => update (fun _ => rest) (lacked u) (standIn t)
      (key.map fun s g => image a.2 (s g), { k with key := k.key <|> key })) <$> down u (.deal rest : Move slots Γ)
  | .corrupt i, k => pure <| if h : i = u ∧ ¬ k.gone then (some ⟨k.key, h.1 ▸ k.keeper, runsOf i k.runs⟩, { k with gone := true }) else (none, k)
  | .move (.deal _), k => pure (none, k)
  | .move (.toss i S J), k => if h : ¬ (i = u ∧ k.gone) ∧ ∃ p, S p = i then
      (fun r => (r, { k with runs := k.runs ++ (r.map fun r => some ⟨S, h.2.choose, J, r⟩).toList })) <$>
        down u (.toss (if i = u then S (mateOf h.2.choose) else i) S J)
    else pure (none, k)
  | .move (.keep h r), k => let k' := { k with runs := k.runs.set h none }
    (k.runs[h]?.join).elim (pure ((), k')) fun y => if owner y ≠ u then (·, k') <$> down u (.keep h r : Move slots Γ) else
      if k.gone ∨ r y.p ≠ y.r then pure ((), k') else
        (fun pid => ((), { k' with keeper := k.keeper.keep pid (kept u y pid) })) <$> here (H (Γ := Γ.beside u) (.pool y.S y.J r))
  | .move m, k => if party m = u ∧ ¬ k.gone then
      (fun r => (m.back u r.1, { k with keeper := r.2.1, attempts := r.2.2.2 })) <$> here (alone (Γ := Γ.beside u) a k.key k.attempts k.keeper (m.recast u))
    else passOn u k m
/-- **The reduction for the guess u.** It runs the adversary once. -/
def guess (𝒜 : Adversary slots Γ) : Pairs.Adversary slots (Γ.beside u) := fun a => do
  let x ← sample (each 2 fun _ => Γ.D.piece)
  Prod.fst <$> (𝒜 a).serve (fun | .inl z, (k : Kept u slots) => (·, k) <$> passed u k.gone z | .inr c, k => reach u a x c k) ⟨false, none, [], ∅, .empty⟩
end Guess
end Ogive.Pairs.Adaptive
