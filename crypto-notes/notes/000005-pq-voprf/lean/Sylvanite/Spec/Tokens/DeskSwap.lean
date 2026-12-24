import Sylvanite.Spec.Tokens.DeskIdeal
/-!
Exchanging token clients behind the adversary's back, any number of times. A name has two addresses: where its visits in
this period go, and where all else goes. `visits` exchanges the first, `rest` the second. The clients may have any histories.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model

variable (Λ : Keys.Lists) (D P : ℕ)

/-- Clocks can differ on the period, or it has just begun. -/
def Turn (t : ℕ) : Prop := t % P < 300 ∨ P ≤ t % P + D + 300
/-- Clocks can differ on whether a refill may start, or a pass of the untranslated code over the cells (`desk::opens`). -/
def Gate (t : ℕ) : Prop := ∃ b ∈ [3600, P - 10800, P - 7200], t % P < b ∧ b ≤ t % P + D + 300

instance (t) : Decidable (Turn D P t) := inferInstanceAs (Decidable (_ ∨ _))
instance (t) : Decidable (Gate D P t) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
deriving instance DecidableEq for kind.Kind, accept.Cell, accept.Config, Mem

/-- What visits in this period can show, if there are at most `q`. -/
noncomputable def Mem.now (m : Mem) (q : ℕ∞) : Fin 16 → ℕ∞ := fun i => min (m.purse false i).val q
/-- What refills and later periods can show, but for the lead. -/
def Mem.rest (m : Mem) := (m.tried, m.kept, m.lease, m.purse true)

inductive Swap | ask (q : Query Λ) | visits (n n' : ℕ) (q : ℕ∞) | rest (n n' : ℕ)
abbrev Swap.Ans : Swap Λ → Type | .ask q => Option q.Ans | _ => Bool

/-- For a name: its addresses; whether it was exchanged in this period, and the visits left to it; whether `rest` ever
exchanged it with a name whose clock differs or that is blurred itself; and the number of times that its
refills, and its other objects, were dropped. -/
structure Name where
  (now rest : ℕ)
  veiled : Bool := false
  left : ℕ∞ := ⊤
  blurred : Bool := false
  age : Bool → ℕ := fun _ => 0

/-- Drops the objects, and with `all` also those that refill. -/
def Name.drop (x : Name) (all : Bool) : Bool → ℕ := fun r => if r → all then x.age r + 1 else x.age r

/-- The time, the names, and for each object its name, age and operation. -/
structure Veils where
  time : ℕ := 0
  names : ℕ → Name := fun n => { now := n, rest := n }
  tabs : ℕ → Option (ℕ × ℕ × U8) := fun _ => none

variable {Q : Type} {R : Q → Type} {M : Model Q R}

open Classical in
/-- The challenger with bit `b`. An exchange takes place away from a `Turn`, needs equal settings and equal `now` or `rest`, and
drops the objects of both names (`visits` keeps the refills). Until the period is over they do not forget, start no visit at a
`Turn` and make no more visits than `visits` named; then all objects but refills are dropped again. For the rest of the game
a blurred name starts no visit at a `Turn` and no refill at a `Gate`. The state of these names is not shown. -/
noncomputable def veil (b : Bool) : ∀ q : Swap Λ, Veils → M.Adv (Query Λ) Query.Ans (q.Ans × Veils) := fun q z =>
  let ask (q : Query Λ) : M.Adv (Query Λ) Query.Ans q.Ans := call (RG := Query.Ans) q
  let both (n n' : ℕ) (f : Name → Name → Name) : Veils := { z with
    names := Function.update (Function.update z.names n (f (z.names n) (z.names n'))) n' (f (z.names n') (z.names n)) }
  let live (h : ℕ) := (z.tabs h).filter fun x => (z.names x.1).age (x.2.2 = 1#u8) = x.2.1
  match q with
  | .visits n n' q => if n ≠ n' ∧ ¬ Turn D P z.time ∧ q ≤ (z.names n).left ∧ q ≤ (z.names n').left then do
      let a ← ask (.look (z.names n).now)
      let a' ← ask (.look (z.names n').now)
      pure (if a.isSome ∧ a.map (fun c => (c.1, c.2.now q)) = a'.map fun c => (c.1, c.2.now q) then (true, both n n' fun x y =>
        { x with now := if b then y.now else x.now, veiled := true, left := q, age := x.drop false }) else (false, z))
    else pure (false, z)
  | .rest n n' => if n ≠ n' ∧ ¬ Turn D P z.time then do
      let a ← ask (.look (z.names n).rest)
      let a' ← ask (.look (z.names n').rest)
      pure (if a.isSome ∧ a.map (fun c => (c.1, c.2.rest)) = a'.map fun c => (c.1, c.2.rest) then (true, both n n' fun x y =>
        { x with rest := if b then y.rest else x.rest, veiled := true, age := x.drop true
                 blurred := x.blurred ∨ y.blurred ∨ a.map (·.2.lead) ≠ a'.map (·.2.lead) }) else (false, z))
    else pure (false, z)
  | .ask (.setup n c lead) => (some ·, z) <$> ask (.setup (z.names n).rest c lead)
  | .ask (.make n h op site) =>
    let x := z.names n
    if x.veiled ∧ (op = 3#u8 ∨ op = 0#u8 ∧ x.left = 0) then pure (none, z) else
    (fun y => (some y, if y then { z with
      names := Function.update z.names n { x with left := if op = 0#u8 then x.left - 1 else x.left }
      tabs := Function.update z.tabs h (some (n, x.age (op = 1#u8), op)) } else z)) <$> ask (.make (if op = 0#u8 then x.now else x.rest) h op site)
  | .ask (.start h field j) => match live h with
    | some (n, _, op) => let x := z.names n
      if op = 0#u8 ∧ (x.veiled ∨ x.blurred) ∧ Turn D P z.time ∨ op = 1#u8 ∧ x.blurred ∧ Gate D P z.time then pure (none, z)
      else (some ·, z) <$> ask (.start h field j)
    | none => pure (none, z)
  | .ask (.go h x) => if (live h).isSome then (some ·, z) <$> ask (.go h x) else pure (none, z)
  | .ask (.ask x) =>
    let t := x.elim (fun t => if t < 2 ^ 62 then max z.time t else z.time) fun _ => z.time
    (some ·, { z with time := t, names := fun n => let y := z.names n
      if y.veiled ∧ era P t ≠ era P z.time then { y with now := y.rest, veiled := false, left := ⊤, age := y.drop false } else y }) <$> ask (.ask x)
  | .ask (.look n) => if (z.names n).veiled ∨ (z.names n).blurred then pure (none, z) else (some ·, z) <$> ask (.look (z.names n).rest)

noncomputable def exchanged {α} (b : Bool) (A : M.Adv (Swap Λ) (Swap.Ans Λ) α) : M.Adv (Query Λ) Query.Ans α :=
  Prod.fst <$> wrap (veil Λ D P b) A {}

/-! ### One refill -/

/-- The queries, and: open object `h` for a refill of cell `i` on one of two clients. -/
abbrev Pick := Query Λ ⊕ (ℕ × ℕ × ℕ × Fin 16)
abbrev Pick.Ans : Pick Λ → Type := SumR (fun q => Option q.Ans) fun _ => Bool

open Classical in
/-- **One refill, alone, shows two bits**: whether the cell was tried and whether the key is stored. Clients with equal settings that
agree on these, and have no lease, differ in nothing that one refill shows, if it starts away from a `Gate` and the game
ends with it. -/
noncomputable def picked (b : Bool) : ∀ q : Pick Λ, Option (ℕ × Fin 16) → M.Adv (Query Λ) Query.Ans (q.Ans × Option (ℕ × Fin 16)) :=
  fun q z => let ask (q : Query Λ) : M.Adv (Query Λ) Query.Ans q.Ans := call (RG := Query.Ans) q
  match q, z with
  | .inl q, none => (some ·, z) <$> ask q
  | .inr (n, n', h, i), none => do
    let a ← ask (.look n)
    let a' ← ask (.look n')
    let f (c : accept.Config × Mem) := (c.1, c.2.tried i, c.2.kept, c.2.lease)
    if a.map f = a'.map f ∧ ∃ c ∈ a, c.2.lease = 0 then
      (fun y => (y, if y then some (h, i) else none)) <$> ask (.make (if b then n' else n) h 1#u8 (.new _))
    else pure (false, z)
  | .inl (.start h field j), some (g, i) => do
    let p ← ask (.ask (.inl 0))
    if h = g ∧ field.val.map (·.val) = [i.val] ∧ ¬ Gate D P p.1.1 then (some ·, z) <$> ask (.start h field j) else pure (none, z)
  | .inl (.go h x), some (g, _) => if h = g then (some ·, z) <$> ask (.go h x) else pure (none, z)
  | .inl (.ask x), _ => (some ·, z) <$> ask (.ask x)
  | .inl _, _ => pure (none, z)
  | .inr _, _ => pure (false, z)

noncomputable def single {α} (b : Bool) (A : M.Adv (Pick Λ) (Pick.Ans Λ) α) : M.Adv (Query Λ) Query.Ans α :=
  Prod.fst <$> wrap (picked Λ D P b) A none

/-! ### The list goes with the client -/

/-- The date of the file lies between a window `w` before the last start of a refill and a day after the end of the period of `t`. -/
def InDate (w t : ℕ) (y : Impl.Tok.Cl.V) : Prop := let e := t - t % P + P
  ∃ δ rest, bytes.get64 y.deref = .ok (some (δ, rest)) ∧ e ≤ δ.val + w + 7200 ∧ δ.val ≤ e + 86400

variable {Λ} (F : Feed Λ) (w : ℕ)

open Classical in
/-- An object that has asked for its list gets the file `other` in place of the one in the reply, if the source admits both
and both are in date. The state notes these objects. -/
noncomputable def carry : ∀ q : Query Λ, (ℕ → Bool) → M.Adv (Query Λ) Query.Ans (q.Ans × (ℕ → Bool)) := fun q z =>
  let ask (q : Query Λ) : M.Adv (Query Λ) Query.Ans q.Ans := call (RG := Query.Ans) q
  let note (h : ℕ) (o : Option Out) := (o, o.elim z fun o => Function.update z h (o matches .file))
  match q with
  | .start h field j => note h <$> ask (.start h field j)
  | .go h x => do
    let p ← ask (.ask (.inl 0))
    let fine (y) := F.file p.1.2 p.1.1 y ∧ InDate P w p.1.1 y
    note h <$> ask (.go h (match x.ev, x.other with
      | .Bytes y, some y' => if z h ∧ fine y ∧ fine y' then { x with ev := .Bytes y' } else x
      | _, _ => x))
  | q => (·, z) <$> ask q

noncomputable def carried {α} (A : M.Adv (Query Λ) Query.Ans α) : M.Adv (Query Λ) Query.Ans α :=
  Prod.fst <$> wrap (carry P F w) A fun _ => false

end Sylvanite.Tok.Desk
