import ExactSeeds.Statement.Protocol
/-! # The robust form: profile, requests and the schedule of a run

This folder treats the form of the signer that goes on beside cheaters, after `proofs/exact-robust.md`. There are `N = 3f + 1` holders. A
batch has any `2f + 1` or more preparers, and a run any `2f + 1` or more online parties. A party starts only on a message that it approves. Each check ends
in a *tally* of two rounds: all online parties commit, take a root, reveal, and take a list. A refused attempt waits for an *audit*.

This file says what a party sends at each view, the list of replies that it has taken. The types of replies, checks, parts and items are
those of `ExactSeeds/Statement`. Here `early` is check 1 of Table 2, on all rows up to Shift on the nonce, and `second` then also covers the
last Mark. The reply `tick` carries no value. It ends the levels and the opening of a check, and it is the root of a tally. With `3f + 1`
online parties `levels` is empty, and its `tick` stands for no message. Band and check 3 come before Release if the count is not decided.
*Test slots* (`σ`, `PerSlot`) are cells of the sorting. The `f + 1` *slots* of the engine are those of `slot` and `gateSlot`.

A request holds its online parties as a set, which the design lists in the order of the profile. An attempt with a mark closes for an audit
on the view just after these marks, a close at Band hands over to the next attempt as a close at the count does, and in Table 2 a party
reveals only after it has taken marks that are all 0.

| online parties | attempts | steps after Top, Shift and Mark on the low part, and Shift on the nonce |
|-|-|-|
| `3f + 1` | one | Mark with the commit of check 1, reveal, Low, check 2, Release (Table 2 of that file) |
| fewer, or several attempts | any | Mark, then for each attempt with no mark: levels, commit, reveal, Low, check 2, Release | -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Common

/-- The profile: holders, corrupt holders borne, the test slots, whether kept parts are carried, and the formatted messages that it
admits. The design tests their first byte and context. Here this is any predicate, which the reduction decides, so a reading of the
reduction as cheap is for a predicate that is cheap and reads no key. Approvals read the formatted message, so a pre-hash and its
collisions lie outside. -/
structure Profile where (N f : ℕ) (σ : Slots) (carry : Bool) (admits : Bytes → Prop)
/-- A party refuses a profile with another number of holders than `3f + 1`. The bound on `N` keeps the low part under a gate below
`q`. Sizes are claimed for `f ≤ 12` only. -/
structure Profile.Valid (Γ : Profile) : Prop where
  holders : Γ.N = 3 * Γ.f + 1
  small : Γ.N ≤ 255
def Profile.setting (Γ : Profile) : Online.Setting := ⟨Γ.σ, Γ.f, Γ.carry⟩

/-- The request of a run: the formatted message, the online set, attempts and gates in order, and for each position the slot of the
engine, among `f + 1`, in which the residues of the attempt or the gate lie. -/
structure Request (Γ : Profile) where
  (msg : Bytes) (O : Finset (Fin Γ.N)) (attempts gates : List Name) (slot gateSlot : ℕ → Fin (Γ.f + 1))
/-- What a party sends at a view. Attempts and gates are given by their positions `a` and `g` in the request. -/
inductive Step
  | top | shift (side : Bool) | mark (side : Bool) | levels (a g : ℕ) | commit (k : Check) (a g : ℕ) | reveal (k : Check) (a g : ℕ)
  | low (a g : ℕ) | band (a g : ℕ) (D : Finset (Fin (6 * 256))) | release (a : ℕ) | stop

variable {Γ : Profile} (r : Request Γ)
/-- The run has `3f + 1` online parties, so its checks need no fold. -/
def Request.full : Bool := 3 * Γ.f + 1 ≤ #r.O
/-- The run takes Table 2: `3f + 1` online parties and one attempt. -/
def Request.short : Bool := r.full && r.attempts.length == 1
/-- The positions of the attempts whose marks are all 0 in each of the given replies. -/
def Request.unmarked (φ : List (ℕ → PerSlot (ZMod 2))) : List ℕ :=
  (List.range r.attempts.length).filter fun a => ∀ x ∈ φ, x a = 0

/-- The steps after the last Mark, for the attempts with no mark, in order, where `free` lists the positions of the gates that no check
has taken. Check 1 on an attempt takes the first such gate of its slot, and the run closes if there is none. An attempt that closes at
the count or at Band hands over to the next. In Table 2 the commit of check 1 has gone out with the last Mark. -/
def Request.tail (w1 : ℕ → Tops) (e' : ℕ → Vec 6 ℤ) : List ℕ → List ℕ → List Reply → Step
  | [], _, _ => .stop
  | a :: more, free, v =>
    match free.find? fun g => r.gateSlot g = r.slot a with
    | none => .stop
    | some g =>
      let B : ℤ := Γ.setting.B
      let afterLow (V : Vec 6 Fq) (v : List Reply) : Step :=
        if Shut B (w1 a) (e' a) (lift V) then tail w1 e' more (free.erase g) v else
        match v with
        | [] => .commit .second a g
        | [.tick] => .reveal .second a g
        | .tick :: .pass :: v =>
          if Decided B (w1 a) (e' a) (lift V) then (if v = [] then .release a else .stop) else
          match v with
          | [] => .band a g (doubt B (w1 a) (e' a) (lift V))
          | .band m :: v =>
            if BandPasses B (w1 a) (e' a) (lift V) (lift m) then
              match v with
              | [] => .commit .third a g
              | [.tick] => .reveal .third a g
              | [.tick, .pass] => .release a
              | _ => .stop
            else tail w1 e' more (free.erase g) v
          | _ => .stop
        | _ => .stop
      if r.short then
        match v with
        | [] => .reveal .early a g
        | [.pass] => .low a g
        | .pass :: .low V :: v => afterLow V v
        | _ => .stop
      else
        match v with
        | [] => .levels a g
        | [.tick] => .commit .first a g
        | [.tick, .tick] => .reveal .first a g
        | [.tick, .tick, .pass] => .low a g
        | .tick :: .tick :: .pass :: .low V :: v => afterLow V v
        | _ => .stop
/-- The step at a view, where `e' a` is `c t₀` for the challenge that the reply to Top gives attempt `a`. A reply of another form stops
the run. -/
def Request.step (e' : ℕ → Vec 6 ℤ) : List Reply → Step
  | [] => .top
  | [.tops _] => .shift false
  | [.tops _, .shifts _] => .mark false
  | [.tops _, .shifts _, .marks φ] => if r.unmarked [φ] = [] then .stop else .shift true
  | [.tops _, .shifts _, .marks φ, .shifts _] => if r.unmarked [φ] = [] then .stop else .mark true
  | .tops w1 :: .shifts _ :: .marks φ :: .shifts _ :: .marks φ' :: v =>
    r.tail w1 e' (r.unmarked [φ, φ']) (List.range r.gates.length) v
  | _ => .stop
/-- The reply `x` to the view `v` closes the attempt at position `a` *for an audit*: at a mark, at the count or at Band. -/
def Request.Refuses (e' : ℕ → Vec 6 ℤ) (v : List Reply) (x : Reply) (a : ℕ) : Prop :=
  match r.step e' v, x with
  | .mark _, .marks φ => φ a ≠ 0 ∧ ∀ φ', v[2]? = some (.marks φ') → φ' a = 0
  | .low a' g, .low _ => a = a' ∧ r.step e' (v ++ [x]) ≠ .commit .second a g
  | .band a' g _, .band _ => a = a' ∧ r.step e' (v ++ [x]) ≠ .commit .third a g
  | _, _ => False
end ExactSeeds.Robust
