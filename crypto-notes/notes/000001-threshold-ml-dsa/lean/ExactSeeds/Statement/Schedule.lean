import ExactSeeds.Statement.Wires
/-! # The profile of a key, and the schedule of a run

A run names one or more attempts and gates. Each party keeps its *view*, the replies that it has taken. What it sends next
follows from the request and the view alone. A reply lists values on all natural numbers, and a real run reads finitely many. -/
noncomputable section
namespace ExactSeeds
open Classical Finset Common

/-- The profile: holders, corrupt parties borne, preparers, online parties and approvers; the slots; whether batches name
their online set (`fixed`); whether kept parts are carried; whether a run of one attempt takes the short schedule (`fast`);
whether a round of approval comes first; and whether a gate is marked spent only in the round of Low (`late`). In this case
`Opens O k P` says that place `k` of Low opens under the online set `O` once the parties of `P` have sent: `P` holds the panel of the place, or
is large enough for a packed place. `Opens` reads the online set and the place alone and is fixed for the key, so a place has the same
panel in all runs under `O`. Panels that turn with the round or with the position of a gate are outside the claims. -/
structure Profile where
  (N f M T approvers : ℕ) (σ : Slots) (fixed carry fast approval late : Bool)
  (Opens : Finset (Fin N) → Fin (6 * 256) → Finset (Fin N) → Prop)
/-- The bounds that a profile meets. Two online sets for one attempt are equal or share more than `f` parties, and so
do two sets that open a place of Low under the late mark. A round of approval and the late mark need a
fixed online set. The short schedule and the late mark need `3f + 1` online parties. An online set of all preparers counts as
fixed, so such a profile may set `fixed`. The low part under a gate stays below `q`. These bounds admit `f` up to 127. Sizes are claimed
for `f ≤ 12` only, and for much larger `f` the term for the matrix reaches 1. -/
structure Profile.Valid (Γ : Profile) : Prop where
  online : 2 * Γ.f + 1 ≤ Γ.T ∧ Γ.T ≤ Γ.M ∧ Γ.M ≤ Γ.N
  approvers : Γ.f + 1 ≤ Γ.approvers ∧ Γ.approvers ≤ Γ.T
  meet : Γ.fixed = true ∨ Γ.M + Γ.f < 2 * Γ.T
  fast : Γ.fast = true → 3 * Γ.f + 1 ≤ Γ.T
  approval : Γ.approval = true → Γ.fixed = true
  late : Γ.late = true → Γ.fixed = true ∧ 3 * Γ.f + 1 ≤ Γ.T
  opens : ∀ O k, Γ.Opens O k O ∧
    ∀ P ⊆ O, ∀ P' ⊆ O, #O = Γ.T → Γ.Opens O k P → Γ.Opens O k P' → Γ.f < #(P ∩ P')
  small : Γ.N ≤ 255
def Profile.setting (Γ : Profile) : Online.Setting := ⟨Γ.σ, Γ.f, Γ.carry⟩

/-- The request of a run: the formatted message, the online set, the approvers, attempts and gates in order, and whether it
names an earlier round of approval in place of a new one. -/
structure RunReq (N : ℕ) where
  (msg : Bytes) (O S : Finset (Fin N)) (attempts gates : List Name) (again : Bool)
/-- A reply of the coordinator, or of a check. Values are listed by the position of their attempt in the request. `tick` ends
the levels and the opening of a check, after which a party sends its Verdict. -/
inductive Reply
  | tops (w1 : ℕ → Tops) | shifts (v : ℕ → PerSlot Fp) | marks (φ : ℕ → PerSlot (ZMod 2))
  | tick | pass | low (V : Vec 6 Fq) | band (m : Vec 6 Fq)
/-- The checks: on all rows of an attempt up to its marks; in the short schedule on Top and the low part only; after Low;
after Band. -/
inductive Check | first | early | second | third
  deriving DecidableEq
/-- What a party sends at a view. Attempts and gates are given by their positions `a` and `g` in the request. At `early` it has
sent its Verdict beside Mark, and waits for the pass. -/
inductive Step
  | top | shift (side : Bool) | mark (side : Bool) | levels (a g : ℕ) | verdict (k : Check) (a g : ℕ)
  | low (a g : ℕ) | band (a g : ℕ) (D : Finset (Fin (6 * 256))) | release (a : ℕ) | stop
/-- A residue, read as an integer in `[0, q)`. -/
def lift (v : Vec 6 Fq) : Vec 6 ℤ := fun k => (v k).val

section Steps
variable (Γ : Profile) (gates : ℕ) (short : Bool) (w1 : ℕ → Tops) (e' : ℕ → Vec 6 ℤ)
/-- The steps after the last Mark, for the attempts with no mark, in order. The check on the next attempt takes the next gate.
An attempt that closes at the count hands over to the next. -/
def tail : List ℕ → ℕ → List Reply → Step
  | [], _, _ => .stop
  | a :: more, g, v =>
    let B : ℤ := Γ.setting.B
    let afterLow (V : Vec 6 Fq) (v : List Reply) : Step :=
      if Shut B (w1 a) (e' a) (lift V) then tail more (g + 1) v else
      match v with
      | [] => .verdict .second a g
      | .pass :: v =>
        if Decided B (w1 a) (e' a) (lift V) then (if v = [] then .release a else .stop) else
        match v with
        | [] => .band a g (doubt B (w1 a) (e' a) (lift V))
        | .band m :: v =>
          if BandPasses B (w1 a) (e' a) (lift V) (lift m) then
            match v with
            | [] => .verdict .third a g
            | [.pass] => .release a
            | _ => .stop
          else tail more (g + 1) v
        | _ => .stop
      | _ => .stop
    if gates ≤ g then .stop else if short then
      match v with
      | [] => .verdict .early a g
      | [.pass] => .low a g
      | .pass :: .low V :: v => afterLow V v
      | _ => .stop
    else
      match v with
      | [] => .levels a g
      | [.tick] => .verdict .first a g
      | [.tick, .pass] => .low a g
      | .tick :: .pass :: .low V :: v => afterLow V v
      | _ => .stop
end Steps
variable {N : ℕ}
/-- The run takes the short schedule. -/
def Profile.short (Γ : Profile) (r : RunReq N) : Bool := Γ.fast && r.attempts.length == 1
/-- The positions of the attempts whose marks are all 0 in each of the given replies. -/
def unmarked (r : RunReq N) (φ : List (ℕ → PerSlot (ZMod 2))) : List ℕ :=
  (List.range r.attempts.length).filter fun a => ∀ x ∈ φ, x a = 0
/-- The step at a view, where `e' a` is `c t₀` for the challenge that the reply to Top gives attempt `a`. A reply of another form
stops the run. -/
def step (Γ : Profile) (r : RunReq N) (e' : ℕ → Vec 6 ℤ) : List Reply → Step
  | [] => .top
  | [.tops _] => .shift false
  | [.tops _, .shifts _] => .mark false
  | [.tops _, .shifts _, .marks φ] => if unmarked r [φ] = [] then .stop else .shift true
  | [.tops _, .shifts _, .marks φ, .shifts _] => if unmarked r [φ] = [] then .stop else .mark true
  | .tops w1 :: .shifts _ :: .marks φ :: .shifts _ :: .marks φ' :: v =>
    tail Γ r.gates.length (Γ.short r) w1 e' (unmarked r [φ, φ']) 0 v
  | _ => .stop
end ExactSeeds
