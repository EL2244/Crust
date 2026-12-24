import Mathlib
/-! # The budget of a shared key

A key may leak a bounded load at each complex root of `X^256 + 1`. No party sees all sessions, so each process holds a part
of the budget in memory. This file follows one root. A maker starts with `2^32 B/h_D`, where `h_X = |X| - T + 1`. A signer
reserves the charge of the peak load when it binds a request, and is paid back down to the charge `⌈e/h_S²⌉` of the true
load `e` when it answers. A new process starts with nothing, and takes gifts under a fresh invitation, less the `T - 1`
largest. The machine runs these rules under every schedule, with restarts, copies that hold no state, and corrupt parties
that give any gift. The fifteen rules of `Rule` have a switch, so that the controls can show that each is needed. The first budget, the payment of the reserve
at Reveal and the other tests of `Ok` have none. -/
namespace Flurry
open Finset Function

/-- `⌈e/h²⌉`: what one signer pays of a load `e` in a set with `h = |S| - t + 1`. -/
def charge (e h : ℕ) : ℕ := (e + h ^ 2 - 1) / h ^ 2
/-- The first budget of a maker of a key with `D` makers: `⌊2^32 B/(D - t + 1)⌋`. -/
def initial (t B D : ℕ) : ℕ := 2 ^ 32 * B / (D - t + 1)
/-- The sum of the gifts of `J`, less their `t - 1` largest. One sort gives this number, so no
program needs to try the sets. -/
def less {n : ℕ} (t : ℕ) (J : Finset (Fin n)) (γ : Fin n → ℕ) : ℕ :=
  ∑ j ∈ J, γ j - (J.powerset.filter (#· < t)).sup fun K => ∑ j ∈ K, γ j
/-- What Take adds at party `i` for the kept entries `J`: the gift of its own old process whole, and the others less the largest. -/
def gain {n : ℕ} (t : ℕ) (i : Fin n) (J : Finset (Fin n)) (γ : Fin n → ℕ) : ℕ :=
  (if i ∈ J then γ i else 0) + less t (J.erase i) γ

namespace Budget
/-- The threshold, the budget `B`, the peak load `E` of one session, the corrupt set, the makers `D` and the signer set `S` of
each request. -/
structure Board (n : ℕ) (I : Type) where (T B E : ℕ) (C D : Finset (Fin n)) (S : I → Finset (Fin n))
/-- One process's state of the key. `V` is the type of invitations. -/
structure Proc (n : ℕ) (V : Type) where (i : Fin n) (budget : ℕ) (checked : Bool) (nu : Option V)
/-- The processes by number, and the history: parties that opened, invitations drawn, gifts (giver, taker, invitation,
amount), the requests that each party bound, and the loads at which parties settled them. -/
structure State (n : ℕ) (I V : Type) where
  (procs : ℕ → Option (Proc n V)) (opened : List (Fin n)) (invited : List V)
  (gifts : List (Fin n × Fin n × V × ℕ)) (bound : List (Fin n × I)) (settled : List (Fin n × I × ℕ))
/-- Each move names a process by its number. Open and Enter replace what the number held. -/
inductive Move (n : ℕ) (I V : Type)
  | «open» (p : ℕ) (i : Fin n) | check (p : ℕ) | reveal (p : ℕ) (ct : I) | answer (p : ℕ) (ct : I) (e : ℕ)
  | enter (p : ℕ) (i : Fin n) (nu : V) | give (p : ℕ) (j : Fin n) (nu : V) (γ : ℕ)
  | take (p : ℕ) (J : Finset (Fin n)) (γ : Fin n → ℕ) | drop (p : ℕ)
/-- The rules under test: a party opens once; all makers agree; a signer has checked; `S` lies in `D`; the budget covers the
reserve; the charge reads `h²`; a reserve is settled once; an invitation is new; Enter gives no budget; a giver has checked;
a gift is within the budget; Give pays; tags of honest givers are tested; Take spends the invitation; the `T - 1` largest
gifts are dropped. -/
inductive Rule
  | single | agreed | signer | inside | afford | square | settle | fresh | empty | giver | within | pays | tagged | once
  | largest
  deriving DecidableEq
variable {n : ℕ} {I V : Type} (B : Board n I) (keeps : Rule → Bool) (s : State n I V)
def State.start : State n I V := ⟨fun _ => none, [], [], [], [], []⟩
/-- Every honest maker has opened its offer under the key. -/
def State.Whole (s : State n I V) (B : Board n I) : Prop := ∀ j ∈ B.D \ B.C, j ∈ s.opened
/-- The charge of the load `e` for a request. With the switch off it reads `h³`. -/
def cost (ct : I) (e : ℕ) : ℕ :=
  let h := #(B.S ct) - B.T + 1
  if keeps .square then charge e h else (e + h ^ 3 - 1) / h ^ 3
/-- The tests of a move. -/
def Ok : Move n I V → Prop
  | .open _ i => i ∈ B.D ∧ i ∉ B.C ∧ (keeps .single → i ∉ s.opened)
  | .check p => ∃ _a ∈ s.procs p, keeps .agreed → s.Whole B
  | .reveal p ct => ∃ a ∈ s.procs p, (keeps .signer → a.checked) ∧ B.T ≤ #(B.S ct) ∧ (keeps .inside → B.S ct ⊆ B.D) ∧
      a.i ∈ B.S ct ∧ (keeps .afford → cost B keeps ct B.E ≤ a.budget)
  | .answer p ct _ => ∃ a ∈ s.procs p, (a.i, ct) ∈ s.bound ∧ (keeps .settle → ∀ x ∈ s.settled, (x.1, x.2.1) ≠ (a.i, ct))
  | .enter _ i nu => i ∈ s.opened ∧ (keeps .fresh → nu ∉ s.invited)
  | .give p _ _ γ => ∃ a ∈ s.procs p, (keeps .giver → a.checked) ∧ (keeps .within → γ ≤ a.budget)
  | .take p J γ => ∃ a ∈ s.procs p, ∃ nu ∈ a.nu, keeps .tagged → ∀ j ∈ J \ B.C, (j, a.i, nu, γ j) ∈ s.gifts
  | .drop _ => True
def State.put (p : ℕ) (a : Proc n V) : State n I V := { s with procs := update s.procs p (some a) }
/-- The effect of a move. -/
def next : Move n I V → State n I V
  | .open p i => { s.put p ⟨i, initial B.T B.B #B.D, false, none⟩ with opened := i :: s.opened }
  | .check p => (s.procs p).elim s fun a => s.put p { a with checked := true }
  | .reveal p ct => (s.procs p).elim s fun a =>
      { s.put p { a with budget := a.budget - cost B keeps ct B.E } with bound := (a.i, ct) :: s.bound }
  | .answer p ct e => (s.procs p).elim s fun a =>
      { s.put p { a with budget := a.budget + (cost B keeps ct B.E - cost B keeps ct e) } with
        settled := (a.i, ct, e) :: s.settled }
  | .enter p i nu =>
      { s.put p ⟨i, if keeps .empty then 0 else initial B.T B.B #B.D, true, some nu⟩ with invited := nu :: s.invited }
  | .give p j nu γ => (s.procs p).elim s fun a =>
      { s.put p { a with budget := if keeps .pays then a.budget - γ else a.budget } with gifts := (a.i, j, nu, γ) :: s.gifts }
  | .take p J γ => (s.procs p).elim s fun a => s.put p { a with
      budget := a.budget + if keeps .largest then gain B.T a.i J γ else ∑ j ∈ J, γ j
      nu := if keeps .once then none else a.nu }
  | .drop p => { s with procs := update s.procs p none }
inductive Reach : State n I V → Prop
  | start : Reach .start
  | step {s : State n I V} (m : Move n I V) : Reach s → Ok B keeps s m → Reach (next B keeps s m)
/-- The request has `T` or more signers, and each one outside `X` has bound it. -/
def State.Done (s : State n I V) (B : Board n I) (X : Finset (Fin n)) (ct : I) : Prop :=
  B.T ≤ #(B.S ct) ∧ ∀ i ∈ B.S ct \ X, (i, ct) ∈ s.bound
/-- `w` gives each request a load under the peak, and under each load at which a party settled it. -/
def State.Loads (s : State n I V) (B : Board n I) (w : I → ℕ) : Prop :=
  (∀ ct, w ct ≤ B.E) ∧ ∀ x ∈ s.settled, w x.2.1 ≤ x.2.2
/-- The loads of the requests `F`, each over `h_S`, which is at most the number of honest signers. -/
noncomputable def weights (w : I → ℕ) (F : Finset I) : ℝ := ∑ ct ∈ F, (w ct : ℝ) / (#(B.S ct) - B.T + 1 : ℕ)

/-! ## The claims -/
/-- **The budget lemma.** Let `X` hold the corrupt parties and have fewer than `T` members. The weighted loads of all requests
that the signers outside `X` have bound sum to at most `2^32 B`. -/
def Bounded : Prop := ∀ (n : ℕ) (I V : Type) (B : Board n I) (X : Finset (Fin n)), B.C ⊆ X → #X < B.T → 0 < B.E →
  ∀ s : State n I V, Reach B keeps s → ∀ w, s.Loads B w → ∀ F : Finset I, (∀ ct ∈ F, s.Done B X ct) →
  weights B w F ≤ 2 ^ 32 * B.B
/-- A request is bound only once every honest maker has opened. -/
def Whole : Prop := ∀ (n : ℕ) (I V : Type) (B : Board n I), #B.C < B.T → 0 < B.E → ∀ s : State n I V, Reach B keeps s →
  ∀ p ct, Ok B keeps s (.reveal p ct) → s.Whole B
def Holds : Prop := Bounded (fun _ => true) ∧ Whole fun _ => true
end Budget
end Flurry
