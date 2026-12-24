import Refine.GyreHelpedBatch.Statement.Keygen
import Refine.GyreHelpedBatch.Statement.Sound
/-! # Key generation, joined across parties and to the model's moves

`Batches` says that the two batches of a party are helpers of `Statement/Engine` on some of its messages. `Agree` says that honest helpers
that end hold one public key, if the MACs on sealed lists and on `kid` are true (that they hold one `kid` is the premise on its echo again).
`KeyTrue` and `ProductsTrue` join these to `SoundKey`, and `Statement/KeyShares` goes on to the secret shares. `KeyMoved` compares the dealing,
the answered rounds between the batches and the last message with the model's moves on its plan. It does not compare tags, refusals, the
last echo, the entries for holders, a holder's last step or the record of runs that count, and it plays no whole run of the model's game.

False MACs, clashes of digests and bad coins are premises, and no theorem bounds their chance. Nothing here speaks of secrecy, of the
test of form (`Statement/KeyShares` does), or of holders in setting B beyond what a helper sends them. The coordinator can move
a dealing of `Kᵢ`, so the points of the keys are free in the claims. The claims
speak of the specification, which `Generates` ties to the crate. A witness takes one translated helper to its end (`Witness.KeyEnd.helper_done`), and
another meets the premises with two honest helpers and no corrupt one (`Witness.Crew.crew_met`). -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256)
/-- **The batches of a party** are runs of the specification of a helper, on its task and some of the party's messages. Each has passed
once the party has gone on. -/
def Batches : Prop := ∀ O K raw (w : Member) l (j : Fin w.c.M), j.val = w.me → let y := w.after O K raw l
  (∃ l₁, l₁.Sublist ((y.first O w j).task :: l) ∧ y.one = (y.first O w j).after O l₁) ∧
  (∃ l₂, l₂.Sublist ((y.second O w j).task :: l) ∧ y.two = (y.second O w j).after O l₂) ∧
  (y.phase = .final ∨ y.phase = .done → y.one.stage = .passed ∧ y.two.stage = .passed)

/-! ## One key -/

/-- The helpers of one committee, each with a task, keys and seeds of its own. -/
structure Crew (c : Committee) where
  (valid : c.Valid) (task own seed : Fin c.M → Bytes) (keys : Fin c.M → ℕ → Bytes)
@[reducible] def Crew.member {c : Committee} (u : Crew c) (a : Fin c.M) : Member :=
  ⟨c, u.valid, a, by have := u.valid.2.2.2; have := a.2; unfold Committee.parties; split_ifs <;> simp_all <;> omega,
    u.task a, u.keys a, u.own a, u.seed a⟩
variable {c : Committee} (u : Crew c) (Ch : Finset (Fin c.M)) (l : Fin c.M → List Bytes)
/-- Helper `a` after the messages `m`. -/
def Crew.after (a : Fin c.M) (m : List Bytes) : Party c := (u.member a).after O K raw m
/-- After the messages `m`, helper `a` has sent the list `v` under its MACs of the stage `s`, and waits for the lists of the others. -/
def Crew.Seals (a : Fin c.M) (m : List Bytes) (s : ℕ) (v : List Fq) : Prop :=
  let y := u.after O K raw a m
  y.phase = .middle ∧ y.seals (u.member a) = s ∧ ∃ x k, y.node O (u.member a) a = .sealed x k ∧ x.map (·.1) = v
/-- Each sealed list of an honest helper that an honest helper accepted was sent by its author at that stage. -/
def TrueSeals : Prop := ∀ a ∉ Ch, ∀ m b s v L τ, m ++ [b] <+: l a → u.Seals O K raw a m s v →
  ((u.after O K raw a m).round O K (u.member a) b).1.isOk → readDelivery (fun _ => v.length) b = some (L, τ) →
  ∀ e ∉ Ch, ∃ m', m' <+: l e ∧ u.Seals O K raw e m' s (L e)
/-- An honest helper that ended took from each honest helper the echo on its own `kid`. The premise reads `kid` alone, and not the image. -/
def TrueEchoes : Prop := ∀ a ∉ Ch, (u.after O K raw a (l a)).phase = .done → ∀ e ∉ Ch, ∃ m, m <+: l e ∧
  (u.after O K raw e m).phase = .final ∧ (u.after O K raw e m).kid = (u.after O K raw a (l a)).kid
/-- All honest helpers hold the `kid` of helper `j`, the seed of `x`, and `t = A s₁ + s₂` for the `s₁` and `s₂` of `x`. -/
def HoldKey (j : Fin c.M) (x : Key.Out1 (Fin 1 → Fq)) : Prop :=
  let rho := Key.rhoOf fun b => x.rho b 0
  ∃ A ∈ expand rho, ∀ a ∉ Ch, let y := u.after O K raw a (l a)
    y.kid = (u.after O K raw j (l j)).kid ∧ y.rho = rho ∧ y.t = A.app (fun i => x.s1 i 0) + fun i => x.s2 i 0
/-- **One public key.** Let the honest helpers keep from batch 1 shares of degree `h` of `s₁`, `s₂` and `ρ`. Once one of them has ended, they hold
one public key. -/
def Agree : Prop := ∀ O K raw c (u : Crew c) Ch l (x : Key.Out1 (Fin 1 → Fq)) (o : Fin c.M → Key.Out1 Fq), #Ch ≤ c.h →
  (∀ a ∉ Ch, let y := u.after O K raw a (l a); y.one.Keeps O (y.first O (u.member a) a) (some (o a))) →
  (∀ i, Shares (g := c.geo) Ch c.h (fun a => (o a).s1 i) (x.s1 i)) → (∀ i, Shares (g := c.geo) Ch c.h (fun a => (o a).s2 i) (x.s2 i)) →
  (∀ i, Shares (g := c.geo) Ch c.h (fun a => (o a).rho i) (x.rho i)) →
  TrueSeals O K raw u Ch l → TrueEchoes O K raw u Ch l → ∀ j ∉ Ch, (u.after O K raw j (l j)).phase = .done → HoldKey O K raw u Ch l j x
/-- The helpers `y a` of the parts `w a` took the messages `m a` and hold the tapes `τ a` and `τ' a`, with no false echo and no clash, and
the coins of helper `j` miss the sets `bad`. -/
def Fair {α : Type} (w : Fin c.M → Part c.geo α) (y : Fin c.M → Helper c.geo) (m : Fin c.M → List Bytes) (τ τ' : Fin c.M → ℕ → Fq)
    (bad : List (Input 1) → Finset (Ext Fq)) (j : Fin c.M) : Prop :=
  (∀ a ∉ Ch, y a = (w a).after O (m a) ∧ ((y a).held O (w a) 0).1 = τ a ∧ ((y a).held O (w a) 1).1 = τ' a) ∧
    Authentic (g := c.geo) O Ch w m ∧ ¬ Clash (g := c.geo) O Ch w m ∧ ∀ V r, V ++ [.coin r] <+: (y j).view → r ∉ bad V
/-- **The public key is that of the circuit in the clear**, on the lanes of the honest helpers' tapes of batch 1. -/
def KeyTrue : Prop := ∀ (c : Committee) (Ch : Finset (Fin c.M)), #Ch ≤ c.h → ∀ τ τ',
  ∃ bad : List (Input 1) → Finset (Ext Fq), (∀ V, #(bad V) ≤ 2 ^ 25) ∧ ∀ O K raw (u : Crew c) l m, ∀ j ∉ Ch,
    let y a := u.after O K raw a (l a)
    Fair O Ch (fun a => (y a).first O (u.member a) a) (fun a => (y a).one) m τ τ' bad j →
    TrueSeals O K raw u Ch l → TrueEchoes O K raw u Ch l → (y j).phase = .done →
    ∃ x, (Key.circuit LinearMap.id (lanesThrough (g := c.geo) Ch τ)).run.2 = some x ∧ HoldKey O K raw u Ch l j x
/-- **The products are true.** Each honest helper's batch 2 ends on shares of degree `h` of the products of the values that the honest
points `k` of the keys and `base` fix. -/
def ProductsTrue : Prop := ∀ (c : Committee) (Ch : Finset (Fin c.M)), #Ch ≤ c.h →
  ∀ τ τ' (k : Fin c.M → Fin c.N × Fin 284 × Fin 11 → Fq) (base : Fin c.M → Fin 256 × Fin 11 → Fq),
  ∃ bad : List (Input 1) → Finset (Ext Fq), (∀ V, #(bad V) ≤ 2 ^ 25) ∧ ∀ O K raw (u : Crew c) (l : Fin c.M → List Bytes) m, ∀ j ∉ Ch,
    let y a := u.after O K raw a (l a)
    (∀ a ∉ Ch, (∀ i e d, ((y a).forms O (u.member a) a).key i e d = k a (i, e, d)) ∧ ∀ p d, slots.baseAt ((expand (y a).rho).getD 0)
      ((((y a).drawn O (u.member a) a).map (·.s1)).getD 0) p d = base a (p, d)) →
    Fair (α := Fin c.N → Fin 256 → Fin 11 → Fq) O Ch (fun a => (y a).second O (u.member a) a) (fun a => (y a).two) m τ τ' bad j → (y j).phase = .final ∨ (y j).phase = .done →
    ∃ o : Fin c.M → Fin c.N → Fin 256 → Fin 11 → Fq, (∀ a ∉ Ch, (y a).two.Keeps O ((y a).second O (u.member a) a) (o a)) ∧
      ∀ i p d, Shares (g := c.geo) Ch c.h (fun a => o a i p d) ((Key.products LinearMap.id slots c.N
        (fun i e d => lanesThrough (g := c.geo) Ch k (i, e, d)) (fun p d => lanesThrough (g := c.geo) Ch base (p, d))
        (lanesThrough (g := c.geo) Ch τ)).run.2 i p d)

/-! ## The model's moves -/

/-- The model's setup for a committee, with any corrupt parties and caps. -/
@[reducible] def Committee.setup (c : Committee) (Ch : Finset (Fin c.M)) (Cs : Finset (Fin c.N)) (runs procs groups len : ℕ) : Setup :=
  { M := c.M, h := c.h, κ := c.k, N := c.N, T := c.T, levels := [c.l], settingA := c.shared, Ch := Ch, Cs := Cs, runs := runs,
    procs := procs, groups := groups, len := len }
/-- Some moves of `stepPlan` on the plan `P`, on some answers of the oracles, lead from one process and log to another and send `out`. -/
inductive PlanSteps {p : Setup} {α : Type} (mk : Marks p 1) (j : Fin p.M) (P : Plan 1 Fq α) :
    Proc p 1 × Log p → List (List Fq) → Proc p 1 × Log p → Prop
  | none (s) : PlanSteps mk j P s [] s
  | more {s s' s'' out out'} (mv : Move p lock) : ¬ Leaves (· ≠ (out, s'))
      (stepPlan (Q := Empty) (R := fun _ => Unit) mk j 0 (fun _ _ _ => []) (P.run s.1.view) mv s.1 s.2) →
      PlanSteps mk j P s' out' s'' → PlanSteps mk j P s (out ++ out') s''
/-- The reply carries one list, open or under `M` tags of 32 bytes, or no list under such tags. Tags are not compared. -/
def Bears (M : ℕ) (r : Bytes) (out : List (List Fq)) : Prop :=
  (∃ v, out = [v] ∧ r = 19 :: wire v) ∨ ∃ v t, (out = [v] ∨ out = [] ∧ v = []) ∧ t.length = 32 * M ∧ r = 20 :: wire v ++ t
/-- **Between the batches**, each answered round is a run of moves on the plan after batch 1, given a log that holds the honest helpers'
entries for what was accepted under MACs (`Entered` gives them from true MACs on the digest). Views count from the end of batch 1, which the marks may put in front. -/
def MovesBetween : Prop := ∀ O K (w : Member) (j : Fin w.c.M) Ch Cs runs procs groups len, j.val = w.me →
  let p := w.c.setup Ch Cs runs procs groups len
  ∀ (echo : _ → Said p) (mark : _ → _ → Said p) coin (y : Party w.c) (x : Proc p 1) (said : Log p) b r y', x.view = y.view → x.halted = false →
    y.round O K w b = (.ok r, y') → y.phase = .middle ∨ y.phase = .circuit ∧ y'.phase = .middle →
    (y.phase = .middle → (∀ k, y.node O w j = .echo k → ∀ a ∉ Ch, (a, echo x.view) ∈ said) ∧ ∀ v k L τ, y.node O w j = .sealed v k →
      readDelivery (fun _ => v.length) b = some (L, τ) → ∀ a ∉ Ch, (a, mark x.view (L a)) ∈ said) →
    ∃ x' out, x'.view = y'.view ∧ x'.halted = false ∧ (if y'.phase = .middle then Bears w.c.M r out else out = []) ∧
      PlanSteps { echo := echo, sealOf := some mark, coin := coin } j (y'.rest O w j 0) (x, said) out (x', match y'.node O w j with
        | .echo _ => (j, echo x'.view) :: said
        | .sealed v _ => (j, mark x'.view (v.map (·.1))) :: said
        | _ => said)
/-- From values by slot to the model's values: `s₁` stays, and coefficient `k` of `σᵢ` weighs the slots. -/
def weigh (N : ℕ) (f : ℕ → Fq) (v : ℕ) : Fq :=
  if v < 5 * 256 then f v else Key.flat (Key.sigmaOf slots N fun i p d => f (5 * 256 + (i.val * 256 + p.val) * 11 + d.val)) (v - 5 * 256)
def weighList (N : ℕ) (l : List Fq) : List Fq := (List.range l.length).map (weigh N (l.getD · 0))
/-- The model's plan, on the party's inputs and tapes, stands at its last echo with the result `o` (as in `IsPlan`). -/
def Party.Planned (w : Member) (y : Party w.c) (j : Fin w.c.M) (o : Key.Held Fq w.c.N 284 11) : Prop :=
  let τ₁ (k : ℕ) := (y.one.held O (y.first O w j) k).1
  let τ₂ (k : ℕ) := (y.two.held O (y.second O w j) k).1
  (Key.plan slots w.c.N w.c.M w.c.h [w.c.l] (fun r => (expand r).getD 0) (At 1 (helperPt j)) (y.forms O w j)
    (τ₁ 0) (τ₁ 1) (τ₂ 0) (τ₂ 1)).run (.taken :: y.one.view ++ y.view ++ y.two.view) = .echo (.pass o)
/-- **The dealing** carries the lists that the model's process sends, if it reads the same values, and the same streams at the places that a
dealing reads. -/
def SendsForms : Prop := ∀ O (w : Member) Ch Cs runs procs groups len, let p := w.c.setup Ch Cs runs procs groups len
  ∀ (ω : Table p lock) (x : Proc p 1) (y : Party w.c), (match x.party with | .inl a => a.val = w.me | .inr i => w.c.M + i.val = w.me) →
    (∀ n < dealtCount slots x.party, dealtValues slots ω x.run x.party n = w.values O n) →
    (∀ b : Fin w.c.M, ∀ n ∈ Deal.formPlaces [w.c.l] (dealtCount slots x.party), x.stream ω (.inr ()) 0 x.party (.inl b) n = y.stream O w w.me b n) →
    y.deal O w = 18 :: le 4 w.c.parties ++ ((List.finRange w.c.M).map (formsSent slots ω x) ++
      List.replicate (w.c.parties - w.c.M) []).flatMap wire
/-- **The last message** in setting B holds lists by slot. Their images under the weights are the lists that the model's process sends with
the result of the model's plan on the party's own inputs and tapes, if the masks and pads that the process reads are the images of the crate's. -/
def SendsLast : Prop := ∀ O K raw (w : Member) l Ch Cs runs procs groups len, let p := w.c.setup Ch Cs runs procs groups len
  ∀ (ω : Table p lock) (x : Proc p 1) (j : Fin w.c.M) o, let y := w.after O K raw l
    j.val = w.me → x.party = .inl j → w.c.shared = false → y.phase = .final → y.Planned O w j o →
    (∀ i : Fin w.c.N, ∀ u ∈ [Deal.Use.mask, .maskPad], ∀ v < w.c.handed,
      x.maskStreams ω i (Deal.place u v) = weigh w.c.N (fun n => y.stream O w w.me (w.c.M + i) (Deal.place u n)) v) →
    ∃ (t₀ : Bytes) (t : Fin w.c.N → Bytes) (v : List Fq) (m : Fin w.c.N → List Fq), t₀.length = 32 * w.c.M ∧ (∀ i, (t i).length = 32) ∧
      x.toHolders slots ω o = weighList w.c.N v :: (List.finRange w.c.N).map (weighList w.c.N <| m ·) ∧
      y.last O w = 21 :: t₀ ++ (ofFn y.rho ++ wire (ofFn y.t) ++ y.dg ++ wire v ++ (List.finRange w.c.N).flatMap fun i => wire (m i) ++ t i)
/-- **The weights are one to one**, so the model's lists fix the crate's. -/
def WeightsApart : Prop := ∀ N, Function.Injective (Key.sigmaOf slots N (S := Fq))
def KeyMoved : Prop := MovesBetween ∧ SendsForms ∧ SendsLast ∧ WeightsApart
end Refine.GyreHelpedBatch
