-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxPlan`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinHelped.Adaptive.Static.Model.Game
open Moulin MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type}

structure Call (G : Setup) where
  (no : ℕ) (seat : Party G) (dg : Transcript G) (holds : Vals → Prop) (shown : Vals → Vals) (step : Step)
  (named own all true' : Vals) (hot : ℕ → ℕ → Fp)
abbrev Ask (G : Setup) := ℕ ⊕ Call G
abbrev Caller (G : Setup) (α : Type) := Prog (Ask G) (fun _ => Option Vals) α
def honest (d : Transcript G) : Finset (Party G) := d.task.signers \ G.corrupt
def back (d : Transcript G) (k : ℕ) : Transcript G := ⟨d.task, d.past.drop k⟩
def stage : Step → ℕ | .w .. => 0 | .testValue _ => 1 | .accept _ => 2 | .release _ => 3 | _ => 4
def names : Step → ℕ → Prop | .testValue c, τ => c τ ≠ none | .accept gv, τ | .release gv, τ => gv τ ≠ none | _, _ => True
variable (c : Call G)
def Call.ts : List ℕ := (c.dg.past.getD (stage c.step) {}).request.1
def Call.live : List ℕ := c.ts.filter (names c.step ·)
def Call.first : Transcript G := back c.dg (stage c.step)
def Call.Own (k : ℕ) : Prop := k < 8 * #c.dg.task.signers * c.live.length ∧ k % #c.dg.task.signers = (c.dg.task.signers.sort (· ≤ ·)).idxOf c.seat
def Call.acc (gv : ℕ → Option Fp) (τ : ℕ) : Fp := ∑ j ∈ range 120 with Admitted c.dg.task.row ((gv τ).getD 0) j, c.hot τ j

structure Box (G : Setup) where
  (pads : Transcript G → Option (Party G → Vals) := fun _ => none) (marks : Party G → Transcript G → Option Vals := fun _ _ => none)
  (notes : Transcript G → Vals := 0) (guards : ℕ → Vals := 0)
abbrev Host (G : Setup) := (x : Ask G) → Box G → PMF (Option Vals × Box G)
variable (b : Box G)
def Box.last : Vals := (b.marks c.seat (back c.dg 1)).getD 0
def Box.Last : Prop := ∀ j ∈ (honest c.dg).erase c.seat, (b.marks j c.dg).isSome
def Box.formed (y : Vals) : Option Vals × Box G :=
  (some (c.shown y), { b with marks := update b.marks c.seat (update (b.marks c.seat) c.dg (some y)) })
def Box.err (k : ℕ) : Vals := (c.dg.past.getD k {}).sum - b.notes (back c.dg (k + 1))
def Box.True (τ : ℕ) : Prop := ∀ g < 1536, (b.err c (stage c.step - 1) (1536 * c.ts.idxOf τ + g)).2 = 0
def eager : Host G
  | .inl _, b => pure (none, b)
  | .inr c, b => if c.holds (b.last c) then ((b.pads c.dg).elim
      ((unif (Table G)).map fun π j => padOver j (honest c.dg) (fun i => (π j i, π i j)) .online) pure).map fun v =>
        Box.formed c { b with pads := update b.pads c.dg (some v) } (c.own + v c.seat + c.named)
    else pure (none, b)
abbrev Flat := Fin (2 ^ 21) → Twin
def Box.sends (u v : Vals) : Option Vals × Box G := let sent := (b.pads c.dg).getD 0
  let y := if b.Last c then c.all + v - ∑ j ∈ (honest c.dg).erase c.seat, sent j else u
  Box.formed c { b with
    pads := update b.pads c.dg (some (update sent c.seat y))
    notes := if b.Last c then update b.notes c.dg (c.true' + v) else b.notes } (y + c.named)
abbrev Guards := Fin (2 ^ 16) → Twin
def lazy (veil : Call G → Box G → Vals → Vals) : Host G
  | .inl no, b => (unif Guards).map fun u => (none, { b with guards := update b.guards no (nth u) })
  | .inr c, b => if c.holds (b.last c) then (unif Flat).map fun u => b.sends c (nth u) (veil c b (nth u)) else pure (none, b)
def rows (l : List ℕ) (n : ℕ × ℕ) (x : ℕ → Vals) : Vals := cut (n.1 * l.length, n.2 * l.length)
  fun k => (byAttempt l n.1 (fun τ g => (x τ g).1) k, byAttempt l n.2 (fun τ g => (x τ g).2) k)
def Call.gap (gv : ℕ → Option Fp) (e : Fp) (τ : ℕ) : K :=
  algebraMap Fp K (-e) + AdjoinRoot.root _ * (algebraMap Fp K (c.acc gv τ) - 1)
def real (_ : Vals) : Vals := let t := c.dg.task; let u := b.guards c.no; let o : OutputShares := fun _ => u; let l := c.live
  let x (τ : ℕ) := macTimes t τ o (MacField.wide (macOf t τ o) + MacField.element (c.dg.past.headD {}).sum (l.idxOf τ))
  match c.step with
  | .testValue _ => rows l (0, 8) fun τ => inner u (skip (0, 1536 * c.ts.idxOf τ) (-b.err c 0)) - macOf t τ o
  | .accept gv => rows l (4, 8 * #t.signers) fun τ =>
      MacField.narrow ((MacField.wide u).1 * c.gap gv (b.err c 0 (l.idxOf τ)).1 τ - (MacField.wide (macOf t τ o)).1, 0) + ofQ fun k => (x τ k).2
  | .release _ => rows l (1280, 0) x
  | _ => 0
def ideal (u : Vals) : Vals := let n := 8 * #c.dg.task.signers; let l := c.live
  match c.step with
  | .testValue _ => cut (0, 8 * l.length) u
  | .accept _ => cut (4 * l.length, n * l.length) fun k =>
      ((u k).1, if b.True c (l.getD (k / n) 0) ∧ ∀ g < 8, (b.err c 0 (8 * (k / n) + g)).2 = 0 then 0 else (u k).2)
  | .release gv => cut (1280 * l.length, 0) fun k => let e := k / 1280; let τ := l.getD e 0
      if b.True c τ ∧ (b.err c 1 e).1 = 0 ∧ (∀ g < 4, (b.err c 0 (4 * e + g)).1 = 0) ∧ c.acc gv τ = 1 then 0 else u k
  | _ => 0
abbrev boxE : Host G := eager
abbrev boxL : Host G := lazy fun _ _ _ => 0
abbrev boxR : Host G := lazy real
abbrev boxI : Host G := lazy ideal

abbrev Trail (G : Setup) := List (Ask G × Bool)
structure Call.Formed : Prop where
  seat : c.seat ∈ honest c.dg ∧ #c.dg.task.signers ≤ 128
  stage : stage c.step ≤ 3 ∧ stage c.step < c.dg.past.length
  ts : c.ts.Pairwise (· < ·) ∧ ∀ τ ∈ c.ts, τ < 32
  holds : c.holds = if Brief.stage c.step < 3 then fun _ => True else
    fun v => ∀ k, c.Own k → ((c.dg.past.headD {}).sum k).2 + (v k).2 = 0
  shown : Brief.stage c.step = 2 → ∀ v v' : Vals, (∀ k, (v k).1 = (v' k).1 ∧ (¬ c.Own k → (v k).2 = (v' k).2)) → c.shown v = c.shown v'
  plain : ∀ k, (Brief.stage c.step = 1 → (c.true' k).2 = 0) ∧ (Brief.stage c.step = 2 → (c.true' k).1 = 0)
def Call.Follows (x : Call G) : Prop := x.seat = c.seat ∧ x.no = c.no ∧ x.dg = back c.dg 1 ∧ stage x.step + 1 = stage c.step ∧
  (2 ≤ stage c.step → x.live = c.live) ∧ ∀ gv, c.step = .release gv → x.step = .accept gv
structure Call.Beside (x : Call G) : Prop where
  same : x.dg = c.dg → x.no = c.no ∧ x.step = c.step
  batch : x.no = c.no → x.dg.task = c.dg.task ∧ x.hot = c.hot
  chain : x.no = c.no → x.seat = c.seat → if x.first = c.first then stage x.step < stage c.step else x.ts.Disjoint c.ts
def Ok (l : Trail G) : Ask G → Prop
  | .inl no => no < G.maxRuns ∧ ∀ y, (.inl no, y) ∉ l
  | .inr c => c.Formed ∧ (∃ y, (.inl c.no, y) ∈ l) ∧ (∀ x y, (.inr x, y) ∈ l → c.Beside x) ∧
      (0 < stage c.step → ∃ x, (.inr x, true) ∈ l ∧ c.Follows x)
def Sums (l : Trail G) : Ask G → Prop
  | .inl _ => True
  | .inr c => c.own = cut (2 ^ 21, 2 ^ 21) c.own ∧ ∀ x : Party G → Call G,
      (∀ j ∈ (honest c.dg).erase c.seat, (.inr (x j), true) ∈ l ∧ (x j).seat = j ∧ (x j).dg = c.dg) →
      c.all = c.own + ∑ j ∈ (honest c.dg).erase c.seat, (x j).own
def Fits : Ask G → Option Vals → Prop | .inl _, r => r = none | .inr c, r => stage c.step < 3 → r.isSome
def Ruled (P : Trail G → Ask G → Prop) : Caller G α → Trail G → Prop
  | .ret _, _ => True
  | .draw p k, l => ∀ y ∈ p.support, Ruled P (k y) l
  | .ask x k, l => P l x ∧ ∀ r, Fits x r → Ruled P (k r) ((x, r.isSome) :: l)

def worth (h : Host G) (pay : α → ℝ≥0∞) (A : Caller G α) : ℝ≥0∞ := Hop.val h (fun a _ => pay a) A {}
def Pads : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : Caller G α), Ruled (fun l x => Ok l x ∧ Sums l x) A [] →
  worth boxE pay A = worth boxL pay A
def Veils : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : Caller G α), (∀ a, pay a ≤ 1) → Ruled Ok A [] →
  worth boxR pay A ≤ worth boxI pay A + G.maxRuns / 2 ^ 169
end MoulinHelped.Adaptive.Brief
