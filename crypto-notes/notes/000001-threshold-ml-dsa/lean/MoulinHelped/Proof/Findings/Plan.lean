import MoulinHelped.Model.Coordinator
import MoulinHelped.Proof.FlowBase
import MoulinHelped.Proof.Packed.SumThin
import MoulinHelped.Proof.Programs.Plan
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

variable (t : Task G) (h : RoundLog G)
def _root_.MoulinHelped.RoundLog.shownOwn (w : Party G → Response G) (i : Party G) : PartyState G := match w i with
  | .disclosed k d => ⟨k, h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0, d⟩
  | _ => ⟨0, 0, 0⟩
def _root_.MoulinHelped.Task.SharesKeys (i j : Party G) : Prop := j ∈ t.parties.erase i ∧ (i ∈ t.dealers ∨ j ∈ t.dealers ∨ t.slots ≠ 0)
def _root_.MoulinHelped.RoundLog.sentOf (i : Party G) (n : ℕ) : Option (Outgoing G (PartyState G)) :=
  (replayed (t.plan.party t i) (h.rounds.map (·.2.broadcast)))[n]?
def shownWord (x : Response G) : Prop := x matches .disclosed ..
def _root_.MoulinHelped.RoundLog.ended (w : Party G → Response G) : Finding G :=
  let y := sortMessages t w shownWord
  if y.Nonempty then y else
  let o := h.shownOwn t w
  let names := t.sortedParties.filter fun i => i ∈ G.corrupt ∧ ((∃ j, t.SharesKeys i j ∧ (o i).streams j ≠ h.streams i j) ∨
    i ∈ t.rounders ∧ ∃ c < t.candidates, (o i).dither c ≠ h.dither i c)
  let pairs := (t.sortedParties.product t.sortedParties).filterMap fun (i, j) =>
    if i < j ∧ t.SharesKeys i j ∧ (o i).streams j ≠ ((o j).streams i).swap then some {i, j} else none
  if names ≠ [] ∨ pairs ≠ [] then { blamed := names, disputes := pairs } else
  let differs (i : Party G) := (List.zipWith (fun s y => s.body (o i) ≠ y.1 i)
    (replayed (t.plan.party t i) (h.rounds.map (·.2.broadcast))) h.rounds).tail.findIdx id
  { blamed := t.sortedParties.filter fun i => differs i + 1 < h.rounds.length ∧ ∀ j ∈ t.parties, differs i ≤ differs j }
structure _root_.MoulinHelped.RoundLog.Clean (w : Party G → Response G) : Prop where
  shown : ∀ i ∈ t.parties, ∃ k d, w i = .disclosed k d
  keys : ∀ i ∈ t.parties ∩ G.corrupt, ∀ j, t.SharesKeys i j → (h.shownOwn t w i).streams j = h.streams i j
  dith : ∀ i ∈ t.rounders ∩ G.corrupt, ∀ c < t.candidates, (h.shownOwn t w i).dither c = h.dither i c
  pairs : ∀ i ∈ t.parties, ∀ j, t.SharesKeys i j → (h.shownOwn t w i).streams j = ((h.shownOwn t w j).streams i).swap
  replay : ∀ i ∈ t.parties, ∀ n, 1 ≤ n → n < h.rounds.length → ∃ s, h.sentOf t i n = some s ∧
    ∃ y ∈ h.rounds[n]?, s.body (h.shownOwn t w i) = y.1 i
def EmptyClean : Prop := ∀ (G : Setup) (t : Task G) (h : RoundLog G) w, ¬ (h.ended t w).Nonempty → h.Clean t w
def EndsSplit : Prop := ∀ (G : Setup) (t : Task G) (h : RoundLog G) c, h.discloseAndReplay t c =
  (fun y => h.ended t y.2.1) <$> gather t {} false fun j => move (.abort (c j))

variable (o : Party G → PartyState G)
structure Agree : Prop where
  keys : ∀ i ∈ t.parties, ∀ j, t.SharesKeys i j → (o i).streams j = ((o j).streams i).swap
  handed : ∀ b, ∀ i ∈ t.parties, ∀ j ∈ t.parties, (o j).received b i = t.plan.entry t i (o i) b j
def sentAt (l : List (Broadcast G)) (j : Party G) (n : ℕ) : Message G :=
  ((replayed (t.plan.party t j) l)[n]?).elim {} fun s => s.body (o j)
def Replies (l : List (Broadcast G)) : Prop := ∀ n r, 1 ≤ n → l[n]? = some r →
  (r.sum = ∑ j ∈ t.dealers.toFinset, (sentAt t o l j n).sum ∧ ∀ j ∈ t.parties, r.list j = (sentAt t o l j n).entry j) ∧
  (n = 2 → #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts))
def totals : Dealt := fun b n => (MoulinMajority.through G.point (t.core b) (fun j => t.plan.points t j (o j) b) 0 n).1
def Bad (d : Dealt) : Prop := (∃ n < t.plan.signs, d false n = 0) ∨
  ∃ e ∈ Icc 1 t.plan.k2, ofCoords (fun c : Fin 8 => d false (t.plan.signs + t.plan.masks + 16 + c)) = (e : Kp)
def Sure {β : Type} (v : Dealt) : Program Affine β → Prop
  | .done _ => True
  | .fail => False
  | .step c k => ∀ r : List (Fp × Affine), List.Forall₂ (MeetsAt v) c r →
      (∀ z ∈ c.zip r, z.1.mask = none → z.2.1 = z.1.truth v) → Sure v (k r)
def Good : Prop := ∀ (G : Setup) (t : Task G), t.Ok → 0 < t.attempts → ∀ (v : Dealt) (y : Vals) (r : Broadcast G),
  (∀ n < t.plan.signs, (y n).1 = v false n ^ 2 ∧ v false n ≠ 0) → Sure v (t.plan.program (signsOf y) (candidateOf t r))
def TrueRun : Prop := ∀ (G : Setup) (t : Task G) (o : Party G → PartyState G) (l : List (Broadcast G)), G.Ok → t.Ok → 0 < t.attempts → t.slots = 0 →
  Agree t o → Replies t o l → ∀ i ∈ t.parties, (t.plan.party t i).after (l.map fun r => (r, r.list)) = .fail → Bad t (totals t o)

def residues (i : Party G) (c : ℕ) : Pair := residue t.row (both (after (2816 * c) (t.plan.additiveShare t i (o i)))) ((o i).dither c)
def rowSum (r : Broadcast G) (e : Party G → ℕ → Pair) (g : ℕ) : ℤ :=
  ∑ n ∈ range (2816 * t.audits) with r.rows g n, ∑ i ∈ t.rounders, flat (e i ((r.audited.sort (· ≤ ·)).getD (n / 2816) 0)) (n % 2816)
def RowOk (x : ℤ) : Prop := 500 * x ^ 2 ≤ 8027 * (2816 * t.audits * #t.rounders) * (Moulin.P : ℤ) ^ 2
def AuditTrue : Prop := ∀ (G : Setup) (t : Task G) (o : Party G → PartyState G) (h : RoundLog G) (r : Broadcast G) (b : Party G → Message G),
  G.Ok → t.Ok → 0 < t.attempts → t.slots = 0 → Agree t o → #r.audited = t.attempts → r.audited ⊆ range (2 * t.attempts) →
  (∃ y ∈ h.rounds[2]?, ∀ i ∈ t.rounders, (y.1 i).toCoordinator = t.plan.roundingMessage t i (o i)) →
  (∀ i ∈ t.parties, (b i).toCoordinator = (t.plan.audit t i (o i) r).toCoordinator ∧ (b i).seeds = (t.plan.audit t i (o i) r).seeds) → ¬ (h.audit t r b).2 → ∃ g < 40, ¬ RowOk t (rowSum t r (residues t o) g)

def AuditAny : Prop := ∀ (G : Setup) (t : Task G) (o : Party G → PartyState G) (h : RoundLog G) (r : Broadcast G) (b : Party G → Message G),
  G.Ok → t.Ok → 0 < t.attempts → (∀ i ∈ t.rounders, ∀ j ∈ t.rounders, i ≠ j → (o i).streams j = ((o j).streams i).swap) →
  (∃ c, ∀ j ∈ t.holders, cut (2816 * t.candidates, 2816 * t.candidates) (t.plan.nonceMask t j (o j)) = curve t.f c (G.point j)) →
  #r.audited = t.audits → r.audited ⊆ range t.candidates → (∃ y ∈ h.rounds[2]?, ∀ i ∈ t.rounders, (y.1 i).toCoordinator = t.plan.roundingMessage t i (o i)) →
  (∀ i ∈ t.holders, (b i).toCoordinator = (t.plan.audit t i (o i) r).toCoordinator ∧ (b i).seeds = (t.plan.audit t i (o i) r).seeds) →
  ¬ (h.audit t r b).2 → ∃ g < 40, ¬ RowOk t (rowSum t r (residues t o) g)

def centred (e : Both Fp) : Pair := (fun k => (e.1 k).valMinAbs, fun k => (e.2 k).valMinAbs)
def ResidueLaw : Prop := ∀ (r : Row), Thin r → ∀ (m : ℕ) (x : Fin m → Both Fp) (F : (Fin m → Pair) → ℝ≥0∞),
  mean (each m fun _ => dither r) (fun d => F fun k => residue r (x k) (d k)) ≤
    .ofReal Chain.dithered ^ m * mean (each m fun _ => unif (Both Fp)) fun e => F fun k => centred (e k)
def Uniform : Prop := ∀ (G : Setup) (t : Task G) (d : Dealt), t.Ok → 0 < t.attempts →
  mean (unif (Fin (2 ^ 22) → Fp)) (fun x => if Bad t (fun b n => if b = false then d b n + nth x n else d b n) then 1 else 0) ≤
    (t.plan.signs : ℝ≥0∞) / Moulin.P + t.plan.k2 / (Moulin.P : ℝ≥0∞) ^ 8
def Number : Prop := ∀ s k2 : ℕ, s ≤ 2125260 → k2 ≤ 3881 →
  (s : ℝ) / Moulin.P + k2 / (Moulin.P : ℝ) ^ 8 + 1.00001 * 80 * Real.exp (-(2 * 8027 / 500)) ≤ 2 ^ (-22.88 : ℝ)

end MoulinHelped.Find
