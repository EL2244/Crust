-- Counterpart under static corruption: `MoulinHelped.Proof.LinkShape`.
import MoulinHelped.Adaptive.OnBytes.Proof.ByteFacts
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q β : Type} {R : Q → Type}

def liveAt (m : Outgoing G O) (live : ℕ) : ℕ := match m.step with | .testValue y => (List.range 32).countP (y · ≠ none) | _ => live
def Follows (ok : List (Broadcast G) → ℕ → Outgoing G O → Prop) (call : Q → Prop) (ans : (x : Q) → R x → Prop)
    (fin : List (Broadcast G) → β → Prop) : PartySteps G O Q R β → List (Broadcast G) → ℕ → Prop
  | .done b, past, _ => fin past b
  | .fail, _, _ => True
  | .send m k, past, live => ok past (liveAt m live) m ∧ ∀ r l, Follows ok call ans fin (k r l) (r :: past) (liveAt m live)
  | .ask x k, past, live => call x ∧ ∀ y, ans x y → Follows ok call ans fin (k y) past live
def Field.Tags : Field G → Bool | .echo .. | .batched .. => true | _ => false
variable (t : Task G) (i : Party G)
def Leaver : Prop := i ∈ t.parties \ t.holders
def echoOf (f : Field G) : Finset (Party G) := if Leaver t i then {i} else (f.senders t).toFinset
def Shaped (tidy : O → Prop) (F : List (Field G)) (m : Outgoing G O) : Prop := match F.find? Field.Tags with
  | none => m.echo = ∅
  | some f => m.echo = echoOf t i f ∧ m.spread = (f matches .batched ..) ∧ ∀ o j, tidy o → i ∈ f.senders t →
      (m.body o).entry j = if m.spread then cut (Form.span (f.piece t).1) ((m.body o).entry j)
        else cut (Form.span (f.entry t i)) ((m.body o).entry i)
def passAt : ℕ := match t with | .keygen _ => 23 | .batch _ _ K => if K.slots = 0 then 17 else 18 | .reshare .. => 3
def Tidy (o : OutputShares) : Prop := cut (12, 0) (o .seedCoin) = o .seedCoin
def Picks : (x : Ask) → x.Ans → Prop | .offsets _ _ _ wt, y => ∀ τ, y τ ≠ none → τ < 32 ∧ wt τ ≠ none | _, _ => True
def Stores (P : KeyInfo → Prop) : Ask → Prop | .store key _ => P key | _ => True
def Waiting (s : State G) (e : ℕ) : Prop := ∃ k, s.fast.waits.lookup e = some k ∧
  ∀ r l, Follows (fun _ _ _ => True) (Stores fun _ => False) (fun _ _ => True) (fun _ _ => True) (k r l) [] 0
abbrev Fields (past : List (Broadcast G)) (_ : ℕ) (m : Outgoing G OutputShares) : Prop := Shaped t i Tidy (t.rounds.getD past.length []) m
def Shapes : Prop := ∀ (G : Setup) (t : Task G) (i : Party G), G.Fit → t.Ok → i ∈ t.parties ∪ t.receivers →
  Follows (fun past _ m => past.length < passAt t ∧ Shaped t i (fun _ => True) (t.rounds.getD past.length []) m ∧ (past.length ≤ 1 → m.lists = false) ∧
      (past.length = 3 → t.attempts ≠ 0 → i ∈ t.rounders → ∀ r ∈ past.head?, ∀ c ∈ r.audited, c < t.candidates ∧
        ∀ o, (m.body o).seeds c = some (o.dither c)))
    (fun _ => True) (fun _ _ => True) (fun past κ => past.length = passAt t ∧ (∀ o, Tidy (κ.out i o) ∧ (t matches .keygen _ → κ.out i o .wideMask = 0)) ∧ ¬ Leaver t i) (t.plan.party t i) [] 0 ∧
  ∀ past : List (Broadcast G), t.slots = 0 → (past.length = passAt t → match t with
    | .keygen ρ => ∀ rid no of, Follows (Fields t i) (Stores fun y => y.runNo = no ∧ y.keyNo = of ∧ y.committee = ρ) Picks (fun _ _ => True)
        (keygenFinish t i rid no of) past 0
    | .batch _ key _ => ∀ word told, Follows (Fields t i) (Stores fun _ => False) Picks (fun now _ => now.length = 19) (openMaskedKey t i key word told) past 0
    | .reshare _ key ρ => ∀ no, Follows (Fields t i) (Stores fun y => y = { key with runNo := no, committee := ρ }) Picks (fun _ _ => True)
        (resharing t i key ρ no) past 0) ∧
    ∀ pool ts msg, t.receivers = ∅ → ts.Pairwise (· < ·) →
      Follows (fun now live m => ∀ taken, Shaped t i Tidy ((onlineRounds t ts.length live taken).getD (now.length - past.length) []) m)
        (Stores fun _ => False) Picks (fun _ _ => True) (signing t i pool ts msg) past 0
/-- The lemmas on tasks carry a set of corrupt parties that they do not read. This one fills the place. -/
@[reducible] def noBad : Bad := ⟨fun _ => False⟩
attribute [local instance] noBad
theorem Leaver.packed {t : Task G} {i : Party G} (h : Leaver t i) : t.slots ≠ 0 := fun e => by simp [Leaver, Task.holders_plain e] at h
theorem echoOf_plain {t : Task G} (h : t.slots = 0) (i : Party G) (f : Field G) : echoOf t i f = (f.senders t).toFinset := if_neg fun u => u.packed h
theorem passAt_packed {t : Task G} (h : t.slots ≠ 0) : passAt t = 18 := by obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed h; rfl
end MoulinHelped.Adaptive.OnBytes.Linking
