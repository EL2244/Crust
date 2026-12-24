import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.Approvals.CoreFlow
import MoulinHelped.Proof.FlowBase
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core
variable {G : Setup} {β γ : Type} (t : Task G) (i : Party G)

def lastAt : ℕ := match t with | .keygen _ => 31 | .reshare .. => 8 | .batch .. => 0
def Fits (l : Party G → Vals) : Prop := (fit G.point t.testers (t.degree true) l).isSome
def Listing (m : Outgoing G OutputShares) : Prop :=
  m.echo = t.testers ∧ m.lists = true ∧ m.spread = false ∧ ∀ o j j', (m.body o).entry j = (m.body o).entry j'
def keyOf : List (Broadcast G) → Shared.Gauss.Key × Vec 6 Fq
  | r :: _ :: r' :: _ => let c (l : Party G → Vals) := (fit G.point t.parties t.f l).getD 0
    (rhoOf fun n => (c r'.list 0 n).1, Moulin.Proof.reduced fun n => (cut (1536, 0) (fun k => c r.list (k % (t.f + 1)) (k / (t.f + 1))) n).1)
  | _ => (0, 0)
def Ends (past : List (Broadcast G)) : Ask → Prop
  | .store key _ => i ∈ t.testers ∧ (∀ r ∈ past.head?, Fits t r.list) ∧ ∀ ρ, t = .keygen ρ → (key.rho, key.t) = keyOf t (past.drop 4)
  | _ => True
def Lists (fin : β → List (Broadcast G) → Prop) : PostCommit G β → List (Broadcast G) → Prop
  | .done a, past => fin a past
  | .fail, _ => True
  | .send m k, past => (past.length + 1 = lastAt t → Listing t m) ∧ ∀ r l, (m.spread = false → l = r.list) → Lists fin (k r l) (r :: past)
  | .ask x k, past => Ends t i past x ∧ ∀ y, Lists fin (k y) past
variable {t i} {fin : β → List (Broadcast G) → Prop} {past : List (Broadcast G)}
theorem lists_bind {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Lists t i (fun a past => Lists t i fin (f a) past) p past) :
    Lists t i fin (p >>= f) past := by
  induction p generalizing past with
  | done a => exact h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l u => ih r l (h.2 r l u)⟩
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem lists_require {p : Prop} {fin : Unit → List (Broadcast G) → Prop} (h : p → fin () past) : Lists t i fin (require p) past := by
  unfold require; split_ifs with c
  exacts [h c, trivial]
theorem lists_fitted {s f l} {fin : (ℕ → Vals) → List (Broadcast G) → Prop} (h : ∀ c, fit G.point s f l = some c → fin c past) :
    Lists t i fin (fitted s f l) past := by
  unfold fitted; rcases e : fit G.point s f l with _ | c
  exacts [trivial, h c e]
theorem lists_flight {m : Outgoing G OutputShares} {fin : Broadcast G × (Party G → Vals) → List (Broadcast G) → Prop}
    (n : past.length + 1 ≠ lastAt t) (h : ∀ r l, fin (r, l) (r :: past)) : Lists t i fin (exchange m) past :=
  ⟨fun e => (n e).elim, fun r l _ => h r l⟩
theorem lists_listing {s e x step} {fin : (Party G → Vals) → List (Broadcast G) → Prop}
    (n : past.length + 1 = lastAt t → e = t.testers ∧ i ∈ s) (h : ∀ r, fin r.list (r :: past)) :
    Lists t i fin (listing i s e x step) past :=
  ⟨fun u => ⟨(n u).1, decide_eq_true (n u).2, rfl, fun _ _ _ => rfl⟩, fun r l u => by rw [u rfl]; exact h r⟩
theorem lists_ask {x : Ask} {fin : x.Ans → List (Broadcast G) → Prop} (s : Ends t i past x) (h : ∀ y, fin y past) :
    Lists t i fin (ask x) past := ⟨s, h⟩
theorem lists_storing {s key share} {fin : Unit → List (Broadcast G) → Prop} (n : past.length + 1 ≠ lastAt t)
    (k : Ends t i past (.store key share)) (h : ∀ r, fin () (r :: past)) : Lists t i fin (storing s key share) past :=
  ⟨k, fun _ => ⟨fun e => (n e).elim, fun r _ _ => ⟨trivial, fun _ => h r⟩⟩⟩
theorem lists_test {of n x s more} {fin : Unit → List (Broadcast G) → Prop} (m : i ∈ t.testers) (h : past.length + 4 = lastAt t)
    (u : ∀ r₁ r₂ r₃ r₄ : Broadcast G, Fits t r₄.list → fin () (r₄ :: r₃ :: r₂ :: r₁ :: past)) :
    Lists t i fin (tagTest t i of n x s more) past := by
  unfold tagTest
  refine lists_bind (lists_bind (lists_listing (fun _ => ⟨rfl, m⟩) fun r₁ => lists_bind (lists_fitted fun _ _ => ?_)))
  refine lists_bind (lists_bind (lists_listing (fun _ => ⟨rfl, m⟩) fun r₂ => lists_bind (lists_fitted fun _ _ => ?_)))
  refine lists_bind (lists_bind (lists_listing (fun _ => ⟨rfl, m⟩) fun r₃ => lists_bind (lists_fitted fun _ _ => ?_)))
  refine lists_bind (lists_bind (lists_listing (fun _ => ⟨rfl, m⟩) fun r₄ => lists_bind (lists_fitted fun _ e => ?_)))
  exact lists_require fun _ => u r₁ r₂ r₃ r₄ (by rw [Fits, e]; rfl)
theorem lists_keying {ρ rid no of} (m : i ∈ (Task.keygen ρ : Task G).parties) (h : past.length = 23) :
    Lists (.keygen ρ) i (fun _ _ => True) ((fun _ => none) <$> keygenFinish (.keygen ρ) i rid no of : PostCommit G (Option ReadyBatch)) past := by
  refine lists_bind ?_
  unfold keygenFinish openChecked openBatched
  refine lists_bind (lists_flight (by simp [lastAt, h]) fun r₁ _ => ?_)
  refine lists_bind (lists_bind (lists_listing (by simp [lastAt, h]) fun r₂ => lists_bind (lists_fitted fun c e => ?_)))
  refine lists_bind (lists_ask trivial fun A => lists_bind (lists_ask trivial fun g => ?_))
  refine lists_bind (lists_bind (lists_flight (by simp [lastAt, h]) fun r₃ _ => lists_bind (lists_fitted fun _ _ => ?_)))
  refine lists_bind (lists_listing (by simp [lastAt, h]) fun r₄ => lists_bind (lists_fitted fun c' e' => ?_))
  refine lists_bind (lists_require fun _ => lists_bind (lists_require fun _ => ?_))
  refine lists_bind (lists_test m (by simp [lastAt, h]) fun _ _ _ r u => ?_)
  refine lists_storing (by simp [lastAt, h]) ⟨m, fun _ v => by cases v; exact u, fun _ _ => ?_⟩ fun r => trivial
  simp only [List.drop_succ_cons, List.drop_zero, keyOf, e, e', Option.getD_some]
theorem lists_handing {S key ρ no} (h : past.length = 3) :
    Lists (.reshare S key ρ) i (fun _ _ => True) ((fun _ => none) <$> resharing (.reshare S key ρ) i key ρ no : PostCommit G (Option ReadyBatch)) past := by
  refine lists_bind ?_
  unfold resharing
  refine lists_bind (lists_flight (by simp [lastAt, h]) fun r₁ _ => lists_bind (lists_require fun m => ?_))
  replace m : i ∈ (Task.reshare S key ρ : Task G).testers := by rwa [Task.testers, if_neg (ne_empty_of_mem m)]
  refine lists_bind (lists_test m (by simp [lastAt, h]) fun _ _ _ r u => ?_)
  exact lists_storing (by simp [lastAt, h]) ⟨m, fun _ v => by cases v; exact u, nofun⟩ fun r => trivial
theorem lists_batch {S key K} {p : PostCommit G β} {fin' b} (g : Good (.batch S key K) i fin' p past b) :
    Lists (.batch S key K) i (fun _ _ => True) p past := by
  induction p generalizing past b with
  | done a => trivial
  | fail => trivial
  | send m k ih => exact ⟨nofun, fun r l u => ih r l (g.2 r l u)⟩
  | ask x k ih =>
    refine ⟨?_, fun y => ih y (g.2 y)⟩
    cases x with
    | store => exact g.1.2.1.elim
    | _ => trivial
def Storeless : PostCommit G β → Prop
  | .send _ k => ∀ r l, Storeless (k r l)
  | .ask x k => isStore x = false ∧ ∀ y, Storeless (k y)
  | _ => True
theorem storeless_short {p ts m} : Storeless (fastSigning t i p ts m) := by
  refine ⟨rfl, fun mu r _ => ⟨rfl, fun pick => ?_⟩⟩
  show Storeless (require _ >>= _)
  unfold require; split_ifs
  exacts [fun _ _ _ _ _ _ => trivial, trivial]
end MoulinHelped.ByteMove.Tie
