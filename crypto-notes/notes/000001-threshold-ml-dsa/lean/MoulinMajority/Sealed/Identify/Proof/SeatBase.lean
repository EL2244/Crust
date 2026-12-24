import MoulinMajority.Sealed.Identify.Proof.EndsTop
import MoulinMajority.Sealed.Identify.Proof.RefusePlan
import MoulinMajority.Sealed.Identify.Proof.FindSplitEarly
/-! # Where the processes of a logged phase stand: the notions -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open Split (Trace)
/-! ## Paths with the machines and the salts -/
def Wc (o : Table G) : Code D α → St D → Trace G → (α → St D → Trace G → Prop) → Prop
  | .ret a, z, L, Q => Q a z L
  | .draw p k, z, L, Q => ∀ b ∈ p.support, Wc o (k b) z L Q
  | .ask (.inl x) k, z, L, Q => Wc o (k (does o x z).1) (does o x z).2 L Q
  | .ask (.inr x) k, z, L, Q => ∀ a z', Free o x.1 z z' → Wc o (k a) (noted x z') (x.2.salt.elim L fun u => (u, a.salt) :: L) Q
def Both (o : Table G) (p : Coordinator D α) (m : Held G) (z : St D) (L : Trace G) (Q : α → Held G → St D → Trace G → Prop) : Prop :=
  Wc o (p m) z L fun r => Q r.1 r.2
section
variable {o : Table G} {L : Trace G}
theorem Wc.of {p : Code D α} {Q R} (u : Wp o p z Q) (v : Split.Walk (fun _ _ => True) p L R) : Wc o p z L fun a z' L' => Q a z' ∧ R a L' := by
  induction p generalizing z L with
  | ret a => exact ⟨u, v⟩
  | draw p k ih => exact fun b hb => ih b (u b hb) (v b hb)
  | ask x k ih => rcases x with x | x; exacts [ih _ u (v _ trivial), fun a z' f => ih a (u a z' f) (v a)]
theorem Wc.mono {p : Code D α} {Q Q' : α → St D → Trace G → Prop} (u : Wc o p z L Q) (e : ∀ a z' L', Q a z' L' → Q' a z' L') : Wc o p z L Q' := by
  induction p generalizing z L with
  | ret a => exact e _ _ _ u
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => rcases x with x | x; exacts [ih _ u, fun a z' f => ih a (u a z' f)]
theorem Wc.and {p : Code D α} {Q Q' : α → St D → Trace G → Prop} (u : Wc o p z L Q) (v : Wc o p z L Q') : Wc o p z L fun a z' L' => Q a z' L' ∧ Q' a z' L' := by
  induction p generalizing z L with
  | ret a => exact ⟨u, v⟩
  | draw p k ih => exact fun b hb => ih b (u b hb) (v b hb)
  | ask x k ih => rcases x with x | x; exacts [ih _ u v, fun a z' f => ih a (u a z' f) (v a z' f)]
theorem Wc.bind {p : Code D α} {f : α → Code D β} {Q : β → St D → Trace G → Prop} (u : Wc o p z L fun a z' L' => Wc o (f a) z' L' Q) : Wc o (p.bind f) z L Q := by
  induction p generalizing z L with
  | ret a => exact u
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => rcases x with x | x; exacts [ih _ u, fun a z' f => ih a (u a z' f)]
theorem Wc.forget {p : Code D α} {Q : α → St D → Trace G → Prop} (u : Wc o p z L Q) : Wp o p z fun a z' => ∃ L', Q a z' L' := by
  induction p generalizing z L with
  | ret a => exact ⟨_, u⟩
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => rcases x with x | x; exacts [ih _ u, fun a z' f => ih a (u a z' f)]
/-- The salts so far stay in the trace. -/
theorem Wc.grows (p : Code D α) : Wc o p z L fun _ _ L' => L ⊆ L' := by
  induction p generalizing z L with
  | ret a => exact List.Subset.refl _
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih =>
    rcases x with x | x
    · exact ih _
    · refine fun a z' _ => (ih a).mono fun _ _ _ u => List.Subset.trans ?_ u
      cases x.2.salt
      exacts [List.Subset.refl _, List.subset_cons_self ..]
variable {p : Coordinator D α} {Q Q' : α → Held G → St D → Trace G → Prop}
theorem Both.of {Q R} (u : Gives o p m z Q) (v : Split.Gives (fun _ _ => True) p m L R) : Both o p m z L fun a m' z' L' => Q a m' z' ∧ R a m' L' := Wc.of u v
theorem Both.mono (u : Both o p m z L Q) (e : ∀ a m' z' L', Q a m' z' L' → Q' a m' z' L') : Both o p m z L Q' := Wc.mono u fun _ _ _ => e _ _ _ _
theorem Both.and (u : Both o p m z L Q) (v : Both o p m z L Q') : Both o p m z L fun a m' z' L' => Q a m' z' L' ∧ Q' a m' z' L' := Wc.and u v
theorem Both.bind {f : α → Coordinator D β} {Q : β → Held G → St D → Trace G → Prop} (u : Both o p m z L fun a m' z' L' => Both o (f a) m' z' L' Q) :
    Both o (p >>= f) m z L Q := Wc.bind u
theorem Both.pure {a : α} (u : Q a m z L) : Both o (Pure.pure a) m z L Q := u
theorem Both.grows : Both o p m z L fun _ _ _ L' => L ⊆ L' := Wc.grows _
theorem Both.forget (u : Both o p m z L Q) : Gives o p m z fun a m' z' => ∃ L', Q a m' z' L' := Wc.forget u
end
/-- The numbers of the salts so far are 0, 1, 2 and so on. -/
def Counted (m : Held G) (L : Trace G) : Prop := m.salts = L.length ∧ L.map (·.1.h.no) = (List.range L.length).reverse

/-! ## What stays true of a process -/
/-- A load that waits has no result. -/
def Unended (z : St D) : Prop := ∀ j p a, proc z j p = some a → ∀ b ∈ a.memory.phases 0, b.wait.isSome → b.result = none
/-- Process p of party j has taken no step under an identifier, or its first such step stands in the log. -/
def Born (j : Party G) (p : ℕ) (z : St D) : Prop := ∃ a, proc z j p = some a ∧ (a.depth = 0 ∧ a.age = 0 ∨ a.depth ≠ 0 ∧
  ∃ run x y notes, (.step j run (.inr (Order.give p x)) (y, some (a.t, a.rid, 0)) notes : Event (layered D)) ∈ z.1.log.events)
def Deep (j : Party G) (p : ℕ) (z : St D) : Prop := ∃ a, proc z j p = some a ∧ a.depth ≠ 0
/-- The reply to round 3, with the word that holds the public parts. -/
def pinned (d : Transcript G) : Broadcast G := { d.reply 3 with word := Identify.wordOf d }
/-- The process has sent the echo that commits, or has passed the commit point with the outputs κ. -/
def Near (t : Task G) (j : Party G) (rid salt : Dig) (r : Broadcast G) (o : PartyState G) (κ : PrepResult G) (a : Proc G) : Prop :=
  a.t = t ∧ a.rid = rid ∧ a.past ≠ [] ∧ (a.past.getLastD {}).sid = salt ∧ ∃ b ∈ a.memory.batch, b.transcript.task = t ∧ 11 ≤ b.transcript.past.length ∧
    pinned b.transcript = r ∧ b.own = o ∧ (a.memory.phases 0 = none ∧ (∀ k ∈ b.wait, ∃ s y, b.log.head? = some (s, y) ∧ s.spread = false ∧
      (t.plan.party t j).after b.transcript.gots = .send s k ∧ ∀ r, k r r.list = .done κ) ∨
    (a.memory.phases 0).isSome ∧ (t.plan.party t j).after b.transcript.gots = .done κ)
/-- The process is live on the hash th, and its load waits no more. -/
def Firm (th : Dig) (a : Proc G) : Prop := a.live ∧ a.th = th ∧ a.memory.batch.isSome ∧ ∃ b ∈ a.memory.phases 0, b.wait = none
def partAt (t : Task G) (r₃ : Broadcast G) (o : Party G → PartyState G) (told : ℕ → Option (ℕ → Moulin.Fp)) (τ : ℕ) : Moulin.Proof.Both Common.Fq :=
  let r := rounded t (shownBy t told (fun j => (o j).received true j) τ) 0
  both (fun k => ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (o i) (2816 * candidateOf t r₃ τ + k)).2) + (modq r.1, modq r.2)
/-- An entry with the number of its salt, its identifier and its salt. -/
abbrev Label (G : Setup) := Outcome G × ℕ × Dig × Dig
def Placed (w : World D) (z : St D) (L : Trace G) : Label G → Prop
  | (.load t c _ got, _, rid, salt) => ∀ p ∈ got, t.Ok ∧ ∃ (κ : PrepResult G) (r : Broadcast G) (o : Party G → PartyState G), (∀ τ, p.image τ ≠ none ↔ κ.revealed τ ≠ none) ∧
      ∀ j ∈ t.signers \ G.corrupt, ∃ a, proc z j (c j) = some a ∧ Near t j rid salt r (o j) κ a
  | (.phase t c p part ts _ _, no, rid, salt) => (∃ S K, t = .batch S p.key K) ∧ t.Ok ∧ p.key ∈ w.pub.1 ∧
      (∃ x ∈ L, x.1.h.no = no ∧ x.1.h.rid = rid ∧ x.2 = salt) ∧ (∀ τ ∈ ts, p.image τ ≠ none) ∧ ∃ (κ : PrepResult G) (th : Dig) (r : Broadcast G) (o : Party G → PartyState G),
      ((∀ τ, p.image τ ≠ none → κ.revealed τ ≠ none) ∧ ∀ τ, ∀ y ∈ p.image τ, y = imageBy t r.word κ.revealed τ (ora w (.a p.key.rho))) ∧ (Rounds t → ∀ τ, κ.revealed τ ≠ none → part τ = partAt t r o κ.revealed τ) ∧
      ∀ j ∈ t.signers \ G.corrupt, Born j (c j) z ∧ ∃ a, proc z j (c j) = some a ∧ Near t j rid salt r (o j) κ a ∧ Firm th a
/-- Two phases lie in one batch on different attempts, or in two batches with different salts and processes. -/
def Parted : Label G → Label G → Prop
  | (.phase t c _ _ ts _ _, no, _), (.phase t' c' _ _ ts' _ _, no', _) => t = t' ∧ c = c' ∧ ts.Disjoint ts' ∨
      no ≠ no' ∧ ∀ j ∈ (t.signers ∩ t'.signers) \ G.corrupt, c j ≠ c' j
  | _, _ => True
def Phased : Outcome G → Prop | .load .. => False | .phase .. => True
/-- What the walk gives for the log. -/
def Seated (w : World D) (z : St D) (L : Trace G) (n : ℕ) (log : List (Outcome G)) : Prop := L.map (·.1.h.no) = (List.range L.length).reverse ∧ L.length ≤ n ∧
  ∃ l : List (Label G), l.map (·.1) = log ∧ (∀ x ∈ l, Placed w z L x) ∧ l.Pairwise Parted ∧ ∀ x ∈ l, Phased x.1 → x.2.1 + 1 < n
/-- The whole program, from the first state. -/
def whole' (dec : Reader G) (pub : List KeyInfo) (n : ℕ) : Coordinator D (KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (Outcome G)) := do
  let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec pub a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
def first' (w : World D) : St D := (⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), ()⟩, [])
end MoulinMajority.Sealed.Identify.Sure
