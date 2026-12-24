import Gyre.Party.Many.Proof.DeliverFacts
import Gyre.Party.Many.Proof.DeliverClaims
import Gyre.Party.Many.Proof.DeliverEnterBase
/-! # Tools for a member that enters a node -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x x' : Member} {wl : Wallet p} {t' : TProc p κ K}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)}
theorem Gives.refresh (hn : y.n = n) (hp : w.s.procs[n]? = some t) : Gives gt gp z H E sign (refresh κ K y u) w
    (t.seen.elim { u with halted := t.halted } fun V => { u with events := V.rest, view := digestBytes V.V, halted := t.halted }, t.halted) w := by
  obtain ⟨o, g, e₁, e₂⟩ := gives_status (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) hp
  refine (hn ▸ g).bind ?_
  rw [e₂, e₁]; cases t.seen <;> exact .pure _
variable (gt gp z sign w n t B v c sl x wl D r y u l₀) in
/-- What holds when a member is about to enter a node, or to answer at one. -/
structure Ready : Prop extends Setting gt gp z w t B v c sl x wl r D where
  room : n < w.d.shades.length
  proc : w.s.procs[n]? = some t
  said : ∀ a, a ∈ x.stated ∨ a ∈ x.earlier → ∃ e ∈ t.said, a = digestBytes e
  view : r.view.length = 64
  past : ∀ e ∈ w.d.signed, e.2 = (seen κ gt gp).digest (e.1.headD 0).val e.1.tail ∧ (e.1.head? = some 14 ∨ e.1.head? = some 11)
  apart : w.d.twin = false → (w.d.signed.map (·.2)).Nodup
  log : ∃ l, w.b.signed = l ++ l₀ ∧ (l.map fun e => e.2.drop (e.2.length - 64)).Perm (w.d.signed.map (·.2))
  who : y.n = n ∧ y.me = x.me ∧ y.party = t.party ∧ y.task = x.task ∧ y.name = digestBytes t.duty.task ∧ y.hello = x.hello.take helloHead ∧
    y.com = t.com ∧ y.next = t.duty.next.com ∧ y.slot = t.slot.val
  same : y.seen = x.seen ∧ y.approved = x.approved ∧
    (y.stored.map fun a => (a.1, a.2.1, a.2.2.1)) = (x.stored.map fun a => (a.1.sharing.name, a.1.sharing.rho, a.1.sharing.t)) ∧
    (w.Fits sign → y.stored.map (·.2.2.2) = x.stored.map (·.2))
  batch : y.batch = x.batch ∧ y.seed = List.ofFn wl.seed
  pub : u.D = r.members ∧ u.shown = r.shown ∧ u.vote = r.vote ∧ u.stated = x.stated ∧ u.earlier = x.earlier ∧
    (∀ a ∈ u.stated, a = (seen κ gt gp).digest 17 u.text ∧ u.text.length = 193) ∧
    ∀ a ∈ u.earlier, a = (seen κ gt gp).digest 17 u.earlierText ∧ u.earlierText.length = 193
/-- The member ends at `r'` with no new signature and no new share. -/
theorem Ready.ends (A : Ready gt gp z sign w n t B v c sl x wl D r y u l₀) {r' : Run} {u' : Pub p} {st er lg fs}
    (ht : t'.party = t.party ∧ t'.duty = t.duty ∧ t'.slot = t.slot ∧ t'.s1 = t.s1 ∧ t'.nonce = t.nonce ∧ t'.spare = t.spare ∧
      t'.approved = t.approved ∧ t'.batch = t.batch ∧ t'.out = t.out ∧ t'.coins = t.coins ∧ t'.own = t.own)
    (live : Live gt H E { x with phase := .running r', stated := st, earlier := er, log := lg } r' t' B D)
    (hu : u'.D = r'.members ∧ u'.locked = r'.locked ∧ u'.shown = r'.shown ∧ u'.vote = r'.vote ∧ u'.stated = st ∧ u'.earlier = er ∧
      u'.halted = t'.halted ∧ (∀ a ∈ u'.stated, a = (seen κ gt gp).digest 17 u'.text ∧ u'.text.length = 193) ∧
      (∀ a ∈ u'.earlier, a = (seen κ gt gp).digest 17 u'.earlierText ∧ u'.earlierText.length = 193) ∧
      (t'.halted = false → u'.view = r'.view ∧ (∀ V ∈ t'.seen, u'.events = V.rest) ∧ ∀ v note k, r'.plan = .show v note k → u'.own = v)) :
    Here gt gp z H E sign v c sl l₀ n { x with phase := .running r', stated := st, earlier := er, log := lg } wl
      { w with
        d := { w.d with shades := w.d.shades.set n { y with phase := .running u' } }
        s := { w.s with procs := w.s.procs.set n t', first := fs } } { y with phase := .running u' } t' := by
  obtain ⟨h₁, h₂, h₃, h₅, h₆, h₇, h₈, h₉, k₁, k₂, k₃⟩ := ht
  exact ⟨A.ground, A.slot.congr h₁ h₂, List.getElem?_set_self A.room, List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.proc).1,
    A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨h₁, h₂, h₃, h₅, h₆, h₇⟩ (h₈ ▸ A.base.approved),
    ⟨B, D, A.dealt.congr (by exact ⟨rfl, rfl, rfl⟩) ⟨h₁, h₂, h₉, k₁, k₂, k₃⟩, live⟩,
    ⟨by rw [Records.Typed.Proc.com, h₁, h₂, h₃]; exact A.who, A.same, A.batch.1, A.batch.2, u', rfl, hu⟩,
    ⟨fun e he => ⟨(A.past e he).1, (A.past e he).2.imp id .inl⟩, A.apart, A.log⟩⟩
end Gyre.Party.Many
