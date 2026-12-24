import ExactSeeds.SlotBatch.Proof.Joined.Rel
import ExactSeeds.Proof.ReduceOffFlat
import LowerBounds.Exact.Proof.Law
/-! # A program with no calls, beside a program under a host -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Backs
open Classical Finset Function
open Common hiding law
open LowerBounds.Exact (law)
open ExactSeeds.Proof.Reduce (Draws)

section Twin
variable {Q Q' α β α' β' σ σ' τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q') → τ → PMF (R' x × τ))
/-- The result of `p` is coupled to the result of `p'` and the last state of the host. -/
def Twin (Rel : α → β → τ → Prop) (p : Prog Empty (fun _ => Unit) α) (p' : Prog Q' R' β) (t : τ) : Prop :=
  Coupled (fun a r => Rel a r.1 r.2) 1 0 (law p) (lawWith g p' t)
variable {g} {Rel : α → β → τ → Prop} {Rel' : α' → β' → τ → Prop} {p : Prog Empty (fun _ => Unit) α} {p' : Prog Q' R' β} {t : τ}
theorem Twin.mono {Rel₂ : α → β → τ → Prop} (c : Twin g Rel p p' t) (i : ∀ a b t, Rel a b t → Rel₂ a b t) : Twin g Rel₂ p p' t :=
  Coupled.mono c (fun _ _ r => i _ _ _ r) le_rfl le_rfl
theorem Twin.pure {a : α} {b : β} (r : Rel a b t) : Twin g Rel (pure a) (pure b) t := by
  unfold Twin; rw [LowerBounds.Exact.law_pure]; exact Coupled.pure r
theorem Twin.bind {f : α → Prog Empty (fun _ => Unit) α'} {f' : β → Prog Q' R' β'} (c : Twin g Rel p p' t)
    (c' : ∀ a b t, Rel a b t → Twin g Rel' (f a) (f' b) t) : Twin g Rel' (p >>= f) (p' >>= f') t := by
  unfold Twin; rw [LowerBounds.Exact.law_bind, lawWith_seq]
  simpa using Coupled.bind c fun a r h => c' a r.1 r.2 h
theorem Twin.map {f : α → α'} {f' : β → β'} (c : Twin g (fun a b t => Rel' (f a) (f' b) t) p p' t) :
    Twin g Rel' (f <$> p) (f' <$> p') t := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact c.bind fun _ _ _ r => .pure r
theorem Twin.left {f : α → α'} {Rel' : α' → β → τ → Prop} (c : Twin g (fun a b t => Rel' (f a) b t) p p' t) :
    Twin g Rel' (f <$> p) p' t := by
  rw [← id_map p']; exact c.map
/-- Draws on the left, beside a call whose answer is drawn. -/
theorem Twin.of_laws {l : PMF α} {l' : PMF (β × τ)} (hp : Draws p l) (hp' : lawWith g p' t = l')
    (c : Coupled (fun a r => Rel a r.1 r.2) 1 0 l l') : Twin g Rel p p' t := by
  unfold Twin; rw [hp.law, hp']; exact c
theorem Twin.sample (l : PMF α) {Rel : α → α → τ → Prop} (r : ∀ a, Rel a a t) : Twin g Rel (sample l) (sample l) t := by
  refine .of_laws (Draws.sample l) (lawWith_sample _ _ _) ?_
  have := Coupled.map (f := id) (g := fun a => (a, t)) (Rel := fun a r => Rel a r.1 r.2)
    ((Coupled.refl l).mono (fun a b e => e ▸ r a) le_rfl le_rfl)
  rwa [PMF.map_id] at this
/-- One program under two hosts that stay side by side on the calls that it makes. -/
theorem Twin.serve {o : Q → Bool} {k : (x : Q) → σ → Prog Empty (fun _ => Unit) (R x × σ)} {k' : (x : Q) → σ' → Prog Q' R' (R x × σ')}
    {Inv : σ → σ' → τ → Prop}
    (hk : ∀ x s s' t, o x = false → Inv s s' t → Twin g (fun a b t => a.1 = b.1 ∧ Inv a.2 b.2 t) (k x s) (k' x s') t)
    {q : Prog Q R α} (hq : q.Calls o 0) {s : σ} {s' : σ'} {t : τ} (hs : Inv s s' t) :
    Twin g (fun a b t => a.1 = b.1 ∧ Inv a.2 b.2 t) (q.serve k s) (q.serve k' s') t := by
  induction q using Prog.induction_do generalizing s s' t with
  | hp a => exact .pure ⟨rfl, hs⟩
  | hs β l f ih =>
    rw [serve_seq, serve_seq, serve_sample, serve_sample]
    refine Twin.bind (Rel := fun a b u => a.1 = b.1 ∧ Inv a.2 b.2 u) (.map (.sample l fun _ => ⟨rfl, hs⟩)) ?_
    rintro ⟨a, s₁⟩ ⟨b, s₂⟩ u ⟨rfl, i⟩
    exact ih a (hq a) i
  | hc x f ih =>
    rw [serve_seq, serve_seq, serve_call, serve_call]
    have ox : o x = false := by have := hq.1; cases e : o x <;> simp_all
    refine (hk x s s' t ox hs).bind ?_
    rintro ⟨a, s₁⟩ ⟨b, s₂⟩ u ⟨rfl, i⟩
    exact ih a (by have := hq.2 a; rwa [Nat.zero_sub] at this) i
end Twin

/-- A fact on the support of the left side may be added. -/
theorem coupled_support {α β : Type} {Rel : α → β → Prop} {P : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (hP : ∀ a ∈ p.support, P a) : Coupled (fun a b => Rel a b ∧ P a) 1 0 p p' := fun F F' h1 hF => by
  have e : mean p F = mean p fun a => if P a then F a else 0 :=
    le_antisymm (mean_mono p fun a ha => by rw [if_pos (hP a ha)]) (mean_mono p fun a _ => by split_ifs <;> simp)
  rw [e]
  refine c _ F' (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => ?_
  split_ifs with k
  exacts [hF a b ⟨r, k⟩, zero_le]

/-! ## The draw of a batch -/

open ExactSeeds.Proof.Reduce (severalP draws_several draws_uniformSlots slotsP)
variable {Q : Type} {R : Q → Type} {N : ℕ}
theorem draws_masks (σ : Slots) (r : BatchReq N) : Draws (masks σ r : Prog Q R _) (law (masks σ r)) := by
  have k {Q : Type} {R : Q → Type} := (Draws.each (Q := Q) (R := R) fun i : Fin (max r.attempts.length (max r.kept r.fresh)) =>
    draws_uniformSlots σ fun | .low => i.val < r.attempts.length | .kept => i.val < r.kept | .fresh => i.val < r.fresh).map
      fun v i => if h : i < max r.attempts.length (max r.kept r.fresh) then v ⟨i, h⟩ else 0
  exact k.of_eq (k.law).symm
section Laid
variable (ρ : Rule) (σ : Slots) (A : Mat) (b : ℕ) (r : BatchReq N) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) (h : Held ρ)
  (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate)
/-- New values under the number `b`, and old ones elsewhere. -/
def here {α : Type} (new : ℕ → α) (old : Name → α) : Name → α := fun x => if x.1 = b then new x.2 else old x
/-- The wires with the new parts and gates. -/
def grown : Held ρ := { h with
  kept := here b k h.kept, fresh := here b f h.fresh, parts := here b (r.attempts.getD · default) h.parts
  gate := here b (fun i p => (g i p).val + named i p) h.gate }
def madeOf : Made := ⟨k, f, fun i => if i < r.attempts.length then (grown ρ b r named h k f g).nonce (b, i) else 0, g⟩
/-- The slots of the batch. -/
def slotsOf (m : Made) (ω : ρ.Coins) (ζ : ℕ → PerSlot Fp) (i : ℕ) : PerSlot Slot
  | .low, j => slotOf σ.low 64 (spotsW (A.app (modq (m.nonces i)))) j (ζ i .low j) (ρ.place ω i .low j, ρ.number ω ζ i .low j)
  | .kept, j => slotOf σ.kept 32 (spotsY (m.kept i)) j (ζ i .kept j) (ρ.place ω i .kept j, ρ.number ω ζ i .kept j)
  | .fresh, j => slotOf σ.fresh 32 (spotsY (m.fresh i)) j (ζ i .fresh j) (ρ.place ω i .fresh j, ρ.number ω ζ i .fresh j)
/-- All wires after the batch has gone on. -/
def laid (ω : ρ.Coins) (ζ : ℕ → PerSlot Fp) : Held ρ :=
  { grown ρ b r named h k f g with
    slot := here b (slotsOf ρ σ A (madeOf ρ b r named h k f g) ω ζ) h.slot
    spoils := update h.spoils b (some (madeOf ρ b r named h k f g, ζ, ω)) }
/-- Their distribution. -/
def goLaw : PMF (Held ρ) :=
  (severalP r.kept (nonce 3) 0).bind fun k => (severalP r.fresh (nonce 2) 0).bind fun f =>
    (severalP r.gates (unif Gate) 0).bind fun g => (ρ.coins z (madeOf ρ b r named h k f g)).bind fun ω =>
      (law (masks σ r)).bind fun ζ => .pure (laid ρ σ A b r named h k f g ω ζ)
theorem draws_go (s : Pair) : Draws ((trueValues (Q := Q) (R := R) N ρ σ A s).go b r z named h) (goLaw ρ σ A b r z named h) := by
  refine (draws_several _ _ _).bind fun k => (draws_several _ _ _).bind fun f => (draws_several _ _ _).bind fun g =>
    (Draws.sample _).bind fun ω => (draws_masks σ r).bind fun ζ => (Draws.pure _).of_eq ?_
  congr 1
end Laid
end ExactSeeds.SlotBatch.Joined.Proof.Backs
