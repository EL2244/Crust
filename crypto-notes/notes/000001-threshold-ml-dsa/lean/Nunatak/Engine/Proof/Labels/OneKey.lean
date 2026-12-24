import Nunatak.Engine.Proof.Labels.Closed
import Nunatak.Engine.Proof.Wire.Natural
/-! # One unknown key beside a corrupt party

With a corrupt party the byte game reads seeds and pads under one hidden key, so its PRF term under many keys is a term under one. -/
noncomputable section
namespace Nunatak.Engine.Labels.OneKey
open Classical Function Common Common.Channels Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Every call of the program lies in `P`. -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem only_bind {P : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only P p) (hf : ∀ a, Only P (f a)) : Only P (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem only_map {P : Q → Prop} {p : Prog Q R α} (f : α → β) (hp : Only P p) : Only P (f <$> p) :=
  only_bind hp fun _ => trivial
theorem only_call {P : Q → Prop} {x : Q} (h : P x) : Only P (call (R := R) x) := ⟨h, fun _ => trivial⟩
theorem only_top (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_via {P₀ : Q → Prop} {P : Q' → Prop} {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, P₀ x → Only P (h x))
    {p : Prog Q R α} (hp : Only P₀ p) : Only P (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact only_bind (hh x hp.1) fun r => ih r (hp.2 r)
theorem only_serve {P₀ : Q → Prop} {P : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, P₀ x → Only P (h x s))
    {p : Prog Q R α} (hp : Only P₀ p) (s : σ) : Only P (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact only_bind (hh x s hp.1) fun r => ih r.1 (hp.2 r.1) r.2
theorem only_each {P : Q → Prop} (n : ℕ) (f : Fin n → Prog Q R β) (hf : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (hf 0) fun _ => only_bind (ih _ fun i => hf _) fun _ => trivial
theorem only_aside {P : Q → Prop} (ν : (z : Q') → PMF (R' z)) {p : Prog (Q ⊕ Q') (Two R R') α}
    (hp : Only (Sum.elim P fun _ => True) p) : Only P (aside ν p) := by
  refine only_map _ (only_serve (fun x T hx => ?_) hp _)
  rcases x with z | z
  · exact only_map _ (only_call hx)
  · simp only [keeps]; split
    · trivial
    · exact only_map _ fun _ => trivial
end
theorem only_handles {O H X Y : Type} {RO : O → Type} (p₀ : H) (n : ℕ) (hn : 1 ≤ n)
    (p : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) (hp : Only (Sum.elim (fun _ => True) fun y => y.1 = p₀) p)
    (s : Finset H) (hs : s ⊆ {p₀}) : Handles n p s := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s hs
  | ask x k ih =>
    rcases x with y | y
    · exact fun r => ih r (hp.2 r) s hs
    · have h1 : insert y.1 s ⊆ {p₀} := Finset.insert_subset (Finset.mem_singleton.2 hp.1) hs
      exact ⟨((Finset.card_le_card h1).trans (by simp)).trans hn, fun r => ih r (hp.2 r) _ h1⟩
variable [EarlyRule] {F : Field₂} {M : EtaMac} {L : ℕ} (W : World) (c : Corruption) (C : Wire.Code F M L)
theorem play_congr {Q : Type} {R : Q → Type} (Fw : PairKey → Sid → Wire.Record F M L) (lift hash)
    (seed seed' : Party → Sid → Prog Q R (Seed F M)) (pad pad' : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256))
    (h1 : ∀ p, hiddenKey c p → seed p = seed' p) (h2 : ∀ p, hiddenKey c p → pad p = pad' p) (strong B) :
    Wire.play W c C Fw lift hash seed pad strong B = Wire.play W c C Fw lift hash seed' pad' strong B := by
  have e1 : ∀ a s piece keys, Wire.hook W c Fw lift seed a s piece keys = Wire.hook W c Fw lift seed' a s piece keys := by
    intro a s piece keys
    unfold Wire.hook
    congr 1
    funext p rq sd st
    split
    · rw [h1 p ‹_›]
    · rfl
  have e2 : ∀ p nm i j (e : Prog Q R (Fin L → Fin 256)),
      (if hiddenKey c p then pad p nm i j else e) = if hiddenKey c p then pad' p nm i j else e := by
    intro p nm i j e
    split
    · rw [h2 p ‹_›]
    · rfl
  unfold Wire.play
  simp only [e1, e2]
/-- Renames every handle to `p₀`. -/
def ren (p₀ : Party) : (x : (((W.Q ⊕ PadAt) ⊕ Party × Sid) ⊕ Call F M) ⊕ Wire.Hash) →
    Prog ((((W.Q ⊕ PadAt) ⊕ Party × Sid) ⊕ Call F M) ⊕ Wire.Hash)
      (Two (Two (Two (Two W.R fun _ : PadAt => Fin L → Fin 256) fun _ : Party × Sid => Seed F M) (Call.Reply F M)) Wire.Hash.Reply)
      (Two (Two (Two (Two W.R fun _ : PadAt => Fin L → Fin 256) fun _ : Party × Sid => Seed F M) (Call.Reply F M)) Wire.Hash.Reply x)
  | .inl (.inl (.inl (.inl y))) => .ask (.inl (.inl (.inl (.inl y)))) .ret
  | .inl (.inl (.inl (.inr y))) => .ask (.inl (.inl (.inl (.inr (p₀, y.2))))) .ret
  | .inl (.inl (.inr y)) => .ask (.inl (.inl (.inr (p₀, y.2)))) .ret
  | .inl (.inr y) => .ask (.inl (.inr y)) .ret
  | .inr y => .ask (.inr y) .ret
abbrev QQ (W : World) (F : Field₂) (M : EtaMac) := (((W.Q ⊕ PadAt) ⊕ Party × Sid) ⊕ Call F M) ⊕ Wire.Hash
abbrev RR (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) : QQ W F M → Type :=
  Two (Two (Two (Two W.R fun _ : PadAt => Fin L → Fin 256) fun _ : Party × Sid => Seed F M) (Call.Reply F M)) Wire.Hash.Reply
def lift0 : (y : W.Q ⊕ Call F M) → Prog (QQ W F M) (RR W F M L) (Two W.R (Call.Reply F M) y)
  | .inl y => call (R := RR W F M L) (.inl (.inl (.inl (.inl y))))
  | .inr y => call (R := RR W F M L) (.inl (.inr y))
def hash0 (y : Wire.Hash) : Prog (QQ W F M) (RR W F M L) y.Reply := call (R := RR W F M L) (.inr y)
def seed0 (p : Party) (s : Sid) : Prog (QQ W F M) (RR W F M L) (Seed F M) := call (R := RR W F M L) (.inl (.inl (.inr (p, s))))
def pad0 (p : Party) (s : Sid) (i : Signer) (j : Fin 1025) : Prog (QQ W F M) (RR W F M L) (Fin L → Fin 256) :=
  call (R := RR W F M L) (.inl (.inl (.inl (.inr (p, s, i, j)))))
theorem split_only (hc : c.active = true) (Fw : PairKey → Sid → Wire.Record F M L) (strong B) :
    Only (Sum.elim (Sum.elim (fun _ => True) fun y : PadAt => y.1 = c.party) fun y : Party × Sid => y.1 = c.party)
      (splitProg W c C Fw strong B) := by
  have e0 : splitProg W c C Fw strong B = aside (ν F M) (aside Wire.Hash.ν
      (Wire.play W c C Fw (lift0 (L := L) W) (hash0 W) (seed0 W) (pad0 W) strong B)) := by
    unfold splitProg; congr 3
  rw [e0]
  refine only_aside _ (only_aside _ ?_)
  have e1 : Wire.play W c C Fw (lift0 (L := L) W) (hash0 W) (seed0 W) (pad0 W) strong B =
      (Wire.play W c C Fw (lift0 (L := L) W) (hash0 W) (seed0 W) (pad0 W) strong B).via (ren (L := L) W c.party) := by
    rw [Wire.play_via]
    have l : (fun y => (lift0 (F := F) (M := M) (L := L) W y).via (ren (L := L) W c.party)) = lift0 W := by
      funext y; rcases y with y | y <;> rfl
    have h : (fun y => (hash0 (F := F) (M := M) (L := L) W y).via (ren (L := L) W c.party)) = hash0 W := rfl
    rw [l, h]
    exact play_congr W c C Fw _ _ _ _ _ _ (fun p hp => by obtain rfl := hp hc; rfl) (fun p hp => by obtain rfl := hp hc; rfl) strong B
  rw [e1]
  exact only_via (P₀ := fun _ => True)
    (fun x _ => by rcases x with (((y | y) | y) | y) | y <;> exact ⟨by simp, fun _ => trivial⟩) (only_top _)
attribute [local irreducible] Only each
theorem readAll_only {O : Type} {RO : O → Type} (P : O ⊕ Party × Bytes × ℕ → Prop) (p : Party) (s : Sid) (h : ∀ y, P (.inr (p, y))) :
    Only P (readAll (O := O) (RO := RO) p s) := by
  unfold readAll
  generalize Fintype.equivFin Place = n
  generalize Fintype.card Place = m at n
  exact only_map _ (only_each _ _ fun _ => only_call (h _))
attribute [local irreducible] readAll
theorem solver_only (hc : c.active = true) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (strong B) :
    Only (Sum.elim (fun _ => True) fun y : Party × Bytes × ℕ => y.1 = c.party)
      ((toStreams e e' (splitProg W c C Fw strong B)).via padReads) := by
  refine only_via (P₀ := Sum.elim (Sum.elim (fun _ => True) fun y : PadAt => y.1 = c.party) fun y : Party × Bytes × ℕ => y.1 = c.party)
    (fun x hx => ?_) (only_map _ (only_serve (fun x s hx => ?_) (split_only W c C hc Fw strong B) _))
  · rcases x with (y | ⟨p, s, i, j⟩) | y
    · exact only_call trivial
    · exact only_each _ _ fun _ => only_call hx
    · exact only_call hx
  · rcases x with y | ⟨p, sd⟩
    · exact only_map _ (only_call hx)
    · exact only_map _ (readAll_only _ p sd fun _ => hx)
/-- With a corrupt party, the KMAC term is the term of solver 0 alone. -/
theorem one_term (hc : c.active = true) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (strong B) :
    kmacTerm W c C e e' strong B = Common.prf W.env (fun k x => pure (kmac k x)) (toOneKey kmac 0
      ((toStreams e e' (splitProg W c C (wireDesign e e' L kmac) strong B)).via padReads)) := by
  rw [← kmacTerm_eq, many_keys _ _ _ _ _ _ W.env kmac _ 1
    (only_handles c.party 1 le_rfl _ (solver_only W c C hc e e' _ strong B) ∅ (Finset.empty_subset _))]
  simp
end Nunatak.Engine.Labels.OneKey

namespace Nunatak.Engine.Labels
open Common Nunatak.Protocol
theorem oneTerm : OneTerm := fun W _ _ _ C e e' c strong B hc => OneKey.one_term W c C hc e e' strong B
theorem queries_of (ha : Nunatak.Asks) (hb : Protocol.AttemptsBounded) : Queries := fun W _ M _ _ _ _ c _ N P hN =>
  ha W P N _ (hb W M c N _ (sim_requests (Wire.toLink_requests hN)))
end Nunatak.Engine.Labels
