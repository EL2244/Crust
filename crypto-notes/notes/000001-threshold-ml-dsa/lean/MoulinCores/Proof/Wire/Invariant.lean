import MoulinCores.Proof.Wire.Plan
import MoulinCores.Proof.Reader.Run
import Common.Tools.Same

/-! # The invariant that ties the desk, the vault, the noises and the board -/
noncomputable section
namespace MoulinCores.Wire.Outer
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {Q Q' α β σ τ : Type} {A : Q → Type} {A' : Q' → Type}

/-! ## Results that can occur -/
/-- Each result meets `Φ`, on each path whose draws lie in their supports. -/
def Ends (Φ : α → Prop) : Prog Q A α → Prop
  | .ret a => Φ a
  | .draw l k => ∀ b ∈ l.support, Ends Φ (k b)
  | .ask _ k => ∀ r, Ends Φ (k r)
namespace Ends
theorem mono {Φ Φ' : α → Prop} (h' : ∀ a, Φ a → Φ' a) {c : Prog Q A α} (h : Ends Φ c) : Ends Φ' c := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem all {Φ : α → Prop} (h : ∀ a, Φ a) (c : Prog Q A α) : Ends Φ c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem seq_iff {Φ : β → Prop} (c : Prog Q A α) (f : α → Prog Q A β) : Ends Φ (c >>= f) ↔ Ends (fun a => Ends Φ (f a)) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact forall_congr' ih
theorem map_iff {Φ : β → Prop} (c : Prog Q A α) (f : α → β) : Ends Φ (f <$> c) ↔ Ends (fun a => Φ (f a)) c := seq_iff c _
theorem pure_iff {Φ : α → Prop} (a : α) : Ends Φ (pure a : Prog Q A α) ↔ Φ a := Iff.rfl
theorem sample_iff {Φ : α → Prop} (l : PMF α) : Ends Φ (sample l : Prog Q A α) ↔ ∀ a ∈ l.support, Φ a := Iff.rfl
theorem support {Φ : α → Prop} {c : Prog Q A α} (h : Ends Φ c) (g : (x : Q) → σ → PMF (A x × σ)) (s : σ) :
    ∀ r ∈ (lawWith g c s).support, Φ r.1 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) s r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b.1 (h b.1) b.2 r hr
/-- Continuations need agree only on results that can occur. -/
theorem same {Φ : α → Prop} {c : Prog Q A α} (h : Ends Φ c) {f f' : α → Prog Q A β} (e : ∀ a, Φ a → (f a).Same (f' a)) :
    (c >>= f).Same (c >>= f') := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact Prog.Same.sample_right l fun b hb => ih b (h b hb)
  | ask x k ih => exact Prog.Same.call_right x fun r => ih r (h r)
/-- A result does not depend on the host that serves the program. -/
theorem served {Φ : α → Prop} {c : Prog Q A α} (h : Ends Φ c) (g : (x : Q) → σ → Prog Q' A' (A x × σ)) (s : σ) :
    Ends (fun r => Φ r.1) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact (seq_iff _ _).2 (all (fun r : A x × σ => ih r.1 (h r.1) r.2) _)
end Ends
/-- A host that another host shows through a map of states, while an invariant holds. -/
theorem serve_abs_inv {Z : Type} {Y : Z → Type} (abs : τ → σ) (I : τ → Prop) {h : (x : Z) → σ → Prog Q A (Y x × σ)}
    {h' : (x : Z) → τ → Prog Q A (Y x × τ)}
    (step : ∀ x t, I t → ((fun r => (r.1, abs r.2)) <$> h' x t).Same (h x (abs t)) ∧ Ends (fun r => I r.2) (h' x t))
    (c : Prog Z Y α) (t : τ) (i : I t) : ((fun r => (r.1, abs r.2)) <$> c.serve h' t).Same (c.serve h (abs t)) := by
  induction c using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
    exact Prog.Same.right _ fun b => ih b t i
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    refine ((step x t i).2.same (f' := fun r => (k r.1).serve h (abs r.2)) fun r hr => ih r.1 r.2 hr).trans ?_
    have := (step x t i).1.left fun r => (k r.1).serve h r.2
    rwa [bind_map_left] at this

/-! ## The book beside the steps that stay ideal -/
/-- The host of the book on messages, with `g` for the hash. -/
def early (g : Bytes → Prog Q A Out) (key : Key) : (z : Bytes ⊕ Ask p) → Vault p → Prog Q A (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => (·, V) <$> g z
  | .inr z, V => if Ask.Ahead z then sample (Vault.answer key z V) else pure (z.refuse, V)
/-- Each result of the code beside this host meets `Φ` with the last vault. -/
def Goes (key : Key) (Φ : α → Vault p → Prop) : Code p α → Vault p → Prop
  | .ret a, V => Φ a V
  | .draw l k, V => ∀ b ∈ l.support, Goes key Φ (k b) V
  | .ask (.inl _) k, V => ∀ r, Goes key Φ (k r) V
  | .ask (.inr z) k, V => if Ask.Ahead z then ∀ o ∈ (Vault.answer key z V).support, Goes key Φ (k o.1) o.2 else Goes key Φ (k z.refuse) V
theorem Goes.ends {key : Key} {Φ : α → Vault p → Prop} {c : Code p α} {V : Vault p} (h : Goes key Φ c V) (g : Bytes → Prog Q A Out) :
    Ends (fun o => Φ o.1 o.2) (c.serve (early g key) V) := by
  induction c generalizing V with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    refine (Ends.seq_iff _ _).2 ?_
    rcases x with x | x
    · exact (Ends.map_iff _ _).2 (Ends.all (fun r => ih r (h r)) _)
    · rw [Goes] at h; rw [early]
      split_ifs at h ⊢
      · exact fun o ho => ih o.1 (h o ho)
      · exact ih _ h

theorem Goes.support {key : Key} {Φ : α → Vault p → Prop} {c : Code p α} {V : Vault p} (h : Goes key Φ c V)
    (g : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p))
    (hl : ∀ z V, ∀ r ∈ (g (.inl z) V).support, r.2 = V)
    (hr : ∀ z V, g (.inr z) V = if Ask.Ahead z then Vault.answer key z V else .pure (z.refuse, V)) :
    ∀ o ∈ (lawWith g c V).support, Φ o.1 o.2 := by
  induction c generalizing V with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) r hr
  | ask x k ih =>
    intro r hr'
    obtain ⟨b, hb, hr'⟩ := (PMF.mem_support_bind_iff ..).1 hr'
    rcases x with x | x
    · rw [hl x V b hb] at hr'; exact ih b.1 (h b.1) r hr'
    · rw [Goes] at h; rw [hr] at hb
      split_ifs at h hb
      · exact ih b.1 (h b hb) r hr'
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
        exact ih _ h r hr'

/-! ## The invariant -/
/-- Signer `j` has sent under the label. -/
def Sent (B : Book p) (j : p.Party) : Label → Prop
  | .top a m => B.tops a j = some m
  | .stage a s v => B.opens a s j = some v
  | .release a v => B.releases a j = some v
/-- The noises after a call. -/
def noiseAfter (V V' : Vault p) (y : Name → p.Party → Vec 5 Fq) : Call p → Name → p.Party → Vec 5 Fq
  | .act n (.enter i j ..) => update y (n, i) (update (y (n, i)) j (y (n, i) j + modq ((V'.tries (n, i)).noise.1 - (V.tries (n, i)).noise.1)))
  | _ => y
/-- The attempt that a call has rounded. -/
def rounds : (x : Call p) → x.Reply → Option Name | .act n (.round i ..), some _ => some (n, i) | _, _ => none
/-- What stands from the rounding on. -/
def fixedOf (key : Key) (W : Desk R) (V : Vault p) (a : Name) : Fixed := ⟨(V.tries a).arc, W.lead a, (V.tries a).point, key.2⟩

variable (C : Finset p.Party) (N : Counts)
/-- The facts on the desk, the vault and the noises. -/
structure Kept (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) : Prop where
  inv : ∃ s, Inv C W.book s
  keyed : W.book.key ≠ none → W.book.keyed
  active : ∀ j n, W.book.status j n ≠ .idle → W.book.key ≠ none
  named : ∀ j n, W.book.status j n = .passed → W.named (some n) ≠ none ∧ W.named none ≠ none
  marks : ∀ a j v, W.book.releases a j = some v → W.marks a v ≠ none
  kits : ∀ a j v, W.book.opens a p.last j = some v → .kit v.kit ∈ W.book.made
  topped : ∀ a j, W.book.tops a j ≠ none → ∃ r, W.book.Tries a r
  fresh : ∀ a ∉ W.book.started, W.book.entered a = ∅
  plans : ∀ a ∈ W.book.started, ∃ r, W.book.Tries a r ∧ (V.tries a).plan.honest = r.honest C ∧ (V.tries a).plan.nonce = r.nonce a.2 ∧
    (V.tries a).entered = W.book.entered a ∧ modq (V.tries a).noise.1 = ∑ j ∈ W.book.entered a, y a j
  unused : ∀ a, ∀ j ∉ W.book.entered a, y a j = 0
  full : ∀ a ∈ W.book.rounded, ∀ r, W.book.At a.1 r → W.book.entered a = r.honest C
  tested : (∀ a, a ∈ W.tested ↔ ∃ j, W.book.releases a j ≠ none) ∧ #W.tested ≤ N.tests
  idle : (∀ a, W.book.agreed a = none) ∧ W.book.asked = ∅ ∧ W.book.tests = 0
/-- The record of the board follows the desk. -/
structure Matches (key : Key) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (Bd : Board R) : Prop where
  fixed : ∀ a, Bd.fixed a = if a ∈ W.book.rounded then some (fixedOf key W V a) else none
  who : ∀ l j, j ∈ Bd.who l ↔ Sent W.book j l
  jobs : ∀ l J, Bd.jobs l = some J → ∃ j r, Sent W.book j l ∧ W.book.At l.attempt.1 r ∧ J = jobOf key W V y r l
/-- What a step leaves as it stands. -/
structure Still (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (W' : Desk R) (V' : Vault p) (y' : Name → p.Party → Vec 5 Fq) :
    Prop where
  requests : ∀ n r, W.book.At n r → W'.book.At n r
  named : ∀ k, W.named k ≠ none → W'.named k = W.named k
  marks : ∀ a v, W.marks a v ≠ none → W'.marks a v = W.marks a v
  tries : ∀ a ∈ W.book.rounded, V'.tries a = V.tries a ∧ y' a = y a ∧ W'.lead a = W.lead a
  nonces : ∀ n, .nonce n ∈ W.book.made → V'.nonces n = V.nonces n
  kits : ∀ κ, .kit κ ∈ W.book.made → V'.kits κ = V.kits κ
/-- What a step changes in the records of roundings and messages. -/
structure Change (B B' : Book p) (round : Option Name) (sends : Option (p.Party × Label)) : Prop where
  rounded : ∀ a, a ∈ B'.rounded ↔ a ∈ B.rounded ∨ round = some a
  new : ∀ a, round = some a → a ∉ B.rounded ∧ sends = none
  sent : ∀ j l, Sent B' j l ↔ Sent B j l ∨ sends = some (j, l)
  once : ∀ j l, sends = some (j, l) → ¬ Sent B j l
/-- The result of the book's step, read as a step of the desk. -/
def Stepped (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (x : Call p) (named : ℕ → R.Holds) (marks : R.Marks)
    (o : x.Reply × Book p) (V' : Vault p) : Prop :=
  let W' := W.note named marks o.2 x o.1; let y' := noiseAfter V V' y x
  W'.1.book = o.2 ∧ Kept C N W'.1 V' y' ∧ Still W V y W'.1 V' y' ∧ Change W.book o.2 (rounds x o.1) W'.2
/-- The board after the rounding of an attempt, if there is one. -/
def afterFix (key : Key) (W : Desk R) (V : Vault p) (Bd : Board R) : Option Name → Board R
  | some a => { Bd with fixed := update Bd.fixed a (some (fixedOf key W V a)) }
  | none => Bd

end MoulinCores.Wire.Outer
