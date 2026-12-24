import Aggregate.Circuit.Statement.Fidelity.Paths
import Aggregate.Kernel.Proof.Fast.Recorder
/-! # The fast copy follows the recorder

The copy under `Fast` stores no row. It tests each row when the row is made, and sets the flag if the test fails. `Sim
p q` says that if `q` ends with no flag, then `p` gives the same result and counters, and makes only rows that pass
the tests. -/
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Transcript

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Transcript

variable {R : Type} [Ck R]

structure OkR (s : Sh R) : Prop where
  bad : s.bad = false
  plain : ∀ r ∈ s.plain, Ck.plain r.1 r.2.1 r.2.2.1 r.2.2.2 = true
  grp : ∀ r ∈ s.grp, Ck.grp r.1 r.2.1 r.2.2 = true
  lin : ∀ r ∈ s.lin, Ck.lin r.1 r.2 = true
  unit : ∀ u ∈ s.ran, Ck.unit R u = true
  ands : ∀ n ∈ s.ands, n < s.nand
  and : ∀ n, n < s.nand → Ck.and R n = true

def Ctl (s c : Sh R) : Prop :=
  s.pend = c.pend ∧ s.nP = c.nP ∧ s.nG = c.nG ∧ s.nL = c.nL ∧ s.words = c.words ∧ s.units = c.units ∧
    s.nand = c.nand

structure Sim {α : Type} (p q : M R α) : Prop where
  mono : ∀ c, (q c).2.bad = false → c.bad = false
  step : ∀ s c, Ctl s c → OkR s → (q c).2.bad = false →
    (p s).1 = (q c).1 ∧ Ctl (p s).2 (q c).2 ∧ OkR (p s).2

structure SimT {α : Type} (p q : T R α) : Prop where
  at' : ∀ t, Sim (p t) (q t)

variable {α β ι : Type}

theorem lit_eq' {γ : Type} (n : Nat) (k : Nat → γ) : lit n k = k n := rfl

theorem Sim.pure (a : α) : Sim (R := R) (Pure.pure a) (Pure.pure a) :=
  ⟨fun _ h => h, fun _ _ h o _ => ⟨rfl, h, o⟩⟩

theorem Sim.bind {p q : M R α} {f g : α → M R β} (h : Sim p q) (k : ∀ a, Sim (f a) (g a)) :
    Sim (p >>= f) (q >>= g) := by
  refine ⟨fun c e => h.mono c ((k (q c).1).mono (q c).2 e), fun s c hc o e => ?_⟩
  obtain ⟨e1, c1, o1⟩ := h.step s c hc o ((k (q c).1).mono (q c).2 e)
  have := (k (q c).1).step (p s).2 (q c).2 c1 o1 e
  rw [← e1] at this
  show (f (p s).1 (p s).2).1 = (g (q c).1 (q c).2).1 ∧ Ctl (f (p s).1 (p s).2).2 (g (q c).1 (q c).2).2 ∧
    OkR (f (p s).1 (p s).2).2
  rw [← e1]; exact this

theorem SimT.pure (a : α) : SimT (R := R) (Pure.pure a) (Pure.pure a) := ⟨fun t => Sim.pure (a, t)⟩

theorem SimT.bind {p q : T R α} {f g : α → T R β} (h : SimT p q) (k : ∀ a, SimT (f a) (g a)) :
    SimT (p >>= f) (q >>= g) := ⟨fun t => Sim.bind (h.at' t) fun x => (k x.1).at' x.2⟩

theorem SimT.lift {p q : M R α} (h : Sim p q) : SimT (Transcript.lift p) (Transcript.lift q) :=
  ⟨fun t => Sim.bind h fun a => Sim.pure (a, t)⟩

theorem SimT.run {p q : T R α} (h : SimT p q) (t : Tr R) : Sim (p t) (q t) := h.at' t

theorem Sim.seq {f g : ι → M R α} (h : ∀ i, Sim (f i) (g i)) (l : List ι) : Sim (Fidelity.seq f l) (Fidelity.seq g l) := by
  induction l with
  | nil => exact Sim.pure _
  | cons i l ih => exact Sim.bind (h i) fun _ => Sim.bind ih fun _ => Sim.pure _

theorem seq_map {κ : Type} (f : κ → M R α) (h : ι → κ) (l : List ι) : seq f (l.map h) = seq (fun i => f (h i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, seq, ih]

theorem each_map [Add R] [Mul R] (O : Ops R) {κ : Type} (f : κ → M R α) (h : ι → κ) (l : List ι) :
    Fast.each O (l.map h) f = Fast.each O l fun i => f (h i) := by
  unfold Fast.each; rw [seq_map]

theorem Sim.turns {f g : α → ι → M R α} (h : ∀ a i, Sim (f a i) (g a i)) (l : List ι) (a : α) :
    Sim (Fidelity.turns f l a) (Fidelity.turns g l a) := by
  induction l generalizing a with
  | nil => exact Sim.pure _
  | cons i l ih => exact Sim.bind (h a i) fun b => ih b

theorem SimT.seqT {f g : ι → T R α} (h : ∀ i, SimT (f i) (g i)) (l : List ι) :
    SimT (Transcript.seqT f l) (Transcript.seqT g l) := by
  induction l with
  | nil => exact SimT.pure _
  | cons i l ih => exact SimT.bind (h i) fun _ => SimT.bind ih fun _ => SimT.pure _

theorem SimT.turnsT {f g : α → ι → T R α} (h : ∀ a i, SimT (f a i) (g a i)) (l : List ι) (a : α) :
    SimT (Paths.turnsT f l a) (Paths.turnsT g l a) := by
  induction l generalizing a with
  | nil => exact SimT.pure _
  | cons i l ih => exact SimT.bind (h a i) fun b => ih b

theorem Sim.ite {c : Prop} [Decidable c] {p q p' q' : M R α} (h : Sim p q) (k : Sim p' q') :
    Sim (if c then p else p') (if c then q else q') := by split <;> assumption

theorem SimT.ite {c : Prop} [Decidable c] {p q p' q' : T R α} (h : SimT p q) (k : SimT p' q') :
    SimT (if c then p else p') (if c then q else q') := by split <;> assumption

theorem Sim.prim {p q : M R α} (mono : ∀ c, (q c).2.bad = false → c.bad = false)
    (h : ∀ pl gr li pe ra an nP nG nL w u n, OkR ⟨pl, gr, li, pe, ra, an, nP, nG, nL, w, u, n, false⟩ →
      ∀ pl' gr' li' ra' an', (q ⟨pl', gr', li', pe, ra', an', nP, nG, nL, w, u, n, false⟩).2.bad = false →
        (p ⟨pl, gr, li, pe, ra, an, nP, nG, nL, w, u, n, false⟩).1 =
          (q ⟨pl', gr', li', pe, ra', an', nP, nG, nL, w, u, n, false⟩).1 ∧
        Ctl (p ⟨pl, gr, li, pe, ra, an, nP, nG, nL, w, u, n, false⟩).2
          (q ⟨pl', gr', li', pe, ra', an', nP, nG, nL, w, u, n, false⟩).2 ∧
        OkR (p ⟨pl, gr, li, pe, ra, an, nP, nG, nL, w, u, n, false⟩).2) : Sim p q := by
  refine ⟨mono, fun s c hc o e => ?_⟩
  have b := mono c e
  have b' := o.bad
  cases s; cases c
  simp only [Ctl] at hc b b'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
  subst b b'
  exact h _ _ _ _ _ _ _ _ _ _ _ _ o _ _ _ _ _ e

end Aggregate.Iop.Fidelity.Kernel
