import Gyre.Records.Quantum.Proof.Walk
import Gyre.Records.Quantum.Proof.ShiftDefs
import Common.Tools.Coupled
import Common.Threshold.Proof.Fixed
import Common.Threshold.Proof.Serve
/-! # Honest code in two runs on fixed tables

`Sim` says that honest code runs alike on two tables: the two runs make the same calls of the service, list the same
digests and end with related values, or the second run meets a clash or a touch. Both runs start from the same book and list. The
first run is the one on the shifted tables. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β α' β' : Type}

/-- The law of a program with no calls. -/
abbrev lawE {γ : Type} (c : Prog Empty Nil γ) : PMF γ := fixed (fun _ => ()) c

theorem Coupled.of_supports {Rel : α → β → Prop} {q : PMF α} {q' : PMF β} (h : ∀ a ∈ q.support, ∀ b ∈ q'.support, Rel a b) :
    Coupled Rel 1 0 q q' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean q F ≤ mean q (fun _ => mean q' F') := mean_mono q fun a ha => by
        calc F a = mean q' (fun _ => F a) := (mean_const _ _).symm
          _ ≤ mean q' F' := mean_mono q' fun b hb => hF a b (h a ha b hb)
    _ = mean q' F' := mean_const _ _
theorem clash_of_suffix {l l' : Log p π} (h : l <:+ l') (c : Clash l) : Clash l' := by
  obtain ⟨a, ha, c⟩ := c
  refine ⟨a, h.subset ha, ?_⟩
  rcases c with c | ⟨b, hb, n, e⟩
  · exact .inl c
  · exact .inr ⟨b, h.subset hb, n, e⟩
theorem fixed_sample' {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (q : PMF α) : fixed g (Common.sample q : Prog Q R α) = q :=
  PMF.bind_pure q
/-- The point is not an input of the hash. -/
def NotHash : In p π → Prop | .hash _ => False | _ => True

section
variable (T T' : Table p π) (z z' : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m m' : Mem p π)
/-- The run has met a clash or a touch. -/
def Lost (b : Book p.N π) (l : Log p π) : Prop := Clash l ∨ Touch z b
/-- Related values with the same book and list, or a clash or a touch in the second run. -/
def SimEnd (Q : β → α → Book p.N π → Log p π → Prop) (r' : β × Book p.N π × Log p π) (r : α × Book p.N π × Log p π) : Prop :=
  (Q r'.1 r.1 r.2.1 r.2.2 ∧ r'.2 = r.2) ∨ Lost z r.2.1 r.2.2
/-- The code `c'` on `T'` and the code `c` on `T` run alike from each book and list that meet `P`. -/
def Sim (P : Book p.N π → Log p π → Prop) (c' : Code p π β) (c : Code p π α) (Q : β → α → Book p.N π → Log p π → Prop) : Prop :=
  ∀ b l, P b l → Coupled (SimEnd z Q) 1 0 (lawE (walk T' z' ν inlaid m' c' b l)) (lawE (walk T z ν inlaid m c b l))

theorem touch_of_wraps {b b' : Book p.N π} (h : b.wraps ⊆ b'.wraps) (t : Touch z b) : Touch z b' :=
  t.imp (fun ⟨w, hw, e⟩ => ⟨w, h hw, e⟩) id
theorem service_wraps (x : Service p.N π) (b : Book p.N π) :
    Leaves (fun r => b.wraps ⊆ r.2.wraps) (service (Q := Empty) (R := Nil) p.C True True z x b) := by
  cases x with
  | enrol i vk => show b.wraps ⊆ Book.wraps (ite _ _ _); split <;> exact fun _ => id
  | sign i t =>
    unfold service serveWith; dsimp only; split
    · exact fun _ => id
    · exact leaves_map _ _ (leaves_all _ fun _ _ => id)
  | verify => exact fun _ => id
  | key => exact fun _ => id
  | link => exact fun _ => id
  | wrap a ek =>
    unfold service serveWith; dsimp only; split
    · exact fun _ => id
    · split
      · exact fun _ => id
      · exact leaves_map _ _ (leaves_all _ fun _ => List.subset_cons_self _ _)
  | decaps a c => exact leaves_map _ _ (leaves_all _ fun _ _ => id)
theorem walk_grows (c : Code p π α) (b : Book p.N π) (l : Log p π) :
    Leaves (fun r => l <:+ r.2.2 ∧ b.wraps ⊆ r.2.1.wraps) (walk T z ν inlaid m c b l) := by
  refine leaves_serve _ (fun s => l <:+ s.2 ∧ b.wraps ⊆ s.1.wraps) (fun x s h => ?_) c (b, l) ⟨List.suffix_refl _, fun _ => id⟩
  rcases x with x | x
  · exact leaves_map _ _ (Common.Threshold.Witness.leaves_mono _ (service_wraps z x s.1) fun r hr => ⟨h.1, fun _ a => hr (h.2 a)⟩)
  · cases x <;> first | exact h | exact ⟨h.1.trans (List.suffix_cons _ _), h.2⟩
theorem walk_grows' {c : Code p π α} {b : Book p.N π} {l : Log p π} {r} (hr : r ∈ (lawE (walk T z ν inlaid m c b l)).support) :
    l <:+ r.2.2 ∧ b.wraps ⊆ r.2.1.wraps :=
  leaves_support _ _ (walk_grows T z ν inlaid m c b l) r hr
theorem walk_lost {c : Code p π α} {b : Book p.N π} {l : Log p π} {r} (hr : r ∈ (lawE (walk T z ν inlaid m c b l)).support)
    (h : Lost z b l) : Lost z r.2.1 r.2.2 :=
  h.imp (clash_of_suffix (walk_grows' T z ν inlaid m hr).1) (touch_of_wraps z (walk_grows' T z ν inlaid m hr).2)
theorem walk_pureS (a : α) (b : Book p.N π) (l : Log p π) : walk T z ν inlaid m (pure a) b l = pure (a, b, l) := rfl
theorem walk_bind (c : Code p π α) (f : α → Code p π β) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m (c >>= f) b l = walk T z ν inlaid m c b l >>= fun r => walk T z ν inlaid m (f r.1) r.2.1 r.2.2 :=
  serve_seq ..
theorem walk_ask {x : In p π} (hx : NotHash x) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m (ask x) b l = pure (rd T z ν inlaid m x, b, l) := by
  cases x <;> first | exact hx.elim | rfl
theorem walk_hashS (x : Node p π) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m (hash x) b l = pure (T.hash x, b, (x, T.hash x) :: l) := rfl
theorem walk_use (x : Service p.N π) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m (use x) b l = (fun y => (y.1, y.2, l)) <$> service p.C True True z x b := by
  unfold walk use; rw [serve_call]; rfl
theorem walk_sample (q : PMF α) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m (sample q) b l = (fun a => (a, b, l)) <$> sample q := rfl
end

namespace Sim
variable {T T' : Table p π} {z z' : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m m' : Mem p π}
  {P P' : Book p.N π → Log p π → Prop} {Q Q' : β → α → Book p.N π → Log p π → Prop}
theorem mono {c' : Code p π β} {c : Code p π α} (h : Sim T T' z z' ν inlaid m m' P c' c Q) (hP : ∀ b l, P' b l → P b l)
    (hQ : ∀ a' a b l, Q a' a b l → Q' a' a b l) : Sim T T' z z' ν inlaid m m' P' c' c Q' := fun b l hb =>
  (h b l (hP b l hb)).mono (fun _ _ r => r.elim (fun r => .inl ⟨hQ _ _ _ _ r.1, r.2⟩) .inr) le_rfl le_rfl
theorem pure {a' : β} {a : α} (h : ∀ b l, P b l → Q a' a b l) : Sim T T' z z' ν inlaid m m' P (Pure.pure a') (Pure.pure a) Q :=
  fun b l hb => Coupled.pure (.inl ⟨h b l hb, rfl⟩)
/-- Code after a clash or a touch runs on with it. -/
theorem lost {c' : Code p π β} {c : Code p π α} (h : ∀ b l, P b l → Lost z b l) : Sim T T' z z' ν inlaid m m' P c' c Q :=
  fun b l hb => Coupled.of_supports fun _ _ _ h2 => .inr (walk_lost T z ν inlaid m h2 (h b l hb))
theorem dead {c' : Code p π β} {c : Code p π α} (h : ∀ b l, P b l → Clash l) : Sim T T' z z' ν inlaid m m' P c' c Q :=
  lost fun b l hb => .inl (h b l hb)
theorem bind {c' : Code p π β} {c : Code p π α} {f' : β → Code p π β'} {f : α → Code p π α'}
    {Q₂ : β' → α' → Book p.N π → Log p π → Prop} (h : Sim T T' z z' ν inlaid m m' P c' c Q)
    (k : ∀ a' a b l, Q a' a b l → Sim T T' z z' ν inlaid m m' (fun b₁ l₁ => b₁ = b ∧ l₁ = l) (f' a') (f a) Q₂) :
    Sim T T' z z' ν inlaid m m' P (c' >>= f') (c >>= f) Q₂ := fun b l hb => by
  simp only [lawE, walk_bind, fixed_bind]
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (h b l hb) fun r' r hr => ?_).mono (fun _ _ h => h) (by simp) (by simp)
  rcases hr with ⟨q, e⟩ | c2
  · have e1 : r'.2.1 = r.2.1 := congrArg Prod.fst e
    have e2 : r'.2.2 = r.2.2 := congrArg Prod.snd e
    rw [e1, e2]; exact k r'.1 r.1 r.2.1 r.2.2 q r.2.1 r.2.2 ⟨rfl, rfl⟩
  · exact Coupled.of_supports fun _ _ _ h2 => .inr (walk_lost T z ν inlaid m h2 c2)
theorem map {c' : Code p π β} {c : Code p π α} {f' : β → β'} {f : α → α'} {Q₂ : β' → α' → Book p.N π → Log p π → Prop}
    (h : Sim T T' z z' ν inlaid m m' P c' c Q) (hQ : ∀ a' a b l, Q a' a b l → Q₂ (f' a') (f a) b l) :
    Sim T T' z z' ν inlaid m m' P (f' <$> c') (f <$> c) Q₂ := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun a' a b l q => Sim.pure fun _ _ e => e.1 ▸ e.2 ▸ hQ a' a b l q
theorem ask {x' x : In p π} {Q₁ : x'.Out → x.Out → Book p.N π → Log p π → Prop} (hx' : NotHash x') (hx : NotHash x)
    (h : ∀ b l, P b l → Q₁ (rd T' z' ν inlaid m' x') (rd T z ν inlaid m x) b l) :
    Sim T T' z z' ν inlaid m m' P (ask x') (ask x) Q₁ := fun b l hb => by
  rw [walk_ask _ _ _ _ _ hx', walk_ask _ _ _ _ _ hx]; exact Coupled.pure (.inl ⟨h b l hb, rfl⟩)
theorem hash (hT : T'.hash = T.hash) (x : Node p π) :
    Sim T T' z z' ν inlaid m m' P (hash x) (hash x) fun d' d _ _ => d' = d ∧ d = T.hash x := fun b l _ => by
  rw [walk_hashS, walk_hashS, hT]; exact Coupled.pure (.inl ⟨⟨rfl, rfl⟩, rfl⟩)
theorem sample (q : PMF α) : Sim T T' z z' ν inlaid m m' P (sample q) (sample q) fun a' a _ _ => a' = a := fun b l _ => by
  rw [walk_sample, walk_sample]
  simp only [lawE, fixed_map, fixed_sample']
  exact Coupled.map ((Coupled.refl q).mono (fun a b e => e ▸ .inl ⟨rfl, rfl⟩) le_rfl le_rfl)
theorem use_eq (x : Service p.N π) (hs : ∀ b, service (Q := Empty) (R := Nil) p.C True True z' x b = service p.C True True z x b) :
    Sim T T' z z' ν inlaid m m' P (use x) (use x) fun r' r _ _ => r' = r := fun b l _ => by
  rw [walk_use, walk_use, hs b]
  exact (Coupled.refl _).mono (fun a b e => e ▸ .inl ⟨rfl, rfl⟩) le_rfl le_rfl
theorem ite {c : Prop} [Decidable c] {x' y' : Code p π β} {x y : Code p π α} (hx : c → Sim T T' z z' ν inlaid m m' P x' x Q)
    (hy : ¬ c → Sim T T' z z' ν inlaid m m' P y' y Q) :
    Sim T T' z z' ν inlaid m m' P (if c then x' else y') (if c then x else y) Q := by
  split
  · exact hx ‹_›
  · exact hy ‹_›
end Sim
end Gyre.Records.Typed.Lifted
