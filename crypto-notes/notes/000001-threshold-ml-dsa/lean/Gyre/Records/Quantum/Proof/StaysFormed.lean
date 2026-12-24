import Gyre.Records.Statement.Typed
import Common.Tools.Calls
import Common.Tools.Prog
import Common.OracleGames.Proof.CountLaw
/-! # Each process has a committee that passes its check, and lists members alone -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
variable {p : Setup} {π : Primitives} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

namespace Tidy
theorem bind {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P c) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem next {P : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem map {P : β → Prop} {c : Prog Q R α} {f : α → β} (hf : ∀ a, P (f a)) : Leaves P (f <$> c) := next (c := c) (f := fun a => pure (f a)) hf
theorem pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem each {n} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Leaves (P i) (f i)) : Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact bind (h 0) fun a ha => bind (ih fun i => h i.succ) fun v hv => Fin.cases ha hv
variable {o : Q → Bool}
theorem calls {P : α → Prop} {c : Prog Q R α} {f : α → Prog Q R β} {n} (h : c.Calls o 0) (hP : Leaves P c) (hf : ∀ a, P a → (f a).Calls o n) :
    (c >>= f).Calls o n := by
  induction c with
  | ret a => exact hf a hP
  | draw l k ih => exact fun b => ih b (h b) (hP b)
  | ask x k ih =>
    have e : (o x).toNat = 0 := Nat.le_zero.1 h.1
    exact ⟨e ▸ Nat.zero_le _, fun b => e ▸ ih b (by simpa using h.2 b) (hP b)⟩
theorem among {n a} {f : Fin n → Prog Q R α} (S : Finset (Fin n)) (h : ∀ i, (f i).Calls o a) (h' : ∀ i ∉ S, (f i).Calls o 0) :
    (Common.each n f).Calls o (#S * a) := by
  have all {n} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (h : ∀ i, (f i).Calls o (a i)) : (Common.each n f).Calls o (∑ i, a i) := by
    induction n with
    | zero => trivial
    | succ n ih => rw [Fin.sum_univ_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind (b := 0) fun _ => trivial
  simpa using all (a := fun i => if i ∈ S then a else 0) fun i => by split; exacts [h i, h' i ‹_›]
theorem served {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : ℕ} {I : σ → Prop}
    (hh : ∀ x s, I s → (h x s).Calls o' (k * (o x).toNat) ∧ Leaves (fun r => I r.2) (h x s)) {c : Prog Q R α} {m} (hc : Law.Calls o c m) (s) (hs : I s) :
    Law.Calls o' (c.serve h s) (k * m) := by
  have spends {γ : Type} {u : Prog Q' R' γ} {P : γ → Prop} {j n} {P' : γ → ℕ → Prop} (a : u.Calls o' j) (b : Leaves P u) (l : j ≤ n)
      (i : ∀ y m, P y → n - j ≤ m → P' y m) : Law.Spends o' u n P' := by
    induction u generalizing j n with
    | ret y => exact i _ _ b (Nat.sub_le ..)
    | draw q f ih => exact fun y _ => ih y (a y) (b y) l i
    | ask x f ih => exact ⟨a.1.trans l, fun r => ih r (a.2 r) (b r) (Nat.sub_le_sub_right l _) fun y m hy e => i y m hy (by have := a.1; omega)⟩
  induction c generalizing m s with
  | ret => trivial
  | draw l f ih => exact fun b hb => ih b (hc b hb) s hs
  | ask x f ih =>
    refine Law.calls_bind.2 (spends (hh x s hs).1 (hh x s hs).2 (Nat.mul_le_mul_left _ hc.1) fun r j i l => Law.calls_mono (ih r.1 (hc.2 _) _ i) ?_)
    rwa [Nat.mul_sub]
end Tidy

/-- The committee of the process passes its check, and its batch lists members alone. -/
def Tidy (x : Proc p π) : Prop := x.duty.who.com.Ok ∧ ∀ b ∈ x.batch, ∀ i, (b.M i).isSome → i ∈ x.duty.who.com.members
namespace Tidy
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem set {l : List (Proc p π)} (hl : ∀ x ∈ l, Tidy x) (n) {y} (hy : Tidy y) : ∀ x ∈ l.set n y, Tidy x :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hl x) (· ▸ hy)
theorem deal (σ : Drawn p π) {x} (hx : Tidy x) (M a o) : Leaves (fun r => Tidy r.2) (deal enc σ x M a o) := by
  unfold Typed.deal
  refine next fun _ => ?_
  split
  · exact hx
  rename_i h
  refine next fun _ => next fun _ => next fun _ => ?_
  split
  · exact hx
  iterate 6 refine next fun _ => ?_
  exact ⟨hx.1, fun b hb => by cases hb; exact (not_not.1 h).2.2.1⟩
theorem test {x : Proc p π} (hx : Tidy x) (b D h w s a) : Leaves (fun r => Tidy r.2) (test enc mat x b D h w s a) := by
  unfold Typed.test
  repeat' first | exact hx | exact map fun _ => hx | refine next fun _ => ?_ | split | dsimp only
theorem step (n) {x : Proc p π} (hx : Tidy x) (b mv) {s : State p π} (hs : ∀ x ∈ s.procs, Tidy x) :
    Leaves (fun r => ∀ x ∈ r.2.procs, Tidy x) (step enc mat Γ H E n x b mv s) := by
  unfold Typed.step
  dsimp only
  simp only [bind_map_left, Functor.map_map]
  split
  case h_5 => split; exacts [hs, bind (test enc mat hx ..) fun _ h => set hs _ h]
  all_goals repeat' first | exact hs | exact set hs _ hx | exact map fun _ => hs | exact map fun _ => set hs _ hx | refine next fun _ => ?_ | split
theorem enlist (σ : Drawn p π) (disk i job c links) : Leaves (fun r => ∀ d ∈ r, d.1.who.com.Ok) (enlist enc σ disk i job c links) := by
  have fin (d : Option (Duty p π)) : ∀ y ∈ d.bind fun d => if d.who.com.Ok ∧ i ∈ d.who.com.members then
      (σ.slot fun x => x.1 = i ∧ x.2.1 = d.purpose ∧ x.2.2.2 = d.who.keys i).map (d, ·) else none, y.1.who.com.Ok := fun y hy => by
    obtain ⟨d, -, hy⟩ := Option.bind_eq_some_iff.1 hy
    split at hy
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ‹_ ∧ _›.1
    · cases hy
  unfold Typed.enlist
  repeat' first | exact fin _ | refine next fun _ => ?_ | split | dsimp only
theorem welcome (σ : Drawn p π) (disk j who key c links sid V gifts n) : Leaves (fun r => ∀ a ∈ r, who.com.Ok ∧ ∀ i, (a.gifts i).isSome → i ∈ who.com.members)
    (welcome enc σ disk j who key c links sid V gifts n) := by
  unfold Typed.welcome
  refine next fun _ => next fun _ => ?_
  dsimp only
  split
  swap; · exact fun _ h => nomatch h
  refine next fun _ => ?_
  split
  · exact fun _ h => nomatch h
  rename_i h
  refine next fun _ => next fun _ => bind (each (P := fun i v => v.isSome → i ∈ who.com.members) fun i => ?_) fun v hv => next fun _ a ha => ?_
  · cases gifts i
    · exact fun h => nomatch h
    · refine next fun _ => next fun _ => pure fun h => ?_
      split at h
      · exact ‹_ ∧ _›.1
      · cases h
  · cases ha; exact ⟨(not_not.1 h).2.2.1, hv⟩
theorem drive [Inhabited π.kem.EK] (keys : Public p.N π) (mv) {s : State p π} (hs : ∀ x ∈ s.procs, Tidy x) :
    Leaves (fun r => ∀ x ∈ r.2.procs, Tidy x) (drive enc mat Γ H E keys mv s) := by
  unfold Typed.drive
  split
  · repeat' first | exact hs | refine next fun _ => ?_ | split
  · exact map fun _ => hs
  · split; exacts [hs, next fun _ => next fun _ => hs]
  · refine bind (enlist ..) fun r hr => ?_
    split
    swap; · exact hs
    split
    · exact hs
    refine next fun _ => next fun _ => next fun _ x hx => (List.mem_append.1 hx).elim (hs x) fun hx => ?_
    rw [List.mem_singleton.1 hx]
    exact ⟨hr _ rfl, fun _ h => nomatch h⟩
  · repeat' first | exact hs | exact map fun _ => hs | refine next fun _ => ?_ | split | dsimp only
  · exact hs
  · have hx := hs _ (List.mem_of_getElem? ‹s.procs[_]? = some _›)
    split; exacts [map fun _ => set hs _ hx, hs]
  · exact bind (deal enc _ (hs _ (List.mem_of_getElem? ‹_›)) ..) fun _ h => set hs _ h
  · rename_i x _ _ _ _ _ _ _ _ hx
    cases x.batch; exacts [hs, step enc mat Γ H E _ (hs _ (List.mem_of_getElem? hx)) _ _ hs]
  · exact hs
end Tidy
end Gyre.Records.Typed.Lifted
