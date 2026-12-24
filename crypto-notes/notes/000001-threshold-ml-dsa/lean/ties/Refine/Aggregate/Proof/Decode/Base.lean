import Aeneas
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds
import Refine.Aggregate.Statement.Packed.Coder

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec

def IfOk {α ε : Type} (r : core.result.Result α ε) (P : α → Prop) : Prop :=
  match r with
  | .Ok x => P x
  | .Err _ => True

@[simp] theorem ifOk_ok {α ε : Type} (x : α) (P : α → Prop) : IfOk (.Ok x : core.result.Result α ε) P ↔ P x := Iff.rfl
@[simp] theorem ifOk_err {α ε : Type} (e : ε) (P : α → Prop) : IfOk (.Err e : core.result.Result α ε) P := trivial

theorem IfOk.mono {α ε : Type} {r : core.result.Result α ε} {P Q : α → Prop} (h : IfOk r P) (i : ∀ x, P x → Q x) :
    IfOk r Q := by cases r with
  | Ok x => exact i x h
  | Err e => trivial

@[simp] theorem from_residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem tried {α ε β : Type} {r : core.result.Result α ε} {P : α → Prop} (h : IfOk r P)
    {k : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) α → Result β} {Q : β → Prop}
    (good : ∀ x, P x → k (.Continue x) ⦃ Q ⦄)
    (bad : ∀ e, k (.Break (.Err e)) ⦃ Q ⦄ := by intro e; simp) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= k) ⦃ Q ⦄ := by
  cases r with
  | Ok x => simpa [core.result.Result.Insts.CoreOpsTry.branch] using good x h
  | Err e => simpa [core.result.Result.Insts.CoreOpsTry.branch] using bad e

theorem iter_succ {τ : Type} (f : ℕ → τ → τ) (n i : ℕ) (t : τ) : iter f (n + 1) i t = f (i + n) (iter f n i t) := by
  induction n generalizing i t with
  | zero => rfl
  | succ n ih => rw [iter, ih (i + 1), iter]; congr 1; omega

theorem iter_loop {σ β τ : Type}
    {body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β)}
    (ab : σ → τ) (f : ℕ → τ → τ) (I : ℕ → σ → Prop) {post : β → Prop} {a b : Usize} {s : σ}
    (hle : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => match r with
        | .cont x => x.1 = it' ∧ I (i.val + 1) x.2 ∧ ab x.2 = f i.val (ab s)
        | .done y => post y ⦄)
    (hd : ∀ it s', core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → I b.val s' →
      ab s' = iter f (b.val - a.val) a.val (ab s) → body (it, s') ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2 ∧
      ab x.2 = iter f (x.1.start.val - a.val) a.val (ab s)) _ _ _ ?_ ⟨rfl, le_refl _, hle, h0, by simp [iter]⟩
  rintro ⟨it, t⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  by_cases hi : it.start.val < b.val
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [h1]; omega))
    refine spec_mono (hs _ it it' t h2 hi e h4) ?_
    rintro (⟨it2, s'⟩ | y) h
    · obtain ⟨rfl, h, h'⟩ := h
      dsimp only at h h' e1 e2 ⊢
      refine ⟨⟨by rw [← h1, ← e2], by omega, by omega, by rwa [e1], ?_⟩, by omega⟩
      rw [e1, show it.start.val + 1 - a.val = it.start.val - a.val + 1 by omega, iter_succ, ← h5, h']
      congr 1; omega
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [h1]; omega))
    have hb : b.val = it'.start.val := by omega
    refine spec_mono (hd _ t e (by rwa [hb]) (by rw [hb]; exact h5)) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem exit_loop {σ β : Type}
    {body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β)}
    (I : ℕ → σ → Prop) {post : β → Prop} {a b : Usize} {s : σ} (hle : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => match r with
        | .cont x => x.1 = it' ∧ I (i.val + 1) x.2
        | .done y => post y ⦄)
    (hd : ∀ it s', core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → I b.val s' →
      body (it, s') ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine iter_loop (fun _ => ()) (fun _ _ => ()) I hle h0 (fun i it it' s _ h e hI => ?_) fun it s e hI _ => hd it s e hI
  refine spec_mono (hs i it it' s h e hI) ?_
  rintro (x | y) h
  · exact ⟨h.1, h.2, rfl⟩
  · exact h

theorem exit_loop0 {β : Type}
    {body : core.ops.range.Range Usize → Result (ControlFlow (core.ops.range.Range Usize) β)}
    (I : ℕ → Prop) {post : β → Prop} {a b : Usize} (hle : a.val ≤ b.val) (h0 : I a.val)
    (hs : ∀ (i : Usize) it it', i.val < b.val →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') → I i.val →
      body it ⦃ r => match r with
        | .cont x => x = it' ∧ I (i.val + 1)
        | .done y => post y ⦄)
    (hd : ∀ it, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → I b.val →
      body it ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body ⟨a, b⟩ ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.start.val)
    (fun x => x.end = b ∧ x.start.val ≤ b.val ∧ I x.start.val) _ _ _ ?_ ⟨rfl, hle, h0⟩
  rintro it ⟨h1, h3, h4⟩
  by_cases hi : it.start.val < b.val
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [h1]; omega))
    refine spec_mono (hs _ it it' hi e h4) ?_
    rintro (it2 | y) h
    · obtain ⟨rfl, h⟩ := h
      dsimp only at e1 e2 ⊢
      exact ⟨⟨by rw [← h1, ← e2], by omega, by rwa [e1]⟩, by omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [h1]; omega))
    have hb : b.val = it'.start.val := by omega
    refine spec_mono (hd _ e (by rwa [hb])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem all_upto {α : Type} {l : List α} {P : α → Prop} {i : ℕ} (hi : i < l.length) (h : ∀ x ∈ l.take i, P x)
    (hx : P l[i]) : ∀ x ∈ l.take (i + 1), P x := by
  intro x hm
  rw [List.take_add_one, List.getElem?_eq_getElem hi] at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h x hm
  · rw [List.mem_singleton.1 hm]; exact hx

theorem usize_size : 2 ^ 32 ≤ Usize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]

theorem shl_usize (x : Usize) (k : U32) (hx : x.val ≤ 4) (h : k.val ≤ 22) : (x <<< k) ⦃ r => r.val = x.val * 2 ^ k.val ⦄ := by
  refine spec_mono (Usize.ShiftLeft_spec x k (by rcases System.Platform.numBits_eq with h | h <;> omega)) fun r hr => ?_
  have : x.val * 2 ^ k.val ≤ 4 * 2 ^ 22 := Nat.mul_le_mul hx (Nat.pow_le_pow_right (by omega) h)
  have := usize_size
  rw [hr.1, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)

theorem shl_22 : (1#usize <<< 22#i32) ⦃ r => r.val = 2 ^ 22 ⦄ := by
  refine spec_mono (Usize.ShiftLeft_IScalar_spec _ _ (by simp)
    (by rcases System.Platform.numBits_eq with h | h <;> simp [h])) fun r hr => ?_
  have := usize_size
  rw [hr.1]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide) this)

def nats {ty : UScalarTy} (l : List (UScalar ty)) : _root_.Array ℕ := (l.map (·.val)).toArray

theorem nats_getD {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l).getD i 0 = l[i].val := by
  simp [nats, h]
@[simp] theorem nats_size {ty : UScalarTy} (l : List (UScalar ty)) : (nats l).size = l.length := by simp [nats]
theorem nats_push {ty : UScalarTy} (l : List (UScalar ty)) (x) : nats (l ++ [x]) = (nats l).push x.val := by simp [nats]
theorem nats_set {ty : UScalarTy} (l : List (UScalar ty)) (i x) : nats (l.set i x) = (nats l).setIfInBounds i x.val := by
  simp [nats, List.map_set]

end Refine.Aggregate.Load.Dec
