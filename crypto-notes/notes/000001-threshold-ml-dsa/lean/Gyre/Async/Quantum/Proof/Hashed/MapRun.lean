import Gyre.Async.Quantum.Proof.Hashed.Steps
open Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Map
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Base.CoverRun (stage_ret stage_ask)
variable {L : Type} [Field L] [Algebra Fq L] {σ σ' α : Type}

abbrev Move (L : Type) := Act ℕ (V L) × Way (V L)
def moveOf : Call (V L) → List (Move L) | .act a w => [(a, w)] | _ => []
def trace (k : (x : Call (V L)) → σ → x.Reply × σ) : Coin.Prog (Call (V L)) Call.Reply α → σ → List (Move L)
  | .ask x c, s => moveOf x ++ trace k (c (k x s).1) (k x s).2
  | _, _ => []
theorem twin {k : (x : Call (V L)) → σ → x.Reply × σ} {k' : (x : Call (V L)) → σ' → x.Reply × σ'} {l : List (Move L)}
    {z : ℕ → σ} {z' : ℕ → σ'} (ho : ∀ x j, oracle x → (k x (z j)).2 = z j ∧ k' x (z' j) = ((k x (z j)).1, z' j))
    (ha : ∀ j y, l[j]? = some y → (k (.act y.1 y.2) (z j)).2 = z (j + 1) ∧
      k' (.act y.1 y.2) (z' j) = ((k (.act y.1 y.2) (z j)).1, z' (j + 1)))
    (d : α) (a : Coin.Prog (Call (V L)) Call.Reply α) : Base.Plain a → ∀ j, j ≤ l.length → trace k a (z j) = l.drop j →
    evalQ k' d a (z' j) = ((evalQ k d a (z j)).1, z' l.length) ∧ (evalQ k d a (z j)).2 = z l.length ∧
      trace k' a (z' j) = l.drop j := by
  induction a with
  | ret f =>
    intro _ j hj e
    obtain rfl : j = l.length := le_antisymm hj (List.drop_eq_nil_iff.1 e.symm)
    exact ⟨rfl, rfl, e⟩
  | coin => exact fun hp => hp.elim
  | ask x c ih =>
    intro hp j hj e
    by_cases hx : oracle x
    · obtain ⟨h1, h2⟩ := ho x j hx
      have h0 : moveOf x = [] := by cases x <;> first | rfl | cases hx
      simp only [trace, evalQ, h0, h1, h2, List.nil_append] at e ⊢
      exact ih _ (hp _) j hj e
    · obtain ⟨b, w, rfl⟩ : ∃ b w, x = .act b w := by cases x <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl hx
      have hy : l[j]? = some (b, w) := by rw [← List.head?_drop, ← e]; rfl
      have lt := (List.getElem?_eq_some_iff.1 hy).1
      obtain ⟨h1, h2⟩ := ha j _ hy
      rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.1 hy).2] at e ⊢
      simp only [trace, evalQ, moveOf, h1, h2, List.singleton_append, List.cons.injEq, true_and] at e ⊢
      exact ih _ (hp _) (j + 1) lt e
theorem trace_mem {C : Finset (Call (V L))} {k : (x : Call (V L)) → σ → x.Reply × σ} (a : Coin.Prog (Call (V L)) Call.Reply α) :
    ∀ s, Within C k a s → ∀ y ∈ trace k a s, Call.act y.1 y.2 ∈ C := by
  induction a with
  | ask x c ih =>
    intro s h y hy
    rcases List.mem_append.1 hy with hy | hy
    · cases x <;> simp only [moveOf, List.mem_singleton, List.not_mem_nil] at hy
      exact hy ▸ h.1
    · exact ih _ _ h.2 y hy
  | _ => exact fun _ _ _ h => nomatch h
theorem trace_length {k : (x : Call (V L)) → σ → x.Reply × σ} (a : Coin.Prog (Call (V L)) Call.Reply α) :
    ∀ s b, a.Calls (· matches .act ..) b → (trace k a s).length ≤ b := by
  induction a with
  | ask x c ih =>
    intro s b h
    have h1 := h.1
    have h2 := ih _ (k x s).2 _ (h.2 (k x s).1)
    cases x <;> simp only [trace, moveOf, List.length_append, List.length_nil, List.length_singleton, Bool.toNat_true,
      Bool.toNat_false] at h1 h2 ⊢ <;> omega
  | _ => exact fun _ _ _ => Nat.zero_le _

theorem plain_script (f : α) : ∀ l : List (Act ℕ (V L)), Base.Plain (script f l)
  | [] => trivial
  | _ :: l => fun _ => plain_script f l
theorem script_end (h : (x : Call₂ (V L)) → σ → x.Reply × σ) (f : α) :
    ∀ (l : List (Act ℕ (V L))) s, (stage h (script f l) s l.length).prog = .ret f
  | [], _ => rfl
  | _ :: l, s => by rw [script, List.length_cons, stage_ask]; exact script_end h f l _
theorem script_head (h : (x : Call₂ (V L)) → σ → x.Reply × σ) (f : α) :
    ∀ (l : List (Act ℕ (V L))) s n, ∀ x ∈ (stage h (script f l) s n).head, ∃ a, x = .old (.act a)
  | [], s, n => by rw [script, stage_ret]; exact fun _ h => nomatch h
  | a :: l, s, 0 => fun _ h => ⟨a, (Option.some.inj h).symm⟩
  | _ :: l, s, n + 1 => by rw [script, stage_ask]; exact script_head h f l _ n

section Cells
variable {X Y : Type} [Zero Y] (M : X → X) (T : Finset X)
def Orb (x : X) : Prop := ∃ A : Set X, x ∈ A ∧ (∀ y ∈ A, y ∈ T) ∧ ∀ y ∈ A, M y ∈ A
def push (f : T → Y) (y : T) : Y := if h : ∃ x, M x = y.1 ∧ Orb M T x then table T f h.choose else f y
variable {M T}
theorem Orb.mem {x : X} (h : Orb M T x) : x ∈ T := let ⟨_, h1, h2, _⟩ := h; h2 _ h1
theorem Orb.next {x : X} (h : Orb M T x) : Orb M T (M x) := let ⟨A, h1, h2, h3⟩ := h; ⟨A, h3 _ h1, h2, h3⟩
theorem push_moved (hM : Function.Injective M) (f : T → Y) {x : X} (h : Orb M T x) :
    table T (push M T f) (M x) = table T f x := by
  have e : ∃ y, M y = M x ∧ Orb M T y := ⟨x, rfl, h⟩
  rw [table, dif_pos h.next.mem, push, dif_pos e, hM e.choose_spec.1]
theorem push_inj (hM : Function.Injective M) : Function.Injective (push M T : (T → Y) → T → Y) := fun f g e => by
  funext z
  by_cases h : Orb M T z.1
  · have := (push_moved hM f h).symm.trans (e ▸ push_moved hM g h)
    simpa only [table, dif_pos z.2] using this
  · have := congrFun e z
    rwa [push, push, dif_neg fun ⟨x, h1, h2⟩ => h (h1 ▸ h2.next), dif_neg fun ⟨x, h1, h2⟩ => h (h1 ▸ h2.next)] at this
end Cells
end Gyre.Async.Hashed.Map
