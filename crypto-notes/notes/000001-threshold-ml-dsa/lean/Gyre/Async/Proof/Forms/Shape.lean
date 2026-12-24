import Gyre.Async.Proof.Forms.Ideal
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

inductive Sig where
  | fresh (n : ℕ)
  | reveal (n : ℕ)
  | multiply (n : ℕ)
  | hash
  deriving DecidableEq

variable {S S' α β : Type}

def sig : Op S → Sig
  | .fresh n => .fresh n
  | .reveal n _ => .reveal n
  | .multiply n .. => .multiply n
  | .hash _ => .hash

def openSigs : List Sig → List Sig
  | [] => []
  | .reveal n :: L => .reveal n :: openSigs L
  | .multiply n :: L => .multiply n :: openSigs L
  | _ :: L => openSigs L

def freshTotal : List Sig → ℕ
  | [] => 0
  | .fresh n :: L => n + freshTotal L
  | _ :: L => freshTotal L

inductive Follows (early : α → Prop) : Circ S α → List Sig → Prop
  | done (a : α) : Follows early (.ret a) []
  | stop {a : α} (L : List Sig) : early a → Follows early (.ret a) L
  | ask {x : Op S} {k : x.Reply → Circ S α} {L : List Sig} :
      (∀ r, Follows early (k r) L) → Follows early (.ask x k) (sig x :: L)

namespace Follows

theorem bind {early : β → Prop} {c : Circ S α} {f : α → Circ S β} {L L' : List Sig}
    (h : Follows (fun _ => False) c L) (hf : ∀ a, Follows early (f a) L') : Follows early (c >>= f) (L ++ L') := by
  induction h with
  | done a => exact hf a
  | stop _ h => exact h.elim
  | ask _ ih => exact .ask ih

theorem call (x : Op S) : Follows (fun _ => False) (Coin.call x : Circ S x.Reply) [sig x] := .ask fun r => .done r

variable [AddCommGroup S] [Module Fq S] [One S] {n : ℕ}

theorem product (x y : Fin n → S) : Follows (fun _ => False) (Arith.product x y) [.fresh n, .multiply n] :=
  .ask (x := .fresh n) fun l => .ask (x := .multiply n x y l) fun _ => .done _

theorem differ (u b : Vec 6 S) : Follows (fun _ => False) (Arith.differ u b) [.fresh 1536, .multiply 1536] :=
  .ask (x := .fresh _) fun l => .ask (x := .multiply _ u b l) fun _ => .done _

end Follows

def products (m : ℕ) : List Sig := (List.replicate m [Sig.fresh 1536, .multiply 1536]).flatten

section Facts
variable {early : α → Prop} {c : Circ S α} {L : List Sig} (H : Bytes → Out)

theorem sig_of_opens (h : Follows early c L) (sup : ℕ → S) : ∀ (u : ℕ) (ans : List (List Fq)) (i : ℕ) (op : Op S),
    (opens H sup c u ans)[i]? = some op → (openSigs L)[i]? = some (sig op) := by
  induction h with
  | done a => intro u ans i op h; simp [opens] at h
  | stop L _ => intro u ans i op h; simp [opens] at h
  | @ask x k L _ ih =>
    intro u ans i op h
    cases x with
    | fresh n => exact ih _ (u + n) ans i op h
    | hash x => exact ih _ u ans i op h
    | reveal n v =>
      cases i with
      | zero => cases ans <;> (obtain rfl := Option.some.inj h; rfl)
      | succ i =>
        cases ans with
        | nil => simp [opens] at h
        | cons a ans => exact ih _ u ans i op h
    | multiply n x y l =>
      cases i with
      | zero => cases ans <;> (obtain rfl := Option.some.inj h; rfl)
      | succ i =>
        cases ans with
        | nil => simp [opens] at h
        | cons a ans => exact ih _ u ans i op h

theorem length_of_ends (h : Follows early c L) (sup : ℕ → S) : ∀ (u : ℕ) (ans : List (List Fq)) (a : α),
    ends H sup c u ans = some a → ¬ early a → ans.length = (openSigs L).length := by
  induction h with
  | done a => intro u ans b h _; cases ans <;> simp_all [ends, openSigs]
  | stop L he => intro u ans b h hb; cases ans <;> simp_all [ends]
  | @ask x k L _ ih =>
    intro u ans b h hb
    cases x with
    | fresh n => exact ih _ (u + n) ans b h hb
    | hash x => exact ih _ u ans b h hb
    | reveal n v =>
      cases ans with
      | nil => simp [ends] at h
      | cons a ans => simpa [sig, openSigs] using ih _ u ans b h hb
    | multiply n x y l =>
      cases ans with
      | nil => simp [ends] at h
      | cons a ans => simpa [sig, openSigs] using ih _ u ans b h hb

theorem supply_congr (h : Follows early c L) {sup sup' : ℕ → S} : ∀ (u : ℕ) (ans : List (List Fq)),
    (∀ i < freshTotal L, sup (u + i) = sup' (u + i)) →
      opens H sup c u ans = opens H sup' c u ans ∧ ends H sup c u ans = ends H sup' c u ans := by
  induction h with
  | done a => intro u ans _; cases ans <;> exact ⟨rfl, rfl⟩
  | stop L _ => intro u ans _; cases ans <;> exact ⟨rfl, rfl⟩
  | @ask x k L _ ih =>
    intro u ans hs
    cases x with
    | fresh n =>
      have e : (fun i : Fin n => sup (u + i)) = fun i : Fin n => sup' (u + i) :=
        funext fun i => hs i (by have := i.2; simp only [sig, freshTotal]; omega)
      simp only [opens, ends, e]
      exact ih _ (u + n) ans fun i hi => by
        rw [Nat.add_assoc]; exact hs _ (by simp only [sig, freshTotal]; omega)
    | hash x => exact ih _ u ans hs
    | reveal n v =>
      cases ans with
      | nil => exact ⟨rfl, rfl⟩
      | cons a ans => exact ⟨congrArg (_ :: ·) (ih _ u ans hs).1, (ih _ u ans hs).2⟩
    | multiply n x y l =>
      cases ans with
      | nil => exact ⟨rfl, rfl⟩
      | cons a ans => exact ⟨congrArg (_ :: ·) (ih _ u ans hs).1, (ih _ u ans hs).2⟩

end Facts

def mapOp (φ : S → S') : Op S → Op S'
  | .fresh n => .fresh n
  | .reveal n v => .reveal n (φ ∘ v)
  | .multiply n x y l => .multiply n (φ ∘ x) (φ ∘ y) (φ ∘ l)
  | .hash x => .hash x

theorem opens_image {φ : S → S'} {ψ : α → β}
    {c : Circ S α} {c' : Circ S' β} (hI : Image φ ψ c c') (H : Bytes → Out) (sup : ℕ → S) :
    ∀ (u : ℕ) (ans : List (List Fq)), opens H (φ ∘ sup) c' u ans = (opens H sup c u ans).map (mapOp φ) ∧
      ends H (φ ∘ sup) c' u ans = (ends H sup c u ans).map ψ := by
  induction hI with
  | ret a => intro u ans; cases ans <;> exact ⟨rfl, rfl⟩
  | @fresh n k k' _ ih => intro u ans; exact ih (fun i => sup (u + i)) (u + n) ans
  | @hash x k k' _ ih => intro u ans; exact ih (H x) u ans
  | @reveal n v k k' _ ih =>
    intro u ans
    cases ans with
    | nil => exact ⟨rfl, rfl⟩
    | cons a ans => exact ⟨congrArg (_ :: ·) (ih _ u ans).1, (ih _ u ans).2⟩
  | @multiply n x y l k k' _ ih =>
    intro u ans
    cases ans with
    | nil => exact ⟨rfl, rfl⟩
    | cons a ans => exact ⟨congrArg (_ :: ·) (ih _ u ans).1, (ih _ u ans).2⟩

section True
variable [AddCommGroup S] [Module Fq S] (φ : S →ₗ[Fq] Fq) (H : Bytes → Out) (sup : ℕ → S) (c : Circ S α) (u : ℕ)

def trueAns : ℕ → List (List Fq)
  | 0 => []
  | i + 1 => trueAns i ++ ((opens H sup c u (trueAns i))[i]?.map (value φ)).toList

omit [AddCommGroup S] [Module Fq S] in
theorem opens_le : ∀ (c : Circ S α) (u : ℕ) (ans : List (List Fq)), (opens H sup c u ans).length ≤ ans.length + 1 := by
  intro c
  induction c with
  | ret a => intro u ans; simp [opens]
  | coin n k _ => intro u ans; simp [opens]
  | ask x k ih =>
    intro u ans
    cases x with
    | fresh n => exact ih _ (u + n) ans
    | hash x => exact ih _ u ans
    | reveal n v =>
      cases ans with
      | nil => simp [opens]
      | cons a ans => simpa [opens] using ih _ u ans
    | multiply n x y l =>
      cases ans with
      | nil => simp [opens]
      | cons a ans => simpa [opens] using ih _ u ans

theorem trueAns_length_le : ∀ i, (trueAns φ H sup c u i).length ≤ i
  | 0 => le_rfl
  | i + 1 => by
    have := trueAns_length_le i
    simp only [trueAns, List.length_append]
    cases (opens H sup c u (trueAns φ H sup c u i))[i]? <;> simp <;> omega

theorem trueAns_length {i : ℕ} {op : Op S} (h : (opens H sup c u (trueAns φ H sup c u i))[i]? = some op) :
    (trueAns φ H sup c u i).length = i := by
  have h1 := (List.getElem?_eq_some_iff.1 h).1
  have h2 := opens_le H sup c u (trueAns φ H sup c u i)
  have h3 := trueAns_length_le φ H sup c u i
  omega

theorem trueAns_prefix {i j : ℕ} (h : i ≤ j) : trueAns φ H sup c u i <+: trueAns φ H sup c u j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem trueAns_stay {i : ℕ} (hop : (opens H sup c u (trueAns φ H sup c u i))[i]? = none) :
    ∀ j, i ≤ j → trueAns φ H sup c u j = trueAns φ H sup c u i := by
  intro j hj
  induction hj with
  | refl => rfl
  | @step m hm ih =>
    have hn : (opens H sup c u (trueAns φ H sup c u i))[m]? = none := by
      rw [List.getElem?_eq_none_iff] at hop ⊢
      exact hop.trans hm
    simp only [trueAns, ih, hn, Option.map_none, Option.toList_none, List.append_nil]

theorem trueAns_get {i j : ℕ} (h : i < j) :
    (trueAns φ H sup c u j)[i]? = (opens H sup c u (trueAns φ H sup c u i))[i]?.map (value φ) := by
  rcases hop : (opens H sup c u (trueAns φ H sup c u i))[i]? with _ | op
  · rw [trueAns_stay φ H sup c u hop j h.le]
    exact List.getElem?_eq_none (trueAns_length_le φ H sup c u i)
  · obtain ⟨rest, hr⟩ := trueAns_prefix φ H sup c u (show i + 1 ≤ j from h)
    have hl := trueAns_length φ H sup c u hop
    rw [← hr]
    simp only [trueAns, hop, Option.map_some, Option.toList_some, List.append_assoc]
    rw [List.getElem?_append_right hl.le, hl]
    simp

theorem trueAns_take {i j : ℕ} (h : i ≤ j) : (trueAns φ H sup c u j).take i = trueAns φ H sup c u i := by
  rcases (trueAns_length_le φ H sup c u i).eq_or_lt with e | hlt
  · obtain ⟨rest, hr⟩ := trueAns_prefix φ H sup c u h
    rw [← hr, List.take_left' e]
  · have k := trueAns_get φ H sup c u hlt
    rw [List.getElem?_eq_none le_rfl, eq_comm, Option.map_eq_none_iff] at k
    rw [trueAns_stay φ H sup c u k j (by omega), ← trueAns_stay φ H sup c u k i hlt.le, List.take_of_length_le hlt.le]

theorem trueAns_of_consistent {ans : List (List Fq)} (h : Consistent φ H sup c u ans) :
    ∀ i, i ≤ ans.length → trueAns φ H sup c u i = ans.take i
  | 0, _ => rfl
  | i + 1, hi => by
    obtain ⟨op, h1, h2⟩ := h i hi
    simp only [trueAns, trueAns_of_consistent h i (by omega), h1, Option.map_some, Option.toList_some, ← h2]
    exact (List.take_succ_eq_append_getElem hi).symm

omit [AddCommGroup S] [Module Fq S] in
theorem opens_length_of_ends : ∀ (c : Circ S α) (u : ℕ) (ans : List (List Fq)) (a : α), ends H sup c u ans = some a →
    (opens H sup c u ans).length = ans.length := by
  intro c
  induction c with
  | ret b => intro u ans a h; cases ans <;> simp_all [ends, opens]
  | coin n k _ => intro u ans a h; simp [ends] at h
  | ask x k ih =>
    intro u ans a h
    cases x with
    | fresh n => exact ih _ (u + n) ans a h
    | hash x => exact ih _ u ans a h
    | reveal n v =>
      cases ans with
      | nil => simp [ends] at h
      | cons b ans => simpa [opens] using ih _ u ans a h
    | multiply n x y l =>
      cases ans with
      | nil => simp [ends] at h
      | cons b ans => simpa [opens] using ih _ u ans a h

theorem trueAns_ends [One S] {early : α → Prop} {L : List Sig} (hF : Follows early c L) {ψ : α → β} {c' : Circ Fq β}
    (hI : Image φ ψ c c') : ∃ a, ends H sup c u (trueAns φ H sup c u (openSigs L).length) = some a := by
  obtain ⟨ans, a, h, he⟩ := exists_true_run φ H sup hI u
  have hl : ans.length ≤ (openSigs L).length := by
    rcases Nat.eq_zero_or_pos ans.length with h0 | h0
    · omega
    · obtain ⟨op, h1, -⟩ := h (ans.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.1 (sig_of_opens H hF sup _ _ _ _ h1)).1
      omega
  have e : trueAns φ H sup c u ans.length = ans := by rw [trueAns_of_consistent φ H sup c u h _ le_rfl, List.take_length]
  refine ⟨a, ?_⟩
  rw [trueAns_stay φ H sup c u (i := ans.length) ?_ _ hl, e, he]
  rw [e, List.getElem?_eq_none_iff, opens_length_of_ends H sup c u ans a he]

end True

end Forms
end Gyre.Async.Arith
