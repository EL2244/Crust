import Faest.Proof.AvgEnum
import Faest.Spec.Prob
/-! Monad laws, expectations, supports, handlers. -/
namespace Faest
namespace Prog
variable {S S' S'' : Sig} {α β γ σ τ : Type}

@[simp] theorem pure_eq (a : α) : (Pure.pure a : Prog S α) = .pure a := rfl
@[simp] theorem bind_eq (p : Prog S α) (f : α → Prog S β) : (p >>= f) = p.bind f := rfl
@[simp] theorem pure_bind' (a : α) (f : α → Prog S β) : (Prog.pure a).bind f = f a := rfl
@[simp] theorem unif_bind (n) (k : Fin (n + 1) → Prog S α) (f : α → Prog S β) :
    (unif n k).bind f = unif n fun i => (k i).bind f := rfl
@[simp] theorem query_bind (q) (k : S.R q → Prog S α) (f : α → Prog S β) :
    (query q k).bind f = query q fun r => (k r).bind f := rfl
@[simp] theorem bind_pure' (p : Prog S α) : p.bind .pure = p := by
  induction p <;> simp [*]
@[simp] theorem bind_assoc' (p : Prog S α) (f : α → Prog S β) (g : β → Prog S γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p <;> simp [*]
theorem ite_bind (c : Prop) [Decidable c] (p q : Prog S α) (f : α → Prog S β) :
    (if c then p else q).bind f = if c then p.bind f else q.bind f := by split <;> rfl

instance : LawfulMonad (Prog S) := LawfulMonad.mk' (Prog S)
  (id_map := fun p => bind_pure' p) (pure_bind := fun _ _ => rfl) (bind_assoc := bind_assoc')

/-! ### Supports -/

/-- `P` holds of every possible output, for all coins and all oracle answers. -/
def All (P : α → Prop) : Prog S α → Prop
  | .pure a => P a
  | unif _ k => ∀ i, All P (k i)
  | query _ k => ∀ r, All P (k r)

@[simp] theorem all_pure {P : α → Prop} {a : α} : All P (.pure a : Prog S α) ↔ P a := Iff.rfl
theorem all_bind {P : β → Prop} {p : Prog S α} {f : α → Prog S β} :
    All P (p.bind f) ↔ All (fun a => All P (f a)) p := by
  induction p <;> simp [All, *]
theorem All.mono {P Q : α → Prop} {p : Prog S α} (h : All P p) (hPQ : ∀ a, P a → Q a) : All Q p := by
  induction p with
  | pure a => exact hPQ a h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun i => ih i (h i)
theorem all_of_forall {P : α → Prop} (h : ∀ a, P a) (p : Prog S α) : All P p := by
  induction p <;> simp [All, *]
theorem All.and {P Q : α → Prop} {p : Prog S α} (h : All P p) (h' : All Q p) :
    All (fun a => P a ∧ Q a) p := by
  induction p with
  | pure a => exact ⟨h, h'⟩
  | unif n k ih => exact fun i => ih i (h i) (h' i)
  | query q k ih => exact fun i => ih i (h i) (h' i)
theorem All.bind {P : α → Prop} {Q : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : All P p)
    (hf : ∀ a, P a → All Q (f a)) : All Q (p.bind f) := all_bind.2 (h.mono hf)
theorem all_mapList {P : β → Prop} {f : α → Prog S β} {l : List α} (h : ∀ a ∈ l, All P (f a)) :
    All (fun bs => bs.length = l.length ∧ ∀ b ∈ bs, P b) (mapList f l) := by
  induction l with
  | nil => simp [mapList]
  | cons a l ih =>
    refine (h a (by simp)).bind fun b hb => (ih fun x hx => h x (by simp [hx])).bind fun bs hbs => ?_
    simp; grind
theorem all_mapList_length (f : α → Prog S β) (l : List α) :
    All (fun bs => bs.length = l.length) (mapList f l) :=
  (all_mapList (P := fun _ => True) fun _ _ => all_of_forall (fun _ => trivial) _).mono fun _ h => h.1

/-! ### Expectations -/

theorem sumFin_eq (n : Nat) (f : Fin n → Rat) : sumFin n f = lsum (List.finRange n) f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih, List.finRange_succ_last, lsum_append, lsum_map]

@[simp] theorem expect_pure (a : α) (f : α → Rat) : (Prog.pure a).expect f = f a := rfl
theorem expect_unif (n) (k : Fin (n + 1) → Prog Sig.empty α) (f : α → Rat) :
    (unif n k).expect f = avg fun i => (k i).expect f := by
  simp only [expect, sumFin_eq, avg, card_fin]; rfl

theorem expect_bind (p : Prog Sig.empty α) (g : α → Prog Sig.empty β) (f : β → Rat) :
    (p.bind g).expect f = p.expect fun a => (g a).expect f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp [expect_unif, ih]
  | query q => exact nomatch q

theorem expect_mono_on {P : α → Prop} {p : Prog Sig.empty α} (hp : All P p) {f g : α → Rat}
    (h : ∀ a, P a → f a ≤ g a) : p.expect f ≤ p.expect g := by
  induction p with
  | pure a => exact h a hp
  | unif n k ih => simp only [expect_unif]; exact avg_mono fun i => ih i (hp i)
  | query q => exact nomatch q
theorem expect_mono (p : Prog Sig.empty α) {f g : α → Rat} (h : ∀ a, f a ≤ g a) :
    p.expect f ≤ p.expect g := expect_mono_on (all_of_forall h p) fun _ h => h
theorem expect_congr_on {P : α → Prop} {p : Prog Sig.empty α} (hp : All P p) {f g : α → Rat}
    (h : ∀ a, P a → f a = g a) : p.expect f = p.expect g :=
  Rat.le_antisymm (expect_mono_on hp fun a ha => h a ha ▸ Rat.le_refl)
    (expect_mono_on hp fun a ha => h a ha ▸ Rat.le_refl)
@[simp] theorem expect_const (p : Prog Sig.empty α) (c : Rat) : p.expect (fun _ => c) = c := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp [expect_unif, ih]
  | query q => exact nomatch q
theorem expect_add (p : Prog Sig.empty α) (f g : α → Rat) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp [expect_unif, ih, avg_add]
  | query q => exact nomatch q
theorem expect_mul_left (p : Prog Sig.empty α) (c : Rat) (f : α → Rat) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp [expect_unif, ih, avg_mul_left]
  | query q => exact nomatch q
theorem expect_le_on {P : α → Prop} {p : Prog Sig.empty α} (hp : All P p) {f : α → Rat} {c : Rat}
    (h : ∀ a, P a → f a ≤ c) : p.expect f ≤ c := by
  have := expect_mono_on (g := fun _ => c) hp h; rwa [expect_const] at this
theorem expect_le (p : Prog Sig.empty α) {f : α → Rat} {c : Rat} (h : ∀ a, f a ≤ c) :
    p.expect f ≤ c := expect_le_on (all_of_forall h p) fun _ h => h
theorem le_expect_on {P : α → Prop} {p : Prog Sig.empty α} (hp : All P p) {f : α → Rat} {c : Rat}
    (h : ∀ a, P a → c ≤ f a) : c ≤ p.expect f := by
  have := expect_mono_on (f := fun _ => c) hp h; rwa [expect_const] at this
theorem expect_nonneg (p : Prog Sig.empty α) {f : α → Rat} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.expect f :=
  le_expect_on (all_of_forall h p) fun _ h => h
theorem expect_lsum (p : Prog Sig.empty α) (l : List β) (f : α → β → Rat) :
    p.expect (fun a => lsum l (f a)) = lsum l fun b => p.expect fun a => f a b := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [lsum_cons, expect_add, ih]
theorem expect_avg_comm [Enum β] (p : Prog Sig.empty α) (f : α → β → Rat) :
    p.expect (fun a => avg (f a)) = avg fun b => p.expect fun a => f a b := by
  simp only [avg, Rat.div_def, Rat.mul_comm _ (_ : Rat)⁻¹, expect_mul_left, expect_lsum]
theorem expect_comm (p : Prog Sig.empty α) (q : Prog Sig.empty β) (f : α → β → Rat) :
    p.expect (fun a => q.expect (f a)) = q.expect fun b => p.expect fun a => f a b := by
  induction q with
  | pure b => rfl
  | unif n k ih => simp only [expect_unif, expect_avg_comm, ih]
  | query q => exact nomatch q
theorem prob_eq (p : Prog Sig.empty Bool) : p.prob = p.expect fun b => ind (b = true) := by
  simp only [prob, ind_bool]

/-- `p` samples uniformly: its expectation of every `f` is the average of `f`. -/
def IsUnif [Enum α] (p : Prog Sig.empty α) : Prop := ∀ f, p.expect f = avg f

theorem expect_bits (n : Nat) (f : BitVec n → Rat) : (bits n).expect f = avg f := by
  have h : 2 ^ n - 1 + 1 = 2 ^ n := by have := Nat.two_pow_pos n; omega
  rw [bits, expect_unif]
  refine avg_inj_card (fun i : Fin (2 ^ n - 1 + 1) => BitVec.ofNat n i.val) (by simp [h]) ?_ f
  intro a b hab
  have := congrArg BitVec.toNat hab
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext this
theorem isUnif_bits (n : Nat) : IsUnif (bits n) := expect_bits n
theorem IsUnif.vec [Enum α] {p : Prog Sig.empty α} (h : IsUnif p) (m : Nat) : IsUnif (vec p m) := by
  induction m with
  | zero => intro f; simp [Prog.vec, avg_vec_zero]
  | succ m ih => intro f; simp only [Prog.vec, expect_bind, expect_pure, h _]; rw [ih, avg_vec_succ]

/-! ### Handlers -/

abbrev Handler (S S' : Sig) (σ : Type) := (q : S.Q) → σ → Prog S' (S.R q × σ)

@[simp] theorem simulate_pure (h : Handler S S' σ) (a : α) (s : σ) :
    (Prog.pure a).simulate h s = .pure (a, s) := rfl
@[simp] theorem simulate_unif (h : Handler S S' σ) (n) (k : Fin (n + 1) → Prog S α) (s : σ) :
    (unif n k).simulate h s = unif n fun i => (k i).simulate h s := rfl
@[simp] theorem simulate_query (h : Handler S S' σ) (q) (k : S.R q → Prog S α) (s : σ) :
    (query q k).simulate h s = (h q s).bind fun rs => (k rs.1).simulate h rs.2 := rfl
@[simp] theorem simulate_bind (h : Handler S S' σ) (p : Prog S α) (f : α → Prog S β) (s : σ) :
    (p.bind f).simulate h s = (p.simulate h s).bind fun r => (f r.1).simulate h r.2 := by
  induction p generalizing s <;> simp [*]
@[simp] theorem simulate_ask (h : Handler S S' σ) (q : S.Q) (s : σ) : (ask q).simulate h s = h q s :=
  bind_pure' _
@[simp] theorem simulate_bits (h : Handler S S' σ) (n : Nat) (s : σ) :
    (bits n).simulate h s = (bits n).bind fun a => .pure (a, s) := rfl
theorem simulate_vec {h : Handler S S' σ} {p : Prog S α} {p' : Prog S' α} {s : σ}
    (hp : p.simulate h s = p'.bind fun a => .pure (a, s)) (m : Nat) :
    (vec p m).simulate h s = (vec p' m).bind fun a => .pure (a, s) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [vec, ih, hp]
theorem simulate_ite (h : Handler S S' σ) (c : Prop) [Decidable c] (p q : Prog S α) (s : σ) :
    (if c then p else q).simulate h s = if c then p.simulate h s else q.simulate h s := by split <;> rfl

/-- Run handler `h`, itself interpreted by `g`. -/
def comp (h : Handler S S' σ) (g : Handler S' S'' τ) : Handler S S'' (σ × τ) :=
  fun q st => ((h q st.1).simulate g st.2).bind fun r => .pure (r.1.1, (r.1.2, r.2))

theorem simulate_simulate (h : Handler S S' σ) (g : Handler S' S'' τ) (p : Prog S α) (s : σ) (t : τ) :
    (p.simulate h s).simulate g t =
      (p.simulate (comp h g) (s, t)).bind fun r => .pure ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t <;> simp [comp, *]

@[simp] theorem lift_pure (g : (q : S.Q) → Prog S' (S.R q)) (a : α) : (Prog.pure a).lift g = .pure a := rfl
@[simp] theorem lift_unif (g : (q : S.Q) → Prog S' (S.R q)) (n) (k : Fin (n + 1) → Prog S α) :
    (unif n k).lift g = unif n fun i => (k i).lift g := rfl
@[simp] theorem lift_query (g : (q : S.Q) → Prog S' (S.R q)) (q) (k : S.R q → Prog S α) :
    (query q k).lift g = (g q).bind fun r => (k r).lift g := rfl
@[simp] theorem lift_bind (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) (f : α → Prog S β) :
    (p.bind f).lift g = (p.lift g).bind fun a => (f a).lift g := by
  induction p <;> simp [*]
@[simp] theorem lift_ask (g : (q : S.Q) → Prog S' (S.R q)) (q : S.Q) : (ask q).lift g = g q := by
  simp [ask]
@[simp] theorem lift_bits (g : (q : S.Q) → Prog S' (S.R q)) (n : Nat) : (bits n).lift g = bits n := rfl
theorem lift_id (p : Prog S α) : p.lift ask = p := by induction p <;> simp [ask, *]
theorem lift_lift (g : (q : S.Q) → Prog S' (S.R q)) (g' : (q : S'.Q) → Prog S'' (S'.R q)) (p : Prog S α) :
    (p.lift g).lift g' = p.lift fun q => (g q).lift g' := by induction p <;> simp [*]
theorem simulate_lift (g : (q : S.Q) → Prog S' (S.R q)) (h : Handler S' S'' σ) (p : Prog S α) (s : σ) :
    (p.lift g).simulate h s = p.simulate (fun q s => (g q).simulate h s) s := by
  induction p generalizing s <;> simp [*]
theorem lift_simulate (h : Handler S S' σ) (g : (q : S'.Q) → Prog S'' (S'.R q)) (p : Prog S α) (s : σ) :
    (p.simulate h s).lift g = p.simulate (fun q s => (h q s).lift g) s := by
  induction p generalizing s <;> simp [*]
theorem lift_mapList (g : (q : S.Q) → Prog S' (S.R q)) (f : α → Prog S β) (l : List α) :
    (mapList f l).lift g = mapList (fun a => (f a).lift g) l := by
  induction l <;> simp [mapList, *]
/-- A handler that keeps its state and forwards through `g` on the queries of `p`. -/
theorem simulate_forward (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) (s : σ) :
    p.simulate (fun q s => (g q).bind fun r => .pure (r, s)) s = (p.lift g).bind fun a => .pure (a, s) := by
  induction p <;> simp [*]

/-- Invariants of handlers are invariants of runs. -/
theorem all_simulate {h : Handler S S' σ} {I : σ → Prop}
    (hI : ∀ q s, I s → All (fun r => I r.2) (h q s)) (p : Prog S α) {s : σ} (hs : I s) :
    All (fun r => I r.2) (p.simulate h s) := by
  induction p generalizing s with
  | pure a => exact hs
  | unif n k ih => exact fun i => ih i hs
  | query q k ih => exact (hI q s hs).bind fun r hr => ih r.1 hr
/-- Outputs of a run are outputs of the program. -/
theorem All.simulate {P : α → Prop} {p : Prog S α} (hp : All P p) (h : Handler S S' σ) (s : σ) :
    All (fun r => P r.1) (p.simulate h s) := by
  induction p generalizing s with
  | pure a => exact hp
  | unif n k ih => exact fun i => ih i (hp i) s
  | query q k ih => exact all_bind.2 (all_of_forall (fun (r : S.R q × σ) => ih r.1 (hp r.1) r.2) _)

end Prog
end Faest
