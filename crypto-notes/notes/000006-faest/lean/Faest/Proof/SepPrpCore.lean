import Faest.Proof.SepSimIntro
import Faest.Proof.IdealPrp
/-! Two worlds that agree until a bad query, and the replacement of one permutation of the ideal cipher. -/
namespace Faest.Sep.Perm
open Prog hiding pure bind
open Ctx Ideal
variable {T S X : Sig} {α : Type} {κ n : Nat}

def ev (w : T.Fn) (B : Prog T α) (f : α → Rat) : Rat := (B.lift fun q => .pure (w q)).expect f

theorem ev_unif (w : T.Fn) (m k) (f : α → Rat) : ev w (.unif m k) f = avg fun i => ev w (k i) f := expect_unif ..
theorem ev_query (w : T.Fn) (q k) (f : α → Rat) : ev w (.query q k) f = ev w (k (w q)) f := rfl

/-- The probability of a bad query. -/
noncomputable def hit (bad : T.Q → Prop) (w : T.Fn) : Prog T α → Rat
  | .pure _ => 0
  | .unif _ k => avg fun i => hit bad w (k i)
  | .query q k => open Classical in if bad q then 1 else hit bad w (k (w q))

theorem hit_bad {bad : T.Q → Prop} {w : T.Fn} {q} {k : T.R q → Prog T α} (h : bad q) : hit bad w (.query q k) = 1 := by
  simp [hit, h]
theorem hit_good {bad : T.Q → Prop} {w : T.Fn} {q} {k : T.R q → Prog T α} (h : ¬bad q) :
    hit bad w (.query q k) = hit bad w (k (w q)) := by simp [hit, h]

theorem hit_range (bad : T.Q → Prop) (w : T.Fn) (B : Prog T α) : 0 ≤ hit bad w B ∧ hit bad w B ≤ 1 := by
  induction B with
  | pure a => simp only [hit]; grind
  | unif m k ih => exact ⟨avg_nonneg fun i => (ih i).1, avg_le fun i => (ih i).2⟩
  | query q k ih =>
    by_cases h : bad q
    · rw [hit_bad h]; grind
    · rw [hit_good h]; exact ih _

theorem hit_step (bad : T.Q → Prop) (w : T.Fn) (q) (k : T.R q → Prog T α) :
    hit bad w (.query q k) ≤ ind (bad q) + hit bad w (k (w q)) := by
  have := hit_range bad w (k (w q))
  by_cases h : bad q
  · rw [hit_bad h, ind_true h]; grind
  · rw [hit_good h, ind_false h]; grind

theorem until_bad {bad : T.Q → Prop} {w w' : T.Fn} (h : ∀ q, ¬bad q → w' q = w q) {f : α → Rat}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (B : Prog T α) :
    ev w' B f ≤ ev w B f + hit bad w B ∧ ev w B f ≤ ev w' B f + hit bad w B := by
  have r (v : T.Fn) (B : Prog T α) : 0 ≤ ev v B f ∧ ev v B f ≤ 1 :=
    ⟨expect_nonneg _ fun a => (hf a).1, expect_le _ fun a => (hf a).2⟩
  induction B with
  | pure a => show f a ≤ f a + 0 ∧ f a ≤ f a + 0; grind
  | unif m k ih =>
    simp only [ev_unif, hit, ← avg_add]
    exact ⟨avg_mono fun i => (ih i).1, avg_mono fun i => (ih i).2⟩
  | query q k ih =>
    by_cases hb : bad q
    · have := r w (.query q k); have := r w' (.query q k)
      rw [hit_bad hb]; grind
    · rw [hit_good hb, ev_query, ev_query, h q hb]; exact ih _

theorem hit_or (p q : T.Q → Prop) (c : Prop) (w : T.Fn) (B : Prog T α) :
    hit (fun x => p x ∨ c ∧ q x) w B ≤ hit p w B + ind c * hit q w B := by
  induction B with
  | pure a => simp only [hit]; grind
  | unif m k ih => simp only [hit, ← avg_mul_left, ← avg_add]; exact avg_mono ih
  | query x k ih =>
    have h1 := hit_range p w (.query x k)
    have h2 := hit_range q w (.query x k)
    have h3 := hit_range (fun x => p x ∨ c ∧ q x) w (.query x k)
    have h4 := Rat.mul_nonneg (ind_nonneg c) h2.1
    by_cases hp : p x
    · rw [hit_bad (bad := p) hp]; grind
    by_cases hq : q x
    · by_cases hc : c
      · rw [hit_bad (bad := q) hq, ind_true hc]; grind
      · have := ih (w x)
        rw [hit_good (by simp [hp, hc]), hit_good hp]
        rw [ind_false hc] at *; grind
    · rw [hit_good (by simp [hp, hq]), hit_good hp, hit_good hq]; exact ih _

def world (E : Cipher κ n) (x : X.Fn) (c : S.Fn) : ((S.plus X).cipher κ n).Fn
  | .inl (.inl q) => c q
  | .inl (.inr q) => x q
  | .inr q => E.answer q

theorem lift_world (B : Prog ((S.plus X).cipher κ n) α) (E x) (c : S.Fn) :
    ((B.inWorld E x).lift fun q => (.pure (c q) : Prog Sig.empty _)) = B.lift fun q => .pure (world E x c q) := by
  induction B with
  | pure a => rfl
  | unif m k ih => exact congrArg (Prog.unif m) (funext ih)
  | query q k ih => rcases q with (q | q) | q <;> exact ih _

def atKey (k : BitVec κ) : ((S.plus X).cipher κ n).Q → Prop
  | .inl _ => False
  | .inr c => c.key = k

theorem key_step (w) (q) (k : _ → Prog ((S.plus X).cipher κ n) α) :
    avg (fun r => hit (atKey r) w (.query q k)) ≤ (if q.isRight then 1 else 0) / 2 ^ κ + avg fun r => hit (atKey r) w (k (w q)) := by
  refine Rat.le_trans (avg_mono fun r => hit_step ..) ?_
  rw [avg_add]
  refine Rat.add_le_add_right.2 ?_
  cases q with
  | inl q => simp [atKey, ind_false, Rat.div_def]
  | inr c =>
    have := avg_ind_eq c.key
    rw [card_bitVec, Rat.natCast_pow] at this
    simp only [atKey, eq_comm (a := c.key), this]
    exact Rat.le_refl

theorem key_le {P : ((S.plus X).cipher κ n).Q → Bool} (hP : ∀ c, P (.inr c) = true) (w)
    {B : Prog ((S.plus X).cipher κ n) α} {t : Nat} (h : B.AtMost P t) : avg (fun r => hit (atKey r) w B) ≤ t / 2 ^ κ := by
  have p2 : (0 : Rat) ≤ 2 ^ κ := Rat.pow_nonneg (by decide)
  induction B generalizing t with
  | pure a =>
    have := div_le_div_right' p2 (Rat.natCast_nonneg (a := t))
    simp only [hit, avg_zero]; simpa [Rat.div_def] using this
  | unif m k ih => simp only [hit]; rw [avg_comm]; exact avg_le fun i => ih i (h i)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 h
    refine Rat.le_trans (key_step w q k) (Rat.le_trans (Rat.add_le_add_left.2 (ih _ (h2 _))) ?_)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def]
    refine div_le_div_right' p2 ?_
    have : (if q.isRight then 1 else 0) + (if P q then t - 1 else t) ≤ t := by
      cases q with
      | inl q => simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false]; split <;> omega
      | inr c => have := h1 (hP c); simp only [hP, Sum.isRight_inr, ite_true]; omega
    have := Rat.natCast_le_natCast.2 this
    rw [Rat.natCast_add] at this
    split <;> simp_all

/-- `E` with the permutation under `k` replaced. -/
def put (E : Cipher κ n) (k : BitVec κ) (F : Cipher 0 n) : Cipher κ n where
  enc r := if r = k then F.enc 0 else E.enc r
  dec r := if r = k then F.dec 0 else E.dec r

theorem vec_put {β : Type} (p : Prog Sig.empty β) (d : β) {k m : Nat} (hk : k < m) (G : (Nat → β) → Rat) :
    (vec p m).expect (fun T => p.expect fun b => G fun i => if i = k then b else T.getD i d) =
      (vec p m).expect fun T => G fun i => T.getD i d := by
  induction m generalizing G with
  | zero => omega
  | succ m ih =>
    simp only [vec, expect_bind, expect, Sym.getD_push]
    by_cases hm : k = m
    · subst hm
      congr 1; funext v
      rw [← expect_const p (p.expect fun a => G fun i => if i = k then a else v.getD i d)]
      congr 1; funext a; congr 1; funext b; congr 1; funext i
      split <;> rfl
    · rw [← ih (by omega) fun F => p.expect fun a => G fun i => if i = m then a else F i]
      congr 1; funext v
      rw [expect_comm]
      congr 1; funext a; congr 1; funext b; congr 1; funext i
      by_cases h1 : i = k <;> by_cases h2 : i = m <;> simp_all

theorem icm_put (k : BitVec κ) (g : Cipher κ n → Rat) : icm (fun E => icm fun F => g (put E k F)) = icm g := by
  have h := vec_put (shuffle (Sym.blocks n)) [] k.isLt fun T =>
    g { enc r x := (T r.toNat).getD x.toNat 0, dec r y := .ofNat n ((T r.toNat).idxOf y) }
  simp only [icm, idealCipher, expect_bind, expect]
  rw [← h]
  congr 1; funext T
  show (vec _ (0 + 1)).expect _ = _
  simp only [vec, expect_bind, expect]
  congr 1; funext b; congr 1
  simp only [put, Cipher.mk.injEq]
  constructor <;> funext r x <;> by_cases e : r = k
  · subst e; simp [Vector.getD]
  · rw [ite_eq_right e, ite_eq_right fun h => e (BitVec.eq_of_toNat_eq h)]
  · subst e; simp [Vector.getD]
  · rw [ite_eq_right e, ite_eq_right fun h => e (BitVec.eq_of_toNat_eq h)]

end Faest.Sep.Perm
