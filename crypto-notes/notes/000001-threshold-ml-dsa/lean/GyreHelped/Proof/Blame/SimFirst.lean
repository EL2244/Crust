import GyreHelped.Proof.Blame.SimSendBat
import GyreHelped.Proof.Blame.SimInv
/-! # Public blame, simulation: round 1 is shared at its batch

An honest signer that spends an attempt sends its digits row. Its true message from `kappa1`'s draw has the law of the
reduction's message, the last one opening the digits, and the binding and the top that it records are read by no draw. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open Layer (weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

namespace First
section Under
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- Signer `j` spends an attempt under the binding `β`. -/
def spend (j : Fin N) (β : Binding) (t : Attempt N r) : Attempt N r := { t with under := update t.under j (some β) }

/-- The batch after signer `j` has spent attempt `a` under `β`. -/
def spendB (a : ℕ) (j : Fin N) (β : Binding) (B : Batch N r) : Batch N r :=
  { modA a (spend j β) B with top := update B.top j (max (B.top j) (a + 1)) }

/-- A binding is read only through the challenge of a sent nonce row. -/
theorem rowDraw_spend (B : Batch N r) {t : Attempt N r} {j : Fin N} (β : Binding) (hn : t.sent j .nonce = none)
    (Y : Vec 6 Fq) (row : Row) : rowDraw Γ B (spend j β t) Y row = rowDraw Γ B t Y row := by
  have hk : ∀ i, knownDealt Γ B (spend j β t) i row = knownDealt Γ B t i row := fun i => by
    unfold knownDealt
    by_cases hC : i ∈ Γ.C
    · rw [if_pos hC, if_pos hC]; rfl
    · rw [if_neg hC, if_neg hC, show (spend j β t).sent = t.sent from rfl]
      cases hm : t.sent i row with
      | none => rfl
      | some m =>
        have hc : rowChal row ((spend j β t).chalOf Γ i) = rowChal row (t.chalOf Γ i) := by
          by_cases e : row = .nonce
          · subst e
            have hij : i ≠ j := fun h => by rw [h, hn] at hm; cases hm
            simp only [Attempt.chalOf, spend, update_of_ne hij]
          · simp only [rowChal, if_neg e]
        simp only [dealtOf, hc]
  simp only [rowDraw, hk]
  rfl

theorem mapM_zipIdx_modify_at {α : Type} (F : α × ℕ → PMF α) (g : α → α) (l : List α) (a n : ℕ) {t : α}
    (ha : l[a]? = some t) (hF : F (g t, n + a) = (F (t, n + a)).map g) :
    ((l.modify a g).zipIdx n).mapM F = ((l.zipIdx n).mapM F).map fun l' => l'.modify a g := by
  induction l generalizing a n with
  | nil => simp at ha
  | cons x l ih =>
    cases a with
    | zero =>
      obtain rfl : x = t := by simpa using ha
      rw [Nat.add_zero] at hF
      simp only [List.modify_zero_cons, List.zipIdx_cons, Layer.mapM_cons', hF, PMF.bind_map, PMF.map_bind,
        PMF.map_comp]
      rfl
    | succ a =>
      have e := ih a (n + 1) (by simpa using ha) (by rwa [show n + 1 + a = n + (a + 1) by omega])
      simp only [List.modify_succ_cons, List.zipIdx_cons, Layer.mapM_cons', e, PMF.map_bind, PMF.map_comp]
      rfl

/-- **Spending an attempt commutes with `kBat`** while the signer has not sent its nonce row. -/
theorem kBat_spendB {B : Batch N r} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t) {j : Fin N} (β : Binding)
    (hn : t.sent j .nonce = none) (Xb : ℕ → Row → Vec 6 Fq) :
    kBat Γ sh (spendB a j β B) Xb = (kBat Γ sh B Xb).map (spendB a j β) := by
  have e1 : kBat Γ sh (modA a (spend j β) B) Xb = (kBat Γ sh B Xb).map (modA a (spend j β)) := by
    unfold kBat
    rw [ktDraw_congr Γ sh (B := B) (B' := modA a (spend j β) B) rfl rfl rfl rfl, PMF.map_bind]
    refine congrArg _ (funext fun kt => ?_)
    rw [PMF.map_comp]
    have e : (fun p : Attempt N r × ℕ => kAtt Γ (withKt Γ sh (modA a (spend j β) B) kt) p.1 (Xb p.2)) =
        fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2) :=
      funext fun p => kAtt_congr Γ (B := withKt Γ sh B kt) (B' := withKt Γ sh (modA a (spend j β) B) kt) rfl rfl rfl rfl _ _
    rw [e, show (withKt Γ sh (modA a (spend j β) B) kt).attempts = (withKt Γ sh B kt).attempts.modify a (spend j β) from rfl,
      mapM_zipIdx_modify_at (fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2)) (spend j β) (withKt Γ sh B kt).attempts a 0
        (t := t) ha (kAtt_map Γ (spend j β) (withKt Γ sh B kt) t (Xb (0 + a)) (rowDraw_spend Γ _ β hn) fun _ => rfl),
      PMF.map_comp]
    rfl
  have e2 := kBat_field Γ sh (fun B' => { B' with top := update B'.top j (max (B'.top j) (a + 1)) })
    (modA a (spend j β) B) Xb rfl rfl rfl rfl rfl fun _ _ => rfl
  refine e2.trans ?_
  rw [e1, PMF.map_comp]
  rfl

theorem spendB_send {B : Batch N r} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t) (j : Fin N) (β : Binding)
    (m : Msg N r) : spendB a j β (modA a (·.send j .digits m) B) =
      { B.put a { t.send j .digits m with under := update t.under j (some β) } with
        top := update B.top j (max (B.top j) (a + 1)) } := by
  have hl := (List.getElem?_eq_some_iff.1 ha).1
  have h1 : (B.put a (t.send j .digits m)).attempts[a]? = some (t.send j .digits m) := List.getElem?_set_self hl
  unfold spendB
  rw [← put_eq_modA ha, ← put_eq_modA h1]
  simp only [Batch.put, List.set_set]
  rfl
end Under

section Step
variable {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (Γ : Setting N)
  (E : Engine Q R N r σ)

/-- Round 1, where it runs: the engine's message, recorded with the binding. -/
theorem parties_first {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hb : st[b]? = some B)
    (ha : B.attempts[a]? = some t) {j : Fin N} {β : Binding} (hβ : (B.bindings j).head? = some β)
    (hc : j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ t.under j = none ∧ β.first ≤ a ∧ B.Bound Γ β ∧
      (B.honest → t.started = some β)) (e : σ) :
    parties up Γ E (.inr (.first b a j)) (st, e) =
      (fun p => (Step.sends [p.1], st.set b (spendB a j β (modA a (·.send j .digits p.1) B)), p.2)) <$>
        E.send (b, a) B t j .digits β.msg 0 e := by
  simp only [parties, find_at hb, ha, Option.map_some, hβ, spendB_send ha]
  rw [if_pos hc]
  rfl
end Step
end First

section Round
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- **Round 1 is shared at its batch.** -/
theorem batchOK1_first (hN : N < q) (z : State N r × (Hidden × Opened)) (hz : InvH Γ sh s₁ z) (b a : ℕ) (j : Fin N)
    (B : Batch N r) (hb : z.1[b]? = some B) : BatchOK1 H expandA Γ sh s₁ (.inr (.first b a j)) z b B := by
  cases ha : B.attempts[a]? with
  | none =>
    refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, find_at hst, h.get_none ha, Option.map_none]
  | some t =>
  cases hβ : (B.bindings j).head? with
  | none =>
    refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    obtain ⟨t', ha', -⟩ := h.get ha
    simp only [parties, find_at hst, ha', Option.map_some, h.2.2.2.2.2.1, hβ]
  | some β =>
  have hiff : ∀ B' t', SameB Γ.C B B' → SameA Γ.C t t' → ((j ∈ B'.S \ Γ.C ∧ B'.cert (some j) = none ∧
      t'.under j = none ∧ β.first ≤ a ∧ B'.Bound Γ β ∧ (B'.honest → t'.started = some β)) ↔
      (j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ t.under j = none ∧ β.first ≤ a ∧ B.Bound Γ β ∧
        (B.honest → t.started = some β))) := fun B' t' h h' => by
    unfold Batch.Bound
    rw [h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1]
  by_cases hc : j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ t.under j = none ∧ β.first ≤ a ∧ B.Bound Γ β ∧
      (B.honest → t.started = some β)
  swap
  · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    obtain ⟨t', ha', h'⟩ := h.get ha
    simp only [parties, find_at hst, ha', Option.map_some, h.2.2.2.2.2.1, hβ]
    rw [if_neg fun g => hc ((hiff B' t' h h').1 g)]
  have hA := (hz.1 b B hb).att a t ha
  have hs : ∀ row, t.sent j row = none := fun row => by
    by_contra h
    have := hA.sent_under (Option.isSome_iff_ne_none.2 h)
    rw [hc.2.2.1] at this; cases this
  have hbl : b < z.1.length := (List.getElem?_eq_some_iff.1 hb).1
  obtain ⟨e', he'⟩ : ∃ e' : Hidden × Opened, e' = (z.2.1, if IsLast Γ B t j .digits then
      openRow Γ s₁ (b, a) t.d 0 (z.2.1 (b, a)) z.2.2 .digits else z.2.2) := ⟨_, rfl⟩
  -- the true run, on each batch that `kBat` draws
  have eO : ∀ B' ∈ (kBat Γ sh B (rowsOfB z b)).support,
      (hostO H expandA Γ sh s₁ (.inr (.first b a j)) (z.1.set b B', z.2)).map
        (fun q => (q.1, (q.2.1[b]?.getD B', q.2.2))) =
      PMF.pure (Step.sends [message B' (B'.attempts[a]?.getD t) j .digits 0], First.spendB a j β
        (modA a (·.send j .digits (message B' (B'.attempts[a]?.getD t) j .digits 0)) B'), e') := fun B' hB' => by
    have h := kBat_same Γ sh B' hB'
    obtain ⟨t', ha', h'⟩ := h.get ha
    have e := First.parties_first (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y) Γ
      (oEngine Γ Γ.a.2 sh s₁) (List.getElem?_set_self hbl : (z.1.set b B')[b]? = some B') ha'
      (by rw [h.2.2.2.2.2.1]; exact hβ) ((hiff B' t' h h').2 hc) z.2
    have hl : IsLast Γ B' t' j .digits ↔ IsLast Γ B t j .digits := by
      unfold IsLast; rw [h.1, h'.2.2.2.2.2.1]
    have e2 : hostO H expandA Γ sh s₁ (.inr (.first b a j)) (z.1.set b B', z.2) =
        PMF.pure (Step.sends [message B' t' j .digits 0], (z.1.set b B').set b (First.spendB a j β
          (modA a (·.send j .digits (message B' t' j .digits 0)) B')), e') := by
      refine (congrArg LowerBounds.Exact.law e).trans ((LowerBounds.Exact.law_pure _).trans ?_)
      rw [he', ← h'.1]
      by_cases hl' : IsLast Γ B t j .digits
      · simp only [if_pos hl', if_pos (hl.2 hl')]
      · simp only [if_neg hl', if_neg fun g => hl' (hl.1 g)]
    rw [e2, PMF.pure_map, ha']
    simp only [Option.getD_some, List.set_set, List.getElem?_set_self hbl]
  -- the reduction's run
  have eH : hostH H expandA Γ sh s₁ (.inr (.first b a j)) z =
      (hLaw Γ B t j .digits 0 (z.2.1 (b, a) .digits)).map fun m =>
        (Step.sends [m], z.1.set b (First.spendB a j β (modA a (·.send j .digits m) B)), e') := by
    have e := First.parties_first (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y) Γ
      (hEngine Γ Γ.a.2 sh s₁) hb ha hβ hc z.2
    refine (congrArg LowerBounds.Exact.law e).trans ((LowerBounds.Exact.law_map _ _).trans ?_)
    refine (congrArg (PMF.map _) (law_hEngine_send Γ sh Γ.a.2 s₁ (b, a) B t j .digits β.msg 0 z.2)).trans ?_
    rw [PMF.map_comp, he']
    simp only [openRow, update_self, Option.getD_some]
    rfl
  unfold BatchOK1
  rw [bind_congr_supp _ eO, eH]
  refine ext_mean fun F => ?_
  have hX : ∀ st : State N r, rowsOfB (st, e') b = rowsOfB z b := fun st => by rw [he']; rfl
  simp only [mean_bind, mean_map, mean_pure, List.getElem?_set_self hbl, Option.getD_some, hX]
  have hz0 : ∀ c : Fin 256 → ℤ, rowChal .digits c = 0 := fun c => if_neg (by decide)
  refine (kBat_send_hLaw Γ sh hN ha hc.1 (hs .digits) (c := 0) (Xo := z.2.1 (b, a) .digits) (by rw [hz0, hz0])
    (fun _ => ⟨fun i _ => by rw [hz0, hz0], ?_⟩) fun m B'' => F (Step.sends [m], First.spendB a j β B'', e')).trans ?_
  · rw [hz0, show scale (0 : Fin 256 → ℤ) (∑ i ∈ B.S, weight B.S i • (B.pub.delta i + rhoOf Γ sh B i)) = 0 from
      map_zero (scaleHom _), smul_zero, toRow_zero, add_zero]
    rfl
  · refine mean_congr _ fun m _ => ?_
    have ha₁ : (modA a (·.send j .digits m) B).attempts[a]? = some (t.send j .digits m) := by
      rw [← put_eq_modA ha]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
    rw [First.kBat_spendB Γ sh ha₁ β (by rw [send_sent_other t m (Or.inr (by decide))]; exact hs .nonce), mean_map]
end Round

end GyreHelped.Blame
