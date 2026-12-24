import Gyre.Unfiltered.Proof.MetDraw
open Common

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

namespace Met

def debt (m : ℝ≥0∞) (c qh M : ℕ) : ℝ≥0∞ := (M * (c + qh + 3 * M) : ℕ) * m

theorem debt_le {m : ℝ≥0∞} {c qh M c' qh' M' : ℕ} (h : M * (c + qh + 3 * M) ≤ M' * (c' + qh' + 3 * M')) :
    debt m c qh M ≤ debt m c' qh' M' := by
  unfold debt
  gcongr

theorem debt_message (m : ℝ≥0∞) {c c' : ℕ} (qh M : ℕ) (hc : c' ≤ c + 1) :
    c' * m + debt m (c + 3) qh M ≤ debt m c qh (M + 1) := by
  unfold debt
  rw [← add_mul, ← Nat.cast_add]
  gcongr
  nlinarith

theorem serve_le (he : Encodings) {A : Mat} {m : ℝ≥0∞} (hm : MassLe A m) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq)
    (s1 : Vec 5 Fq) (tr : Bytes) (p : Coin.Prog Call Call.Reply Forgery) :
    ∀ (qh M : ℕ) (s : St) (T T' : Table) (K : Finset Bytes), p.Calls isHash qh → p.Calls isMessage M →
      (∀ i, Free (s.attempts i)) → Split s.set T T' → Covers K T →
      prob (p.serve (respond tr (unset A t s1)) (bare s) >>= fun r => wins A rho t r.1 r.2) T ≤
      prob (p.serve (respond tr (drawn A t s1)) s >>= fun r => wins A rho t r.1 r.2) T' + debt m K.card qh M := by
  induction p with
  | ret f => exact fun qh M s T T' K _ _ _ h _ => le_add_right (wins_le h A rho t f)
  | coin n k ih =>
    intro qh M s T T' K hq hM hs h hK
    simp only [serve_coin, coin_bind, prob_coin]
    exact tsum_le_add _ fun i _ => ih i qh M s T T' K (hq i) (hM i) hs h hK
  | ask x k ih =>
    intro qh M s T T' K hq hM hs h hK
    have free : ∀ i c, Free c → ∀ j, Free (Function.update s.attempts i c j) := fun i c hc j => by
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact hs j
    simp only [serve_ask, bind_assoc]
    cases x with
    | hash x =>
      simp only [respond, map_def, bind_assoc, pure_bind, bare_hash]
      refine couple h hK x fun o U U' hU hc => (ih o _ _ s U U' _ (hq.2 o) (hM.2 o) hs hU hc).trans ?_
      have h1 : 1 ≤ qh := hq.1
      have h2 := card_insert_le x K
      refine add_le_add_right (debt_le ?_) _
      exact Nat.mul_le_mul_left _ (show _ + (qh - 1) + 3 * M ≤ _ by omega)
    | step i =>
      exact step_le (hs i) fun v c hc => ih v _ _ _ T T' K (hq.2 v) (hM.2 v) (free i c hc) h hK
    | message i msg =>
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, (Nat.sub_add_cancel hM.1).symm⟩
      have hb : (bare s).attempts i = s.attempts i := rfl
      simp only [respond, hb]
      split
      · rename_i r _
        simp only [bind_assoc, bare_hash]
        refine couple h hK _ fun o U U' hU hc => ?_
        refine (fin_le he hm t s1 hU hc r _ (ε := debt m (K.card + 3) qh M) fun c set V V' K' hf hV hc' hK' => ?_).trans
          (add_le_add_right (debt_message m qh M (card_insert_le _ _)) _)
        refine step_le (s := { s with set := set, attempts := Function.update s.attempts i c, msgs := msg :: s.msgs })
          (by simpa using hf) fun v c' hf' => ?_
        refine (ih v qh M _ V V' K' (hq.2 v) (hM.2 v) (fun j => ?_) hV hc').trans (add_le_add_right (debt_le ?_) _)
        · simpa using free i c' hf' j
        · have := card_insert_le (tr ++ msg) K
          exact Nat.mul_le_mul_left _ (by omega)
      · simp only [pure_bind]
        refine (ih [] qh M s T T' K (hq.2 _) (hM.2 _) hs h hK).trans (add_le_add_right (debt_le ?_) _)
        exact Nat.mul_le_mul (by omega) (by omega)

theorem free_init (A : Mat) (i : ℕ) : Free ((St.init A).attempts i) := by
  dsimp only [St.init]
  exact Free.prepare A

end Met

theorem hopMet : Encodings → HopMet := by
  intro he p A rho t s1 qH N m hp hm
  unfold play
  refine Met.couple (s := St.init A) (K := ∅) (fun _ => rfl) (fun _ h => absurd rfl h) _ fun o U U' hU hc => ?_
  refine (Met.serve_le he hm rho t s1 _ p qH N (St.init A) U U' _ hp.1 hp.2 (Met.free_init A) hU hc).trans
    (add_le_add_right ?_ _)
  have : N * ((insert (pkEncode rho t) (∅ : Finset Bytes)).card + qH + 3 * N) ≤ N * (qH + 3 * N + 4) :=
    Nat.mul_le_mul_left _ (by simp only [insert_empty_eq, card_singleton]; omega)
  unfold Met.debt
  gcongr
  exact_mod_cast this

end Gyre.Unfiltered
