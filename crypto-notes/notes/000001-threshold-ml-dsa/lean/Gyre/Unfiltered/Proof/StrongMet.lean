import Gyre.Unfiltered.Proof.CarryDigits
import Gyre.Unfiltered.Proof.Met
import Gyre.Unfiltered.Proof.StrongPlan
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

namespace StrongMet
open Gyre.Unfiltered.Met

variable {α : Type}

theorem next_le {c : Circ Fq α} (hc : Free c) (H : Bytes → Coin.P Out) {f g : List Fq × Circ Fq α → Coin.P Bool} {T T' : Table}
    {ε : ℝ≥0∞} (h : ∀ r, Free r.2 → prob (f r) T ≤ prob (g r) T' + ε) :
    prob (next Coin.call c >>= f) T ≤ prob (next H c >>= g) T' + ε := by
  obtain ⟨e, hn, hl⟩ := hc.next H
  rw [e]
  exact noAsk_le hn fun r hr => h r (hl r hr)

theorem ahead_le {c : Attempt} (hc : Free c) (H : Bytes → Coin.P Out) {f g : List Fq × List Fq × List Fq → Coin.P Bool}
    {T T' : Table} {ε : ℝ≥0∞} (h : ∀ r, prob (f r) T ≤ prob (g r) T' + ε) :
    prob (ahead Coin.call c >>= f) T ≤ prob (ahead H c >>= g) T' + ε := by
  simp only [ahead, bind_assoc, pure_bind]
  exact next_le hc H fun _ h1 => next_le h1 H fun _ h2 => next_le h2 H fun _ h3 => next_le h3 H fun _ _ => h _

theorem gives_le {s : St} {T T' : Table} {K : Finset Bytes} (h : Split s.set T T') (hK : Covers K T) (A : Mat)
    (t d : Vec 6 Fq) (msg mu : Bytes) {c : Attempt} (hc : Free c) {f g : List Forgery → Coin.P Bool} {ε : ℝ≥0∞}
    (hf : ∀ l U U' (K' : Finset Bytes), Split s.set U U' → Covers K' U → K'.card ≤ K.card + 2 →
      prob (f l) U ≤ prob (g l) U' + ε) :
    prob (gives Coin.call A t d msg mu c >>= f) T ≤ prob (gives s.hash A t d msg mu c >>= g) T' + ε := by
  unfold gives
  rw [bind_assoc, bind_assoc]
  refine ahead_le hc _ fun ⟨e, psi, lam⟩ => ?_
  dsimp only
  split
  · exact hf _ T T' K h hK (Nat.le_add_right _ _)
  · simp only [bind_assoc, pure_bind]
    refine couple h hK _ fun o U U' hU hc => couple hU hc _ fun o' V V' hV hc' => hf _ V V' _ hV hc' ?_
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))

abbrev drawnFree (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Finisher :=
  drawFree A s1 (t - A.app s1) 0 (fun _ => none) fun _ => False

theorem drawnFree_eqv (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (s : St) (r : Ready Fq) (mu : Bytes) :
    Eqv (drawnFree A t s1 s r mu) (drawn A t s1 s r mu) := by
  refine Eqv.trans (Eqv.bind_right (g := pure) fun ⟨c, s'⟩ _ => ?_) (Eqv.of_eq (bind_pure _))
  simp only [and_false, if_false]
  exact Eqv.drop _ _

theorem wins_le {s : St} {T T' : Table} (h : Split s.set T T') (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq)
    (f : Forgery) (made : List Forgery) :
    prob (winsStrongly A rho t f (bare s, made)) T ≤ prob (winsStrongly A rho t f (s, made)) T' := by
  refine alike_verify s rho A t f _ _ T T' h fun b U U' _ => ?_
  simp only [pure_def, prob_ret]
  exact le_rfl

theorem debt_message (m : ℝ≥0∞) {c c' : ℕ} (qh M : ℕ) (hc : c' ≤ c + 1) :
    c' * m + debt m (c + 5) qh M ≤ debt m c qh (M + 1) := by
  unfold debt
  rw [← add_mul, ← Nat.cast_add]
  gcongr
  nlinarith

theorem serve_le {A : Mat} {m : ℝ≥0∞} (hm : MassLe A m) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq)
    (s1 : Vec 5 Fq) (tr : Bytes) (p : Coin.Prog Call Call.Reply Forgery) :
    ∀ (qh M : ℕ) (s : St) (made : List Forgery) (T T' : Table) (K : Finset Bytes), p.Calls isHash qh →
      p.Calls isMessage M → (∀ i, Free (s.attempts i)) → Split s.set T T' → Covers K T →
      prob (p.serve (respondListing A t tr (unset A t s1)) (bare s, made) >>= fun r => winsStrongly A rho t r.1 r.2) T ≤
      prob (p.serve (respondListing A t tr (drawnFree A t s1)) (s, made) >>= fun r => winsStrongly A rho t r.1 r.2) T'
        + debt m K.card qh M := by
  induction p with
  | ret f => exact fun qh M s made T T' K _ _ _ h _ => le_add_right (wins_le h A rho t f made)
  | coin n k ih =>
    intro qh M s made T T' K hq hM hs h hK
    simp only [serve_coin, coin_bind, prob_coin]
    exact tsum_le_add _ fun i _ => ih i qh M s made T T' K (hq i) (hM i) hs h hK
  | ask x k ih =>
    intro qh M s made T T' K hq hM hs h hK
    have free : ∀ i c, Free c → ∀ j, Free (Function.update s.attempts i c j) := fun i c hc j => by
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact hs j
    simp only [serve_ask, bind_assoc]
    cases x with
    | hash x =>
      simp only [respondListing, respond, map_def, bind_assoc, pure_bind, bare_hash]
      refine couple h hK x fun o U U' hU hc => (ih o _ _ s made U U' _ (hq.2 o) (hM.2 o) hs hU hc).trans ?_
      have h1 : 1 ≤ qh := hq.1
      have h2 := card_insert_le x K
      refine add_le_add_right (debt_le ?_) _
      exact Nat.mul_le_mul_left _ (show _ + (qh - 1) + 3 * M ≤ _ by omega)
    | step i =>
      simp only [respondListing, respond, map_def, bind_assoc, pure_bind]
      exact step_le (hs i) fun v c hc => ih v _ _ _ made T T' K (hq.2 v) (hM.2 v) (free i c hc) h hK
    | message i msg =>
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, (Nat.sub_add_cancel hM.1).symm⟩
      have hb : (bare s).attempts i = s.attempts i := rfl
      simp only [respondListing, hb]
      split
      · rename_i r _
        simp only [bind_assoc, pure_bind, bare_hash]
        refine couple h hK _ fun o U U' hU hc => ?_
        rw [((drawnFree_eqv A t s1 s r _).bind_left _).prob U']
        refine (fin_le encodings hm t s1 hU hc r _ (ε := debt m (K.card + 5) qh M)
          fun c set V V' K' hf hV hc' hK' => ?_).trans (add_le_add_right (debt_message m qh M (card_insert_le _ _)) _)
        refine gives_le (s := { s with set := set }) hV hc' A t _ _ _ hf fun l W W' K'' hW hc'' hK'' => ?_
        refine step_le (s := { s with set := set, attempts := Function.update s.attempts i c, msgs := msg :: s.msgs })
          (by simpa using hf) fun v c' hf' => ?_
        refine (ih v qh M ⟨Function.update (Function.update s.attempts i c) i c', msg :: s.msgs, set⟩ (l ++ made) W W' K''
          (hq.2 v) (hM.2 v) (fun j => ?_) hW hc'').trans (add_le_add_right (debt_le ?_) _)
        · simpa using free i c' hf' j
        · have := card_insert_le (tr ++ msg) K
          exact Nat.mul_le_mul_left _ (by omega)
      · simp only [pure_bind]
        refine (ih [] qh M s made T T' K (hq.2 _) (hM.2 _) hs h hK).trans (add_le_add_right (debt_le ?_) _)
        exact Nat.mul_le_mul (by omega) (by omega)

end StrongMet

theorem strongMet : StrongMet := by
  intro p A rho t s1 qH N m hp hm
  unfold playListing
  refine Met.couple (s := St.init A) (K := ∅) (fun _ => rfl) (fun _ h => absurd rfl h) _ fun o U U' hU hc => ?_
  refine (StrongMet.serve_le hm rho t s1 _ p qH N (St.init A) [] U U' _ hp.1 hp.2 (Met.free_init A) hU hc).trans
    (add_le_add_right ?_ _)
  have : N * ((insert (pkEncode rho t) (∅ : Finset Bytes)).card + qH + 3 * N) ≤ N * (qH + 3 * N + 4) :=
    Nat.mul_le_mul_left _ (by simp only [insert_empty_eq, card_singleton]; omega)
  unfold Met.debt
  gcongr
  exact_mod_cast this

end Gyre.Unfiltered
