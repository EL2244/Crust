import Gyre.Unfiltered.Proof.EndLast
import Gyre.Unfiltered.Proof.EndTries
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Ending
open Classical Finset
open scoped ENNReal

theorem prob_coin_le {n : ℕ} {f g : Fin (n + 1) → Coin.P Bool} {T : Table} {ε : ℝ≥0∞}
    (h : ∀ i, prob (f i) T ≤ prob (g i) T + ε) : prob (.coin n f) T ≤ prob (.coin n g) T + ε := by
  simp only [prob, Coin.law, PMF.bind_apply] at *
  calc _ ≤ ∑' i, (PMF.uniformOfFintype (Fin (n + 1)) i * Coin.law (g i) T true + PMF.uniformOfFintype (Fin (n + 1)) i * ε) :=
        ENNReal.tsum_le_tsum fun i => by rw [← mul_add]; exact mul_le_mul_right (h i) _
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

def cost (D d : ℕ) : ℝ≥0∞ := (d * D : ℕ) * 2⁻¹ ^ 512
theorem cost_mono {D d d' : ℕ} (h : d ≤ d') : cost D d ≤ cost D d' :=
  mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_right D h)) _
theorem cost_succ {D d l : ℕ} (h : l ≤ D) : cost D d + l * 2⁻¹ ^ 512 ≤ cost D (d + 1) := by
  rw [cost, cost, ← add_mul, ← Nat.cast_add]
  exact mul_le_mul_left (Nat.cast_le.2 (by rw [add_mul, one_mul]; omega)) _

structure Inv (tr : Bytes) (s : St) (T : Table) (L : Log) : Prop where
  apart : Apart L
  table : Held T L
  set : Held s.set L
  points : Points tr s.set s.msgs L
  tries : ∀ j, NoHash (s.attempts j)

theorem message_le (henc : Encodings) {A : Mat} {t : Vec 6 Fq} {tr : Bytes} {s : St} {T : Table} {L : Log}
    (hI : Inv tr s T L) (i : ℕ) (m : Bytes) {f g : List Fq × St → Coin.P Bool} {D d : ℕ} (hD : L.length + 3 ≤ D)
    (h : ∀ r T' L', Inv tr r.2 T' L' → L'.length ≤ L.length + 3 → prob (f r) T' ≤ prob (g r) T' + cost D d) :
    prob (respond tr (draw A 0 0 t (fun _ => none) fun _ => True) (.message i m) s >>= f) T ≤
    prob (respond tr (draw A 0 0 t (fun _ => none) fun _ => True) (.message i m) s >>= g) T + cost D (d + 3) := by
  simp only [respond]
  split
  swap
  · exact (h _ T L hI (by omega)).trans (add_le_add le_rfl (cost_mono (by omega)))
  rename_i r _
  simp only [bind_assoc]
  refine (hash_le (ε := cost D (d + 2)) hI.apart hI.table hI.set _ fun o1 T1 hA1 hT1 => ?_).trans
    (add_le_add le_rfl (cost_succ (by omega)))
  obtain ⟨rest, e, hrest⟩ := draw_shape A 0 0 t (fun _ => none) (fun _ => True) s r (take 64 o1)
  rw [e]
  simp only [bind_assoc]
  rw [prob_unif_bind, prob_unif_bind]
  refine (mean_fresh (ε := cost D (d + 1)) ((tr ++ m, o1) :: L) (fun _ => prob_le_one _ _) fun out hout => ?_).trans
    (add_le_add le_rfl (cost_succ (by simp; omega)))
  refine (hash_le (ε := cost D d) hA1 hT1 (hI.set.cons _) _ fun o T2 hA2 hT2 => ?_).trans
    (add_le_add le_rfl (cost_succ (by simp; omega)))
  refine noAsk_le (hrest out o).1 fun ⟨c, s'⟩ he => ?_
  obtain ⟨hc, htries, hmsgs, w1, hset⟩ := (hrest out o).2 _ he
  simp only at hc htries hmsgs hset
  have hN : ∀ j, NoHash (Function.update s'.attempts i c j) := noHash_update (htries ▸ hI.tries) i hc
  refine noAsk_le (noAsk_step hN i) fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := leaf_step hN i hr
  simp only at h1 h2
  have hlen : (take 64 o1).length = 64 := length_take (by norm_num) _
  refine h r T2 ((take 64 o1 ++ w1Encode w1, out) :: (take 48 out, o) :: (tr ++ m, o1) :: L)
    ⟨hA2.cons fun b hb lb => ?_, hT2.cons _, ?_, ?_, h3⟩ (by simp)
  · rcases List.mem_cons.1 hb with rfl | hb
    · rw [length_take (by norm_num)] at lb; omega
    · exact hout b hb
  · rw [h2, hset]; exact ((hI.set.cons _).cons _).update _ _
  · rw [h1, h2, hset, hmsgs]
    intro x o' hx
    rcases eq_or_ne x (take 64 o1 ++ w1Encode w1) with rfl | hne
    · exact ⟨by rw [List.length_append, hlen, henc.1], m, List.mem_cons_self, o1, by simp, List.take_left' hlen⟩
    · rw [Function.update_of_ne hne] at hx
      obtain ⟨a, m', hm', o'', b, c⟩ := hI.points x o' hx
      exact ⟨a, m', List.mem_cons_of_mem _ hm', o'', by simp [b], c⟩

theorem serve_le (hsol : Solves) (henc : Encodings) {A : Mat} {rho : Fin 32 → Fin 256} {t : Vec 6 Fq} {tr : Bytes}
    (htr : tr.length = 64) {D : ℕ} (p : Coin.Prog Call Call.Reply Forgery) : ∀ (a b : ℕ) (s : St) (T : Table) (L : Log),
    Inv tr s T L → p.Calls isHash a → p.Calls isMessage b → L.length + (a + 3 * b + 2) ≤ D →
    prob (p.serve (respond tr (draw A 0 0 t (fun _ => none) fun _ => True)) s >>= fun r => wins A rho t r.1 r.2) T ≤
    prob (p.serve (respond tr (draw A 0 0 t (fun _ => none) fun _ => True)) s >>= fun r =>
      answer A rho t r.1 r.2 >>= check A t) T + cost D (a + 3 * b + 2) := by
  induction p with
  | ret f =>
    intro a b s T L hI _ _ hD
    rw [serve_ret, ret_bind, ret_bind]
    refine (last_le hsol htr hI.apart hI.table hI.set hI.points).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ (cost_mono (d := 0 + 1 + 1) (by omega))
    refine le_trans (add_le_add ?_ le_rfl) (cost_succ (by omega))
    exact le_trans (add_le_add zero_le le_rfl) (cost_succ (by omega))
  | coin n k ih =>
    intro a b s T L hI ha hb hD
    rw [serve_coin, coin_bind, coin_bind]
    exact prob_coin_le fun i => ih i a b s T L hI (ha i) (hb i) hD
  | ask x k ih =>
    intro a b s T L hI ha hb hD
    rw [serve_ask, bind_assoc, bind_assoc]
    cases x with
    | hash y =>
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have : 1 ≤ a := ha.1; omega⟩
      simp only [respond, map_def, bind_assoc, pure_bind]
      refine (hash_le (ε := cost D (a + 3 * b + 2)) hI.apart hI.table hI.set y fun o T' hA hT => ?_).trans
        (add_le_add le_rfl ((cost_succ (by omega)).trans (cost_mono (by omega))))
      exact ih o a b s T' _ ⟨hA, hT, hI.set.cons _, hI.points.cons _, hI.tries⟩ (ha.2 o) (hb.2 o) (by simp; omega)
    | step i =>
      refine noAsk_le (noAsk_step hI.tries i) fun r hr => ?_
      obtain ⟨h1, h2, h3⟩ := leaf_step hI.tries i hr
      exact ih r.1 a b r.2 T L ⟨hI.apart, hI.table, h2 ▸ hI.set, h1 ▸ h2 ▸ hI.points, h3⟩ (ha.2 _) (hb.2 _) hD
    | message i m =>
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have : 1 ≤ b := hb.1; omega⟩
      refine (message_le (d := a + 3 * b + 2) henc hI i m (by omega) fun r T' L' hI' hL => ?_).trans
        (add_le_add le_rfl (cost_mono (by omega)))
      exact ih r.1 a b r.2 T' L' hI' (ha.2 _) (hb.2 _) (by omega)

theorem play_le (hsol : Solves) (henc : Encodings) {A : Mat} {rho : Fin 32 → Fin 256} {t : Vec 6 Fq} {qH N : ℕ}
    {p : Coin.Prog Call Call.Reply Forgery} (hp : Caps p qH N) :
    prob (play p A rho t (draw A 0 0 t (fun _ => none) fun _ => True) (wins A rho t)) (fun _ => none) ≤
    prob (play p A rho t (draw A 0 0 t (fun _ => none) fun _ => True) (answer A rho t) >>= check A t) (fun _ => none) +
      cost (qH + 3 * N + 4) (qH + 3 * N + 4) := by
  simp only [play, bind_assoc]
  have hS : ∀ L, Held (St.init A).set L := fun L x o hx => by cases hx
  have := hash_le (s := St.init A) (T := fun _ => none) (L := []) (fun a ha => by cases ha) (hS _) (hS _)
    (pkEncode rho t) fun o T hA hT => serve_le hsol henc (A := A) (rho := rho) (t := t) (D := qH + 3 * N + 4)
      (length_take (by norm_num) o) p qH N (St.init A) T _
      ⟨hA, hT, hS _, fun x o hx => (by cases hx), fun _ => by
        simp only [St.init]; exact NoHash.prepare A⟩ hp.1 hp.2 (by simp; omega)
  rw [hash_none rfl] at this
  exact this.trans (add_le_add le_rfl ((cost_succ (by simp)).trans (cost_mono (by omega))))

attribute [local irreducible] setup in
theorem games_le (hsol : Solves) (henc : Encodings) {𝒜 : Attacker} {qH N : ℕ}
    (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) (A : Mat) (t : Vec 6 Fq) :
    prob (toKey 𝒜 A t) (fun _ => none) ≤ prob (toSis 𝒜 A t >>= check A t) (fun _ => none) +
      cost (qH + 3 * N + 4) (qH + 3 * N + 4) := by
  rw [toKey, toSis, game_eq, game_eq, bind_assoc]
  refine noAsk_le (NoAsk.unif _) fun rho _ => ?_
  rw [bind_assoc]
  refine noAsk_le (NoAsk.setup A) fun ⟨v, key⟩ _ => ?_
  cases key with
  | none => simp only [Option.elim]; rw [pure_def, prob_false]; exact zero_le
  | some key => exact play_le hsol henc (hc rho A t v)

attribute [local irreducible] Coin.unif in
theorem stmsis_eq (B : Mat → Vec 6 Fq → Coin.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) :
    stmsis B = Coin.Pr (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= fun t => B A t >>= check A t) := rfl

end Gyre.Unfiltered.Ending

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Ending
open scoped ENNReal

theorem hopEnd : Solves → Encodings → HopEnd := by
  intro hsol henc 𝒜 qH N hc
  have h : prob (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= fun t => toKey 𝒜 A t) (fun _ => none) ≤
      prob (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= fun t => toSis 𝒜 A t >>= check A t) (fun _ => none) +
        cost (qH + 3 * N + 4) (qH + 3 * N + 4) :=
    noAsk_le (NoAsk.unif _) fun A _ => noAsk_le (NoAsk.unif _) fun t _ => games_le hsol henc hc A t
  have hcost : cost (qH + 3 * N + 4) (qH + 3 * N + 4) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by simp))
  have hfin := fun (p : Coin.P Bool) => ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one p fun _ => none)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _, hcost⟩) h
  rw [ENNReal.toReal_add (hfin _) hcost] at h'
  have e : (cost (qH + 3 * N + 4) (qH + 3 * N + 4)).toReal = (qH + 3 * N + 4) ^ 2 / 2 ^ 512 := by
    rw [cost, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv, sq]
    push_cast; rfl
  rw [e] at h'
  rw [stmsis_eq, Pr_eq, Pr_eq]
  exact h'

end Gyre.Unfiltered
