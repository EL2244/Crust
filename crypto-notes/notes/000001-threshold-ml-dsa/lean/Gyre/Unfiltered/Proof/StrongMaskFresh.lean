import Gyre.Unfiltered.Proof.Met
import Gyre.Unfiltered.Proof.StrongMaskSame
import Gyre.Unfiltered.Proof.StrongMaskServe
import Gyre.Unfiltered.Proof.StrongMaskTry
open Gyre.Unfiltered.Mask Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongMask
open Classical Finset Gyre.Unfiltered.Mask Gyre.Unfiltered.Met
open scoped ENNReal

attribute [local irreducible] Coin.unif box

def FinLe (B : ℕ) (δ : ℕ → ℝ≥0∞) (fin fin' : Finisher) : Prop :=
  ∀ (s : St) (set set' T T' : Table) (r : Ready Fq) (mu : Bytes) (c : ℕ) (f g : Attempt × St → Coin.P Bool) (ε : ℝ≥0∞),
    c ≤ B → InStep c set T set' T' →
    (∀ a set₁ set₁' U U', Free a → InStep (c + 1) set₁ U set₁' U' →
      prob (f (a, put s set₁)) U ≤ prob (g (a, put s set₁')) U' + ε) →
    prob (fin (put s set) r mu >>= f) T ≤ prob (fin' (put s set') r mu >>= g) T' + (δ s.msgs.length + ε)

theorem InStep.mark {c : ℕ} {set set' T T' : Table} (h : InStep c set T set' T') (x : Bytes) (out : Out)
    (free : Prop) : InStep (c + 1) (StrongMask.mark set x out free) T (StrongMask.mark set' x out free) T' := by
  unfold StrongMask.mark
  split
  · exact h.mono (Nat.le_succ _)
  · exact h.change x (by simp) (fun y hy => ⟨Function.update_of_ne hy .., rfl, Function.update_of_ne hy .., rfl⟩)
      fun _ => le_rfl

theorem finLe_drawFree (B : ℕ) (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq))
    (swap : ℕ → Prop) : FinLe B (fun _ => 0) (drawFree A s1 s2 t b swap) (drawFree A s1 s2 t b swap) := by
  intro s set set' T T' r mu c f g ε _ h hf
  simp only [drawFree_eq, draw_tail, bind_assoc, zero_add]
  refine noAsk_le (.unif _) fun out _ => Alike.hash (n := 0) s _ (fun h => absurd h (take_short out)) _ _ T T' c ε h
    fun o U U' _ hU => noAsk_le (.box _ _ _) fun lam _ => noAsk_le (.box _ _ _) fun lam' _ =>
      noAsk_le (.unif _) fun xi _ => noAsk_le (.unif _) fun u _ => ?_
  rw [← bind_assoc, ← bind_assoc, tail_unset, tail_unset, bind_assoc, bind_assoc]
  exact noAsk_le (noAsk_pick _ _ _) fun v _ => hf _ _ _ U U' (.shown _ _ _ _) (hU.mark _ _ _)

theorem mass_unif {ι κ : Type} [Fintype ι] [Nonempty ι] {x : ι → κ} (hx : Function.Injective x) (y : κ) :
    ∑' a, PMF.uniformOfFintype ι a * (if x a = y then 1 else 0) ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  by_cases hy : ∃ a, x a = y
  · obtain ⟨a, rfl⟩ := hy
    rw [tsum_eq_single a fun b hb => by rw [if_neg fun e => hb (hx e), mul_zero], if_pos rfl, mul_one,
      PMF.uniformOfFintype_apply]
  · have : ∀ a, ¬ x a = y := fun a e => hy ⟨a, e⟩
    simp only [this, if_false, mul_zero, tsum_zero, zero_le]

theorem card_w1 : (Fintype.card (Vec 6 (ZMod 16)) : ℝ≥0∞) = 2 ^ 6144 := by
  have h (e : ℕ) : ((16 ^ e : ℕ) : ℝ≥0∞) = 2 ^ (4 * e) := by
    rw [pow_mul, Nat.cast_pow]
    norm_num
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, h]

theorem finLe_flat (he : Encodings) (B : ℕ) : FinLe B (fun _ => B * (2 ^ 6144)⁻¹) (flat False) (flat True) := by
  intro s set set' T T' r mu c f g ε hc h hf
  obtain ⟨K, hK, cover⟩ := h.2
  unfold flat
  rw [bind_assoc, bind_assoc, prob_unif_bind, prob_unif_bind]
  refine tsum_le_apart _ (fun w => mu ++ w1Encode w ∈ K) ?_ (fun _ => prob_le_one _ _) fun w hw => ?_
  · have all := mass_mem _ _ (mass_unif (x := fun w => mu ++ w1Encode w)
      fun w w' e => he.2.1 (List.append_cancel_left e)) K
    rw [card_w1] at all
    exact (le_of_eq (tsum_congr fun _ => by congr)).trans
      (all.trans (mul_le_mul_left (Nat.cast_le.2 (hK.trans hc)) _))
  · have hl : 48 < (mu ++ w1Encode w).length := by rw [List.length_append, he.1]; omega
    generalize hx : mu ++ w1Encode w = x at hw hl
    have new := (h.1 x).symm.trans (by_contra fun e => hw (cover x hl e))
    rw [Option.or_eq_none_iff] at new
    simp only [bind_assoc, pure_bind]
    refine noAsk_le (.unif _) fun p _ => noAsk_le (.box _ _ _) fun lam _ => ?_
    by_cases ok : accepts r.d p.1 p.2
    · simp only [ok, not_true, false_and]
      exact noAsk_le (.unif _) fun out _ => hf _ _ _ T T' (.shown _ _ _ _) (h.mark _ _ _)
    · simp only [ok, mark, not_false_iff, and_false, and_true, if_false, if_true]
      rw [(Eqv.drop _ _).prob, prob_unif_bind, prob, Base.law_early _ new.2, PMF.bind_apply]
      refine tsum_le_add _ fun out _ => hf _ _ _ T _ (.shown _ _ _ _) (h.change x ?_ (fun y hy => ?_) fun _ => le_rfl)
      · simp [put, new.1]
      · exact ⟨Function.update_of_ne hy .., rfl, rfl, Function.update_of_ne hy ..⟩

theorem FinLe.switch {B τ : ℕ} {m : ℝ≥0∞} {fin G G' : Finisher} (h : FinLe B (fun _ => 0) fin fin)
    (hG : FinLe B (fun _ => m) G G') :
    FinLe B (fun j => if j = τ then m else 0) (Mask.switch τ fin G) (Mask.switch τ fin G') := by
  intro s set set' T T' r mu c f g ε hc hs hf
  unfold Mask.switch
  rw [show (put s set).msgs = s.msgs from rfl, show (put s set').msgs = s.msgs from rfl]
  dsimp only
  split
  · exact hG s set set' T T' r mu c f g ε hc hs hf
  · exact h s set set' T T' r mu c f g ε hc hs hf

theorem serve_le {B : ℕ} {δ debt : ℕ → ℝ≥0∞} (hd : ∀ j, δ j + debt (j + 1) ≤ debt j) {fin fin' : Finisher}
    (hf : FinLe B δ fin fin') (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (tr : Bytes)
    (p : Coin.Prog Call Call.Reply Forgery) : ∀ (qh M c : ℕ) (s : St) (made : List Forgery) (set set' T T' : Table),
      p.Calls isHash qh → p.Calls isMessage M → c + qh + 3 * M ≤ B → (∀ i, Free (s.attempts i)) →
      InStep c set T set' T' →
      prob (p.serve (respondListing A t tr fin) (put s set, made) >>= fun r => winsStrongly A rho t r.1 r.2) T ≤
      prob (p.serve (respondListing A t tr fin') (put s set', made) >>= fun r => winsStrongly A rho t r.1 r.2) T'
        + debt s.msgs.length := by
  induction p with
  | ret f => exact fun qh M c s made set set' T T' _ _ _ _ h => wins_le h s made A rho t f _
  | coin n k ih =>
    intro qh M c s made set set' T T' hq hM hB hs h
    simp only [serve_coin, coin_bind, prob_coin]
    exact tsum_le_add _ fun i _ => ih i qh M c s made set set' T T' (hq i) (hM i) hB hs h
  | ask x k ih =>
    intro qh M c s made set set' T T' hq hM hB hs h
    have free : ∀ i a, Free a → ∀ j, Free (Function.update s.attempts i a j) := fun i a ha j => by
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact hs j
    simp only [serve_ask, bind_assoc]
    cases x with
    | hash x =>
      simp only [respondListing, respond, map_def, bind_assoc, pure_bind]
      have h1 : 1 ≤ qh := hq.1
      exact Alike.hash (n := 1) s x (fun _ => le_rfl) _ _ T T' c _ h fun o U U' _ hU =>
        ih o _ _ _ s made set set' U U' (hq.2 o) (hM.2 o) (show _ + (qh - 1) + 3 * M ≤ _ by omega) hs hU
    | step i =>
      simp only [respondListing, respond, map_def, bind_assoc, pure_bind]
      exact step_le (hs i) fun v a ha => ih v _ _ c _ made set set' T T' (hq.2 v) (hM.2 v) hB (free i a ha) h
    | message i msg =>
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, (Nat.sub_add_cancel hM.1).symm⟩
      by_cases hi : ∃ r, s.attempts i = .ret (some r)
      · obtain ⟨r, hi⟩ := hi
        rw [listing_ready (s := put s set) msg hi, listing_ready (s := put s set') msg hi]
        simp only [bind_assoc]
        refine Alike.hash (n := 1) s _ (fun _ => le_rfl) _ _ T T' c _ h fun o U U' _ hU => ?_
        refine (hf s set set' U U' r _ _ _ _ (debt (s.msgs.length + 1)) (by omega) hU
          fun a set₁ set₁' V V' ha hV => ?_).trans (add_le_add_right (hd _) _)
        simp only [listed, bind_assoc, pure_bind]
        refine alike_gives s A t r.d msg _ ha _ _ V V' _ _ hV fun l W W' _ hW => ?_
        refine step_le (s := { s with attempts := Function.update s.attempts i a, msgs := msg :: s.msgs })
          (by simpa using ha) fun v a' ha' => ?_
        refine ih v qh M _ _ _ set₁ set₁' W W' (hq.2 v) (hM.2 v) (by omega) (fun j => ?_) hW
        simpa using free i a' ha' j
      · rw [listing_idle (s := put s set) msg (not_exists.1 hi), listing_idle (s := put s set') msg (not_exists.1 hi)]
        exact ih [] qh M c s made set set' T T' (hq.2 _) (hM.2 _) (by omega) hs h

theorem play_le {qH N τ : ℕ} {m : ℝ≥0∞} {fin fin' : Finisher}
    (hf : FinLe (qH + 3 * N + 4) (fun j => if j = τ then m else 0) fin fin') (A : Mat) (rho : Fin 32 → Fin 256)
    (t : Vec 6 Fq) {p : Coin.Prog Call Call.Reply Forgery} (hp : Caps p qH N) :
    prob (playListing p A rho t fin (winsStrongly A rho t)) (fun _ => none) ≤
      prob (playListing p A rho t fin' (winsStrongly A rho t)) (fun _ => none) + m := by
  have start : InStep 0 (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) :=
    ⟨fun _ => rfl, ∅, le_rfl, fun _ _ h => absurd rfl h⟩
  refine Alike.hash (n := 1) (St.init A) (pkEncode rho t) (fun _ => le_rfl) _ _ _ _ 0 m start fun o U U' _ hU => ?_
  refine serve_le (debt := fun j => if j ≤ τ then m else 0) (fun j => ?_) hf A rho t _ p qH N _ (St.init A) [] _ _ U U'
    hp.1 hp.2 (by omega) (free_init A) hU
  by_cases h : j = τ
  · simp [h]
  · rw [if_neg h, zero_add]
    exact le_of_eq (if_congr (by omega) rfl rfl)

end Gyre.Unfiltered.StrongMask
