import SeedEngine.Setup.Proof.Whole
import SeedEngine.Setup.Proof.Layer
import SeedEngine.Setup.Proof.HedgedTop
import SeedEngine.Proof.HonestFigures
/-! The engine on salts and coins from fresh bytes, at the sizes of the designs, and on dealt keys. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common _root_.SeedEngine.Setup.Setting
open Common.Prog (Calls)
namespace Freshly
variable {P : Setting} {W : P.Wiring} (D : Hedging W) {α : Type}

theorem front_fresh (c) (s : (wiredSimulator W).σ) (T) : front (freshOpens D) (freshSimulator D) c (s, T) =
    (fun r => (r.1.1, r.2, r.1.2)) <$> ((reorder D c).serve (keeps (Derive.law D)) T).serve (front Wire.opens (wiredSimulator W)) s := by
  rcases c with (c | z) | c
  · have e : ((reorder D (.inl (.inl c))).serve (keeps (Derive.law D)) T).serve (front Wire.opens (wiredSimulator W)) s =
        (fun r => ((r.1, T), r.2)) <$> front Wire.opens (wiredSimulator W) (.inl c) s := rfl
    rw [e, Functor.map_map]
    simp only [front, freshOpens, freshSimulator, Sum.elim_inl, via_map]
    split <;> simp only [_root_.map_bind]
  · have e : (reorder D (.inl (.inr z))).serve (keeps (Derive.law D)) T = keeps (Derive.law D) (.inr z) T :=
      serve_call (keeps (Derive.law D)) (.inr z) T
    rw [e, Net.serve_keeps, Functor.map_map]
    simp only [front, freshOpens, freshSimulator, Sum.elim_inr, via_map, Net.via_fetch]
  · rfl

theorem serve_fresh (p : Prog ((Wire W ⊕ Derive D) ⊕ P.Look) (Two (Two Wire.Ans (Derive.Ans D)) Look.Ans) α) (s T) :
    Prod.fst <$> (Prod.fst <$> (p.via (reorder D)).serve (keeps (Derive.law D)) T).serve (front Wire.opens (wiredSimulator W)) s =
      Prod.fst <$> p.serve (front (freshOpens D) (freshSimulator D)) (s, T) := by
  induction p generalizing s T with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b s T)
  | ask c k ih =>
    have e : (Prog.ask c k).serve (front (freshOpens D) (freshSimulator D)) (s, T) =
        front (freshOpens D) (freshSimulator D) c (s, T) >>= fun r => (k r.1).serve (front (freshOpens D) (freshSimulator D)) r.2 := rfl
    rw [e, front_fresh, Prog.ask_eq, via_bind, via_call, serve_seq, _root_.map_bind, serve_seq, _root_.map_bind]
    refine Eq.trans ?_ (_root_.map_bind ..).symm
    refine Eq.trans ?_ (bind_map_left ..).symm
    exact congrArg _ (funext fun r => ih ..)

theorem ideal_fresh (p : Prog ((Wire W ⊕ Derive D) ⊕ P.Look) (Two (Two Wire.Ans (Derive.Ans D)) Look.Ans) α) :
    (wiredIdeal W).law (unhedged D (p.via (reorder D))) = (idealWith (freshOpens D) (freshSimulator D)).law p := by
  rw [wiredIdeal, Net.idealWith_law, Net.idealWith_law, unhedged, aside]
  simp only [serve_fresh]
  exact (PMF.bind_map (wiredSimulator W).first (·, fun _ => none) fun s : (freshSimulator D).σ =>
    P.func.law (Prod.fst <$> p.serve (front (freshOpens D) (freshSimulator D)) s)).symm

theorem reorder_calls {p : Prog ((Wire W ⊕ Derive D) ⊕ P.Look) (Two (Two Wire.Ans (Derive.Ans D)) Look.Ans) α}
    {o : Wire W ⊕ Derive D → Bool} {o' : (Wire W ⊕ P.Look) ⊕ Derive D → Bool} {n : ℕ} (h : p.Calls (Sum.elim o fun _ => false) n)
    (a : ∀ c, o' (.inl (.inl c)) = o (.inl c)) (b : ∀ z, o' (.inr z) = o (.inr z)) (c : ∀ c, o' (.inl (.inr c)) = false) :
    (p.via (reorder D)).Calls o' n := by
  refine Nat.one_mul n ▸ Calls.via (k := 1) (fun x => ?_) h
  rcases x with (x | z) | x <;> exact calls_ask (k := id) _ (by simp [a, b, c])
end Freshly
open Freshly Gated

theorem wholeFresh (step : OnStep) (hedged : Hedged) (kem : FromKem) : WholeFresh := by
  intro E _ K P okP T X F C M k link apart δ pre W D A N m q q' hc hq hq'
  have a := fromFresh hedged kem P okP W D ((above T X F A).via (reorder D)) q q'
    (reorder_calls D (above_low T F X (Sum.elim (fun c => Wire.isHash (.inl c)) fun _ => false)
      (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> exact h)))
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (reorder_calls D (above_low T F X Sum.isRight (hq'.of_le (by rintro (((_ | _) | _) | _) h <;> exact h)))
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  have b := (abs_le.1 (step E K P T X F C M k link apart δ pre _ _ (freshOpens D) (freshSimulator D) A N m hc)).2
  rw [Env.Pr, ideal_fresh, ← Env.Pr] at a
  dsimp only
  linarith

set_option exponentiation.threshold 512 in
theorem freshAtSize (whole : WholeFresh) (size : AtSize) : FreshAtSize := by
  intro E _ K P okP T X F C M l δ s r pre hK hD hn hN W D hf hF A N m hc cap hδ hq
  have a := whole E K P okP T X F C M _ 1 1 δ pre W D A N m (2 ^ 128) (2 ^ 128) hc
    (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h))
    (hq.of_le (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))
  have b := size P W (unhedged D ((above T X F A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
  have c := SeedEngine.Proof.wholeBound E X l s (SeedEngine.Proof.rings_mono pre.profile.rowed r) N 1 le_rfl cap
  have c' : (N.calls E : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have d : (N.calls E : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
  have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 + 1 / 2 ^ 120 + 1 / 2 ^ 129 + (2 ^ 128) ^ 2 / 2 ^ 512 ≤
      1 / 2 ^ 119 := by norm_num
  dsimp only at a ⊢
  rw [price, SeedEngine.Setting.readCost, s.digest, hF, Nat.cast_one, one_mul, Nat.cast_pow 2 512, Nat.cast_pow 2 128,
    Nat.cast_ofNat] at a
  linarith

theorem fromDealer (dealer : Dealer) (step : OnStep) : FromDealer := by
  intro E _ K P T X F C M k link apart δ pre D seen F' B RB opens S A N m hc
  have a := dealer P D seen F' B RB opens S (above T X F A)
  have b := (abs_le.1 (step E K P T X F C M k link apart δ pre B RB opens S A N m hc)).2
  dsimp only
  linarith

end SeedEngine.Setup.Proof
