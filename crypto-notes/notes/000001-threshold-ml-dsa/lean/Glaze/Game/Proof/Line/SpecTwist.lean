import Glaze.Game.Proof.Line.SpecVector
/-! # Code for a plain twist -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.SpecCode
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Leak (near_sized held_lt below)
open Cost.Short (ev_both)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x y : ℤ}
variable {Q : Type} {R : Q → Type} {J : Port Q R}

theorem words_made : Cost.Made 500 fun g => ∀ v, Plays v (retry 8 (Common.unif Spec.Words) (fun x => pure (decide (2 ^ 28 ≤ x.1.val))) 0)
    (both (sized 66) (sized 66)) g 10000 :=
  ⟨_, fun v Q R J => (ex_retry (J := J) (m := 700) (m' := 300)
    ((inferInstance : Ex lib 0 J v (sample (Common.unif Spec.Words)) (both (sized _) (sized _)) _ _).mono
      (fun _ _ q => ⟨sized_le (by decide +kernel) q.1, sized_le (by decide +kernel) q.2⟩) (by decide +kernel))
    (fun z => (inferInstance : Ex lib 0 J (.pair v z.w) (sample (pure (decide (2 ^ 28 ≤ z.a.1.val)))) (sized 2) _ _).mono (fun _ _ => id) (by decide +kernel))
    (⟨_, _, rfl, ⟨⟨rfl, by decide⟩, rfl, by decide⟩, le_rfl⟩ : Ev lib v (0 : Spec.Words) _ (.num 0) 1)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem keptBy_made : Cost.Made 9000 fun g => ∀ v (t : Fin 257), Plays (.pair v (num t)) (keptBy t) pairs g 60000000000 :=
  ⟨_, fun v t Q R J => (ex_retry (J := J) (r := pairs) (ok := fun w => pure (decide ((257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, Spec.vector t w i ^ 2)))
    (Ex.alike (alike_each _ _) (Ex.each (k := 129) (N := 129) (s := fun _ => both (sized 66) (sized 66)) (hk := ⟨evFixedUpto⟩) (h := fun i => words_made.spec _ Q R J)))
    (fun z => Ex.alike (.sure _ _) (Ex.pure (h := (evAfter (c' := .pair .snd (.comp .snd .fst)) (k := 5) (kept_made.spec lib z.a t z.w z.ok) rfl).bool decide_eq_true_iff)))
    (⟨_, _, rfl, fun j => by rw [get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩, le_rfl⟩ :
      Ev lib _ (0 : Fin 129 → Spec.Words) pairs (.num 0) 1)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem coins_made : Cost.Made 300 fun g => ∀ v, Plays v (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 26))) (table (table (sized 28))) g 20000000 :=
  ⟨_, fun v Q R J => (inferInstance : Ex lib 0 J v (sample (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 26)))) (table (table (sized _))) _ _).mono
    (fun _ _ q i j => sized_le (by decide +kernel) (q i j)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shift_made : Cost.Made 40 fun g => ∀ v, Plays v (Common.unif (ZMod 32)) (sized 7) g 40 :=
  ⟨_, fun v Q R J => (inferInstance : Ex lib 0 J v (sample (Common.unif (ZMod 32))) (sized _) _ _).mono
    (fun _ _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.twistCode : TwistCode :=
  ⟨_, fun v Q R J => (Ex.alike (alike_bind _ _) (ex_bind' (r' := twist)
    (Ex.alike (alike_each _ _) (Ex.each (k := 257) (N := 257) (s := fun _ => pairs) (hk := ⟨evFixedUpto⟩) (h := fun i => exAt (keptBy_made.spec v i.a Q R J) i.ok.1))) fun x =>
    Ex.alike (alike_bind _ _) (ex_bind' (coins_made.spec _ Q R J) fun y => Ex.alike (alike_bind _ _) (ex_bind' (shift_made.spec _ Q R J) fun s =>
      Ex.alike (alike_bind _ _) (ex_bind' (shift_made.spec _ Q R J) fun s' => Ex.alike (.sure _ _) (Ex.pure (h :=
        (inferInstance : Ev lib (.pair (.pair (.pair (.pair v x.w) y.w) s.w) s'.w) ((x.a, y.a), s.a, s'.a) _ _ _).as fun _ => id))))))).mono
      (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.SpecCode
