import Rep3.EndToEnd.Oracle
import Potluck.Checks.Main
/-! The game with oracles counts the right calls and can be won. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open BlackBox Scenario
namespace Oracle
variable {S : Sig} {m : Nat} {α : Type}

theorem atMost_calling {c : (AndHash S m).Q → Bool} {p : Prog S α} {n} : (calling p).AtMost c n ↔ p.AtMost (fun q => c (.inl q)) n := by
  induction p generalizing n with
  | pure a => exact .rfl
  | unif j k ih => exact forall_congr' fun i => ih i
  | query q k ih =>
    show AtMost c (.query (.inl q) fun r => calling (k r)) n ↔ _
    simp only [atMost_query, ih]

theorem atMost_hashing {c : (AndHash S m).Q → Bool} {p : Prog (RO m) α} {n} :
    (hashing p).AtMost c n ↔ AtMost (S := RO m) (fun q => c (.inr q)) p n := by
  induction p generalizing n with
  | pure a => exact .rfl
  | unif j k ih => exact forall_congr' fun i => ih i
  | query q k ih =>
    show AtMost c (.query (.inr q) fun r => hashing (k r)) n ↔ _
    simp only [atMost_query, ih]

theorem call_then_hash {β γ} (c : (AndHash S m).Q → Bool) {p : Prog S α} {g : α → Prog (RO m) β} {f : α → β → γ} {n}
    (hp : p.AtMost (fun q => c (.inl q)) 0) (hg : ∀ a, AtMost (S := RO m) (fun q => c (.inr q)) (g a) n) :
    ((calling p).bind fun a => (hashing (g a)).bind fun b => .pure (f a b)).AtMost c n :=
  ((atMost_calling.2 hp).bind fun a => (atMost_hashing.2 (hg a)).map _).mono (Nat.le_of_eq (Nat.zero_add _))

theorem mixed_fails {C : Ctx} (H : Hash C.P.M) (k pk msg rho) :
    ex (mixed H (C.sign' k pk msg rho)) (fun σ => ind (σ = none)) = (1 - C.padm) ^ 2 ^ 32 := by
  rw [ex_mixed H (List.Subset.refl _)]
  have start : Checks.NoLast (C := C) (graph H ((Transfer.queries (C.sign' k pk msg rho)).filter (!isRandom ·.tag))) := fun q e => by
    simp [lookup_graph, e, isRandom]
  generalize graph H _ = c at start
  unfold Ctx.sign' Ctx.digest
  simp only [bind_eq]
  exact Checks.skip (Ctx.atMost_hash ..) start fun _ _ h => Checks.skip (Ctx.atMost_hash ..) h fun _ _ h =>
    Checks.skip (Ctx.atMost_hash ..) h fun _ _ h => Checks.skip (Checks.pre_noLast _ _ _ _) h fun _ _ h => Checks.finish_none _ _ h

end Oracle
open Oracle

theorem oracleBudgets : OracleBudgets := fun C qh qr qs =>
  ⟨fun A => forall_congr' fun s =>
    ⟨fun h => ⟨(atMost_calling (S := Api C) (c := Sum.elim _ _)).1 h.2.1, (atMost_calling (S := Api C) (c := Sum.elim _ _)).1 h.2.2⟩,
      fun h => ⟨fun t _ => (atMost_calling (S := Api C) (c := Sum.elim (fun _ => false) _)).2 (atMost_false (A s) (qh t)),
        (atMost_calling (S := Api C) (c := Sum.elim _ _)).2 h.1, (atMost_calling (S := Api C) (c := Sum.elim _ _)).2 h.2⟩⟩,
    fun p => ⟨fun h t r => atMost_hashing.1 ((h none).1 t r),
      fun h _ => ⟨fun t r => atMost_hashing.2 (h t r), 
        (atMost_hashing (S := Api C) (c := Sum.elim _ fun _ => false)).2 (atMost_false p qr),
        (atMost_hashing (S := Api C) (c := Sum.elim _ fun _ => false)).2 (atMost_false p qs)⟩⟩⟩

attribute [local irreducible] Ctx.sign' in
theorem oracleGameWinnable : OracleGameWinnable := fun D hD hT hc hd hq hh hl => by
  refine ⟨fun start => ?_, fun strong => ⟨thief_value D hD hT hc hd hq hh hl strong, ?_⟩⟩
  · unfold oracleThief
    generalize Sanity.sweep ++ Sanity.sweep = l
    simp only [bind_eq, pure_eq]
    refine ⟨fun t r => call_then_hash (S := Api D.C) (Sum.elim _ _) (atMost_false ..) fun _ => (BlackBox.count_sign r ..).mono ?_, ?_, ?_⟩
    · cases t <;> simp [Ctx.tg]
    all_goals exact call_then_hash (S := Api D.C) (Sum.elim _ _) (Sanity.runJob_free _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _) fun _ => atMost_false ..
  · rw [thief_value D hD hT hc hd hq hh hl strong, probMixed_keyGen]
    have small : (1 - D.C.padm) ^ 2 ^ 32 ≤ (1 / 2) ^ 4096 := by obtain ⟨s, T, b, e, -⟩ := hD; rw [e]; exact padm_pow_le s T b
    refine Rat.le_trans (by rw [expect_const]; exact Rat.le_refl) (expect_mono _ (f := fun _ => 1 - (1 / 2) ^ 4096) fun key => ?_)
    have f := mixed_fails D.H key.1 key.2 [] 0
    simp only [ex, mixed, bind_eq, pure_eq, lift_bind, lift_pure, wp_bind, wp_pure] at f ⊢
    generalize (D.C.sign' key.1 key.2 [] 0).lift _ = p at f ⊢
    have one := wp_add p [] (fun r => ind (r.1 = none)) fun r => ind (r.1.isSome = true)
    rw [show (fun r : _ × Cache D.C.P.M => ind (r.1 = none) + ind (r.1.isSome = true)) = fun _ => 1 from
      funext fun | (none, _) => by simp [ind] | (some _, _) => by simp [ind], wp_const, f] at one
    generalize (1 - D.C.padm) ^ 2 ^ 32 = a, (1 / 2 : Rat) ^ 4096 = b at *
    grind

end Faest.Rep3.E2E
