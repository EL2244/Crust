import Refine.Freshet.Proof.Game.Count
/-! # The reduction plays the model's game, with its counts of calls -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

theorem valid (ok : Y.Ok) : Y.St.Valid := by
  obtain ⟨⟨h4, h128⟩, hC, -, -, hk⟩ := ok
  have := Lock.root.char
  have cast {a b : ℕ} (ha : a < 8380417) (hb : b < 8380417) (e : (a : F) = b) : a = b :=
    ((CharP.natCast_eq_natCast F 8380417).1 e).eq_of_lt_of_lt ha hb
  have hf : Y.s.f = (Y.s.n - 1) / 3 := rfl
  have lt (i : Fin Y.s.n) : i.val + 1 < 8380417 := by omega
  have hs : Y.s.slots = if 4 ≤ Y.s.f then 5 else if Y.s.f = 1 then 2 else 3 := rfl
  refine ⟨show 3 * Y.s.f + 1 ≤ Y.s.n by omega, hC, fun i j e => Fin.ext ?_, fun i e => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := cast (a := i.val + 1) (b := j.val + 1) (lt i) (lt j) e; omega
  · have := cast (a := i.val + 1) (b := 0) (lt i) (by omega) (e.trans Nat.cast_zero.symm); omega
  · show 1 ≤ Y.s.slots; split_ifs at hs <;> omega
  · show Y.s.slots ≤ 5; split_ifs at hs <;> omega
  · show Y.s.slots ≤ Y.s.n - 2 * Y.s.f; split_ifs at hs <;> omega
  · show Y.s.n + Y.s.slots < 8380417; split_ifs at hs <;> omega
  · show 1 ≤ Y.S.cap
    unfold keyCount at hk
    split_ifs at hk; omega

/-- A program on H, run by moves of the model's game, leaves the state as it is. -/
theorem serve_hash {α : Type} (a : Rho × Mat) (p : P α) (m : Views.State Y.St) :
    (p.via fun b => (call (Views.Move.hash b) : Prog (Views.Move Y.St) Views.Move.Reply Out)).serve (Views.step Y.St a) m =
      (·, m) <$> onH p := by
  rw [serve_via, onH, ← serve_still]
  congr 1
theorem game_eq (base : Oracles) (A : Adversary Y) (final : Bool) :
    played base A >>= judged final = Views.game Y.St (few final) (toModel base A) := by
  simp only [played, Views.game, toModel, judged, forgeryOf, onH, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_seq, ← via_each,
    serve_hash, bind_map_left, serve_pure]
  congr 1; funext a; congr 1; funext k
  rw [serve_via]
  congr 2; funext c m
  rcases c with y | ⟨i, b⟩
  · exact (serve_call (Views.step Y.St a) y m).symm
  · exact (serve_hash a _ m).symm
theorem model_eq (base : Oracles) (A : Adversary Y) (final : Bool) :
    whole (played base A >>= judged final) = .ofReal (Views.chance Y.St (few final) (toModel base A)) := by
  rw [whole_eq_lazy, game_eq, Views.chance, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
/-- The chance of a true result, as a mean over runs with tables drawn as they are read. -/
theorem whole_eq_mean (p : Views.O Y.St Prop) :
    whole p = mean (lawWith (ro Views.Point.law) p fun _ => none) fun r => ind r.1 := by
  rw [whole_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem seeded_le (base : Oracles) (A : Adversary Y) : whole (End.Seeded <$> played base A) ≤ Y.s.n / 2 ^ 256 := by
  simp only [whole_eq_mean, played, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, End.Seeded,
    mean_const]
  rw [mean_comm]
  refine mean_le _ fun k _ => ?_
  rw [mean_unif_prod]
  simp only [mean_const]
  have := mean_unif_set (Set.range fun i => fix 32 (k.1 i).1) Y.s.n (by
    simpa using Set.encard_image_le (fun i => fix 32 (k.1 i).1) Set.univ)
  rwa [show (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞) = 2 ^ 256 by
    rw [show Fintype.card (Fin 32 → Fin 256) = 256 ^ 32 by simp]; norm_num] at this
theorem counts (ok : Y.Ok) (base : Oracles) {A : Adversary Y} {k qH qG qA : ℕ} (hk : Y.K.Calls k) (h : Counted A qH qG qA) (a : Rho × Mat) :
    (toModel base A a).Calls Views.Move.isH (callsH Y k qH qA) ∧ (toModel base A a).Calls Views.Move.isG (callsG Y qG qA) ∧
      (toModel base A a).Calls Views.Move.isVote qA := by
  have key (o : Views.Move Y.St → Bool) (wH wG wV c : ℕ) (hw : ∀ y, (o y).toNat ≤ weigh wH wG 0 wV y) (h₁ : wG + (wG + (wV + wH * k)) ≤ c)
      (h₂ : (Y.s.n + 2) * wG + (Y.s.n * k + 4) * wH + wV ≤ c) :
      (toModel base A a).Calls o (Y.s.n * (wH * k) + (wH * qH + (wG * qG + c * qA) + Y.s.n * (wH * k) + 0)) := by
    have hash {α : Type} {p : P α} (hp : p.Calls (fun _ => true) k) :
        (p.via fun b => (call (Views.Move.hash b) : Prog (Views.Move Y.St) Views.Move.Reply Out)).Calls o (wH * k) :=
      Prog.Calls.via (fun b => (Prog.Calls.call (Views.Move.hash b)).mono (by simpa [weigh] using hw (.hash b))) hp
    refine (Prog.Calls.each fun _ => hash hk.1).bind fun ks => Prog.Calls.bind ?_ fun _ => trivial
    refine Prog.Calls.of_map (f := (·, ())) ?_
    rw [← serve_still]
    exact Weighs.run (wE := 0) (wV := wV) (wS := wH * k) ⟨fun y _ => ((Prog.Calls.call y).mono (hw y)).map,
      fun x _ => (hash (hk.2.1 ..)).map, hk, by omega, h₁, h₂⟩ base a _ h ()
  have n1 : k ≤ Y.s.n * k := Nat.le_mul_of_pos_left _ (by have := ok.1.1; omega)
  refine ⟨(key _ 1 0 0 (Y.s.n * k + 4) (fun y => ?_) (by omega) (by omega)).mono ?_,
    (key _ 0 1 0 (Y.s.n + 2) (fun y => ?_) (by omega) (by omega)).mono ?_,
    (key _ 0 0 1 1 (fun y => ?_) (by omega) (by omega)).mono ?_⟩
  · cases y <;> simp [weigh, Views.Move.isH]
  · unfold callsH; ring_nf; omega
  · cases y <;> simp [weigh, Views.Move.isG]
  · unfold callsG; simp
  · cases y <;> simp [weigh, Views.Move.isVote]
  · simp

end Refine.Freshet.Code
