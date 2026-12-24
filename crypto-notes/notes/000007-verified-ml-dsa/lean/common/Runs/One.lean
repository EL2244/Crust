import Runs.Join
import OnProgram.VerifyMath
import OnProgram.FipsC
import Signer.Run
/-! All programs that follow the relation give the same games. -/
namespace MlDsa.Processor.Ends
open Skel Skel.Q Skel.Dist Classical Lang Orc
attribute [local irreducible] Signer.Spec.keygen Signer.Spec.sign

theorem under_pv {α : Type} (O : Oracle) (g : α → Rat) (T : Orc α) : (under O T).E g = pv O g T := by
  induction T with
  | ret a => exact under_ret ..
  | ask p k ih => rw [under_ask, ih]; rfl
  | coin d k ih => rw [under_coin]; exact E_congr _ ih
theorem call_both {ι ε : Type} {B : ι → Binary ε} {code : ε → Proc} {tr : ι → Trs ε} {X X' : Callee ι ε} (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i))
    (hX : Plays B code X) (hX' : Plays B code X') {x : ι × Shell ε} (ok : x.2.Ok (B x.1) code) (O : Oracle) (e : ε) {a b c d : Bytes}
    (h : Small a ∧ Small b ∧ Small c ∧ Small d) (n : Ev.fault ∉ trace O (opened (code e)) [a, b, c, d]) :
    ∃ u, Gives O (X x e [a, b, c, d]) u ∧ Gives O (X' x e [a, b, c, d]) u ∧
      noLeak u = noLeak (marks O (opened (code e)) [a, b, c, d]) := by
  obtain ⟨u, t, hu, z, tk⟩ := (hB x.1).call ok O e (by simp only [List.forall_mem_cons]; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, nofun⟩) n
  rw [← z] at tk
  exact ⟨u, hX x _ _ O u hu, hX' x _ _ O u hu, tk.2.trans (Signer.Join.noLeak_twice _).symm⟩
end MlDsa.Processor.Ends

namespace MlDsa.Signer.Free
open Skel Skel.Q Skel.Dist Classical Lang Join Processor.Ends
attribute [local irreducible] Spec.keygen Spec.sign
variable {ι F : Type} {code : Entry → Proc} {B : ι → Processor.Binary Entry} {tr : ι → Processor.Trs Entry} {X X' : Processor.Callee ι Entry}
theorem equal (C : Fine code) (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i)) (hX : Processor.Plays B code X)
    (hX' : Processor.Plays B code X') (won : F → World → Orc Bool)
    (A : Prog (Cmd × ι × Processor.Shell Entry) Ans F) (hA : A.Budget (fun c => unfit B code c.2 c.1) 0) :
    Processor.wins (fun w c => step (X c.2) w c.1) {} won A = Processor.wins (fun w c => step (X' c.2) w c.1) {} won A := by
  have key : ∀ O w (c : Cmd × ι × Processor.Shell Entry), unfit B code c.2 c.1 = 0 → Good w →
      (∀ g, pv O g (step (X c.2) w c.1) = pv O g (step (X' c.2) w c.1)) ∧ ∀ g g', (∀ a t, Good t → g (a, t) ≤ g' (a, t)) →
        pv O g (step (X' c.2) w c.1) ≤ pv O g' (step (X' c.2) w c.1) := fun O w ⟨c, x⟩ hc hw => by
    rcases step_cases hw c with ⟨p, rfl⟩ | ⟨n, rfl⟩ | ⟨hx, h⟩ | ⟨β, d, sk, r, hx, hl, hb, hr, hf, h⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · rw [h, h]; exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    have ok := unfit_ok hx hc
    have sm : sk.length ≤ 2 ^ 32 := by rw [hl]; cases c <;> simp only [skLen] <;> omega
    have z := fun b => call_both hB hX hX' ok.1 O c.entry ⟨⟨Nat.zero_le _, IsBytes.nil⟩, ⟨ok.2, IsBytes.nat _⟩, ⟨sm, hb⟩, ⟨by rw [(hr b).1]; decide, (hr b).2⟩⟩
      (fine_noFault (fine_opened C) O (hf b))
    refine ⟨fun g => ?_, fun g g' k => ?_⟩ <;> rw [h, h]
    · refine E_congr _ fun b => ?_
      obtain ⟨u, g1, g2, -⟩ := z b
      rw [pv_gives O g1, pv_gives O g2]
    · refine E_mono _ fun b => ?_
      obtain ⟨u, -, g2, e⟩ := z b
      rw [pv_gives O g2, pv_gives O g2, after_congr w _ c e]
      exact k _ _ (fine_good (fine_opened C) O hw (hf b) (hr b))
  exact wins_same (fun _ => Good) _ (fun _ => good_start) (fun O w q a b g => by rw [under_pv, under_pv]; exact (key O w q a b).1 g)
    (fun O w q a b g g' k => by rw [under_pv, under_pv]; exact (key O w q a b).2 g g' k) won A hA
theorem den_free {G : Reg XQ Problems.Y} {A : QP G (Cmd × ι × Processor.Shell Entry) Ans F} (x) (h : A.Budget (fun c => unfit B code c.2 c.1) 0 0) :
    (A.den fun U => (lift U).mapQ (·, x)).Budget (fun c => unfit B code c.2 c.1) 0 :=
  den_budget _ (fun P => Cover.budget_mapQ (c := fun c => unfit B code x c) (e := (·, x)) (c' := fun c => unfit B code c.2 c.1)
    (fun _ => Nat.le_refl _) (Join.lift_free (fun _ => rfl) P)) h
end MlDsa.Signer.Free
