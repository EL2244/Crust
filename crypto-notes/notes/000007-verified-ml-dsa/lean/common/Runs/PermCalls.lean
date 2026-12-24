import Runs.More
import Sponge.Weak
/-! Single calls over the permutation, and shells that depend on it. -/
namespace MlDsa.Processor.Ends
open Lang Sponge Classical
theorem move_eq {c : Processor.Call} {k π s O} (hi : c.ideal = false) (hk : s.rip.toNat ≠ c.P.code + k) : c.moveOn k π s = c.move O s := by
  unfold Call.moveOn Call.move
  cases (c.P.shell.drop 1).idxOf? s.rip.toNat
  · rcases c.I.hooks.lookup (s.rip.toNat - c.P.code) with _ | ⟨d, n⟩ <;> simp [hi, hk]
  · rfl
/-- The run over π has the events of the program, through the transducer and G. -/
theorem run_on {ε : Type} {B : Binary ε} {code F k G} (h : Implements B code F) (z : Sponged k B code G) (π e P ins junk s)
    (r : (B.call code e P ins junk true).Ready s ins) (n : Ev.fault ∉ trace (sponge π) (code e) ins) :
    let u := replace G ((F e P).feed (trace (sponge π) (code e) ins)).1
    (B.call code e P ins junk true).RunsOn k π s u ∧ noLeak u = marks (sponge π) (code e) ins := by
  obtain ⟨_, v, a, b, rfl⟩ := z π e P ins junk s r n
  obtain ⟨u, c, d, rfl⟩ := h e P ins junk s _ r n
  cases b.unique c
  exact ⟨a, (noLeak_replace ..).trans d⟩
end MlDsa.Processor.Ends

namespace MlDsa.Signer.Free
open Skel Skel.Q Skel.Dist Classical Lang Join Processor Processor.Ends Sponge OnBinary
open OnProgram (entry fine)
attribute [local irreducible] Spec.keygen Spec.sign Fips.verify marks
theorem overV (i : Bool) : Ends.Sponged (place i) (signer (fun _ : Unit => PCode.verify) i) (fun _ => PCode.verify) (binSponge i) ∧
    Ends.Permutes (place i) (signer (fun _ : Unit => PCode.verify) i) (fun _ => PCode.verify) (binKeccak i) :=
  ⟨sponged_of verify_mem i, permutes_of verify_mem i⟩
theorem signsOn (π i e P ins junk s) (f : Fit e ins) (r : ((signer entry i).call entry e P ins junk true).Ready s ins) :
    ∃ u, ((signer entry i).call entry e P ins junk true).RunsOn (place i) π s u ∧ Gives (sponge π) (Spec.exec e ins) (noLeak u) :=
  have h := run_on (carried i).1 (over i).1 π e P ins junk s r (fine_noFault fine _ f)
  ⟨_, h.1, h.2 ▸ fine.refines _ e ins f⟩
theorem verifiesOn (π i pk M σ P junk s) (f : IsBytes pk ∧ IsBytes M ∧ IsBytes σ)
    (r : ((signer (fun _ : Unit => PCode.verify) i).call (fun _ => PCode.verify) () P [pk, M, σ, []] junk true).Ready s
      [pk, M, σ, []]) :
    ∃ u v, ((signer (fun _ : Unit => PCode.verify) i).call (fun _ => PCode.verify) () P [pk, M, σ, []] junk true).RunsOn
      (place i) π s u ∧ Gives (sponge π) (Fips.verify pk M σ) v ∧ .fault ∉ u ∧ reply u = ([if v = some true then 1 else 0], []) := by
  obtain ⟨v, g, m⟩ := OnProgram.verify_is (sponge π) pk M σ f
  have n : Ev.fault ∉ trace (sponge π) PCode.verify [pk, M, σ, []] := fun z => by
    have : Ev.fault ∈ marks (sponge π) PCode.verify [pk, M, σ, []] := by unfold marks; exact List.mem_filter.mpr ⟨z, rfl⟩
    rw [m] at this; split at this <;> simp at this
  have h := run_on (verifier i).1 (overV i).1 π () P _ junk s r n
  refine ⟨_, v, h.1, g, calm_of (h.2.trans (by unfold marks; rfl)) n, ?_⟩
  rw [← reply_noLeak, h.2, m]; split <;> rfl
/-- Two admissible shells with the same places give the same events. -/
theorem shells (π i) {H H' : Shell Entry} (a : H.Ok (signer entry i) entry) (b : H'.Ok (signer entry i) entry) (p : H'.place = H.place)
    {e ins} (f : Fit e ins) (hs : ∀ v ∈ ins, Small v) :
    resultsOn (signer entry) entry place π (i, H') e ins = resultsOn (signer entry) entry place π (i, H) e ins := by
  have n := fine_noFault fine (sponge π) f
  cases hf : (entry e).head.fits 0 (ins.map (·.length))
  · exact absurd (by rw [trace_of_not_fits _ (entry e) _ hf]; exact List.mem_cons_self) n
  have x := result_of (run_on (carried i).1 (over i).1 π e _ ins _ _ (a e ins hs hf) n).1
  have y := result_of (run_on (carried i).1 (over i).1 π e _ ins _ _ (b e ins hs hf) n).1
  exact congrArg Prog.ret (y.trans (Eq.trans (by rw [p]) x.symm))
/-- **The first state and the leftovers may depend on the permutation.** -/
theorem securePT (T : (Sponge.St → Sponge.St) → Shell Entry → Shell Entry)
    (hT : ∀ π i H, H.Ok (signer entry i) entry → (T π H).Ok (signer entry i) entry ∧ (T π H).place = H.place) {a red}
    (h : SecureP (resultsOn (signer entry) entry place) (unfit (signer entry) entry) a red) :
    SecureP (fun π x => resultsOn (signer entry) entry place π (x.1, T π x.2)) (unfit (signer entry) entry) a red := fun s A q k n ℓ m z b1 b2 b3 b4 b5 => by
  have w := h s A q k n ℓ m z b1 b2 b3 b4 b5
  refine ⟨Rat.le_trans (le_of_eq' ?_) w.1, w.2⟩
  have key : ∀ π w (c : Cmd × Bool × Shell Entry), unfit (signer entry) entry c.2 c.1 + c.1.isXof = 0 → Good w →
      (∀ g, pv (sponge π) g (step (resultsOn (signer entry) entry place π (c.2.1, T π c.2.2)) w c.1) =
        pv (sponge π) g (step (resultsOn (signer entry) entry place π c.2) w c.1)) ∧
      ∀ g g', (∀ a t, Good t → g (a, t) ≤ g' (a, t)) → pv (sponge π) g (step (resultsOn (signer entry) entry place π c.2) w c.1) ≤
        pv (sponge π) g' (step (resultsOn (signer entry) entry place π c.2) w c.1) := fun π w ⟨c, i, H⟩ hc hw => by
    rcases step_cases hw c with ⟨p, rfl⟩ | ⟨n, rfl⟩ | ⟨hx, h⟩ | ⟨β, d, sk, r, hx, hl, hb, hr, hf, h⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · rw [h, h]; exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    have ok := unfit_ok hx (Nat.eq_zero_of_add_eq_zero_right hc)
    refine ⟨fun g => ?_, fun g g' k => ?_⟩ <;> rw [h, h]
    · exact E_congr _ fun b => by rw [shells π i ok.1 (hT π i H ok.1).1 (hT π i H ok.1).2 (hf b) (fit_small (hf b) ok.2)]
    · refine E_mono _ fun b => ?_
      have n := fine_noFault fine (sponge π) (hf b)
      cases fits : (entry c.entry).head.fits 0 ([[], (msgOf c).nat, sk, r b].map (·.length))
      · exact absurd (by rw [trace_of_not_fits _ _ _ fits]; exact List.mem_cons_self) n
      obtain ⟨x, y⟩ := run_on (carried i).1 (over i).1 π _ _ _ _ _ (ok.1 _ _ (fit_small (hf b) ok.2) fits) n
      have gd := fine_good fine (sponge π) hw (hf b) (hr b)
      rw [← y, after_congr w _ c (noLeak_twice _)] at gd
      rw [show resultsOn (signer entry) entry place π (i, H) _ _ = .ret _ from congrArg Prog.ret (result_of x)]
      exact k _ _ gd
  exact winsP_same (fun _ => Good) _ (fun _ => good_start) (fun π w q a b g => by rw [under_pv, under_pv]; exact (key π w q a b).1 g)
    (fun π w q a b g g' k => by rw [under_pv, under_pv]; exact (key π w q a b).2 g g' k) _ A (budget_less z)
theorem brokenP (i H) (hH : Shell.Ok (signer entry i) entry H) {a red} (ha : a ≤ 2 ^ 16) (h : SecureP Weak.run (unfit (signer entry) entry) a red) (s) :
    1 - 1 / 2 ^ 233 ≤ (red 1 (Weak.forger (i, H)) 0).adv s :=
  Weak.broken (i, H) ha (by simp [unfit, Processor.unfit, hH]) h s
end MlDsa.Signer.Free
