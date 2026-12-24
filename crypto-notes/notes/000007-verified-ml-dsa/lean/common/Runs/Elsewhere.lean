import Runs.PermCalls
import Runs.One
import Signer.Complex
/-! The first state and the leftovers of a call may depend on the oracles and on all that the game has stored. -/
namespace MlDsa.Signer.Free
open Skel Skel.Q Skel.Dist Classical Lang Join Processor Processor.Ends Sponge OnBinary
open OnProgram (entry fine)
attribute [local irreducible] Spec.keygen Spec.sign Fips.verify marks
variable {X : Callee Bool Entry} {F : Type}

/-- From each state that is ready at the place of the shell, the run has the events that the game shows. -/
theorem anyState (hX : Plays (signer entry) entry X) {i H e ins} (ok : Shell.Ok (signer entry i) entry H) (f : Fit e ins)
    (hs : ∀ b ∈ ins, Small b) (O junk s) (r : ((signer entry i).call entry e (H.place e (ins.map (·.length))) ins junk true).Ready s ins) :
    ∃ u, ((signer entry i).call entry e (H.place e (ins.map (·.length))) ins junk true).Runs O s u ∧ Gives O (X (i, H) e ins) u ∧
      noLeak u = marks O (entry e) ins := by
  have n := fine_noFault fine O f
  cases hf : (entry e).head.fits 0 (ins.map (·.length))
  · exact absurd (by rw [trace_of_not_fits _ (entry e) _ hf]; exact List.mem_cons_self) n
  obtain ⟨u, a, -, x⟩ := (carried i).1 e _ ins _ _ O (ok e ins hs hf) n
  obtain ⟨v, b, m, y⟩ := (carried i).1 e _ ins _ _ O r n
  exact ⟨v, b, y.trans x.symm ▸ hX (i, H) e ins O u a, m⟩
theorem fit_bytes {e ins} (f : Fit e ins) (h : ∀ b ∈ ins, b.length ≤ 2 ^ 32) : ∀ b ∈ ins, Small b := by
  cases e with
  | keygen => obtain ⟨ξ, rfl, a⟩ := f; exact fit_small (e := .keygen) ⟨ξ, rfl, a⟩ (Nat.zero_le _)
  | sign q x => obtain ⟨M, sk, r, rfl, a⟩ := f; exact fit_small (e := .sign q x) ⟨M, sk, r, rfl, a⟩ (h M (by simp))
theorem anyWorld (hX : Plays (signer entry) entry X) (Y : World → Callee Bool Entry)
    (hY : ∀ O w i H e ins, Shell.Ok (signer entry i) entry H → Fit e ins → (∀ b ∈ ins, b.length ≤ 2 ^ 32) → ∃ junk s,
      let c := (signer entry i).call entry e (H.place e (ins.map (·.length))) ins junk true
      c.Ready s ins ∧ ∀ l, c.Runs O s l → Gives O (Y w (i, H) e ins) l)
    (won : F → World → Orc Bool) (A : Prog (Cmd × Bool × Shell Entry) Ans F) (hA : A.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0) :
    Processor.wins (fun w c => step (Y w c.2) w c.1) {} won A = Processor.wins (fun w c => step (X c.2) w c.1) {} won A := by
  have key : ∀ O w (c : Cmd × Bool × Shell Entry), unfit (signer entry) entry c.2 c.1 = 0 → Good w →
      (∀ g, pv O g (step (Y w c.2) w c.1) = pv O g (step (X c.2) w c.1)) ∧ ∀ g g', (∀ a t, Good t → g (a, t) ≤ g' (a, t)) →
        pv O g (step (X c.2) w c.1) ≤ pv O g' (step (X c.2) w c.1) := fun O w ⟨c, i, H⟩ hc hw => by
    rcases step_cases hw c with ⟨p, rfl⟩ | ⟨n, rfl⟩ | ⟨hx, h⟩ | ⟨β, d, sk, r, hx, hl, hb, hr, hf, h⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · rw [h, h]; exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    have ok := unfit_ok hx hc
    have z : ∀ b, ∃ u, Gives O (Y w (i, H) c.entry [[], (msgOf c).nat, sk, r b]) u ∧ Gives O (X (i, H) c.entry [[], (msgOf c).nat, sk, r b]) u ∧
        noLeak u = marks O (entry c.entry) [[], (msgOf c).nat, sk, r b] := fun b =>
      have sm := fit_small (hf b) ok.2
      have ⟨junk, s, a, y⟩ := hY O w i H _ _ ok.1 (hf b) fun v m => (sm v m).1
      have ⟨u, p, g, m⟩ := anyState hX ok.1 (hf b) sm O junk s a
      ⟨u, y u p, g, m⟩
    refine ⟨fun g => ?_, fun g g' k => ?_⟩ <;> rw [h, h]
    · refine E_congr _ fun b => ?_
      obtain ⟨u, g1, g2, -⟩ := z b
      rw [pv_gives O g1, pv_gives O g2]
    · refine E_mono _ fun b => ?_
      obtain ⟨u, -, g2, e⟩ := z b
      have gd := fine_good fine O hw (hf b) (hr b)
      rw [← e, after_congr w _ c (noLeak_twice _)] at gd
      rw [pv_gives O g2, pv_gives O g2]
      exact k _ _ gd
  exact wins_same (fun _ => Good) _ (fun _ => good_start) (fun O w q a b g => by rw [under_pv, under_pv]; exact (key O w q a b).1 g)
    (fun O w q a b g g' k => by rw [under_pv, under_pv]; exact (key O w q a b).2 g g' k) won A hA
theorem anyWorldC {st st' : World → Cmd × Bool × Shell Entry → Orc (Ans × World)} (won : F → World → Orc Bool)
    (h : ∀ A : Prog _ _ F, A.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0 → Processor.wins st {} won A = Processor.wins st' {} won A)
    {G} (A : QL.CP G _ Ans F) (x) (p : Quant.PlainC A) (hA : A.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0 0) :
    Amplitudes.oddsC st {} won (fun U => (lift U).mapQ (·, x)) A = Amplitudes.oddsC st' {} won (fun U => (lift U).mapQ (·, x)) A := by
  have w : ∀ t : Rat, 0 < t → ∃ r : Sig.Real,
      (Amplitudes.oddsC st {} won (fun U => (lift U).mapQ (·, x)) A ≤ r + .ofRat t ∧ r ≤ Amplitudes.oddsC st {} won (fun U => (lift U).mapQ (·, x)) A + .ofRat t) ∧
      Amplitudes.oddsC st' {} won (fun U => (lift U).mapQ (·, x)) A ≤ r + .ofRat t ∧ r ≤ Amplitudes.oddsC st' {} won (fun U => (lift U).mapQ (·, x)) A + .ofRat t :=
    fun t t0 => by
      have a := Amplitudes.complex st {} won (fun U => (lift U).mapQ (·, x)) A p t0
      have b := (Amplitudes.complex st' {} won (fun U => (lift U).mapQ (·, x)) A p t0).2.2
      have e := h _ (den_free x (a.2.1 _ _ _ hA))
      rw [Amplitudes.Games.wins_odds, Amplitudes.Games.wins_odds] at e
      rw [← e] at b
      exact ⟨_, a.2.2, b⟩
  exact Std.le_antisymm (QL.le_of_small (c := 2) fun t t0 _ => by obtain ⟨r, ⟨a, -⟩, -, b⟩ := w t t0; grind)
    (QL.le_of_small (c := 2) fun t t0 _ => by obtain ⟨r, ⟨-, a⟩, b, -⟩ := w t t0; grind)
theorem anyWorldP (T : (Sponge.St → Sponge.St) → World → Shell Entry → Shell Entry)
    (hT : ∀ π w i H, H.Ok (signer entry i) entry → (T π w H).Ok (signer entry i) entry ∧ (T π w H).place = H.place)
    (won : F → World → Orc Bool) (A) (hA : A.Budget (onCmd fun c => unfit (signer entry) entry c.2 c.1) 0) :
    Sponge.wins (fun π w (c : Cmd × Bool × Shell Entry) => step (resultsOn (signer entry) entry place π (c.2.1, T π w c.2.2)) w c.1) {} won A =
      Sponge.wins (fun π w c => step (resultsOn (signer entry) entry place π c.2) w c.1) {} won A := by
  have key : ∀ π w (c : Cmd × Bool × Shell Entry), unfit (signer entry) entry c.2 c.1 = 0 → Good w →
      (∀ g, pv (sponge π) g (step (resultsOn (signer entry) entry place π (c.2.1, T π w c.2.2)) w c.1) =
        pv (sponge π) g (step (resultsOn (signer entry) entry place π c.2) w c.1)) ∧
      ∀ g g', (∀ a t, Good t → g (a, t) ≤ g' (a, t)) → pv (sponge π) g (step (resultsOn (signer entry) entry place π c.2) w c.1) ≤
        pv (sponge π) g' (step (resultsOn (signer entry) entry place π c.2) w c.1) := fun π w ⟨c, i, H⟩ hc hw => by
    rcases step_cases hw c with ⟨p, rfl⟩ | ⟨n, rfl⟩ | ⟨hx, h⟩ | ⟨β, d, sk, r, hx, hl, hb, hr, hf, h⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    · rw [h, h]; exact ⟨fun _ => rfl, fun _ _ k => k _ _ hw⟩
    have ok := unfit_ok hx hc
    refine ⟨fun g => ?_, fun g g' k => ?_⟩ <;> rw [h, h]
    · exact E_congr _ fun b => by rw [shells π i ok.1 (hT π w i H ok.1).1 (hT π w i H ok.1).2 (hf b) (fit_small (hf b) ok.2)]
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
    (fun π w q a b g g' k => by rw [under_pv, under_pv]; exact (key π w q a b).2 g g' k) _ A hA
end MlDsa.Signer.Free
