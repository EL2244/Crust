import RimeCapped.Levers.Proof.Any.Front.Sound
/-! # Any T of N: from single steps to a whole run -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (Hidden hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G} {w : Win} {N Q : ℕ}

theorem run_le (h1 : 1 ≤ G.ρ.ns) (h2 : G.ρ.ns ≤ G.ρ.K) (hk : Keeps) (hs : ∀ m, StepAt D a key m) (he : EndAt D a w)
    (p : Prog (Move G) (Move.Reply D) Forgery) {q n b : ℕ} {t : St G} {T' : Table D} (hq : Law.Calls Move.isOracle p q)
    (hn : Law.Calls (!·.isOracle) p n) (hQ : b + q + most G * n + 7 ≤ Q) (hN : t.count + n ≤ N) (sane : t.Sound → t.Sane) :
    mean (hidden D.toDraws a.2 t.count) (worst a b t T' fun s T =>
      mean (run (p.serve (Direct.answer D a key) s >>= fun r => judge D a w r.1 r.2) T) fun r => ind r.1) ≤
    mean (lawWith (answer D a key) p (t, T')) (fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1) +
      ((q + most G * n + 7 : ℕ) * (guess N + clash Q N) + n * stale Q + t.left / 2 ^ 256) := by
  induction p generalizing q n b t T' with
  | ret o =>
    refine mean_le _ fun ω _ => iSup₂_le fun T c => (he o t ω T T' b Q N (by omega) (by omega) c).trans ?_
    rw [lawWith, mean_pure]
    gcongr
    refine le_trans ?_ (le_self_add.trans le_self_add)
    gcongr
    · exact_mod_cast (by omega : 7 ≤ q + most G * n + 7)
    · exact le_add_self
  | draw l k ih =>
    rw [lawWith, mean_bind, ← mean_add_const]
    refine le_trans ?_ (mean_mono l fun v hv => ih v (hq v hv) (hn v hv) hQ hN sane)
    rw [mean_comm]
    refine mean_mono _ fun ω _ => iSup₂_le fun T c => (mean_bind l _ _).le.trans (mean_mono l fun v _ => ?_)
    exact le_iSup₂ (f := fun T (_ : Tabs a b t ω T T') => mean (run ((k v).serve (Direct.answer D a key) (t.real ω) >>=
      fun r => judge D a w r.1 r.2) T) fun r => ind r.1) T c
  | ask m k ih =>
    by_cases so : t.Sound
    swap; · exact (mean_le _ fun _ _ => iSup₂_le fun _ c => (so c.toBase.sound).elim).trans zero_le
    have sa := sane so
    have c1 := hq.1; have c2 := hn.1
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + m.isOracle.toNat := ⟨q - _, (Nat.sub_add_cancel c1).symm⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + (!m.isOracle).toNat := ⟨n - _, (Nat.sub_add_cancel c2).symm⟩
    have hc : cost m = m.isOracle.toNat + most G * (!m.isOracle).toNat := by unfold cost; cases m.isOracle <;> simp
    rw [Nat.mul_add] at hQ
    have := hs m t T' b Q N sa (by omega) (by omega) (fun r => mean (run ((k r.1.1).serve (Direct.answer D a key) r.1.2 >>=
      fun r => judge D a w r.1 r.2) r.2) fun r => ind r.1) (fun _ => mean_ind_le_one _ _)
      ((Nice.const ind).run fun r : _ × State G => (k r.1).serve (Direct.answer D a key) r.2 >>= fun r => judge D a w r.1 r.2)
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · simp only [Prog.ask_eq, serve_seq, serve_call, bind_assoc, run_bind, mean_bind]
    have step : ∀ r ∈ (answer D a key m (t, T')).support, mean (hidden D.toDraws a.2 r.2.1.count) (worst a (b + cost m) r.2.1 r.2.2 fun s T =>
        mean (run ((k r.1).serve (Direct.answer D a key) s >>= fun r => judge D a w r.1 r.2) T) fun r => ind r.1) + t.tested m / 2 ^ 256 ≤
        mean (lawWith (answer D a key) (k r.1) r.2) (fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1) +
          ((q + most G * n + 7 : ℕ) * (guess N + clash Q N) + n * stale Q + t.left / 2 ^ 256) := fun r hr => by
      obtain ⟨-, k1, k2, k3, -⟩ := hk G h1 h2 D a key m t T' r hr
      refine (add_le_add_left (ih r.1 (q := q) (n := n) (by simpa using hq.2 r.1) (by simpa using hn.2 r.1) (by omega) (by omega)
        (k1 sa)) _).trans ?_
      rw [add_assoc, add_assoc, ← ENNReal.add_div]
      gcongr
      exact_mod_cast k2 sa
    rw [add_comm (_ + _) (_ / _), ← add_assoc, ← mean_add_const]
    refine (add_le_add_left (mean_mono _ step) _).trans_eq ?_
    rw [mean_add_const, lawWith, mean_bind, hc]
    push_cast
    ring

theorem tabs_start (ω : Hidden G.ρ) : Tabs (D := D) a 0 .start ω (fun _ => none) fun _ => none :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, nofun, by simp [Tab.size, Tab.dom], nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, sane_start.shape,
    nofun, nofun⟩,
    nofun, fun _ _ _ => rfl, fun _ _ _ _ _ _ c => (c rfl).elim, nofun⟩
theorem hide_of (hk : Keeps) (hs : ∀ G : Sharing, 1 ≤ G.ρ.ns → G.ρ.ns ≤ G.ρ.K → ∀ (D : Draws G) a key m, StepAt D a key m)
    (he : ∀ G : Sharing, 1 ≤ G.ρ.ns → G.ρ.ns ≤ G.ρ.K → ∀ (D : Draws G) a w, EndAt D a w) : Hide := by
  intro G h1 h2 D a key w p q n hq hn Q
  refine le_trans ?_ ((run_le (b := 0) (t := .start) (T' := fun _ => none) (Q := Q) (N := n) h1 h2 hk (hs G h1 h2 D a key) (he G h1 h2 D a w) p
    hq hn (by omega) (by simp [St.start]) fun _ => sane_start).trans ?_)
  · exact le_mean _ fun ω _ => le_iSup₂ (f := fun T (_ : Tabs a 0 .start ω T fun _ => none) => mean (run (p.serve (Direct.answer D a key)
      (St.start.real ω) >>= fun r => judge D a w r.1 r.2) T) fun r => ind r.1) _ (tabs_start ω)
  · rw [midWin]
    gcongr
    exact_mod_cast left_start
end RimeCapped.Levers.Any.Middle
