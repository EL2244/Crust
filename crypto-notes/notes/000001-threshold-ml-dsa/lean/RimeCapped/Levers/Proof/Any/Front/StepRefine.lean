import RimeCapped.Levers.Proof.Any.Front.StepRefineLaw
/-! # Any T of N: the step Refine -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open RimeCapped.Mid (each_map_law)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G} {b h N Q : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' : Table D} {g : Dig} {u : Rec G}
  {S : Signers G} {sds : Fin G.ρ.T → Seed} {es : Fin G.ρ.K → Option (Fin G.ρ.J)} {lows : Fin G.ρ.T → LowPads G.ρ}

namespace Refine
/-- If the view was joined, seeds that pass the test are those of the team, with its sums and keys. -/
theorem team (s : t.Sane) (H : Base a b t ω T T') (hg : t.gid = some g) (m : u ∈ t.sessions) (h2 : 2 ≤ u.passed) (hS : u.S = some S)
    (hl : ∀ n, T'.low g (S.at n) (sds n) = some ((u.list n).1, some (lows n))) : ∀ J ∈ t.joined u.vw, J.seeds = sds ∧
      ∀ j, T'.order u.vw sds j = some (J.keys j) ∧ J.x j = low (u.sums j) - ∑ n, lows n j ∧ J.os = G.ρ.offsets u.pk u.file := by
  intro J hJ
  obtain ⟨j1, j2, pads, j3, j4⟩ := H.joined g hg _ J hJ
  obtain ⟨S', s1, s2, -⟩ := (H.shown g hg u m).opened h2
  cases hS.symm.trans s1
  obtain ⟨e1, e2, e3, e4⟩ := H.clean'.view s2 j1
  obtain ⟨⟨v, hv, v1, -, -, -, -, v2, -⟩, -⟩ := s.joined _ J hJ
  have os : J.os = G.ρ.offsets u.pk u.file := by rw [Joined.os, ← v2, H.keyed v hv v1, H.keyed u m h2, e4]
  have e (n) := H.clean'.low (hl n) (e1 ▸ e2 ▸ j3 n)
  obtain rfl : sds = J.seeds := funext fun n => (e n).2.2.1
  obtain rfl : lows = pads := funext fun n => Option.some.inj (e n).2.2.2
  exact ⟨rfl, fun j => ⟨j2 j, e3 ▸ j4 j, os⟩⟩
/-- The relation after the step. -/
theorem tabs_refined {c : Fin G.ρ.K → Option (Vec 6 Fq × G.ρ.Places)} {vw : Dig} (H : Tabs a b t ω T T') (hg : t.gid = some g)
    (hu : t.sessions[h]? = some u) (hs : u.stage = 2) (hp : u.passed = 2) (hS : u.S = some S)
    (hl : ∀ n, T'.low g (S.at n) (sds n) = some ((u.list n).1, some (lows n)))
    (hc : ∀ j, Ordered (G.ρ.offsets u.pk u.file) T' u.vw sds j (low (u.sums j) - ∑ n, lows n j) (es j) (c j)) (hv : T'.view2 u.vw sds es = some vw)
    (w : Fin G.ρ.K → D.Coins) : let r := fun j => coined D a.2 (u.y j) (c j) (w j)
    Tabs a (b + G.ρ.K) (t.put h (u.refined sds es lows r (padded r (ω u.run).fine) vw)) ω
      (puts G.ρ.K (fun j => cell (.draw (ω u.run).tk 1 j)) w T) T' := by
  intro r
  have m := List.mem_of_getElem? hu
  have un : ∀ (n : Fin 3) j, n ≠ 0 → T (cell (.draw (ω u.run).tk n j)) = none := fun n j hn => H.unread u (St.mem_all m) n j (.inl ⟨.inr hs, hn⟩)
  have gr := Grows.puts (c := fun j => cell (.draw (ω u.run).tk 1 j)) (fun j => un 1 j (by decide)) w
  have hu' := put_get hu { u with stage := 0 }
  have H1 := (H.toBase.drop hu).add_draws (u := { u with stage := 0 }) (St.mem_all (List.mem_of_getElem? hu')) rfl 1 (fun j => un 1 j (by decide)) w
  have H2 := H1.put hu' (u' := u.refined sds es lows r (padded r (ω u.run).fine) vw) ⟨rfl, rfl, rfl⟩ (by simp [Rec.refined, hp])
    (fun c => by simp [hp] at c) (fun _ => by simp [Rec.refined]) (fun g' hg' => ?_) (fun g' hg' => ?_) fun n j c => ?_
  · rw [put_put] at H2
    refine ⟨H2, fun g' hg' => ?_, (H.seals.puts (c := fun j => .draw (ω u.run).tk 1 j) w).frame (t := t) (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩
    have k := (H.guards g' hg').puts (c := fun j => .draw (ω u.run).tk 1 j) w fun _ _ _ => ⟨nofun, nofun⟩
    exact ⟨k.opened.put H.shape hu rfl (fun _ => id) rfl (fun _ => hp.ge) ⟨rfl, rfl, rfl⟩ fun _ c => by omega,
      k.revealed.put H.shape hu rfl (fun _ => id) rfl fun c => by simp [Rec.refined] at c⟩
  · have := (H.own g' hg' u m).grows gr
    simp only [Own, Rec.seed, Rec.seed', Rec.nonces, Rec.pads, hp, fines_padded] at this ⊢
    exact this
  · cases hg.symm.trans hg'
    refine ⟨fun _ => (H.shown g hg u m).opened hp.ge, fun _ S' e => ?_, fun c => by simp [Rec.refined] at c⟩
    cases hS.symm.trans e
    refine ⟨hv, hl, fun j k hk => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    rcases he : es j with _ | e
    · rw [(hc j).1 he] at hy; cases hy
    obtain ⟨keys, p, q⟩ := (hc j).2 e he
    exact ⟨e, he, keys, p, q.symm.trans hy⟩
  · obtain rfl : n = 2 := by simpa [Rec.Pending, Rec.refined] using c
    exact (puts_other _ fun j' => by simp).trans (un 2 j (by decide))

/-- The step of the holder against the step of the middle game with the holder's pads. -/
theorem early (st : t.Sane) (H : Tabs a b t ω T T') (hg : t.gid = some g) (hu : t.sessions[h]? = some u) (hs : u.stage = 2) (hp : u.passed = 2)
    (hlast : u.last = u.vw) (hS : u.S = some S) {b' : ℕ} (hb : b + G.ρ.T + G.ρ.K + 1 + G.ρ.K ≤ b') (hQ : b' ≤ Q) (hN : t.count ≤ N) :
    Below (Ends a b' t h u ω) (ind (∃ n, Covered t ω (cell (.low g (S.at n) (sds n)))) + (G.ρ.T + G.ρ.K + 1 : ℕ) * clash Q N)
      (Direct.onRefine D a h sds es (t.real ω) u.i (u.fill (ω u.run))).run T
      (stepWith a t T' h u g S sds es fun r => pure (padded r (ω u.run).fine)) := by
  have m := List.mem_of_getElem? hu
  rw [fill_two hs hS, refine_run (t.real ω) hg]
  refine Below.unless _ fun c => ?_
  refine ((lockstep H (open_lows S u.list sds c) (Q := Q) (by omega) hN).bind (e' := G.ρ.K * clash Q N + (1 : ℕ) * clash Q N) ?_).weaken
    (by push_cast; exact le_of_eq (by ring))
  rintro ⟨o, U⟩ ⟨o', U'⟩ ⟨rfl, HU, -, hU⟩
  rcases o with _ | lows
  · exact (Below.pure ⟨rfl, (HU.lose hu).mono (by omega)⟩).weaken zero_le
  have hl := mem_lows hU
  have tm := team st HU.toBase hg m hp.ge hS hl
  simp only [Option.elim_some]
  rw [if_pos fun J hJ => (tm J hJ).1]
  refine .early (sets (D := D) t u sds es lows) ((lockstep HU open_sets (Q := Q) (by omega) hN).bind ?_)
  rintro ⟨c, V⟩ ⟨_, V'⟩ ⟨rfl, HV, -, hV⟩
  have hc := mem_sets (fun J hJ => (tm J hJ).2) _ hV
  refine .early (Code.ask D (.view2 u.vw sds es)) (((lockstep HV (open_ask not_covered_view2) (Q := Q) (by omega) hN).bind (e' := 0) ?_).weaken
    (add_zero _).le)
  rintro ⟨vw, W⟩ ⟨_, W'⟩ ⟨rfl, HW, -, hW⟩
  obtain ⟨g2, hv⟩ := mem_run_call hW
  have g1 := run_grows _ _ _ hV
  have inj : Injective fun j : Fin G.ρ.K => cell (G := G) (.draw (ω u.run).tk 1 j) := fun _ _ e => by simpa using e
  have un : ∀ j, W (cell (.draw (ω u.run).tk 1 j)) = none := fun j => HW.unread u (St.mem_all m) 1 j (.inl ⟨.inr hs, by decide⟩)
  simp only [outcome_eq, PMF.pure_bind]
  rw [each_map_law, show ∀ (f : (Fin G.ρ.K → D.Coins) → _) p, f <$> p = PMF.map f p from fun _ _ => rfl, PMF.bind_map]
  refine Below.puts inj un D.coins (fun _ v => v) (fun _ => (PMF.map_id _).symm) fun w => ?_
  have gr := HW.toBase.sub.trans (Grows.puts un w)
  set s : Opened G := u.seen (ω u.run) S with hsd
  have sy : s.y = u.y := by simp [hsd, Rec.seen, Rec.made, Rec.nonces, hp]
  have sf : s.fine = (ω u.run).fine := by simp [hsd, Rec.seen, Rec.made, Rec.pads, hp]
  have sv : s.vw = u.vw := hlast
  let r := fun j => coined D a.2 (u.y j) (c j) (w j)
  have loop := run_each_pure (f := fun j => (Direct.finer D a.2 s lows sds es j).run) (v := fun j => (r j).map (shown s j))
    fun j => sy ▸ run_finer (s := s) (by rw [sv]; exact ((hc j).grows g2).grows gr) (puts_self inj w j)
  have rec' : (u.refined sds es lows r (padded r (ω u.run).fine) vw).fill (ω u.run) =
      .refined ⟨{ s with vw := vw }, lows, fun j => ((r j).map (shown s j)).map (·.2)⟩ := by
    rw [fill_three (u := u.refined sds es lows r (padded r (ω u.run).fine) vw) rfl hS]
    simp only [Rec.seen, Rec.made, Rec.seed, Rec.seed', Rec.nonces, Rec.pads, fines_padded, Option.map_map, hsd, hp]
    rfl
  refine (Below.pure (v := some (fun j => ((r j).map (shown s j)).map (·.1), (t.real ω).put h u.i
    (.refined ⟨{ s with vw := vw }, lows, fun j => ((r j).map (shown s j)).map (·.2)⟩) (t.books u.i)))
    (b := tail t h u sds es lows r (padded r (ω u.run).fine) (vw, W')) (And.intro ?_ ?_)).congr ?_ (PMF.pure_bind _ _)
  · rw [← rec']
    refine congrArg some (Prod.ext (funext fun j => ?_) (real_put' (u.refined sds es lows r (padded r (ω u.run).fine) vw)))
    rcases hr : r j with _ | y <;> simp [padded, shown, hr, sf]
  · exact (tabs_refined HW hg hu hs hp hS (fun n => g2 _ _ (g1 _ _ (hl n))) (fun j => (hc j).grows g2) hv w).mono (by omega)
  · rw [run_bind, loop, PMF.pure_bind, run_bind, sv]
    exact (congrArg (PMF.bind · _) (run_known (gr _ _ hv))).trans (PMF.pure_bind _ _)
end Refine

theorem step_refine (h sds es) : StepAt D a key (.refine h sds es) := by
  intro t T' b Q N s hQ hN
  have hc : cost (G := G) (.refine h sds es) = G.N + 2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2) := rfl
  rw [hc] at hQ ⊢
  have hN' : t.count ≤ N := le_self_add.trans hN
  refine matches_take s h 2 (Direct.onRefine D a h sds es) (fun u g => refine a t T' h u g sds es) le_self_add
    (fun _ _ v c => by cases v <;> first | rfl | simp [number] at c) fun u g hu hs _ hg => ?_
  have w := s.well u (List.mem_of_getElem? hu)
  have hp : u.passed = 2 := by have := w.stage; omega
  obtain ⟨S, -, hS, -⟩ := w.listed hp.ge
  have hT := Signers.card_le S
  refine ⟨Refine.refine_count, _, _, fun ω T H => Refine.early (Q := Q) s H hg hu hs hp (w.two hp) hS (by omega) hQ hN',
    fun Φ hΦ => (Refine.late s.shape hu hS Φ hΦ).le, ?_⟩
  rw [mean_add_const]
  refine (add_le_add_left (mean_covered_some s.shape (fun n => .low g (S.at n) (sds n)) hN') _).trans ?_
  exact (errors_mono (by omega) (by omega)).trans (le_self_add.trans le_self_add)
end RimeCapped.Levers.Any.Middle
