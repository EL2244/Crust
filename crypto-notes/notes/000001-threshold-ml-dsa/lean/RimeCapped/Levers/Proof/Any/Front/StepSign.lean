import RimeCapped.Levers.Proof.Any.Front.StepSignTags
/-! # Any T of N: Sign -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open RimeCapped.Mid (each_map_law)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G} {b h N Q : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' : Table D} {g : Dig}
  {u : Rec G} {S : Signers G} {sds : Fin G.ρ.T → Seed} {tags : Party G → Tag}

theorem sign_run {β : Type} (i : Party G) (s : Revealed G) (f : (Fin G.ρ.K → Option (Ready G.ρ × Bytes)) → β) :
    (Direct.sign D i g key s sds tags >>= fun r => pure (f r) : Step D β).run =
      (highs' D g s.S s.list sds).run >>= fun o => o.elim (pure none) fun pads => (tagged D i s.S s.vw tags).run >>= fun o =>
        o.elim (pure none) fun _ => each _ (fun j => (Direct.flag D i key s sds pads j).run) >>= fun r => pure (some (f r)) := by
  simp only [Direct.sign, bind_assoc, step_bind (highs' D g s.S s.list sds), step_bind (tagged D i s.S s.vw tags), lift_bind]
  rfl
/-- The outcome of the test on given coins. -/
def coined (D : Draws G) (x : Centre) (v : Option (Ready G.ρ × Bytes)) (c : D.Coins) : Option (Ready G.ρ × Bytes) :=
  v.filter fun v => G.ρ.admits v.1.I v.1.c ∧ D.accept (theta v.1.I v.1.c x v.1.y) c
theorem flag_eq (x : Centre) (v : Option (Ready G.ρ × Bytes)) : flag (D := D) x v = coined D x v <$> D.coins := by
  refine ext_mean fun φ => ?_
  rcases v with _ | v
  · simp [flag, coined]
  · by_cases c : G.ρ.admits v.1.I v.1.c <;> simp [flag, coined, c, Levers.Draws.laws, Option.filter]
theorem run_flag {X : Aimed G} {pads j c n} (σ : Secret G.ρ) (k : Hit T u pads j n (X.hit j)) (hn : T.rank u.last sds j = some n)
    (hc : T (cell (.draw σ.tk 2 j)) = some c) : run (Direct.flag D u.i key ⟨⟨u.seen σ S, u.lows, u.kept⟩, u.mu, u.live⟩ sds pads j).run T =
      .pure (coined D (key.rest u.i S) (u.target X j) c, T) := by
  rcases hl : u.live j with _ | S'
  · simp [Direct.flag, Rec.target, hl, need, coined, run_pure]
  rcases hb : u.kept j with _ | y
  · simp [Direct.flag, Rec.target, hl, hb, need, coined, run_pure]
  obtain ⟨hs, h1, h4⟩ := k S' hl y hb
  have h2 := run_listed h1
  have h3 : run (Code.ask D (.draw σ.tk 2 j)) T = .pure (c, T) := run_known hc
  have h5 : run (Code.ask D (.rank u.last sds j)) T = .pure (n, T) := run_known hn
  simp only [Direct.flag, Rec.seen, Rec.made, hl, hb, need_bind, Option.elim_some, lift_bind, test_bind]
  rw [listed] at h2
  rw [run_bind, h2, PMF.pure_bind, run_bind, h5, PMF.pure_bind, Rec.target, h4, chosen, hl, hb]
  dsimp only
  rcases Row.pick (fun m => (hs m).2) _ n with _ | m
  · rfl
  simp only [Option.elim_some]
  rw [run_bind, h3, PMF.pure_bind]
  dsimp only
  split_ifs with e <;> simp [coined, run_pure, e, Option.filter]

/-- If all tags were sent and all digests open, the view was aimed on these seeds. -/
theorem aimed_of (s : t.Sane) (H : Tabs a b t ω T T') (hg : t.gid = some g) (hu : u ∈ t.sessions) (h4 : 4 ≤ u.passed) (hS : u.S = some S) {pads}
    (hp : ∀ m, T.high g (S.at m) (sds m) = some ((u.list m).2, some (pads m))) (ht : ∀ l ∈ S.honest.erase u.i, t.tags (u.last, l, u.i) ≠ none) :
    ∃ X, t.aims u.last = some X ∧ X.seeds = sds ∧ ∀ j, ∃ n, T.rank u.last sds j = some n ∧ Hit T u pads j n (X.hit j) := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (((H.guards g hg).revealed u hu h4 S hS fun l hl => by
    by_cases c : l = u.i
    · exact ⟨u, hu, c.symm, h4, rfl⟩
    · exact s.tags _ _ _ (ht l (mem_erase.2 ⟨c, hl⟩))).resolve_right fun ⟨m, q⟩ => q _ _ (hp m))
  obtain ⟨⟨w, hw, w4, wl, wS, -, e⟩, -⟩ := s.aims _ X hX
  obtain ⟨p', ns, h1, h2⟩ := (H.aims g hg _ X hX).grows H.sub
  obtain ⟨e1, e2, e3, e4, e5⟩ := H.sound.last u hu w hw h4 w4 wl.symm
  obtain ⟨e6, e7, e8, e9, -⟩ := H.sound.view u hu w hw (by omega) (by omega) e1
  obtain rfl : S = X.S := Option.some.inj (hS.symm.trans (e6.trans wS))
  have k (m) := H.clean.high (hp m) (show T.high g (X.S.at m) (X.seeds m) = some ((u.list m).2, some (p' m)) by rw [e7, h1 m, e])
  obtain rfl : pads = p' := funext fun m => Option.some.inj (k m).2.2.2
  obtain rfl : sds = X.seeds := funext fun m => (k m).2.2.1
  refine ⟨X, hX, rfl, fun j => ⟨ns j, by have := (h2 j).1; rw [e] at this; exact wl ▸ this, fun S' hl y hy => ?_⟩⟩
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (((s.well w hw).live w4).2 j (by rw [← e4, show u.live j = some S' from hl]; rfl))
  obtain ⟨⟨-, c1⟩, c2⟩ := e5 j y hy y' hy'
  have := (h2 j).2 S' (by rw [e]; exact e4 ▸ hl) y' (by rw [e]; exact hy')
  rw [e] at this
  simpa only [e2, e3, e8, e9, c1, c2] using this

/-- The relation and the holders' state after the flags r. -/
theorem tabs_flagged (H : Tabs a b t ω T T') (hu : t.sessions[h]? = some u) (h4 : u.stage = 4 ∧ u.passed = 4) (w : Fin G.ρ.K → D.Coins) (r) :
    Tabs a (b + G.ρ.K) (flagged t h u S r) ω (puts G.ρ.K (fun j => cell (.draw (ω u.run).tk 2 j)) w T) T' := by
  have m := List.mem_of_getElem? hu
  have hn (j) : T (cell (.draw (ω u.run).tk 2 j)) = none := H.unread u (St.mem_all m) 2 j (.inr ⟨.inr h4.1, rfl⟩)
  have h1 := (H.toBase.drop hu).add_draws (u := { u with stage := 0 }) (St.mem_all (List.mem_of_getElem? (put_get hu _))) rfl 2 hn w
  have h2 := h1.put (put_get hu _) (u' := { u with stage := 5, passed := 5, ready := r }) ⟨rfl, rfl, rfl⟩ (by simp [h4.2]) (by simp [h4.2])
    (by simp [h4.2]) (fun g hg => by
      simpa [Own, Rec.seed, Rec.seed', Rec.nonces, Rec.pads, h4.2] using (H.own g hg u m).grows (Grows.puts hn w))
    (fun g hg => let k := H.shown g hg u m; ⟨fun _ => k.1 (by omega), fun _ => k.2 (by omega), fun _ => k.3 (by omega)⟩)
    fun _ _ c => by simp [Rec.Pending] at c
  rw [put_put] at h2
  refine ⟨h2.frame ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g hg => Guards.puts (c := fun j => .draw (ω u.run).tk 2 j) ⟨?_, ?_⟩ w (by simp),
    Seals.puts (c := fun j => .draw (ω u.run).tk 2 j) (H.seals.frame (t' := flagged t h u S r) ⟨rfl, rfl, rfl, rfl, rfl⟩) w⟩
  · exact (H.guards g hg).opened.put H.shape hu (u' := { u with stage := 5, passed := 5, ready := r }) rfl (fun _ => id) rfl (fun _ => by omega)
      ⟨rfl, rfl, rfl⟩ fun c => by omega
  · exact (H.guards g hg).revealed.put H.shape hu (u' := { u with stage := 5, passed := 5, ready := r }) rfl (fun _ => id) rfl
      fun _ => ⟨by omega, rfl, rfl, rfl⟩
theorem real_flagged (h4 : u.passed = 4) (hS : u.S = some S) (r) : (t.real ω).put h u.i (.flagged (u.seen (ω u.run) S) r) (t.books u.i) =
    (t.put h { u with stage := 5, passed := 5, ready := r }).real ω := by
  rw [← real_put', fill_five rfl (by exact hS)]
  simp [Rec.seen, Rec.made, Rec.seed, Rec.seed', Rec.nonces, Rec.pads, h4]

theorem below_sign (s : t.Sane) (H : Tabs a b t ω T T') (hg : t.gid = some g) (hu : t.sessions[h]? = some u) (h4 : u.stage = 4) (hS : u.S = some S)
    (hz : ¬ ∃ m, Covered t ω (cell (.high g (S.at m) (sds m)))) (hQ : b + G.ρ.T ≤ Q) (hN : t.count ≤ N) :
    Below (Ends a (b + G.ρ.T + G.ρ.K) t h u ω) (G.ρ.T * clash Q N + (2 ^ 256)⁻¹)
      (Direct.onSign D key h sds tags (t.real ω) u.i (u.fill (ω u.run))).run T (sign key t T' h u g sds tags) := by
  have m := List.mem_of_getElem? hu
  have p4 : u.passed = 4 := by have := (s.well u m).stage; omega
  rw [fill_four h4 hS, Direct.onSign, show (t.real ω).gid = some g from hg, need_bind, Option.elim_some, sign_run, sign, hS, Option.elim_some]
  refine (lockstep H (open_highs S u.list sds hz) hQ hN).bind ?_
  rintro ⟨o, U⟩ ⟨_, U'⟩ ⟨rfl, HU, hr, -⟩
  have no : Below (Ends (β := Fin G.ρ.K → Bool) a (b + G.ρ.T + G.ρ.K) t h u ω) 0 (pure none) U (pure (none, U')) := below_fail HU hu le_self_add
  rcases o with _ | pads
  · refine (no.weaken zero_le).congr rfl ?_
    cases t.aims u.last <;> simp [Option.filter]
  refine below_tagged _ (fun c => ?_) fun c => no.congr rfl ?_
  swap
  · have : ¬ ∀ x ∈ S.honest.erase u.i, t.tags (u.last, x, u.i) = some (tags x) := fun p => c fun l hl => (HU.seals.tags ..).trans (p l hl)
    cases t.aims u.last <;> simp only [Option.filter, this, false_and, and_false, decide_false] <;> rfl
  have ht : ∀ x ∈ S.honest.erase u.i, t.tags (u.last, x, u.i) = some (tags x) := fun l hl => (HU.seals.tags ..).symm.trans (c l hl)
  obtain ⟨X, hX, hs, ha⟩ := aimed_of s HU hg m p4.ge hS (mem_highs hr) fun l hl => by rw [ht l hl]; nofun
  have hn (j) : U (cell (.draw (ω u.run).tk 2 j)) = none := HU.unread u (St.mem_all m) 2 j (.inr ⟨.inr h4, rfl⟩)
  have inj : Injective fun j : Fin G.ρ.K => cell (G := G) (.draw (ω u.run).tk 2 j) := fun _ _ e => by simpa using e
  rw [hX, Option.filter_some, if_pos (by simpa [hs] using ht)]
  simp only [Option.elim_some, flag_eq, each_map_law, bind_map_left]
  refine Below.puts inj hn D.coins (fun _ c => c) (fun _ => (PMF.map_id _).symm) fun w => ?_
  refine (Below.pure (v := some _) (b := (some _, U')) ⟨rfl, tabs_flagged HU hu ⟨h4, p4⟩ w _⟩).congr ?_ rfl
  rw [run_bind, run_each_pure fun j => (ha j).elim fun _ c => run_flag (ω u.run) (c.2.grows (Grows.puts hn w)) (Grows.puts hn w _ _ c.1) (puts_self inj w j), PMF.pure_bind]
  simp only [show (t.real ω).books = t.books from rfl, real_flagged p4 hS]; rfl

theorem step_sign (h : ℕ) (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) : StepAt D a key (.sign h sds tags) := by
  intro t T' b Q N s hQ hN
  have hc : cost (.sign h sds tags : Move G) = G.N + 2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2) := rfl
  rw [hc] at hQ ⊢
  refine matches_take s h 4 (Direct.onSign D key h sds tags) (fun u g => sign key t T' h u g sds tags) le_self_add
    (fun _ _ v c => by cases v <;> first | rfl | simp [number] at c) fun u g hu h4 _ hg => ?_
  have w := s.well u (List.mem_of_getElem? hu)
  obtain ⟨S, -, hS, -⟩ := w.listed (by have := w.stage; omega)
  have hT := Signers.card_le S
  refine meets_plain (fun ω => ind (∃ m, Covered t ω (cell (.high g (S.at m) (sds m)))) + (G.ρ.T * clash Q N + (2 ^ 256)⁻¹)) ?_
    (fun ω T H => .unless _ fun hz => (below_sign s H hg hu h4 hS hz (by omega) (by omega)).mono (fun r r' c => ?_) le_rfl) ?_
  · have no {U : Table D} : All (fun r : Done D (Fin G.ρ.K → Bool) => ∀ v, r.1 = some v → v.2.count = t.count) (pure (none, U)) := .pure nofun
    exact All.elim no fun _ => .bind fun _ => .elim no fun _ => .bind fun _ => .pure fun _ e => by cases e; rfl
  · rcases r' with ⟨_ | v, U⟩ <;> exact ⟨c.1, c.2.mono (by omega)⟩
  · rw [mean_add_const, ← add_assoc, show t.tested (.sign h sds tags) = 1 from if_pos ⟨u, hu, h4⟩, Nat.cast_one, one_div]
    refine add_le_add (le_trans ?_ le_self_add) le_rfl
    exact (add_le_add_left (mean_covered_some s.shape (fun m => .high g (S.at m) (sds m)) (by omega)) _).trans (errors_mono (by omega) (by omega))
end RimeCapped.Levers.Any.Middle
