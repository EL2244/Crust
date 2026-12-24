import LargeTables.Proof.Engine.Ends.Base

/-! The public program in the worlds with no move, at a reply. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common SeedEngine Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} (fake : Bool) (ω : Omega G)

/-- The host of the public program, for one hidden value. -/
abbrev host (C C' : Finset G.H) (X : G.Profile) (fake : Bool) (ω : Omega G) := under ((world C C' fake false).host ω) (whole C C' X)

theorem mean_host (c : G.Call) (z : Pub G) (τ : Log G) (F : Call.Ans G c × Pub G × Log G → ℝ≥0∞) :
    mean (host C C' X fake ω c (z, τ)) F = mean (lawWith ((world C C' fake false).host ω) (whole C C' X c z) τ) fun r => F (r.1.1, r.1.2, r.2) := by
  rw [host, under, mean_map]
theorem mean_sends (i : G.H) (n : ℕ) (p : Past G) (s : Pub G) (τ : Log G) (F : (G.Sent × Pub G) × Log G → ℝ≥0∞) :
    mean (lawWith ((world C C' fake false).host ω) (sends i n p s) τ) F = let m := (p.as C' fake i).message ((s.snap p).table C C' ω.1) i
      F ((m, s.say i n m), τ ++ [⟨.send i p (s.snap p), m⟩]) := by
  rw [sends, mean_lawWith_map, mean_peek]
  simp only [world, answer, message, Bool.false_eq_true, false_and, if_false, mean_pure']
  rfl

theorem reply_le {i : G.H} {n : ℕ} {p : Past G} {z : Pub G} (τ : Log G) (e : G.Reply) (hp : z.runs i n = some (p, .live))
    (F : G.Sent × Pub G × Log G → ℝ≥0∞) (K : Option G.Live × Tab (Hash.Ans G) → ℝ≥0∞)
    (stop : ∀ s₁ τ', (s₁ = z ∨ Took X p.L (z.tested C i p e) e none s₁) → F (.stop, s₁.set i n p .stopped, τ') ≤ K (none, s₁.tab))
    (go : ∀ L s₁ τ₁, Took X p.L (z.tested C i p e) e (some L) s₁ → L.taken ≠ L.levels + 4 →
      let m := ((p.next L).as C' fake i).message ((z.snap p).table C C' ω.1) i
      F (m, (s₁.went C i n (p.next L)).say i n m, τ₁) ≤ K (some ((p.next L).as C' fake i), s₁.tab))
    (pass : ∀ L s₁ τ₁, Due p.L i e → Took X p.L (z.tested C i p e) e (some L) s₁ → L.taken = L.levels + 4 →
      mean (lawWith ((world C C' fake false).host ω) (passes i n (p.next L) (s₁.set i n (p.next L) .passed)) τ₁) (fun r => F (.stop, r.1, r.2)) ≤
        K (some ((p.next L).as C' fake i), s₁.tab)) :
    mean (host C C' X fake ω (.reply i n e) (z, τ)) F ≤
      mean (lawWith (ro (Hash.law G)) ((p.as C' fake i).take ((z.snap p).table C C' ω.1) i e) z.tab) K := by
  rw [mean_host, take_eq, due_as]
  simp only [whole, hp]
  by_cases d : Due p.L i e
  · rw [if_pos d, mean_lawWith_seq, mean_peek]
    simp only [world, answer, mean_pure']
    by_cases b : Tests (p.as C' fake i) ((z.snap p).table C C' ω.1) i e
    · rw [if_pos b, if_pos ⟨d, b⟩, takeAs_as, lawWith_map, mean_map, mean_lawWith_seq]
      refine serve_le (world C C' fake false) ω (takeAs p.L e) (z.tested C i p e) _ _ _ fun o s₁ h => ?_
      have k : Took X p.L (z.tested C i p e) e o s₁ := (took_of_path h).1
      cases o with
      | none => exact (mean_lawWith_pure ..).trans_le (stop s₁ _ (.inr k))
      | some L =>
        by_cases w : L.taken = L.levels + 4
        · simp only [if_pos w]
          rw [mean_lawWith_map]; exact pass L s₁ _ d k w
        · simp only [if_neg w]
          refine (mean_sends fake ω i n (p.next L) (s₁.went C i n (p.next L)) _ _).trans_le ?_
          have t : ((s₁.went C i n (p.next L)).snap (p.next L)).table C C' ω.1 = (z.snap p).table C C' ω.1 := by
            rw [k.frame]; simp only [Snap.table, Pub.snap, Past.next, k.next.1]; rfl
          simp only [t]
          exact go L s₁ _ k w
    · rw [if_neg b, if_neg fun h => b h.2, mean_lawWith_pure, mean_lawWith_pure]; exact stop z _ (.inl rfl)
  · rw [if_neg d, if_neg fun h => d h.1, mean_lawWith_pure, mean_lawWith_pure]; exact stop z _ (.inl rfl)

theorem mean_passes (i : G.H) (n : ℕ) (p : Past G) (s : Pub G) (τ : Log G) (F : Pub G × Log G → ℝ≥0∞) :
    mean (lawWith ((world C C' fake false).host ω) (passes i n p s) τ) F =
      let fin (s : Pub G) (τ : Log G) := let r := if fake then s.outs i p.L.now else p.L.outs ((s.snap p).table C C' ω.1) i
        F (s.kept i n p r, τ ++ [⟨.result i p (s.snap p) (s.made p.L.now), r⟩])
      if s.first p.L.rid = none then mean (answer C C' fake false ω (.first p.L.prog (s.snap p) (s.given p.L.prog))) fun m =>
        fin (s.opened p m) (τ ++ [⟨.first p.L.prog (s.snap p) (s.given p.L.prog), m⟩]) else fin s τ := by
  rw [passes, mean_lawWith_seq]
  by_cases f : s.first p.L.rid = none
  · simp only [if_pos f]
    rw [mean_lawWith_map, mean_peek]
    refine congrArg _ (funext fun m => ?_)
    rw [mean_lawWith_seq, mean_peek]
    simp only [world, answer, mean_pure', mean_lawWith_pure]; rfl
  · simp only [if_neg f]
    rw [mean_lawWith_pure, mean_lawWith_seq, mean_peek]
    simp only [world, answer, mean_pure', mean_lawWith_pure]; rfl

theorem start_eq {i : G.H} {x : G.Name} {y : G.Request} (priv : G.Priv) {z : Pub G} (τ : Log G) (hx : X x = some y)
    (hc : z.salts.newest i = some (y.salt i) ∧ ∀ ρ w, (y.prog.given i z.store (z.memory i) ρ w).isSome)
    (F : Option (G.Dg × G.Sent) × Pub G × Log G → ℝ≥0∞) :
    mean (host C C' X fake ω (.start i x priv) (z, τ)) F = mean (ro (Hash.law G) (.name x) z.tab) fun r =>
      let p := z.born C' i y r.1 priv; let s := Pub.begun { z with tab := r.2, clash := z.clash ∨ Clash X z.tab (.name x) r.1 } i p
      let m := (p.as C' fake i).message ((s.snap p).table C C' ω.1) i
      F (some (r.1, m), s.say i (z.salts.count i) m, τ ++ [⟨.send i p (s.snap p), m⟩]) := by
  rw [mean_host]
  simp only [whole, hx]
  rw [if_pos hc, mean_lawWith_seq, mean_ask]
  refine congrArg _ (funext fun r => ?_)
  simp only []
  rw [mean_lawWith_seq, mean_sends]
  simp only [mean_lawWith_pure]; rfl

/-- The mean over a run of the public program, host by host. -/
theorem avg_eq {α : Type} (A : Prog G.Call (Call.Ans G) α) (φ : Omega G → α → Pub G → Log G → ℝ≥0∞) :
    avg C C' X fake false A φ = mean (unif (Omega G)) fun ω => mean (lawWith (host C C' X fake ω) A ({}, [])) fun r => φ ω r.1 r.2.1 r.2.2 := by
  simp only [avg, Peeks.World.run, mean_bind, mean_map, looks, mean_lawWith_serve]; rfl
theorem host_step {c : G.Call} {s : Pub G × Log G} (h : Reach C C' X s.1 s.2) : ∀ r ∈ (host C C' X fake ω c s).support,
    Reach C C' X r.2.1 r.2.2 ∧ Later s.1 r.2.1 ∧ s.2 <+: r.2.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have p : Peeks.Path (whole C C' X c s.1) s.2 w.1 w.2 := fun e => ends_support _ ω e w hw ⟨rfl, rfl⟩
  exact ⟨.step c h p, (step_of_path p).grows, p.prefix⟩

end LargeTables.Engine.Ends
