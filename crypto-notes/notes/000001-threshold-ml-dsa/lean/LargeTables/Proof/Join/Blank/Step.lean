import LargeTables.Proof.Join.Blank.Fam

/-! # Each turn keeps the comparison -/
noncomputable section
namespace LargeTables.Run.Blank.Case
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open scoped ENNReal
variable {c : Case}

variable (c) in
abbrev Cmp {β : Type} := Compare (β := β) (unif Narrow) (unif Wide) (c.Reached c.S) c.Held (fun u => ¬ c.Live u) c.Fam
variable {s : Narrow → Right c.F} {t : Wide → Right c.F} {k : ℝ≥0∞} {x : Move' c.F} {G G' : x.Ans × Right c.F → ℝ≥0∞}
variable (H₀ : c.Facts)
include H₀

theorem weight_le {s' : Narrow → Right c.F} (h : ∀ j, c.Idle s' j → c.Idle s j) :
    rateSums * ∏ j with c.Idle s' j, rate c.F c.C' j ≤ rateSums * ∏ j with c.Idle s j, rate c.F c.C' j :=
  mul_le_mul_right (prod_le_prod_of_subset_of_one_le' (fun j => by simpa using h j) fun j _ _ => H₀.rate j) _

theorem step_sourced (f : c.Fam s t k) (i : ∀ μ, c.Reached c.S (s μ)) (i' : ∀ b, c.Held (t b)) (l : ∀ μ, c.Live (s μ)) (src : c.Sourced x (s 0) (t 0))
    (cmp : c.Cmp G G') : mean (unif Narrow) (fun μ => mean (c.turn c.S x (s μ)) G) ≤ k * mean (unif Wide) fun b => mean (c.turn c.B x (t b)) G' := by
  obtain ⟨Ω, Ω', ω, ω', Rel, φ, φ', cp, H⟩ := src
  rcases f with ⟨hd, a, e, fr, wt⟩ | ⟨μ₀, b₀, u, v, rfl, rfl, a, st, tied, ps, wt⟩
  · have p μ b : c.Pair' (val μ) (val b) (s μ) (t b) := ⟨(a μ b).1, (a μ b).2, i μ, (i' b).1, l μ, (i' b).2⟩
    have H μ b := H _ _ _ _ _ _ _ _ (p μ b) (p μ 0) (p 0 b) fun n => (n (e μ)).elim
    simp only [fun μ => (H μ 0).1, fun b => (H 0 b).2.1, mean_map]
    refine of_source cp (one_mul k).le (fun w μ => φ w (s μ)) (fun w b => φ' w (t b)) cmp fun w w' r hw hw' => ?_
    have E μ b := (H μ b).2.2 w w' r hw hw'
    have idle j (h : c.Idle (fun μ => (φ w (s μ)).2) j) : c.Idle s j := fun μ => (E μ 0).1.idle j (h μ)
    refine ⟨fun μ => (c.keepsS (i μ) (by rw [(H μ 0).1]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩)).1,
      fun b => c.keepsB (i' b) (by rw [(H 0 b).2.1]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨w', hw', rfl⟩), (φ' w' (t 0)).1, fun μ => (E μ 0).1.answer,
      fun b => (E 0 b).1.answer.symm.trans (E 0 0).1.answer, .inl ⟨hd, fun μ b => ⟨(E μ b).1.alike, (E μ b).1.stock⟩, fun μ => (E μ 0).2 (e μ), fun j h =>
        ⟨fun μ μ' q => by simp only [(fr j (idle j h)).1 μ μ' q], fun b b' q => by simp only [(fr j (idle j h)).2 b b' q]⟩, (weight_le H₀ idle).trans wt⟩⟩
  · have p : c.Pair' μ₀ b₀ u v := ⟨a, st, i 0, (i' 0).1, l 0, (i' 0).2⟩
    have H := H _ _ _ _ _ _ _ _ p p p fun _ => tied
    simp only [H.1, H.2.1, mean_map]
    refine of_source cp (one_mul k).le (fun w _ => φ w u) (fun w _ => φ' w v) cmp fun w w' r hw hw' => ?_
    have E := (H.2.2 w w' r hw hw').1
    have m : φ w u ∈ (c.turn c.S x u).support := by rw [H.1]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩
    have r' := (c.keepsS (i 0) m).1
    have gr := Reach.grows c.ok (rewrites_setKey c.key) (i 0) (c.movesS (i 0) _ m)
    refine ⟨fun _ => r', fun _ => c.keepsB (i' 0) (by rw [H.2.1]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨w', hw', rfl⟩), _, fun _ => E.answer, fun _ => rfl,
      .inr ⟨μ₀, b₀, _, _, rfl, rfl, E.alike, E.stock, fun g o g₂ h => ?_, ps.imp id fun ⟨g, o, g₂, h⟩ => ⟨g, o, g₂, passed_grows gr h⟩, wt⟩⟩
    rcases ps with ps | ⟨g', o', g₂', h'⟩
    · exact (no_second r' ps h).elim
    · rw [(Reach.one_second c.ok r' h (passed_grows gr h')).2.2]; exact tied g' o' g₂' h'

theorem step_opens (f : c.Before s t k) (i : ∀ μ, c.Reached c.S (s μ)) (i' : ∀ b, c.Held (t b)) (l : ∀ μ, c.Live (s μ)) (o : c.Opens x (s 0))
    (cmp : c.Cmp G G') : mean (unif Narrow) (fun μ => mean (c.turn c.S x (s μ)) G) ≤ k * mean (unif Wide) fun b => mean (c.turn c.B x (t b)) G' := by
  obtain ⟨hd, a, e, -, w⟩ := f
  obtain ⟨j, n, g, y, l₀, o₁, g₂, rfl, h₁, h₂, h₃⟩ := id o
  have := H₀.sums_coupled (c.W g₂) (fun μ => mean (c.turn c.S (.collect j n) (s μ)) G) (fun b => mean (c.turn c.B (.collect j n) (t b)) G')
    (fun _ => mean_le_one _ cmp.1) fun μ b r => ?_
  · rw [add_zero] at this
    exact this.trans (mul_le_mul_left ((le_mul_of_one_le_right' (one_le_prod' fun j _ => H₀.rate j)).trans w) _)
  have p : c.Pair' (val μ) (val b) (s μ) (t b) := ⟨(a μ b).1, (a μ b).2, i μ, (i' b).1, l μ, (i' b).2⟩
  obtain ⟨j', n', g', y', l', o', g₂', ex, k₁, k₂, k₃⟩ := opens_of (a 0 b).1 (a μ b).1 o
  obtain ⟨rfl, rfl⟩ : j = j' ∧ n = n' := by simpa using ex
  obtain rfl : g₂ = g₂' := by
    have := (a 0 b).1.funcs.passed.trans (a μ b).1.funcs.passed.symm
    rw [this, k₃] at h₃; exact (Option.some.inj h₃).symm
  have ps : Passed (s μ).1.2 (.second g' y') g₂ := Holds.passed (i μ).1 ⟨n, (i μ).2.runs j n _ k₁, k₃⟩
  have tied : Tied c.key.2 c.W (val μ) (val b) (s μ).1.2 := fun g o d h => by rw [(Reach.one_second c.ok (i μ) h ps).2.2]; exact r
  obtain ⟨z, z', e₁, e₂, E, -⟩ := H₀.collect p (fun _ h => by rw [k₂] at h; cases h) fun _ => tied
  have m : z ∈ (c.turn c.S (.collect j n) (s μ)).support := by simp [e₁]
  have r' := (c.keepsS (i μ) m).1
  have gr := Reach.grows c.ok (rewrites_setKey c.key) (i μ) (c.movesS (i μ) _ m)
  have := cmp.2.2 z.1 (fun _ => z.2) (fun _ => z'.2) 1 (.inr ⟨val μ, val b, _, _, rfl, rfl, E.alike, E.stock, fun g o d h => by
    rw [(Reach.one_second c.ok r' h (passed_grows gr ps)).2.2]; exact r, .inr ⟨_, _, _, passed_grows gr ps⟩, le_rfl⟩) (fun _ => r')
    fun _ => c.keepsB (i' b) (by simp [e₂])
  simp only [mean_const, one_mul] at this
  rw [e₁, e₂, mean_pure, mean_pure]
  rwa [show (z.1, z'.2) = z' by rw [E.answer]] at this

theorem step_joins {j y} {G G' : Option (c.F.Dg × ℕ) × Right c.F → ℝ≥0∞} (f : c.Before s t k) (i : ∀ μ, c.Reached c.S (s μ)) (i' : ∀ b, c.Held (t b))
    (l : ∀ μ, c.Live (s μ)) (o : c.Joins (.start j (.first, y)) (s 0)) (cmp : c.Cmp G G') :
    mean (unif Narrow) (fun μ => mean (c.turn c.S (.start j (.first, y)) (s μ)) G) ≤ k * mean (unif Wide) fun b => mean (c.turn c.B (.start j (.first, y)) (t b)) G' := by
  obtain ⟨hd, a, e, fr, w⟩ := f
  have p μ b : c.Pair' (val μ) (val b) (s μ) (t b) := ⟨(a μ b).1, (a μ b).2, i μ, (i' b).1, l μ, (i' b).2⟩
  obtain ⟨φ, φ', H⟩ := H₀.joins (p 0 0) o
  have H μ b := H _ _ _ _ _ _ _ _ (p μ b) (p μ 0) (p 0 b)
  have idle : c.Idle s j := by
    obtain ⟨j', y', ex, -, -, h, -⟩ := o
    obtain rfl : j = j' := by injection ex
    exact fun μ => bare_idle (((a 0 0).1.homes.stage j).trans ((a μ 0).1.homes.stage j).symm) h
  have off {n} {m m' : Fin 12 → Fin n} (q : ∀ i, Leads c.F c.C' (.inr i) j → m i = m' i) (z : c.F.setting.Priv) : setSums c.C' j (val m) z = setSums c.C' j (val m') z := by
    simp only [setSums, val]; congr 2 <;> funext i <;> split_ifs with h <;> simp [q i, *]
  have e₁ : mean (unif Narrow) (fun μ => mean (c.turn c.S (.start j (.first, y)) (s μ)) G) =
      mean (unif Narrow) fun μ => mean masks fun z => G (φ (setSums c.C' j (val μ) z) (s μ)) := by
    rw [← H₀.redraw (fun i => Leads c.F c.C' (.inr i) j) (fun μ μ' => mean masks fun z => G (φ (setSums c.C' j (val μ') z) (s μ))) fun m m' n n' q q' => by
      simp only [(fr j idle).1 m m' q, off q']]
    refine mean_congr _ fun μ _ => ?_
    rw [(H μ 0).1, mean_map]; conv_lhs => rw [H₀.masks_split j]
    simp only [mean_bind, mean_map]; rfl
  have e₂ : mean (unif Wide) (fun b => mean (c.turn c.B (.start j (.first, y)) (t b)) G') =
      mean (unif Wide) fun b => mean (c.wideR j) fun z => G' (φ' (setSums c.C' j (val b) z) (t b)) := by
    rw [← H₀.redraw (fun i => Leads c.F c.C' (.inr i) j) (fun b b' => mean (c.wideR j) fun z => G' (φ' (setSums c.C' j (val b') z) (t b))) fun m m' n n' q q' => by
      simp only [(fr j idle).2 m m' q, off q']]
    refine mean_congr _ fun b _ => ?_
    rw [(H 0 b).2.1, mean_map, H₀.widened_split j]
    simp only [mean_bind, mean_map]; rfl
  rw [e₁, e₂]
  refine of_source (k' := rateSums * ∏ i ∈ ({i | c.Idle s i} : Finset _).erase j, rate c.F c.C' i) (H₀.masks_coupled j)
    (le_trans (by rw [mul_left_comm, mul_prod_erase _ (rate c.F c.C') (by simpa using idle)]) w)
    (fun z μ => φ (setSums c.C' j (val μ) z) (s μ)) (fun z b => φ' (setSums c.C' j (val b) z) (t b)) cmp fun z z' r hz hz' => ?_
  have E μ b := (H μ b).2.2 _ _ (r (val μ) (val b))
  have back i (h : c.Idle (fun μ => (φ (setSums c.C' j (val μ) z) (s μ)).2) i) : c.Idle s i ∧ i ≠ j :=
    ⟨fun μ => (E μ 0).1.idle i (h μ), fun q => (E 0 0).2.1 (q ▸ h 0)⟩
  have apart {i} (h : i ≠ j) {n} {m m' : Fin 12 → Fin n} (q : ∀ k, ¬ Leads c.F c.C' (.inr k) i → m k = m' k) (k) (hk : Leads c.F c.C' (.inr k) j) : m k = m' k :=
    q k fun hi => h (WithTop.coe_injective (Eq.trans (Eq.symm hi) hk))
  refine ⟨fun μ => (c.keepsS (x := .start j (.first, y)) (i μ) ?_).1, fun b => c.keepsB (x := .start j (.first, y)) (i' b) ?_, (φ' (setSums c.C' j (val 0) z') (t 0)).1, fun μ => (E μ 0).1.answer,
    fun b => (E 0 b).1.answer.symm.trans (E 0 0).1.answer, .inl ⟨hd, fun μ b => ⟨(E μ b).1.alike, (E μ b).1.stock⟩, fun μ => (E μ 0).2.2 (e μ), fun i h =>
      ⟨fun μ μ' q => by simp only [(fr i (back i h).1).1 μ μ' q, off (apart (back i h).2 q)],
        fun b b' q => by simp only [(fr i (back i h).1).2 b b' q, off (apart (back i h).2 q)]⟩,
      mul_le_mul_right (prod_le_prod_of_subset_of_one_le' (fun i h => mem_erase.2 ⟨(back i (mem_filter.1 h).2).2, mem_filter.2 ⟨mem_univ _, (back i (mem_filter.1 h).2).1⟩⟩) fun j _ _ => H₀.rate j) _⟩⟩
  · rw [(H μ 0).1, PMF.mem_support_map_iff]
    exact ⟨_, by rw [H₀.masks_split j]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨μ, by simp, (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩⟩, rfl⟩
  · rw [(H 0 b).2.1, PMF.mem_support_map_iff]
    exact ⟨_, by rw [H₀.widened_split j]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, by simp, (PMF.mem_support_map_iff _ _ _).2 ⟨z', hz', rfl⟩⟩, rfl⟩

omit H₀ in
/-- The reference pair of a family. -/
theorem Fam.pair (f : c.Fam s t k) (i : ∀ μ, c.Reached c.S (s μ)) (i' : ∀ b, c.Held (t b)) (l : ∀ μ, c.Live (s μ)) : ∃ μ b, c.Pair' μ b (s 0) (t 0) := by
  rcases f with ⟨-, a, -⟩ | ⟨μ, b, u, v, rfl, rfl, a, st, -⟩
  exacts [⟨_, _, (a 0 0).1, (a 0 0).2, i 0, (i' 0).1, l 0, (i' 0).2⟩, ⟨μ, b, a, st, i 0, (i' 0).1, l 0, (i' 0).2⟩]

theorem step_turn (f : c.Fam s t k) (i : ∀ μ, c.Reached c.S (s μ)) (i' : ∀ b, c.Held (t b)) (cmp : c.Cmp G G') :
    mean (unif Narrow) (fun μ => mean (c.turn c.S x (s μ)) G) ≤ k * mean (unif Wide) fun b => mean (c.turn c.B x (t b)) G' := by
  by_cases l : ∀ μ, ¬ c.Live (s μ)
  · exact of_dead (h := c.turn c.S) (I := c.Reached c.S) (Dead := fun u => ¬ c.Live u) (fun _ _ h _ hr => c.keepsS h hr) i l cmp _
  replace l : ∀ μ, c.Live (s μ) := by
    obtain ⟨μ₀, l⟩ := Classical.not_forall_not.1 l
    rcases f with ⟨hd, a, e, -⟩ | ⟨μ, b, u, v, rfl, -⟩
    exacts [fun μ => live_of (a μ₀ 0).1 (a μ 0).1 (i μ₀) (i μ) hd (e μ) l, fun _ => l]
  obtain ⟨μ, b, p⟩ := f.pair i i' l
  have go := fun src => step_sourced H₀ f i i' l src cmp
  match x, G, G', cmp, go with
  | .start j y, G, G', cmp, go =>
    by_cases o : c.Joins (.start j y) (s 0)
    · rcases f with f | ⟨_, _, u, v, rfl, -, -, -, -, ps, -⟩
      · obtain ⟨j', y', ex, -⟩ := id o
        obtain ⟨rfl, rfl⟩ : j = j' ∧ y = (.first, y') := by simpa using ex
        exact step_joins H₀ f i i' l o cmp
      · exact (not_joins (i 0) ps o).elim
    · exact go (H₀.start p o)
  | .collect j n, G, G', cmp, go =>
    by_cases st : ∃ k, (s 0).1.1.stage j = .stored k
    · exact go (H₀.items p st.choose_spec)
    by_cases o : c.Opens (.collect j n) (s 0) ∧ c.Before s t k
    · exact step_opens H₀ o.2 i i' l o.1 cmp
    rcases f with f | ⟨μ₀, b₀, u, v, rfl, rfl, a, sk, tied, ps, w⟩
    · refine go (c.sourced_of_plain fun μ' b' u v μ₁ b₁ q q₁ _ => ?_)
      have no : ¬ c.Opens (.collect j n) u := fun h => o ⟨opens_of q₁.alike p.alike h, f⟩
      exact ⟨fun h => no h.1, H₀.collect q (fun k h => st ⟨k, bare_stored ((q₁.alike.homes.stage j).trans (p.alike.homes.stage j).symm) h⟩) fun h => (no h).elim⟩
    · have q : c.Pair' μ₀ b₀ u v := ⟨a, sk, i 0, (i' 0).1, l 0, (i' 0).2⟩
      obtain ⟨z, z', e₁, e₂, E, -⟩ := H₀.collect (n := n) q (fun k h => st ⟨k, h⟩) fun _ => tied
      have m : z ∈ (c.turn c.S (.collect j n) u).support := by simp [e₁]
      have r' := (c.keepsS (i 0) m).1
      have gr := Reach.grows c.ok (rewrites_setKey c.key) (i 0) (c.movesS (i 0) _ m)
      have := cmp.2.2 z.1 (fun _ => z.2) (fun _ => z'.2) k (.inr ⟨μ₀, b₀, _, _, rfl, rfl, E.alike, E.stock, fun g o d h => by
        rcases ps with ps | ⟨g', o', d', h'⟩
        · exact (no_second r' ps h).elim
        · rw [(Reach.one_second c.ok r' h (passed_grows gr h')).2.2]; exact tied g' o' d' h', ps.imp id fun ⟨g, o, d, h⟩ => ⟨g, o, d, passed_grows gr h⟩, w⟩)
        (fun _ => r') fun _ => c.keepsB (i' 0) (by simp [e₂])
      simp only [e₁, e₂, mean_pure]
      rwa [show (z.1, z'.2) = z' by rw [E.answer]] at this
  | .take j a y, G, G', cmp, go =>
    exact go (c.sourced_of_plain fun _ _ _ _ _ _ q _ _ => ⟨fun h => by obtain ⟨⟨_, _, _, _, _, _, _, h, -⟩, -⟩ := h; simp at h, H₀.take q⟩)
  | .engine (.pass ..), G, G', cmp, go => exact go (H₀.pass p)
  | .key, _, _, _, go | .share .., _, _, _, go | .draw _, _, _, _, go | .weights _, _, _, _, go | .matrix, _, _, _, go | .move _, _, _, _, go
  | .engine (.hash _), _, _, _, go | .engine .ready, _, _, _, go | .engine .points, _, _, _, go | .engine (.chosen ..), _, _, _, go => exact go (H₀.simple trivial p)

end LargeTables.Run.Blank.Case
