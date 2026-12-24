import LargeTables.Proof.Engine.Tests.Turn

/-! On a view that is not true, μ_* + e* = 0 has chance 1/k at the first message of the last list. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting LargeTables.Engine.Move LargeTables.Engine.Swap Program
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {u v s : G.Ver}

/-- The values r of the move, with s added on one name. -/
def lifted (rid : G.Dg) (s : G.Ver) (r : G.Dg → G.Ver) : G.Dg → G.Ver := r + Pi.single rid s
theorem offset_views {P : G.Program} {ρ} (hρ : ρ ∈ P.rings) {a a' : G.Seen} (e : a.take (P.height + 2) = a'.take (P.height + 2)) (w : G.Slotted) (o) :
    P.error w a ρ (P.blocks ρ).length = P.error w a' ρ (P.blocks ρ).length ∧ P.star w a o ρ = P.star w a' o ρ ∧ P.blindSum w a o ρ = P.blindSum w a' o ρ := by
  simp only [error, Program.star, blindSum, final, folded_views hρ e _ le_rfl, true_and, and_true]
  congr 2; funext x; simp only [delta, final, folded_views hρ e _ le_rfl]

theorem alike_sums {P : G.Program} (g : P.Good) {ρ} (hρ : ρ ∈ P.rings) {w w' : G.Slotted} (h : ∀ s, P.Same (w s) (w' s)) (a : G.Seen) (o) :
    P.error w a ρ (P.blocks ρ).length = P.error w' a ρ (P.blocks ρ).length ∧ P.blindSum w a o ρ = P.blindSum w' a o ρ := by
  simp only [error, blindSum, final, alike_folded g hρ h _ le_rfl, (alike_gamma hρ h).1, and_self]
theorem weight_turn (hF : StepFacts) (g : Given G C C' X η) {j p S m} (reach : Reach C C' X z (τ ++ [⟨.send j p S, m⟩])) (good : z.Good)
    (hp : z.past p.L.rid j = some p) (tk : p.L.taken = p.L.levels + 3) (alone : (z.snap p).Alone j (p.L.levels + 3))
    (h : Named C C' X z (τ ++ [⟨.send j p S, m⟩]) η p.L.rid p.L.prog (closer (τ ++ [⟨.send j p S, m⟩]) g p.L.rid)) (ω : Omega G)
    (bal : z.Full C p.L.rid (p.L.levels + 2) (p.L.prog.height + 2) → let w := (z.last p.L.rid p.L.prog).values C C' false ω.1
      Fit p.L.prog.Checked Cᶜ ((z.last p.L.rid p.L.prog).points C C' false ω.1) w ∧ ∀ ρ ∈ p.L.prog.rings,
        v ρ = u ρ * p.L.prog.error w p.L.seen ρ (p.L.prog.blocks ρ).length + s ρ * gen (p.L.prog.star w p.L.seen p.L.opened ρ)) :
    (world C C' false true).weight (ω.1 + nudge C C' z p.L.rid p.L.prog (closer (τ ++ [⟨.send j p S, m⟩]) g p.L.rid) false (change u v) ω.1,
      lifted p.L.rid s ω.2) τ = (world C C' false true).weight ω τ := by
  have F := h.facts
  have P := prior hF g reach good
  have sh := h.self u v ω.1
  refine Peeks.World.weight_congr _ _ _ _ fun x hx => congrFun (congrArg _ ?_) _
  have hx' : x ∈ τ ++ [⟨.send j p S, m⟩] := by simp [hx]
  obtain ⟨l, q, own, B, who⟩ := entry_name F hx'
  by_cases e : q.L.rid = p.L.rid
  swap
  · exact answer_apart F (shiftOf_apart F e) false true (by simp [lifted, Pi.single_eq_of_ne e]) own rfl B who
  rw [e] at B
  have early {l q'} (a : (snapOf x.1).runs l = some q') : q'.L.taken < p.L.levels + 3 := by
    by_cases lj : l = j
    · subst lj; exact tk ▸ before_last F P rfl (by omega) hx a (levels_eq F hp B a).2 (levels_eq F hp B a).1
    · obtain ⟨q'', b, c, -⟩ := B l q' a
      exact c.trans_lt (alone l lj q'' b)
  clear own e
  change answer C C' false true _ _ = answer C C' false true _ _
  obtain ⟨y, a⟩ := x
  cases y with
  | send l q S' =>
    replace B : S'.Before z p.L.rid := B
    obtain ⟨o, r⟩ := who l q S' rfl
    obtain ⟨q', hq', le, e, -⟩ := B l q o
    have lt := early o
    have lv := (levels_eq F hp B o).1
    have lv' : q'.L.levels = p.L.levels := by rw [← lv, e]; rfl
    have pr : q.L.prog = p.L.prog := by rw [e]; exact h.prog (p := q') hq'
    by_cases c : S'.Completes C l q
    · have rq := (levels_eq F hp B o).2
      have full := full_of_completes F hx' c
      rw [rq, pr, lv] at full
      obtain rfl := closer_eq g F P ⟨q, S', a, hx', rq, c⟩
      obtain ⟨fit, bal⟩ := bal full
      obtain ⟨b, m₁, m₂⟩ := sh.closing hq' (lv' ▸ full)
      have eq : q'.upto (q'.L.levels + 2) = q := by rw [lv', ← lv, ← c.1, ← e]
      rw [eq] at m₁ m₂
      have all : Full C S' q'.L.prog.depth := full_of o c.2 (by have := c.1; simp only [Live.levels, pr, h.prog hq'] at *; omega)
        (by simp only [Live.levels, pr, h.prog hq']; omega)
      have vals (t) : S'.values C C' false t = (z.last p.L.rid p.L.prog).values C C' false t := by
        rw [values_eq g F hq' B all, ← h.prog hq']; obtain ⟨_, _, -, -, -, x⟩ := past_ok F hq'; rw [← x]; rfl
      have runs : ∀ l ∉ C, (z.past p.L.rid l).isSome := fun l hl => let ⟨_, f⟩ := full; let ⟨_, a, _⟩ := f l hl; Option.isSome_iff_exists.2 ⟨_, a⟩
      have same := sh.values runs
      have view : q.L.seen.take (p.L.prog.height + 2) = p.L.seen.take (p.L.prog.height + 2) ∧
          q'.L.seen.take (p.L.prog.height + 2) = p.L.seen.take (p.L.prog.height + 2) := by
        obtain ⟨d, f⟩ := full
        obtain ⟨p₁, a₁, k₁, d₁⟩ := f j (past_ok F hp).choose_spec.choose_spec.2.2.1.honest
        obtain ⟨p₂, a₂, k₂, d₂⟩ := f _ h.honest
        cases hp.symm.trans a₁; cases hq'.symm.trans a₂
        have := (same_view F hp hq' k₁ k₂ (pubs_two _).ge (h.prog hq').symm (d₂.trans d₁.symm)).1
        refine ⟨?_, this.symm⟩
        rw [this, ← eq, Engine.upto_seen, List.take_take, lv', h.prog hq']
        exact congrArg (List.take · _) (min_eq_left (pubs_two _).ge)
      have o₁ : q.L.opened = p.L.opened := opened_views pr (pr ▸ view.1)
      have o₂ : q'.L.opened = p.L.opened := opened_views (h.prog hq') (h.prog hq' ▸ view.2)
      simp only [answer, message, c, and_self, if_true, h.table_last B o, m₁, m₂, vals, pr, rq, o₁]
      refine congrArg (fun a => pure (LargeTables.Setting.Sent.blind a)) (funext fun ρ => ?_)
      split_ifs with hρ
      swap
      · rfl
      rw [sh.closing_sum hq' (lv' ▸ full) fit hρ, o₂, h.turned_last, bal ρ hρ]
      have er := h.error_turned (u := u) (v := v) hp (by omega) full fit hρ
      have e₁ := (alike_sums h.good hρ same p.L.seen p.L.opened).1.trans er
      have e₂ := (alike_sums h.good hρ same p.L.seen p.L.opened).2
      simp only [offset, (offset_views hρ view.1 _ 0).1, (offset_views hρ view.1 _ _).2.1, (offset_views hρ view.1 _ _).2.2,
        (offset_views hρ view.2 _ _).2.2, e₁, e₂, alike_star h.good hρ same, (alike_gamma hρ same).2.1, h.star_turned, (h.blind_turned _ ρ).1, lifted,
        Pi.add_apply, Pi.single_eq_same]
      ring
    · have := sh.message hq' le (fun _ ρ _ => ?_) (fun k y => c ?_) fun k => absurd k (by omega)
      · rw [← e] at this
        simp only [answer, message, c, and_false, if_false, h.table_last B o, this]
      · have y0 (a) : p.L.prog.moved (checkBase C' p.L.prog (change u v) l) 0 ρ (.y₀ a) = 0 := Ring.fill_zero ..
        simp only [final, Pi.zero_apply, p.L.prog.folded_Y_aside _ (base_aside l), y0, Kind.join_zero, smul_zero, add_zero]
      · obtain ⟨full, rfl⟩ := y
        obtain ⟨q₁, S₁, m₁, he, r₁, c₁⟩ := closer_closes g (exists_closer hF g reach good hp (by rw [← lv', ← k]; exact full))
        obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hx'
        obtain ⟨i', hi', ei'⟩ := List.getElem_of_mem he
        obtain ⟨o₁, B₁, -⟩ := F.peeks _ he _ q₁ S₁ rfl
        have := F.once ⟨i, hi⟩ ⟨i', hi'⟩ _ q S' q₁ S₁ ((levels_eq F hp B o).2.trans r₁.symm)
          (by have := c₁.1; have := (levels_eq F hp (r₁ ▸ B₁) o₁).1; omega) (.inl ⟨congrArg Sigma.fst ei, congrArg Sigma.fst ei'⟩)
        cases this
        cases congrArg Sigma.fst (ei.symm.trans ei')
        exact c₁
  | test l q S' r =>
    replace B : S'.Before z p.L.rid := B
    obtain ⟨o, -⟩ := who l q S' rfl
    obtain ⟨q', hq', le, e, -⟩ := B l q o
    have lt := early o
    have lv' : q'.L.levels = p.L.levels := by rw [← (levels_eq F hp B o).1, e]; rfl
    have := sh.tests hq' le (e ▸ due_of_test reach l q S' r a hx') fun k => absurd k (by omega)
    rw [← e] at this
    simp only [answer, h.table_last B o, this]
  | first Pr S' y =>
    replace B : S'.Before z p.L.rid := B
    simp only [answer, Bool.false_eq_true, if_false, Snap.vectors, h.snap_prog B]
  | result l q S' made =>
    replace B : S'.Before z p.L.rid := B
    obtain ⟨o, -⟩ := who l q S' rfl
    have e (ρ x) := h.snap_prog (u := u) (v := v) (t := ω.1) B l ρ x
    simp only [Snap.points, o, Option.map_some, Option.getD_some, Past.as, Bool.false_eq_true, if_false] at e
    simp only [answer, Bool.false_eq_true, if_false]
    exact congrArg _ (by funext ρ x; simp only [Live.outs, e])

theorem mass_le_of_maps' {Q Ω A : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A] (f : Ω → (q : Q) → PMF (R q)) (τ : Peeks.Log R)
    (β : A → Ω → Ω) (inj : ∀ a, Injective (β a)) (φ α : Ω → ℝ≥0∞) (ψ : A → Ω → ℝ≥0∞) {ε : ℝ≥0∞}
    (hw : ∀ a ω, (⟨unif Ω, f⟩ : Peeks.World R Ω).weight (β a ω) τ * φ (β a ω) ≤ (⟨unif Ω, f⟩ : Peeks.World R Ω).weight ω τ * ψ a ω)
    (hψ : ∀ ω, mean (unif A) (ψ · ω) ≤ ε * α ω) : (⟨unif Ω, f⟩ : Peeks.World R Ω).mass φ τ ≤ ε * (⟨unif Ω, f⟩ : Peeks.World R Ω).mass α τ := by
  set W : Peeks.World R Ω := ⟨unif Ω, f⟩
  calc W.mass φ τ = mean (unif A) fun _ => W.mass φ τ := (mean_const ..).symm
    _ = mean (unif A) fun a => mean (unif Ω) fun ω => W.weight (β a ω) τ * φ (β a ω) :=
      congrArg _ (funext fun a => (mean_inj (inj a) fun ω => W.weight ω τ * φ ω).symm)
    _ ≤ mean (unif A) fun a => mean (unif Ω) fun ω => W.weight ω τ * ψ a ω := mean_mono _ fun a _ => mean_mono _ fun ω _ => hw a ω
    _ = mean (unif Ω) fun ω => W.weight ω τ * mean (unif A) (ψ · ω) := by rw [mean_comm]; simp only [mean_mul]
    _ ≤ mean (unif Ω) fun ω => ε * (W.weight ω τ * α ω) := mean_mono _ fun ω _ => by rw [mul_left_comm]; gcongr; exact hψ ω
    _ = _ := mean_mul ..
theorem line_rare (ρ : G.Rg) (x₀ : G.Λ ρ) {x₁ : G.Λ ρ} (h : x₁ ≠ 0) :
    mean (unif (G.Λ ρ)) (fun a => ind (x₀ + a * x₁ = 0)) ≤ 1 / (SeedEngine.residues (G.Λ ρ) : ℝ≥0∞) :=
  (mean_ind_mono _ fun _ _ e => ⟨0, e.trans (mul_zero _).symm⟩).trans (Kind.under_rare (g := x₁) (x₀ := x₀) fun c => h c.self)

theorem stepLast (hF : StepFacts) (names : StepNames) : StepLast :=
  rare_of_marked names (fun _ _ => FirstLast) (by simp) (fun _ C C' => LastHit C C' false) (fun G C C' ω q h => by cases q <;> first | exact h.1 | exact h.elim)
  fun G C C' X η g τ q st mark => by
    cases q with
    | send j p S =>
      obtain ⟨z, n, reach, run, rfl⟩ := st .stop
      obtain ⟨good, tk, alone⟩ := mark
      have F := hF G C C' X η g _ _ reach good.1
      have K := stepKept hF G C C' X η g _ _ reach good
      have hp := past_of_run F run
      have h : Named C C' X z _ η p.L.rid p.L.prog (closer (τ ++ [⟨.send j p (z.snap p), .stop⟩]) g p.L.rid) := ⟨g, F, K, ⟨j, p, hp, rfl⟩, closer_honest g F _⟩
      have all : ∀ l ∉ C, (z.past p.L.rid l).isSome := fun l hl => by
        obtain ⟨_, _, _, _, _, -, -, uf⟩ := K.form _ j p hp (by omega)
        exact all_runs F hp (k := p.L.levels + 1) (i := p.L.prog.height + 1) (fun l a b => by
          obtain ⟨q, c, d, e⟩ := (not_not.1 uf).1 l a b
          exact ⟨q, c, d, e.trans (upto_digest p (pubs_one _).ge)⟩) l hl
      let w (ω : Omega G) := (z.last p.L.rid p.L.prog).values C C' false ω.1
      let fit (ω : Omega G) := ∀ ρ x, p.L.prog.Checked ρ x → (G.kind ρ).Fits Cᶜ G.f' ((z.last p.L.rid p.L.prog).points C C' false ω.1 · ρ x)
      let D (ω : Omega G) (ρ) := p.L.prog.error (w ω) p.L.seen ρ (p.L.prog.blocks ρ).length
      let I (ω : Omega G) (ρ) := p.L.prog.star (w ω) p.L.seen p.L.opened ρ
      let E (ρ) (ω : Omega G) := fit ω ∧ p.L.prog.lastPoint (w ω G.base) ρ + p.L.blinded ρ = 0 ∧
        ¬ ((z.snap p).Others C j p (p.L.levels + 2) (p.L.prog.height + 2) ∧ D ω ρ = 0 ∧ I ω ρ = ⊥)
      refine mass_rings g F hp (E' := E) (fun ω ⟨_, a, b, ρ, hρ, c⟩ => ⟨ρ, hρ, fun ρ x hx => ?_, c⟩) fun ρ hρ => ?_
      · cases x with
        | prog x => exact b ρ x
        | _ => obtain ⟨f, d, e⟩ := a ρ _ hx.1.1 hx.2; exact ⟨f, d.trans (Ring.Shape.deg_le ..), e⟩
      let β (u v s : G.Ver) (ω : Omega G) : Omega G :=
        (ω.1 + nudge C C' z p.L.rid p.L.prog (closer (τ ++ [⟨.send j p (z.snap p), .stop⟩]) g p.L.rid) false (change u v) ω.1, lifted p.L.rid s ω.2)
      have inj (u v s) : Injective (β u v s) := h.inj _ (add_left_injective _)
      have same (u v s ω) : ∀ σ, p.L.prog.Same (w (β u v s ω) σ) ((w ω + turned C C' z p.L.rid p.L.prog u v ω.1) σ) := (h.self u v ω.1).values all
      have last (u v s ω) : p.L.prog.lastPoint (w (β u v s ω) G.base) ρ = p.L.prog.lastPoint (w ω G.base) ρ + v ρ := by
        rw [lastPoint_congr h.good (same u v s ω _).checked, Pi.add_apply, lastPoint_add, Pi.add_apply]
        simp only [lastPoint, if_pos hρ, h.turned_last]
      by_cases full : z.Full C p.L.rid (p.L.levels + 2) (p.L.prog.height + 2)
      swap
      · refine mass_le_of_maps _ τ _ (fun a => inj 0 (Pi.single ρ a) 0) _
          (fun a ω => ind (p.L.prog.lastPoint (w ω G.base) ρ + p.L.blinded ρ + a * 1 = 0)) (fun a ω => ?_) fun ω => line_rare ρ _ one_ne_zero
        refine mul_le_mul' (weight_turn hF g reach good hp tk alone h ω fun c => absurd c full).le (ind_mono fun e => ?_)
        have := e.2.1
        rw [last, Pi.single_eq_same] at this
        linear_combination this
      have others : (z.snap p).Others C j p (p.L.levels + 2) (p.L.prog.height + 2) := fun l hl _ => by
        obtain ⟨d, f⟩ := full
        obtain ⟨p₁, a₁, -, d₁⟩ := f j (F.runs _ _ _ _ run).honest
        obtain ⟨q, a, k, e⟩ := f l hl
        cases hp.symm.trans a₁
        exact ⟨q, a, k, e.trans d₁.symm⟩
      let A (c : G.Λ ρ × G.Λ ρ) (ω : Omega G) := gen (I ω ρ) = c.1 ∧ D ω ρ = c.2
      calc _ ≤ (world C C' false true).mass (fun ω => ∑ c, ind (E ρ ω ∧ A c ω)) τ := Peeks.World.mass_mono _ fun ω _ =>
            (ind_mono fun e => ⟨(_, _), mem_univ _, e, rfl, rfl⟩).trans (ind_exists_mem_le univ fun c => E ρ ω ∧ A c ω)
        _ ≤ ∑ c, 1 / (SeedEngine.residues (G.Λ ρ) : ℝ≥0∞) * (world C C' false true).mass (fun ω => ind (A c ω)) τ := by
          rw [Peeks.World.mass_sum]
          refine sum_le_sum fun ⟨γ, d⟩ _ => ?_
          let x₁ := if γ = 0 then d else γ
          refine mass_le_of_maps' _ τ _ (fun a => inj (Pi.single ρ (if γ = 0 then a else 0)) (Pi.single ρ (a * x₁)) (Pi.single ρ (if γ = 0 then 0 else a))) _ _
            (fun a ω => ind (A (γ, d) ω ∧ x₁ ≠ 0 ∧ p.L.prog.lastPoint (w ω G.base) ρ + p.L.blinded ρ + a * x₁ = 0)) (fun a ω => ?_) fun ω => ?_
          · set u : G.Ver := Pi.single ρ (if γ = 0 then a else 0)
            set v : G.Ver := Pi.single ρ (a * x₁)
            set s : G.Ver := Pi.single ρ (if γ = 0 then 0 else a)
            by_cases e : E ρ (β u v s ω) ∧ A (γ, d) (β u v s ω)
            swap
            · rw [ind_neg e, mul_zero]; exact zero_le
            obtain ⟨⟨f, e₁, e₂⟩, e₃, e₄⟩ := e
            have back := h.fit_back all f
            have eI : I (β u v s ω) ρ = I ω ρ := (alike_star h.good hρ (same u v s ω) _).trans (h.star_turned ..)
            have eD : D (β u v s ω) ρ = D ω ρ :=
              (alike_sums h.good hρ (same u v s ω) _ 0).1.trans (h.error_turned (u := u) (v := v) hp (by omega) full back hρ)
            rw [eI] at e₂ e₃
            rw [eD] at e₂ e₄
            refine mul_le_mul' (weight_turn hF g reach good hp tk alone h ω fun _ => ⟨back, fun ρ' _ => ?_⟩).le ((ind_le_one _).trans (ind_pos ⟨⟨e₃, e₄⟩, ?_, ?_⟩).ge)
            · by_cases c : ρ' = ρ
              · subst c
                change _ = _ * D ω ρ' + _ * gen (I ω ρ')
                simp only [u, v, s, x₁, Pi.single_eq_same, e₃, e₄]
                split_ifs <;> simp
              · simp only [u, v, s, Pi.single_eq_of_ne c, zero_mul, add_zero]
            · simp only [x₁]
              split_ifs with c
              · exact fun d0 => e₂ ⟨others, e₄.trans d0, by rw [← span_gen (I ω ρ), e₃, Ideal.span_singleton_eq_bot]; exact c⟩
              · exact c
            · rw [last, show v ρ = a * x₁ from Pi.single_eq_same ..] at e₁
              linear_combination e₁
          · by_cases c : A (γ, d) ω ∧ x₁ ≠ 0
            · rw [ind_pos c.1, mul_one]
              exact (mean_ind_mono _ fun _ _ e => e.2.2).trans (line_rare ρ _ c.2)
            · exact (mean_le _ fun a _ => (ind_neg fun e => c ⟨e.1, e.2.1⟩).le).trans zero_le
        _ ≤ _ := by
          rw [← mul_sum, ← Peeks.World.mass_sum]
          gcongr
          refine Peeks.World.mass_mono _ fun ω _ => ?_
          rw [sum_eq_single (gen (I ω ρ), D ω ρ) (fun c _ ne => ind_neg fun e => ne (Prod.ext e.1.symm e.2.symm)) (by simp)]
          exact ind_le_one _
    | _ => exact mark.elim

end LargeTables.Engine.Tests
