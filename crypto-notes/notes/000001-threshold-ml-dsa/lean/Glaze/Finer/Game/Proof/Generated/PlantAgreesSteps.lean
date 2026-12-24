import Glaze.Finer.Game.Proof.Generated.PlantAgreesRules
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesSteps` for cells of 11 bits and more signers.
/-! # Calls in order: the steps of key generation -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ} {m m' : Mach Γ R}
  {w : Log (scheme₅ Γ test)} {st : Party Γ.ρ → ℕ → Option (Run Γ.ρ)} {i : Party Γ.ρ} {run : ℕ} {x : Command (types₅ Γ) ⊕ In₅ Γ}
  {r : Run Γ.ρ} {t : Trail Γ.ρ}

attribute [local irreducible] Does

variable (C w st i run x) in
/-- The invariant after a step with the result `y`. -/
def Done (y : Said₅ Γ × Option (Run Γ.ρ)) (m : Mach Γ R) : Prop :=
  ∀ ns, Kept C (w.add (.step i run x y.1 ns), update st i (update (st i) run y.2)) m
variable (w i run x) in
/-- The input is no message of a session. -/
def Apart : Prop := ∀ y ns x', (under x' (w.add (.step i run x y ns))).events = (under x' w).events
theorem ends (ok : Ok C m) (h : Good C w st m) (hx : Apart w i run x) : Done C w st i run x (.quiet, none) m :=
  fun ns => .inr ⟨ok, (h.note i run x _ ns (hx _ _)).move none (by simp) (by simp)⟩
theorem Frame.signed (f : Frame m m') : m'.board.signed = m.board.signed := by obtain ⟨-, _, _, _, _, e, -, rfl⟩ := f; exact e

variable (C w st m i run x r t) in
/-- The run of an honest party has checked the messages of one more step, after the first. -/
structure At : Prop where
  (ok : Ok C m) (good : Good C w st m) (hi : i ∉ C) (hx : Apart w i run x) (hr : st i run = some r) (ne : r.trail ≠ [])
  (grown : ∃ es, t = r.trail ++ [es]) (en : Endorsed m.board.signed t)
namespace At
variable (a : At C m w st i run x r t)
include a
theorem frame (ok : Ok C m') (f : Frame m m') : At C m' w st i run x r t :=
  { a with ok, good := a.good.frame f, en := f.signed ▸ a.en }
theorem view : t.step 1 = r.trail.step 1 := by
  obtain ⟨es, rfl⟩ := a.grown; exact step_append _ _ (List.length_pos_iff.2 a.ne)
theorem owner : m.owner (t.step 1, i) = some run := a.view ▸ a.good.owned i run r a.hr a.ne
theorem early {k : ℕ} (le : t.length ≤ k) : ¬ Reached m.owner st (t.step 1) i k := fun ⟨run', o, p⟩ => by
  obtain rfl : run = run' := Option.some.inj (a.owner.symm.trans o)
  have := p r a.hr
  obtain ⟨es, rfl⟩ := a.grown; simp at le; omega
theorem stop : Done C w st i run x (.quiet, none) m := ends a.ok a.good a.hx
theorem next (b : Body Γ.ρ) (id : Option (Ident Γ.ρ)) (hid : ∀ x ∈ id, x.first = t.step 1 ∧ t.length = 7) (y ns) :
    let st' := update st i (update (st i) run (some { trail := t, own := b, ident := id }))
    Good C (w.add (.step i run x y ns)) st' m ∧ Reached m.owner st' (t.step 1) i t.length := by
  have ne : t ≠ [] := by obtain ⟨es, rfl⟩ := a.grown; simp
  refine ⟨(a.good.note i run x y ns (a.hx _ _)).move _ (fun v o r₁ e => ?_) fun r₁ e => ?_, run, a.owner, fun r₁ e => ?_⟩
  · obtain rfl := Option.some.inj e
    obtain ⟨es, rfl⟩ := a.grown; exact ⟨ne, r, a.hr, by simp⟩
  · obtain rfl := Option.some.inj e
    exact ⟨fun e => (ne e).elim, fun _ => a.owner, a.en, nofun, hid⟩
  · simp only [update_self, Option.mem_def, Option.some.injEq] at e; subst e; rfl

variable (eff : Effects test C n Qr R₀ X)
include eff
theorem third (len : t.length = 2) : Does test C n Qr R₀ X i run (do (← op₅ (.digests (t.step 1))).elim (pure (.quiet, none)) fun d => post t { digests := d }) m
    (Done C w st i run x) := by
  have free : m.got (t.step 1, i) = none := by_contra fun c => a.early len.le (a.good.got _ _ c)
  refine Does.bind (Does.op eff a.ok ?_) ?_
  on_goal 1 => refine ⟨⟨a.hi, a.owner, free, fun l hl => a.good.at₁ a.en hl (by omega)⟩, fun _ _ _ _ _ e => by cases e⟩
  rintro d _ ⟨ok, m₁, f, rfl, hd⟩
  rcases d with _ | d
  · exact Does.pure (ends ok (a.good.frame f) a.hx)
  simp only [Mach.after, reduceCtorEq, if_false] at ok ⊢
  refine (Does.post eff a.hi ok t _).mono ?_
  rintro _ _ ⟨rfl, ok', rfl⟩ ns
  have a₁ := a.frame (m' := m₁) ⟨ok.1, { ok.2 with }⟩ f
  obtain ⟨g, reach⟩ := a₁.next { digests := d } none nofun (.signed (.inl (t, { digests := d }))) ns
  have free : m₁.got (t.step 1, i) = none := by_contra fun c => a₁.early len.le (a₁.good.got _ _ c)
  refine .inr ⟨ok', (g.seeds free (len ▸ reach) _).sign (fun _ => reach) (by omega) (fun _ => ⟨_, update_self .., hd d rfl⟩)
    (by omega) (by omega) (by omega)⟩

theorem fourth (len : t.length = 3) (same : ∀ U : PieceSet Γ.ρ, i ∉ U.1 → ∀ l ∉ U.1, (t.step 3 l).digests U = (t.step 3 i).digests U) :
    Does test C n Qr R₀ X i run (do post t { bytes := ← op₅ (.coin (t.step 1)) }) m (Done C w st i run x) := by
  have free : m.opened (t.step 1) i = none := by_contra fun c => a.early len.le (a.good.opened _ _ c).2.1
  by_cases room : (∀ l ∉ C, l ≠ i → m.opened (t.step 1) l ≠ none) → m.count < R
  swap
  · obtain ⟨others, full⟩ := Classical.not_imp.1 room
    refine (Does.leaves (L := fun y => ∃ b, y.1 = .signed (.inl (t, b))) (fun _ _ => ⟨_, rfl⟩) m).mono ?_
    rintro ⟨_, _⟩ _ ⟨b, rfl⟩ ns
    exact .inl (a.good.void a.hi len free others full x b ns)
  refine Does.bind (Does.op eff a.ok ?_) ?_
  on_goal 1 => refine ⟨⟨a.hi, a.owner, free, fun l hl => ?_, fun l hl U hi hU => ?_, room⟩, fun _ _ _ _ _ e => by cases e⟩
  · obtain ⟨s, e, -⟩ := a.good.at₂ a.en hl (by omega); simp [e]
  · obtain ⟨s, e, p⟩ := a.good.at₂ a.en hl (by omega)
    obtain ⟨s', e', p'⟩ := a.good.at₂ a.en a.hi (by omega)
    obtain ⟨y, ey, ty⟩ := p U hU
    obtain ⟨y', ey', ty'⟩ := p' U hi
    have := a.ok.2.apart (.digest _ U y) (.digest _ U y') _ ty (same U hi l hU ▸ ty')
    simp only [Ora₅.digest.injEq, true_and] at this
    simp [e, e', ey, ey', this]
  rintro c _ ⟨ok, s, rfl⟩
  refine (Does.post eff a.hi ok t _).mono ?_
  rintro _ _ ⟨rfl, ok', rfl⟩ ns
  obtain ⟨g, reach⟩ := a.next { bytes := c } none nofun (.signed (.inl (t, { bytes := c }))) ns
  refine .inr ⟨ok', (g.coin a.hi free (len ▸ reach) (by simp [opening, Log.add, len]) room _).sign (fun _ => ?_) (by omega) (by omega)
    (fun _ => ⟨s, ?_⟩) (by omega) (by omega)⟩
  · unfold numberAt; split <;> exact reach
  · unfold numberAt; split <;> simp

theorem fifth (len : t.length = 4) : Does test C n Qr R₀ X i run (do
      let d ← each _ fun l => op₅ (.ora (.coin l (t.step 4 l).bytes))
      if ∀ l, d l = (t.step 1 l).digest then let (salt, _, A) ← expand t; post t { digest := ← op₅ (.commit t salt A) } else pure (.quiet, none))
    m (Done C w st i run x) := by
  refine (Does.each (F := fun l d m => m.table (.coin l (t.step 4 l).bytes) = some d) (fun _ _ _ _ h f => f.1 _ _ h)
    (fun l m ok => Does.read eff a.hi ok rfl) a.ok).bind ?_
  rintro d m₁ ⟨ok, f, hd⟩
  refine Does.ite (fun same => ?_) fun _ => Does.pure (a.frame ok f).stop
  refine (Does.expand eff a.hi ok t).bind ?_
  rintro ⟨salt, rho, A⟩ m₂ ⟨ok₂, f₂, hs, hA⟩
  replace a := (a.frame ok f).frame ok₂ f₂
  have num : m₂.number (t.step 1) ≠ none := a.good.full _ i a.hi fun l hl => by
    obtain ⟨s, e⟩ := a.good.at₃ a.en hl (by omega); simp [e]
  have bytes (l) : (t.step 4 l).bytes = m₂.coins (t.step 1) l := by
    by_cases hl : l ∈ C
    · exact a.ok.2.coins _ l _ num (by_contra fun c => (a.good.opened _ _ c).1 hl) (same l ▸ f₂.1 _ _ (hd l))
    · obtain ⟨s, e⟩ := a.good.at₃ a.en hl (by omega)
      obtain ⟨s', e'⟩ := a.good.number _ num l hl
      exact congrArg Prod.fst (Option.some.inj (e.symm.trans e'))
  have free : m₂.made (t.step 1, i) = none := by
    rcases e : m₂.made (t.step 1, i) with _ | ⟨t', d'⟩
    exacts [rfl, (a.early len.le (a.good.made _ _ _ _ e).1).elim]
  dsimp only
  refine Does.bind (Does.op eff a.ok ?_) ?_
  on_goal 1 => refine ⟨⟨a.hi, a.owner, num, free, len, bytes⟩, fun _ _ _ _ _ e => ?_⟩
  · cases e
    exact ⟨rho, by rw [← funext bytes]; exact hs, hA⟩
  rintro d' _ ⟨ok₃, rho', m₃, found, f₃, rfl⟩
  refine (Does.post eff a.hi ok₃ t _).mono ?_
  rintro _ _ ⟨rfl, ok', rfl⟩ ns
  obtain ⟨g, reach⟩ := a.next { digest := d' } none nofun (.signed (.inl (t, { digest := d' }))) ns
  have g₃ := (g.seed found).frame f₃
  obtain ⟨grow, T, b, s, k, -, -, rfl⟩ := f₃
  refine .inr ⟨ok', (g₃.commit free (len ▸ reach) ⟨num, ?_⟩ bytes d').sign (fun _ => reach) (by omega) (by omega) (by omega)
    (fun _ => update_self ..) (by omega)⟩
  show Found _ _ (update m₂.seed (t.step 1) (salt, rho', A) (t.step 1))
  rw [update_self]; exact ⟨grow _ _ found.1, grow _ _ found.2⟩

theorem sixth (len : t.length = 5) : Does test C n Qr R₀ X i run (post t {}) m (Done C w st i run x) := by
  refine (Does.post eff a.hi a.ok t _).mono ?_
  rintro _ _ ⟨rfl, ok', rfl⟩ ns
  obtain ⟨g, reach⟩ := a.next {} none nofun (.signed (.inl (t, {}))) ns
  refine .inr ⟨ok', g.sign (fun _ => reach) (fun _ t' b' s l' e => ?_) (by omega) (by omega) (by omega) (by omega)⟩
  exact (a.early (k := t'.length) (by omega) (e ▸ a.good.said i a.hi t' b' s (by rintro rfl; cases l'))).elim

theorem seventh (len : t.length = 6) : Does test C n Qr R₀ X i run (do let (y, s) ← op₅ (.open t); post t { part := y, bytes := s }) m (Done C w st i run x) := by
  have free : m.shown (t.step 1, i) = none := by_contra fun c => a.early len.le (a.good.shown _ _ c).1
  refine Does.bind (Does.op eff a.ok ?_) ?_
  on_goal 1 => refine ⟨⟨a.hi, a.owner, free, len, fun l hl => a.good.at₄ a.en hl (by omega), a.good.at₅ a.en a.hi (by omega)⟩,
    fun _ _ _ _ _ e => by cases e⟩
  rintro ⟨y, s⟩ _ ⟨ok, rfl⟩
  refine (Does.post eff a.hi ok t _).mono ?_
  rintro _ _ ⟨rfl, ok', rfl⟩ ns
  obtain ⟨g, reach⟩ := a.next { part := y, bytes := s } none nofun (.signed (.inl (t, { part := y, bytes := s }))) ns
  exact .inr ⟨ok', (g.opens (run := run) a.hi len free (len ▸ reach) a.en (y, s)).sign (fun _ => reach) (by omega) (by omega) (by omega) (by omega)
    fun _ => update_self ..⟩

theorem eighth {binds : Prop} (hb : binds) (len : t.length = 7) : Does test C n Qr R₀ X i run (do
      let d ← each _ fun l => op₅ (.ora (.commit l (t.take 4) (t.step 7 l).part (t.step 7 l).bytes))
      if binds → ∀ l, d l = (t.step 5 l).digest then
        let (salt, a) ← expand t; let y := ∑ l, trim Γ.ρ (t.step 7 l).part
        let x : Ident Γ.ρ := ⟨t.step 1, salt, (a, y.2 - image a.2 (centredPair y.1)), y.1⟩
        if ← op₅ (.test x) then op₅ (.sign (.inr x)); pure (.signed (.inr x), some { trail := t, own := {}, ident := some x })
        else pure (.quiet, none)
      else pure (.quiet, none)) m (Done C w st i run x) := by
  refine (Does.each (F := fun l d m => m.table (.commit l (t.take 4) (t.step 7 l).part (t.step 7 l).bytes) = some d)
    (fun _ _ _ _ h f => f.1 _ _ h) (fun l m ok => Does.read eff a.hi ok rfl) a.ok).bind ?_
  rintro d m₁ ⟨ok, f, hd⟩
  refine Does.ite (fun same => ?_) fun _ => Does.pure (a.frame ok f).stop
  refine (Does.expand eff a.hi ok t).bind ?_
  rintro ⟨salt, rho, A⟩ m₂ ⟨ok₂, f₂, hs, hA⟩
  replace a := (a.frame ok f).frame ok₂ f₂
  have shown (l) (hl : l ∉ C) := a.good.at₆ a.en hl (by omega)
  obtain ⟨-, seeded, bytes⟩ := a.good.made _ _ _ _ (a.good.at₄ a.en a.hi (by omega))
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (a.good.shown (t.step 1) i (by simp [shown i a.hi])).2
  have five := a.good.at₅ a.en a.hi (by omega) e he
  have sum := a.ok.2.sums _ e (fun l => ((t.step 7 l).part, (t.step 7 l).bytes)) he fun l _ => by
    rw [five, List.take_take, step_take _ (by omega), ← same hb l]; exact f₂.1 _ _ (hd l)
  have seed : m₂.seed (t.step 1) = (salt, rho, A) := by
    rw [step_take _ (by omega)] at bytes
    have e₁ := seeded.2.1; rw [← funext bytes, hs] at e₁
    simp only [Option.some.injEq, Prod.mk.injEq] at e₁
    have e₂ := seeded.2.2; rw [← e₁.2, hA] at e₂
    exact Prod.ext e₁.1.symm (Prod.ext e₁.2.symm (Option.some.inj e₂).symm)
  dsimp only
  generalize hx : (⟨t.step 1, salt, ((rho, A), _), _⟩ : Ident Γ.ρ) = id
  have first : id.first = t.step 1 := hx ▸ rfl
  have settled : m₂.Settled C id := by
    refine ⟨fun l hl => by simp [first, shown l hl], ?_⟩
    have : ∑ l, trim Γ.ρ (t.step 7 l).part = e.2 + ∑ l ∈ Cᶜ, trim Γ.ρ ((m₂.shown (t.step 1, l)).getD 0) := by
      rw [sum, ← sum_add_sum_compl C]; congr 1
      exact sum_congr rfl fun l hl => by rw [shown l (mem_compl.1 hl)]; rfl
    rw [first, ← hx, this]; simp only [Mach.ident, seed, he, Option.elim_some]
  refine Does.bind (Does.op eff a.ok ?_) ?_
  on_goal 1 => refine ⟨⟨a.hi, first ▸ a.owner, settled⟩, fun _ _ _ _ _ e => by cases e⟩
  rintro pass _ ⟨ok₃, rfl⟩
  refine Does.ite (fun yes => ?_) fun _ => Does.pure (ends ok₃ (a.good.tests _ _) a.hx)
  refine Does.bind (Does.op eff ok₃ ?_) ?_
  on_goal 1 => refine ⟨⟨a.hi, trivial⟩, fun _ _ _ _ _ e => by cases e⟩
  rintro _ _ ⟨ok', rfl⟩
  refine Does.pure fun ns => ?_
  obtain ⟨g, -⟩ := a.next {} (some id) (by rintro _ ⟨⟩; exact ⟨first, len⟩) (.signed (.inr id)) ns
  refine .inr ⟨ok', (g.tests (i := i) (run := run) id pass).certify ?_ ?_ ?_⟩ <;> simp only [Mach.after, yes, if_true]
  exacts [settled, first ▸ seeded, Set.mem_insert ..]
end At

end Glaze.Game.Generated.Plant.Order
