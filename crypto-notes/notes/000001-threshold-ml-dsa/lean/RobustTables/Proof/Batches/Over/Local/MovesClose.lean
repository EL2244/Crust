import RobustTables.Proof.Batches.Over.Local.Func

/-! # The copy with all pieces put in and the copy in which they enter late -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Local (flat onto)
open MoulinCores (coupled_seq coupled_maps)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β γ δ : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {ω : Drawn F} {as : Tags (F.setting C C')}

/-- The table with the pieces put in under all names. -/
def filled (ω : Drawn F) (P : (F.setting C C').Program) (t : (F.setting C C').Table) : (F.setting C C').Table :=
  { t with src := fun rid => withRounds (t.src rid) (roundsOf C' (ω.1 rid P.preparers)) }
/-- The known streams of both copies after they are named. -/
def Named' (ω : Drawn F) (s s' : Copy Y E) : Prop := ∃ k' : (F.setting C C').Program → (F.setting C C').Table,
  s.sim.base.known = some (fun P => filled ω P (k' P)) ∧ s'.sim.base.known = some k' ∧
  s.func.known = some (fun P => (filled ω P (k' P)).src) ∧ s'.func.known = some (fun P => (k' P).src) ∧
  ∀ P rid, (s.rounds rid P.preparers).isSome → (filled ω P (k' P)).src rid = (k' P).src rid
structure Close (ω : Drawn F) (as : Tags (F.setting C C')) (s s' : Copy Y E) : Prop where
  same : s' = { s with func := s'.func, sim := s'.sim }
  pair : Pair as s.sim.base.known s'.sim.base.known (s.mem, s.sim) (s'.mem, s'.sim)
  func : s'.func = knowing s'.func.known s.func
  tags : ∀ i n rid P, as i n = some (rid, P) → (s.rounds rid P.preparers).isSome ∧ Used s.func i n
  records : ∀ rid B, s.func.records rid = some B → (s.rounds rid B.req.prog.preparers).isSome
  runs : ∀ j n rid o, s.home.runs j n = some (rid, o) → (s.rounds rid o.crew).isSome
  early : s.home.fixed = none → s.func.known = none ∧ s'.func.known = none ∧ s.sim.base.known = none ∧ s'.sim.base.known = none ∧
    ∀ rid S, s.rounds rid S = none
  late : s.home.fixed ≠ none → Named' ω s s'
/-- The copy with another functionality and another simulator. -/
abbrev re (s : Copy Y E) (f : (F.setting C C').Func) (m : E.Sim) : Copy Y E := { s with func := f, sim := m }

namespace Close
variable {s s' : Copy Y E} (c : Close ω as s s')
include c
theorem meet : Meet as s.sim.base.known s'.sim.base.known := fun i n rid P h => by
  have t := (c.tags i n rid P h).1
  by_cases e : s.home.fixed = none
  · rw [(c.early e).2.2.2.2] at t; cases t
  · obtain ⟨k', a, b, -, -, d⟩ := c.late e
    rw [a, b]
    show flat (k' P) rid = flat (filled ω P (k' P)) rid
    unfold flat
    rw [d P rid t]; rfl
theorem known {P rid} (t : (s.rounds rid P.preparers).isSome) : s'.known rid P = s.known rid P := by
  by_cases e : s.home.fixed = none
  · rw [(c.early e).2.2.2.2] at t; cases t
  · obtain ⟨k', -, -, a, b, d⟩ := c.late e
    unfold Copy.known
    rw [a, b]
    exact (d P rid t).symm
/-- The memory of the holders may change, but for what was named and for new runs. -/
theorem home {h : Home Y} (e : h.fixed = s.home.fixed) (r : ∀ j n rid o, h.runs j n = some (rid, o) → (s.rounds rid o.crew).isSome) :
    Close ω as { s with home := h } { s' with home := h } :=
  ⟨by rw [c.same], c.pair, c.func, c.tags, c.records, r, fun q => c.early (e ▸ q), fun q => c.late (e ▸ q)⟩
theorem keyed (a : Prop) (k) : Close ω as { s with keyed := a, key := k } { s' with keyed := a, key := k } :=
  ⟨by rw [c.same], c.pair, c.func, c.tags, c.records, c.runs, c.early, c.late⟩
/-- The copies after a call of the batches. -/
theorem after {as'} {u u' : E.Mem × E.Sim} {f : (F.setting C C').Func} (pr : Pair as' s.sim.base.known s'.sim.base.known u u') (k : f.known = s.func.known)
    (tg : ∀ i n rid P, as' i n = some (rid, P) → (s.rounds rid P.preparers).isSome ∧ Used f i n)
    (rc : ∀ rid B, f.records rid = some B → (s.rounds rid B.req.prog.preparers).isSome) :
    Close ω as' { s with mem := u.1, sim := u.2, func := f } { s' with mem := u'.1, sim := u'.2, func := knowing s'.func.known f } := by
  have a : u.2.base.known = s.sim.base.known := pr.sims.known
  have b : u'.2.base.known = s'.sim.base.known := by rw [pr.sims.same]; rfl
  refine ⟨by rw [c.same, pr.mem], by rw [a, b]; exact pr, rfl, tg, rc, c.runs, fun q => ?_, fun q => ?_⟩
  · have := c.early q
    exact ⟨k.trans this.1, this.2.1, a.trans this.2.2.1, b.trans this.2.2.2.1, this.2.2.2.2⟩
  · obtain ⟨k', h₁, h₂, h₃, h₄, h₅⟩ := c.late q
    exact ⟨k', a.trans h₁, b.trans h₂, k.trans h₃, h₄, h₅⟩
theorem keeps {u u' : E.Mem × E.Sim} {f : (F.setting C C').Func} (pr : Pair as s.sim.base.known s'.sim.base.known u u') (k : Keeps s.func f) :
    Close ω as { s with mem := u.1, sim := u.2, func := f } { s' with mem := u'.1, sim := u'.2, func := knowing s'.func.known f } :=
  c.after pr k.known (fun i n rid P h => ⟨(c.tags i n rid P h).1, k.used _ _ (c.tags i n rid P h).2⟩) fun rid B h => by
    obtain ⟨B₀, a, b⟩ := k.records rid B h
    rw [b]; exact c.records rid B₀ a
end Close

/-- The functionality answers alike on both tables. -/
theorem host_close {s s' : Copy Y E} (c : Close ω as s s') (e : s.home.fixed ≠ none) (h : Hashes E) (z : Lower E) (f f' : (F.setting C C').Func)
    (ok : NoStart z) (r : f' = knowing s'.func.known f ∧ Keeps s.func f) :
    Coupled (fun a b => a.1 = b.1 ∧ b.2 = knowing s'.func.known a.2 ∧ Keeps s.func a.2) 1 0 (funcHost X h z f) (funcHost X h z f') := by
  obtain ⟨rfl, k⟩ := r
  obtain ⟨k', -, -, a, b, d⟩ := c.late e
  have hf : f.known.isSome := by rw [k.known, a]; rfl
  have hn : s'.func.known.isSome := by rw [b]; rfl
  have tr {f₁ : (F.setting C C').Func} (k₁ : Keeps f f₁) : Keeps s.func f₁ := ⟨k₁.known.trans k.known, fun rid B h => by
    obtain ⟨B₁, u, v⟩ := k₁.records rid B h
    obtain ⟨B₂, u', v'⟩ := k.records rid B₁ u
    exact ⟨B₂, u', v.trans v'⟩, fun i m h => k₁.used _ _ (k.used _ _ h)⟩
  rcases z with (u | z) | z
  · have hu : ∀ i x v, u ≠ .start i x v := by rintro i x v rfl; exact ok
    show Coupled _ 1 0 (fixed _ (user X.profile u f)) (fixed _ (user X.profile u (knowing _ f)))
    rw [user_over X.profile hf hn u hu]
    exact (coupled_image _ (user_keeps X.profile u hu) _).mono (fun a b r => by rw [r.1]; exact ⟨rfl, rfl, tr r.2⟩) le_rfl le_rfl
  · show Coupled _ 1 0 (fixed _ (adversary matching z f)) (fixed _ (adversary matching z (knowing _ f)))
    rw [adversary_over matching hn (fun rid B h => ?_) z]
    · exact (coupled_image _ (adversary_keeps matching hf z) _).mono (fun a b r => by rw [r.1]; exact ⟨rfl, rfl, tr r.2⟩) le_rfl le_rfl
    · obtain ⟨B₀, u, v⟩ := k.records rid B h
      have := d B.req.prog rid (by rw [v]; exact c.records rid B₀ u)
      unfold Func.streams
      rw [k.known, a, show (knowing s'.func.known f).known = _ from b]
      exact congrArg _ this.symm
  · exact Coupled.pure ⟨rfl, rfl, k⟩
/-- Before any run has started, a quiet call other than a hash is refused. -/
theorem eng_none (h : Hashes E) (a : E.Ask) (q : Quiet (E := E) (.inr a)) (m : E.Mem) (u : E.Sim) (f) (e : ∀ i n, m.runs i n = none) :
    eng X h (.inr a) ((m, u), f) = .pure (.refused, (m, u), f) := by
  have : code X (.inr a) (m, u) = pure (.refused, m, u) := by
    cases a <;> first | exact q.elim | simp only [code, Extra.front, e, Option.elim_none]
  rw [eng, this]
  exact PMF.pure_map ..
theorem engOn_quiet (q : QuietPar) {s s' : Copy Y E} (c : Close ω as s s') (h : Hashes E) (z : E.Call) (hz : Quiet z) :
    Coupled (fun a b => a.1 = b.1 ∧ Close ω as a.2 b.2 ∧ a.2.home = s.home) 1 0 (engOn X h s z) (engOn X h s' z) := by
  by_cases e : s.home.fixed = none
  · have none' (i n) : s.mem.runs i n = none := by
      rcases u : s.mem.runs i n with _ | v
      · rfl
      · have := (c.tags _ _ _ _ (c.pair.runs i n v u)).1
        rw [(c.early e).2.2.2.2] at this; cases this
    rcases z with z | z
    · rw [engOn, engOn, eng_hash, eng_hash, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, c, rfl⟩
    · rw [engOn, engOn, eng_none h z hz _ _ _ none', eng_none h z hz _ _ _ (by rw [show s'.mem = s.mem from c.pair.mem]; exact none'), PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, c, rfl⟩
  · rw [engOn, engOn, eng, eng, PMF.map_comp, PMF.map_comp]
    refine Coupled.map (((q p F C C' E X z as _ _ _ _ hz c.meet c.pair).run (host_close c e h) ⟨c.func, .refl _⟩).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨a, u⟩, f⟩ ⟨⟨_, u'⟩, _⟩ ⟨⟨rfl, pr⟩, rfl, k⟩
    exact ⟨rfl, c.keeps pr k, rfl⟩
theorem engOn_result {s s' : Copy Y E} (c : Close ω as s s') (h : Hashes E) (j n) : ∃ a, engOn X h s (.inr (.result j n)) = .pure (a, s) ∧
    engOn X h s' (.inr (.result j n)) = .pure (a, s') := by
  refine ⟨_, by rw [engOn, eng_result, PMF.pure_map], ?_⟩
  rw [engOn, eng_result, PMF.pure_map, show s'.func.stand = s.func.stand by rw [c.func]; rfl]
theorem engOn_draw {s s' : Copy Y E} (c : Close ω as s s') (h : Hashes E) (j) :
    Coupled (fun a b => a.1 = b.1 ∧ Close ω as a.2 b.2 ∧ a.2.home = s.home) 1 0 (engOn X h s (.inr (.draw j))) (engOn X h s' (.inr (.draw j))) := by
  have k : s'.func.known.isSome = s.func.known.isSome := by
    by_cases e : s.home.fixed = none
    · rw [(c.early e).1, (c.early e).2.1]
    · obtain ⟨k', -, -, a, b, -⟩ := c.late e
      rw [a, b]; rfl
  rw [engOn, engOn, eng_draw, eng_draw, k]
  split_ifs
  · rw [PMF.map_comp, PMF.map_comp]
    refine coupled_maps _ fun a _ => ⟨rfl, ?_, rfl⟩
    have := c.keeps c.pair (f := { s.func with
      count := update s.func.count j (s.func.count j + 1), salt := update s.func.salt j (some a), stood := update s.func.stood j s.func.store })
      ⟨rfl, (Keeps.refl _).records, used_draw _ j _ _⟩
    rw [comp_apply, comp_apply]
    conv_rhs => rw [c.func]
    exact this
  · rw [PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, c, rfl⟩

/-! ## Code of the translator -/
/-- Two pieces of code of the translator give related results and leave the game in the same state. -/
def Cp (N : ℕ) (g : Fns Y E) (key : Key) (Rel : α → β → Prop) (x : Relay Y E α) (y : Relay Y E β) : Prop :=
  ∀ w, Coupled (fun a b => Rel a.1 b.1 ∧ a.2 = b.2) 1 0 (runR N g key x w) (runR N g key y w)
namespace Cp
variable {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {x : Relay Y E α} {y : Relay Y E β}
theorem pure {a b} (h : Rel a b) : Cp N g key Rel (Pure.pure a) (Pure.pure b) := fun _ => Coupled.pure ⟨h, rfl⟩
theorem refl (x : Relay Y E α) : Cp N g key Eq x x := fun _ => (Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl⟩) le_rfl le_rfl
theorem bind (h : Cp N g key Rel x y) {f : α → Relay Y E γ} {f' : β → Relay Y E δ} (hf : ∀ a b, Rel a b → Cp N g key Rel' (f a) (f' b)) :
    Cp N g key Rel' (x >>= f) (y >>= f') := fun w => by
  rw [runR_bind, runR_bind]
  refine coupled_seq (h w) ?_
  rintro ⟨a, u⟩ ⟨b, _⟩ ⟨r, rfl⟩
  exact hf a b r u
theorem seq (x : Relay Y E α) {f : α → Relay Y E γ} {f' : α → Relay Y E δ} (hf : ∀ a, Cp N g key Rel' (f a) (f' a)) : Cp N g key Rel' (x >>= f) (x >>= f') :=
  (refl x).bind fun a _ e => e ▸ hf a
theorem map (h : Cp N g key Rel x y) {f : α → γ} {f' : β → δ} (hf : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Cp N g key Rel' (f <$> x) (f' <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun a b r => pure (hf a b r)
theorem maps (x : Relay Y E α) {f : α → γ} {f' : α → δ} (hf : ∀ a, Rel' (f a) (f' a)) : Cp N g key Rel' (f <$> x) (f' <$> x) :=
  (refl x).map fun a _ e => e ▸ hf a
theorem ite {c : Prop} [Decidable c] {x' : Relay Y E α} {y' : Relay Y E β} (h : c → Cp N g key Rel x y) (h' : ¬ c → Cp N g key Rel x' y') :
    Cp N g key Rel (if c then x else x') (if c then y else y') := by
  split_ifs with a
  exacts [h a, h' a]
theorem engine {s s' : Copy Y E} {z : E.Call} {Rel : _ → _ → Prop} (h : Coupled Rel 1 0 (engOn X g.hash s z) (engOn X g.hash s' z)) :
    Cp N g key Rel (s.engine X z) (s'.engine X z) := fun w => by
  rw [runR_engine, runR_engine]
  exact Coupled.map (h.mono (fun _ _ r => ⟨r, rfl⟩) le_rfl le_rfl)
end Cp

end RobustTables.Batch.Over.Near
