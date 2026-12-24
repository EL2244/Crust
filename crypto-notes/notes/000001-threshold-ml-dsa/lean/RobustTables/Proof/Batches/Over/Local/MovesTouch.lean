import RobustTables.Proof.Batches.Over.Local.MovesPlain

/-! # The moves that name streams, read pieces and start runs -/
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

theorem put_where {G : SeedEngine.Setting} (f : G.H → ℕ → β) (i n b j m) : put f i n b j m = if j = i ∧ m = n then b else f j m := by
  by_cases e : j = i
  · subst e; simp [Setting.put, update_apply]
  · simp [Setting.put, e]
/-- The relation between the two sides. -/
def Sides (ω : Drawn F) (r r' : Right Y E) : Prop := r'.2 = r.2 ∧ ∃ as, Close ω as r.1 r'.1

theorem fix_close {r r' : Right Y E} (R : Sides ω r r') (k marks beside) : Coupled (fun a b => a.1 = b.1 ∧ Sides ω a.2 b.2) 1 0
    (ahead X N g key true ω (.fix k marks beside) r) (ahead X N g key false ω (.fix k marks beside) r') := by
  obtain ⟨s, w⟩ := r
  obtain ⟨s', w'⟩ := r'
  obtain ⟨rfl, as, c⟩ := R
  obtain ⟨f, m, rfl⟩ : ∃ f m, s' = re s f m := ⟨_, _, c.same⟩
  refine Coupled.mono (Rel := fun a b => Sides ω a.2 b.2) ?_ (fun _ _ h => ⟨rfl, h⟩) le_rfl le_rfl
  simp only [ahead, if_true, Bool.false_eq_true, if_false]
  by_cases e : s.home.fixed.isSome
  · rw [if_pos e, if_pos e]; exact Coupled.pure ⟨rfl, as, c⟩
  rw [if_neg e, if_neg e]
  have e' : s.home.fixed = none := by simpa using e
  obtain ⟨a, a', b, b', d⟩ := c.early e'
  dsimp only at a' b'
  have no (i n y) : as i n ≠ some y := fun h => by
    have := (c.tags i n y.1 y.2 h).1
    rw [d] at this; cases this
  rw [engOn, engOn, eng_fix, eng_fix, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map, a, a', b, b']
  have sm := c.pair.sims
  refine Coupled.pure ⟨rfl, as, rfl, ⟨rfl, c.pair.runs, rfl, ?_, sm.world, sm.base, sm.live, sm.verdict⟩, ?_, fun i n rid P h => (no _ _ _ h).elim,
    c.records, c.runs, nofun, fun _ => ⟨fun _ => k, rfl, rfl, rfl, rfl, fun P rid h => ?_⟩⟩
  · have := sm.same
    dsimp only at this ⊢
    rw [this]; rfl
  · have := c.func
    dsimp only at this ⊢
    rw [this]; rfl
  · dsimp only at h
    rw [d] at h; cases h

theorem touched_close {r r' : Right Y E} (e : r'.2 = r.2) (c : Close ω as r.1 r'.1) (fx : r.1.home.fixed.isSome) (rid S) :
    let a := touched key true (ω.1 rid S) r rid S; let b := touched key false (ω.1 rid S) r' rid S
    b.2 = a.2 ∧ Close ω as a.1 b.1 ∧ (a.1.rounds rid S).isSome ∧ a.1.home = r.1.home := by
  obtain ⟨s, w⟩ := r
  obtain ⟨s', w'⟩ := r'
  obtain rfl : w' = w := e
  obtain ⟨f, m, rfl⟩ : ∃ f m, s' = re s f m := ⟨_, _, c.same⟩
  dsimp only at c fx
  by_cases t : (s.rounds rid S).isSome
  · simp only [touched, t, if_true]
    exact ⟨trivial, c, trivial, trivial⟩
  have fx' : s.home.fixed ≠ none := by simpa [Option.isSome_iff_ne_none] using fx
  obtain ⟨k', a, a', b, b', d⟩ := c.late fx'
  dsimp only at a' b'
  have kits : kitsOf C' (if h : Nonempty (F.setting C C').Program then (re s f m).known rid h.some else fun _ => (default, 0)) (ω.1 rid S) =
      kitsOf C' (if h : Nonempty (F.setting C C').Program then s.known rid h.some else fun _ => (default, 0)) (ω.1 rid S) := by
    split_ifs
    · unfold Copy.known
      rw [b, show (re s f m).func.known = _ from b']; rfl
    · rfl
  have grow {z} {rid' S'} (h : (s.rounds rid' S').isSome) : (update s.rounds rid (update (s.rounds rid) S (some z)) rid' S').isSome := by
    by_cases u : rid' = rid
    · subst u
      rw [update_self]
      by_cases v : S' = S
      · subst v; rw [update_self]; rfl
      · rw [update_of_ne v]; exact h
    · rw [update_of_ne u]; exact h
  simp only [touched, t, Bool.false_eq_true, if_false, if_true, kits]
  refine ⟨trivial, ⟨rfl, ⟨rfl, c.pair.runs, ?_⟩, ?_, fun i n rid P h => ⟨grow (c.tags i n rid P h).1, (c.tags i n rid P h).2⟩,
    fun rid B h => grow (c.records rid B h), fun j n rid o h => grow (c.runs j n rid o h), fun q => (fx' q).elim, fun _ => ?_⟩, by simp, trivial⟩
  · have sm := c.pair.sims
    refine ⟨rfl, ?_, sm.world, sm.base, sm.live, sm.verdict⟩
    have := sm.same
    dsimp only [enter] at this ⊢
    rw [this]; rfl
  · have := c.func
    dsimp only [enter] at this ⊢
    rw [this]; rfl
  · let k₂ (P : (F.setting C C').Program) : (F.setting C C').Table := if P.preparers = S then
      { k' P with src := update (k' P).src rid (withRounds ((k' P).src rid) (roundsOf C' (ω.1 rid S))) } else k' P
    have fl (P) : filled ω P (k₂ P) = filled ω P (k' P) := by
      unfold k₂
      split_ifs
      · unfold filled
        congr 1
        funext n
        by_cases u : n = rid
        · subst u; dsimp only; rw [update_self]; rfl
        · dsimp only; rw [update_of_ne u]
      · rfl
    refine ⟨k₂, by simp only [fl]; exact a, by dsimp only [enter]; rw [a']; rfl, by simp only [fl]; exact b, ?_, fun P n h => ?_⟩
    · dsimp only [enter]
      rw [b']
      refine congrArg some (funext fun P => ?_)
      unfold k₂
      dsimp only
      split_ifs <;> rfl
    · rw [fl]
      unfold k₂
      dsimp only at h
      by_cases u : n = rid
      · subst u
        rw [update_self] at h
        split_ifs with v
        · dsimp only; rw [update_self, ← v]; rfl
        · rw [update_of_ne v] at h; exact d P n h
      · rw [update_of_ne u] at h
        split_ifs
        · dsimp only; rw [update_of_ne u]; exact d P n h
        · exact d P n h
theorem read_close {r r' : Right Y E} (R : Sides ω r r') (rid S) : Coupled (fun a b => a.1 = b.1 ∧ Sides ω a.2 b.2) 1 0
    (ahead X N g key true ω (.read rid S) r) (ahead X N g key false ω (.read rid S) r') := by
  obtain ⟨e, as, c⟩ := R
  have hh : r'.1.home = r.1.home := by rw [c.same]
  have hk : r'.1.key = r.1.key := by rw [c.same]
  simp only [ahead, hh, hk]
  refine Coupled.pure ?_
  split_ifs with h
  · obtain ⟨a, b, -, -⟩ := touched_close (key := key) e c h.1 rid S
    exact ⟨by rw [b.same], a, as, b⟩
  · exact ⟨rfl, e, as, c⟩

/-! ## Starts -/
variable (h : Hashes E) (j : p.Party) (t : Bytes) (f : (F.setting C C').Func)
theorem started_knowing (n) : started X h j t (knowing n f) = ((started X h j t f).1, knowing n (started X h j t f).2) := by
  unfold started
  cases X.request t with
  | none => rfl
  | some o =>
    simp only [Option.elim_some, show (knowing n f).salt = f.salt from rfl, show (knowing n f).records = f.records from rfl,
      show (knowing n f).store = f.store from rfl]
    split_ifs <;> rfl
theorem used_start {f₁ : (F.setting C C').Func} (a : f₁.count = f.count) (b : f₁.salt = update f.salt j none) (i m) (u : Used f i m) : Used f₁ i m := by
  unfold Used at u ⊢
  rw [a, b]
  refine u.imp_right fun u => ⟨u.1, ?_⟩
  by_cases c : i = j
  · subst c; exact update_self ..
  · rw [update_of_ne c]; exact u.2
theorem started_spec {o} (e : X.request t = some o) : let r := started X h j t f; let rid : F.Dg := h (.inl (.name (.inr t)))
    r.2.known = f.known ∧ (∀ i m, Used f i m → Used r.2 i m) ∧
    (∀ rid' B, r.2.records rid' = some B → (∃ B₀, f.records rid' = some B₀ ∧ B.req = B₀.req) ∨ (rid' = rid ∧ B.req.prog = o.program (X.layout o))) ∧
    ∀ b, r.1 = some b → b = (rid, f.count j) ∧ ¬ Used f j (f.count j) ∧ Used r.2 j (f.count j) := by
  unfold started
  simp only [e, Option.elim_some]
  split_ifs with a b
  · refine ⟨rfl, used_start j f rfl rfl, fun rid' B u => ?_, fun _ u => ⟨(Option.some.inj u).symm, ?_, .inr ⟨rfl, update_self ..⟩⟩⟩
    · simp only [Func.note, update_apply] at u
      split_ifs at u with c
      · cases u
        subst c
        rcases v : f.records (h (.inl (.name (.inr t)))) with _ | B₀
        · exact .inr ⟨rfl, rfl⟩
        · exact .inl ⟨B₀, rfl, rfl⟩
      · exact .inl ⟨B, u, rfl⟩
    · rintro (u | u)
      · exact lt_irrefl _ u
      · rw [a.2] at u; cases u.2
  · exact ⟨rfl, used_start j f rfl rfl, fun _ B u => .inl ⟨B, u, rfl⟩, nofun⟩
  · exact ⟨rfl, fun _ _ u => u, fun _ B u => .inl ⟨B, u, rfl⟩, nofun⟩
theorem engOn_start (jp : JoinPar) {s s' : Copy Y E} (c : Close ω as s s') {o} (e : X.request t = some o)
    (tc : (s.rounds (h (.inl (.name (.inr t)))) o.crew).isSome) :
    Coupled (fun a b => a.1 = b.1 ∧ (∃ as, Close ω as a.2 b.2) ∧ a.2.home = s.home ∧ a.2.rounds = s.rounds ∧
      ∀ rid y, a.1 = .started rid y → rid = h (.inl (.name (.inr t)))) 1 0
      (engOn X h s (.inr (.start j (.inr t) ()))) (engOn X h s' (.inr (.start j (.inr t) ()))) := by
  obtain ⟨k, u, rc, sp⟩ := started_spec h j t s.func e
  have rc' (rid B) (v : (started X h j t s.func).2.records rid = some B) : (s.rounds rid B.req.prog.preparers).isSome := by
    rcases rc rid B v with ⟨B₀, a, b⟩ | ⟨a, b⟩
    · rw [b]; exact c.records rid B₀ a
    · rw [a, b]; exact tc
  rw [engOn, engOn, eng_start, eng_start, c.func, started_knowing]
  dsimp only
  rcases v : (started X h j t s.func).1 with _ | b
  · simp only [Option.elim_none, PMF.pure_map]
    exact Coupled.pure ⟨rfl, ⟨as, c.after c.pair k (fun i n rid P a => ⟨(c.tags i n rid P a).1, u _ _ (c.tags i n rid P a).2⟩) rc'⟩, rfl, rfl, nofun⟩
  obtain ⟨rfl, nu, us⟩ := sp b v
  have fr : as j (s.func.count j) = none := by
    rcases a : as j (s.func.count j) with _ | y
    · rfl
    · exact (nu (c.tags _ _ y.1 y.2 a).2).elim
  have ps : X.profile.parse (.inr t) = some ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ := by
    show (X.request t).map _ = _
    rw [e]; rfl
  have tg (i n rid P) (a : put as j (s.func.count j) (some (h (.inl (.name (.inr t))), o.program (X.layout o))) i n = some (rid, P)) :
      (s.rounds rid P.preparers).isSome ∧ Used (started X h j t s.func).2 i n := by
    rw [put_where] at a
    split_ifs at a with d
    · cases a; rw [d.1, d.2]; exact ⟨tc, us⟩
    · exact ⟨(c.tags i n rid P a).1, u _ _ (c.tags i n rid P a).2⟩
  have mt : Meet (put as j (s.func.count j) (some (h (.inl (.name (.inr t))), o.program (X.layout o)))) s.sim.base.known s'.sim.base.known :=
    fun i n rid P a => by
      have t := (tg i n rid P a).1
      by_cases e : s.home.fixed = none
      · rw [(c.early e).2.2.2.2] at t; cases t
      · obtain ⟨k', a, b, -, -, d⟩ := c.late e
        rw [a, b]
        show flat (k' P) rid = flat (filled ω P (k' P)) rid
        unfold flat
        rw [d P rid t]; rfl
  simp only [Option.elim_some, joining, PMF.map_comp]
  refine Coupled.map (((jp p F C C' E X j t _ _ _ as _ _ _ _ ps fr mt c.pair).run (S := Eq)
    (fun z f _ _ r => r ▸ (Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl⟩) le_rfl le_rfl) rfl).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨a, w⟩, _⟩ ⟨⟨_, w'⟩, _⟩ ⟨⟨rfl, pr⟩, -⟩
  exact ⟨rfl, ⟨_, c.after pr k tg rc'⟩, rfl, rfl, fun _ _ d => by cases d; rfl⟩
theorem Close.dealt {s s' : Copy Y E} (c : Close ω as s s') {rid o} (tc : (s.rounds rid o.crew).isSome) (y) :
    Close ω as (dealt X s rid o y) (dealt X s' rid o y) := by
  have kn := c.known (P := o.program (X.layout o)) tc
  obtain ⟨f, m, rfl⟩ : ∃ f m, s' = re s f m := ⟨_, _, c.same⟩
  refine ⟨rfl, c.pair, ?_, c.tags, c.records, c.runs, c.early, c.late⟩
  have := c.func
  unfold Over.dealt
  rw [kn]
  dsimp only at this ⊢
  rw [this]; rfl
theorem start_close (jp : JoinPar) {r r' : Right Y E} (R : Sides ω r r') : Coupled (fun a b => a.1 = b.1 ∧ Sides ω a.2 b.2) 1 0
    (ahead X N g key true ω (.start j t) r) (ahead X N g key false ω (.start j t) r') := by
  obtain ⟨e, as, c⟩ := R
  have hh : r'.1.home = r.1.home := by rw [c.same]
  have hk : r'.1.key = r.1.key := by rw [c.same]
  have hr : r'.1.func.records = r.1.func.records := by rw [c.func]; rfl
  simp only [ahead, hh, hk, hr]
  split_ifs with a
  swap
  · exact Coupled.pure ⟨rfl, e, as, c⟩
  rcases q : X.request t with _ | o
  · exact Coupled.pure ⟨rfl, e, as, c⟩
  obtain ⟨e₁, c₁, tc, h₁⟩ := touched_close (key := key) e c a.1 (g.hash (.inl (.name (.inr t)))) o.crew
  simp only [Option.elim_some]
  refine Coupled.map ((engOn_start g.hash j t jp c₁ q tc).mono ?_ le_rfl le_rfl)
  rintro ⟨y, u⟩ ⟨_, u'⟩ ⟨rfl, ⟨as', d⟩, hu, ru, st⟩
  dsimp only at d hu ru st ⊢
  have rec' : u'.func.records = u.func.records := by rw [d.func]; rfl
  have tc' : (u.rounds (g.hash (.inl (.name (.inr t)))) o.crew).isSome := by rw [ru]; exact tc
  rw [rec']
  refine ⟨rfl, e₁, as', ?_⟩
  have dl : ∀ (P : Prop) [Decidable P], let v := if P then dealt X u (g.hash (.inl (.name (.inr t)))) o (ω.2 (g.hash (.inl (.name (.inr t))))) else u
      Close ω as' v (if P then dealt X u' (g.hash (.inl (.name (.inr t)))) o (ω.2 (g.hash (.inl (.name (.inr t))))) else u') ∧ v.home = u.home ∧
        v.rounds = u.rounds := fun P _ => by
    dsimp only
    split_ifs
    exacts [⟨d.dealt tc' _, rfl, rfl⟩, ⟨d, rfl, rfl⟩]
  obtain ⟨d₁, d₂, d₃⟩ := dl (r.1.func.records (g.hash (.inl (.name (.inr t)))) = none ∧ u.func.records (g.hash (.inl (.name (.inr t)))) ≠ none)
  split
  · rename_i rid z
    refine d₁.home (by rw [d₂, hu, h₁]) fun i n rid' o' v => ?_
    rw [d₃]
    have v' : put (G := F.setting C C') r.1.home.runs j (r.1.home.salts j) (some (rid, o)) i n = some (rid', o') := v
    rw [put_where] at v'
    split_ifs at v'
    · cases v'; rw [st _ _ rfl]; exact tc'
    · exact d.runs i n rid' o' (by rw [hu, h₁]; exact v')
  · exact d₁

end RobustTables.Batch.Over.Near
