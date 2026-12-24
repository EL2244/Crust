import LargeTables.Proof.Many.Begin
import LargeTables.Proof.Many.Pass

/-! # A start keeps the relation, and so does each call -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable (M : Fin k → Mat) (key : KeyOnly.Key) {X i} {l : F.Homes k × F.setting.Func} {u : Right F k} {j : p.Party} {y : F.Order × (p.Party → F.Dg)}
theorem next_facts {st next : F.Stage} {o : F.Order} (h : st.next o = some next) : (∀ g ∈ source o, g ∈ kept st) ∧ ∀ g ∈ kept next, g ∈ kept st := by
  unfold Stage.next at h
  split at h
  · cases h; exact ⟨nofun, nofun⟩
  · split at h <;> cases h
    next c => exact ⟨fun g e => by cases e; rw [c.1]; rfl, fun _ e => e⟩
  · split at h <;> cases h
    next c => exact ⟨fun g e => c ▸ e, fun _ e => e⟩
  · split at h <;> cases h
    exact ⟨nofun, fun _ e => e⟩
  · cases h
theorem tests_copy (R : Rel X i l u) (hj : j ∈ l.1.ready) (P) : Tests j y u.1.2 P ↔ Tests j y l.2 P := by
  rw [Tests, Tests, R.copy.newest j hj, R.copy.store]
  refine and_congr_right fun _ => forall₂_congr fun ρ x => ?_
  have sh (g ρ' x') : (u.1.2.held j g ρ' x').map (·.1) = (l.2.held j g ρ' x').map (·.1) := by
    simp only [Func.held, R.copy.passed]
    split
    · have := (R.copy.made g).1
      simp only [Func.outs]
      generalize u.1.2.made g = a, l.2.made g = b at this
      rcases a with _ | a <;> rcases b with _ | b <;> first | rfl | exact congrFun₃ (Option.some.inj this) j ρ' x' | cases this
    · rfl
  unfold Program.given
  split
  · rfl
  · next ρ' g x' m _ =>
    have := sh g ρ' x'
    generalize u.1.2.held j g ρ' x' = a, l.2.held j g ρ' x' = b at this
    rcases a with _ | a <;> rcases b with _ | b <;> first | rfl | skip
    · cases this
    · cases this
    · simp only [Option.bind_some, Option.some.inj this]; split <;> rfl
  · rfl
theorem tests_part (R : Rel X i l u) (hj : j ∈ l.1.ready) {P} (hP : X.program y.1 = some P) (src : ∀ g ∈ source y.1, Owned l.1 l.2 i g) :
    Tests j y u.2.2 P ↔ Tests j y l.2 P := by
  rw [Tests, Tests, R.part.newest j hj, R.part.store, given_congr hP j _ (held' := l.2.held j) fun g hg => ?_]
  have e : (∃ n, u.2.2.passed j n = some g) ↔ ∃ n, l.2.passed j n = some g := exists_congr fun n => by
    rw [R.part.passed]
    refine ⟨fun h => by split at h; exacts [h, nomatch h], fun h => (if_pos ?_).trans h⟩
    obtain ⟨d, D, e₁, e₂, e₃⟩ := R.inv.passed j n g h
    obtain ⟨z, r, a₁, a₂, -⟩ := R.inv.record d D e₂
    exact ⟨d, D, z, e₁, e₂, a₁, R.inv.unique ⟨d, D, z, e₂, a₁, a₂, e₃⟩ (src g hg) ▸ a₂⟩
  simp only [Func.held, e, Func.outs, R.part.made, if_pos (src g hg)]
theorem alike_at (R : Rel X i l u) (P rid) : Alike (recordAt y u.1.2 P rid) (recordAt y l.2 P rid) ∧
    ((∀ D ∈ l.2.records rid, ¬ Ours i l.1 D.x) → recordAt y u.1.2 P rid = recordAt y l.2 P rid) := by
  have := R.copy.records rid
  unfold recordAt
  generalize u.1.2.records rid = a, l.2.records rid = b at this
  cases this with
  | none => exact ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ => rfl⟩
  | some h => exact ⟨h.1, fun c => h.2 (h.1.1 ▸ c _ rfl)⟩
theorem takes_copy (R : Rel X i l u) (P rid) : Takes j y u.1.2 P rid ↔ Takes j y l.2 P rid := by
  have a := (alike_at (y := y) R P rid).1
  rw [Takes, Takes, a.1, ← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, a.2.2.2]
theorem joins (R : Rel X i l u) {r} (c : j ∈ l.1.ready ∧ ∀ r' ∈ l.1.owner y, r' = r) {next} (hn : ((l.1.home r).stage j).next y.1 = some next) {P}
    (hP : X.program y.1 = some P) {rid} (t : Takes j y l.2 P rid) : Joins X l.1 l.2 j y r rid (recordAt y l.2 P rid) := by
  refine ⟨R.inv, c.1, c.2, t.1, ?_, fun g hg => R.inv.stage r j g ((next_facts hn).1 g hg)⟩
  unfold recordAt
  rcases l.2.records rid with _ | D
  exacts [.inr ⟨rfl, rfl, hP⟩, .inl rfl]
/-- The memory of run r takes the new run. -/
theorem inv_started {s : F.Homes k} {f} (I : Inv X s f) {r next} (hn : ((s.home r).stage j).next y.1 = some next) (ru : Runs s f r j (s.salts j)) :
    Inv X (setHome s r (started { s.home r with salts := s.salts } j y.1 next true)) f := by
  refine { I with runs := fun a b m x => ?_, stage := fun a b g x => ?_ }
  · by_cases ha : a = r
    · subst ha
      simp only [setHome, update_self, started, if_true, put_apply] at x
      split at x
      · next c => obtain ⟨rfl, rfl⟩ := c; exact ru
      · exact I.runs a b m x
    · simp only [setHome, update_of_ne ha] at x; exact I.runs a b m x
  · by_cases ha : a = r
    · subst ha
      simp only [setHome, update_self, started, if_true] at x
      exact (keeps_at (D := fun _ => False) (s.home a) _ j next rfl (fun g e => .inl ((next_facts hn).2 g e)) b g x).elim (I.stage a b g) False.elim
    · simp only [setHome, update_of_ne ha] at x; exact I.stage a b g x

theorem start_other (R : Rel X i l u) {r} (hr : r ≠ i) (c : j ∈ l.1.ready ∧ ∀ r' ∈ l.1.owner y, r' = r) :
    Below X i ((fun o => (o.1.1, admitted j y l.1 r o.1.1 o.1.2, o.2)) <$> starts X j y (homeL l r) l.2)
      ((fun o => (o.1.1, (admitted j y u.1.1 r o.1.1 o.1.2, o.2), u.2)) <$> starts X j y (homeL l r) u.1.2) := by
  have no {f t} (a : Near j l.2 f) (b : Near j u.1.2 t) : Rel X i (admitted j y l.1 r none (homeL l r), f) ((admitted j y u.1.1 r none (homeL l r), t), u.2) := by
    have := (R.touch r).refused (j := j) a b (.inl rfl)
    rwa [R.homeR_eq hr] at this
  unfold starts
  rcases hn : ((homeL l r).stage j).next y.1 with _ | next
  · exact Below.pure (no (.inl rfl) (.inl rfl))
  simp only [Option.elim, _root_.map_bind, Functor.map_map]
  refine Below.same _ fun a => ?_
  unfold begun
  rcases hP : X.program y.1 with _ | P
  · exact Below.pure (no (.inl rfl) (.inl rfl))
  simp only [Option.elim, tests_copy R c.1]
  split
  · simp only [Functor.map_map]
    refine Below.map _ fun rid => ?_
    simp only [named', takes_copy R]
    split
    · next t =>
      have J := joins R c hn hP t
      have eq := (alike_at (y := y) R P rid).2 fun D hD o => hr (J.ours_new.1 (by
        rcases J.old with e | e
        · cases e.symm.trans hD; exact (J.ours_iff e).2 o
        · cases e.1.symm.trans hD))
      refine ⟨by rw [R.copy.count], inv_started (s := taken l.1 j y r) J.inv' hn ((J.runs (a := a)).2 (by rw [if_pos ⟨rfl, by rw [R.inv.count]; rfl⟩])),
        fun b hb => ?_, rfl, ?_, ?_, ?_, { J.copy R.copy (alike_at R P rid).1 fun _ => ⟨eq, rfl⟩ with }, { J.skip R.part hr with }⟩
      · simp only [admitted, setHome, update_apply, R.homes b hb]; rfl
      · simp only [admitted, R.ready]
      · simp only [admitted, R.owner]; rfl
      · simp only [admitted, setHome, update_of_ne hr.symm, R.home]; rfl
    · exact ⟨rfl, no (.inr rfl) (.inr rfl)⟩
  · exact Below.pure (no (.inl rfl) (.inl rfl))

theorem start_own (R : Rel X i l u) (c : j ∈ l.1.ready ∧ ∀ r' ∈ l.1.owner y, r' = i) :
    Below X i ((fun o => (o.1.1, admitted j y l.1 i o.1.1 o.1.2, o.2)) <$> starts X j y (homeL l i) l.2)
      ((fun o => (o.1.1.1, (admitted j y u.1.1 i o.1.1.1 o.1.1.2, o.1.2), o.2)) <$> goR C C' N X ν i M key u i (.start j y)) := by
  intro K K' b T
  have hm : u.2.1 = homeL l i := R.home
  have no {f w T} (a : Near j l.2 f) (e : Near j u.2.2 w) : val (K (none, admitted j y l.1 i none (homeL l i), f)) T ≤
      val (K' (none, (admitted j y u.1.1 i none (homeR u i), u.1.2), homeL l i, w)) T :=
    b _ _ _ (hm ▸ (R.touch i).refused (j := j) a (.inl rfl) e) T
  rw [goR_start_own, bind_map_left, bind_map_left, LawfulMonad.bind_assoc, val_extra (.inl (.inl (.inl (.inl (.inl (.name (.inl y))))))), val_seq (nameOf y)]
  erw [lawWith_call]
  refine mean_mono _ fun d hd => ?_
  have nm := val_named (k := k) y (grows_ro _ T d hd).2
  obtain ⟨rid, T⟩ := d
  dsimp only at nm ⊢
  rw [hm]
  unfold starts
  rcases hn : ((homeL l i).stage j).next y.1 with _ | next
  · split
    · exact (no (.inl rfl) (.inl rfl)).trans_eq (by rw [← hm]; rfl)
    · exact no (.inl rfl) (.inl rfl)
  have src (g) (hg : g ∈ source y.1) : Owned l.1 l.2 i g := R.inv.stage i j g ((next_facts hn).1 g hg)
  simp only [Option.elim, LawfulMonad.bind_assoc, bind_map_left]
  rw [val_drawn]
  split
  · next cl =>
    refine mean_le _ fun a _ => le_of_le_of_eq ?_ (show val (K' (none, (admitted j y u.1.1 i none (homeR u i), u.1.2), homeL l i, u.2.2)) T = _ by rw [← hm]; rfl)
    unfold begun
    rcases X.program y.1 with _ | P
    · exact no (.inl rfl) (.inl rfl)
    simp only [Option.elim]
    split
    · rw [bind_map_left, nm, named', if_neg]
      · exact no (.inr rfl) (.inl rfl)
      · obtain ⟨D, h₁, h₂⟩ := cl
        exact fun t => h₂ (by have := ((takes_copy R P rid).2 t).1; rwa [recordAt, h₁] at this)
    · exact no (.inl rfl) (.inl rfl)
  · next cl =>
    simp only [LawfulMonad.bind_assoc, bind_map_left]
    rw [val_drawn]
    refine mean_mono _ fun a _ => ?_
    unfold begun
    rcases hP : X.program y.1 with _ | P
    · exact no (.inl rfl) (.inl rfl)
    simp only [Option.elim, tests_part R c.1 hP src, tests_copy R c.1]
    by_cases ts : Tests j y l.2 P
    · have same : recordAt y u.2.2 P rid = recordAt y l.2 P rid := by
        rw [recordAt, recordAt, R.part.records]
        rcases h : l.2.records rid with _ | D
        · rfl
        · have := R.copy.records rid
          rw [h] at this
          generalize h' : u.1.2.records rid = e at this
          cases this with | @some D' _ al =>
          have x : D.x = .inl y := al.1.1 ▸ not_not.1 fun n => cl ⟨D', h', n⟩
          obtain ⟨z, r, a₁, a₂, -⟩ := R.inv.record rid D h
          cases x.symm.trans a₁
          rw [Option.filter_some, if_pos (decide_eq_true ⟨y, x, c.2 r a₂ ▸ a₂⟩)]
      have tw : Takes j y u.2.2 P rid ↔ Takes j y l.2 P rid := by rw [Takes, Takes, same]
      simp only [if_pos ts, bind_map_left, nm, named']
      by_cases t : Takes j y l.2 P rid
      · have J := joins R c hn hP t
        simp only [if_pos t, if_pos (tw.2 t), same, Option.isSome_some, if_true, Functor.map_map, bind_map_left]
        rw [nm]
        simp only [named', if_pos ((takes_copy R P rid).2 t), R.part.count]
        refine b _ (admitted j y l.1 i (some (rid, l.2.salts.count j)) (started (homeL l i) j y.1 next true), join l.2 j rid (recordAt y l.2 P rid) a)
          ((admitted j y u.1.1 i (some (rid, l.2.salts.count j)) (homeR u i), join u.1.2 j rid (recordAt y u.1.2 P rid) 0),
            started (homeL l i) j y.1 next true, join u.2.2 j rid (recordAt y l.2 P rid) a) ⟨inv_started (s := taken l.1 j y i) J.inv' hn ((J.runs (a := a)).2 (by rw [if_pos ⟨rfl, by rw [R.inv.count]; rfl⟩])),
          fun e he => ?_, R.salts, ?_, ?_, ?_, { J.copy R.copy (alike_at R P rid).1 fun h => (h rfl).elim with }, { J.part R.part with }⟩ _
        · simp only [admitted, setHome, update_of_ne he, R.homes e he]
        · simp only [admitted, R.ready]
        · simp only [admitted, R.owner]
        · simp only [admitted, setHome, update_self]
      · simp only [if_neg t, if_neg (mt tw.1 t)]; exact no (.inr rfl) (.inr rfl)
    · simp only [if_neg ts]; exact no (.inl rfl) (.inl rfl)

theorem step : Step := by
  rintro p F k C C' N X ν i M key l u R (z | ⟨r, x⟩)
  · have e : hostR C C' N X ν i M key (.inl z) u = (·, u) <$> up (onHash z) := by
      simp only [hostR, relay, serve_map, serve_call, outer, Functor.map_map]
    rw [e]; exact Below.map _ fun _ => ⟨rfl, R⟩
  cases x with
  | key => exact quiet C C' N ν M key R r _ trivial trivial (fun _ h => pure (none, h)) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => mild_same ..
  | share => exact quiet C C' N ν M key R r _ trivial trivial (fun _ h => pure ((), h)) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => mild_same ..
  | matrix =>
    exact quiet C C' N ν M key R r _ trivial trivial (fun A h => pure (if h.seeded then some A else none, h)) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => mild_same ..
  | weights g =>
    exact quiet C C' N ν M key R r _ trivial trivial (fun _ h => (·, h) <$> look (.weights g)) (fun _ _ => weights_eq ..) (fun _ _ => weights_eq ..)
      fun _ _ => leaves_map _ fun _ => mild_same ..
  | take j a y => exact quiet C C' N ν M key R r _ trivial trivial _ (fun _ _ => take_eq ..) (fun _ _ => take_eq ..) fun _ _ => take_mild ..
  | move x => exact quiet C C' N ν M key R r _ trivial trivial _ (fun _ _ => move_eq ..) (fun _ _ => move_eq ..) fun _ _ => move_mild ..
  | collect j n => exact collect C C' N ν M key R r j n
  | draw j => exact draw C C' N ν M key R r j
  | engine z =>
    cases z
    exacts [engine_hash C C' N ν M key R r _, engine_ready C C' N ν M key R r, engine_points C C' N ν M key R r, engine_chosen C C' N ν M key R r _ _,
      engine_pass C C' N ν M key _ _ _ _ _ R r]
  | start j y =>
    rw [hostL_start, hostR_start, R.ready, R.owner]
    split
    · next c =>
      rw [goL_start]
      by_cases hr : r = i
      · subst hr; exact start_own C C' N ν M key R c
      · rw [goR_start_other _ _ _ _ _ _ _ _ _ _ _ hr, R.homeR_eq hr, Functor.map_map]; exact start_other R hr c
    · exact Below.pure R

end LargeTables.Run.Many
