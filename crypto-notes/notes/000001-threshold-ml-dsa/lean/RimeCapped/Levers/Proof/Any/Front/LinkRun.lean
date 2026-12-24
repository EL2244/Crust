import RimeCapped.Levers.Proof.Any.Front.LinkRest
/-! # Any T of N: from single moves to a whole run behind the front -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Mid (hashHost)
open RimeCapped.Any (nearest)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G}

theorem via_forged (k : PK) (o : Forgery) (new : Bytes → Bytes → Prop) :
    (forged (call : Bytes → P Out) k o new).via (Code.hash D) = forged (Code.hash D) k o new := by
  simp only [forged, via_bind, via_recompute', via_verify', via_call, via_pure]
/-- The part of the relation that does not read sessions. -/
structure Bare (t : St G) (f : Front.State D) (c : Core.State G) : Prop where
  key₁ : f.key = t.key
  key₂ : c.key = t.key
  gid : f.gid = t.gid
  aimed : ∀ y ∈ c.log.aimed, y ∈ t.aimed
  flagged : ∀ y ∈ c.log.flagged, Released t.flags y
/-- The test of the forgery. -/
theorem judge_le (a : Rho × Mat) (w : Win) (L : Bare t f c) (T : Table D) (o : Forgery) :
    mean (run (judge' D a w o t) T) (fun r => ind r.1) ≤ mean (lawWith hashHost (c.key.elim (pure False) fun v =>
      forged call (.of a v) o (RimeCapped.Core.New w c.log.aimed c.log.flagged)) T.hashes) fun r => ind r.1 := by
  rw [judge', L.key₂]
  rcases t.key with _ | v
  · simp only [Option.elim_none, mean_run_pure, mean_lawWith_pure, le_refl]
  simp only [Option.elim_some]
  rw [← mean_run_via _ T fun p _ _ => ind p, via_forged]
  simp only [forged, mean_run_bind, mean_run_pure]
  refine mean_mono _ fun r _ => mean_mono _ fun r' _ => ind_mono (And.imp_right fun z => ?_)
  have := z.2
  unfold RimeCapped.Core.New
  split_ifs at this ⊢
  exacts [mt (L.aimed _) this, mt (L.flagged _) this]
theorem judge_zero (a : Rho × Mat) (w : Win) (bad : ¬ t.Sound) (T : Table D) (o : Forgery) :
    mean (run (judge' D a w o t) T) (fun r => ind r.1) = 0 := by
  rw [judge']
  rcases t.key with _ | v
  · simp only [Option.elim_none, mean_run_pure, ind_false]
  simp only [Option.elim_some, forged, mean_run_bind, mean_run_pure, bad, false_and, and_false, ind_false, mean_const]
/-- A run from records that disagree wins nothing. -/
theorem run_zero (hk : Keeps) (hn : 1 ≤ G.ρ.ns) (hK : G.ρ.ns ≤ G.ρ.K) (a : Rho × Mat) (w : Win) (p : Prog (Move G) (Move.Reply D) Forgery)
    (s : t.Steady) (bad : ¬ t.Sound) (T : Table D) :
    mean (lawWith (answer D a key) p (t, T)) (fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1) = 0 := by
  induction p generalizing t T with
  | ret o => simp only [lawWith, mean_pure]; exact judge_zero a w bad T o
  | draw l k ih => simp only [lawWith, mean_bind, ih _ s bad, mean_const]
  | ask m k ih =>
    simp only [lawWith, mean_bind]
    refine le_zero_iff.1 (mean_le _ fun r hr => ?_)
    have := (hk G hn hK D a key m t T r hr).1 s
    exact (ih r.1 this.1 (mt this.2 bad) r.2.2).le
/-- A whole run, for any relation R that each move keeps. -/
theorem link_run (hk : Keeps) (hn : 1 ≤ G.ρ.ns) (hK : G.ρ.ns ≤ G.ρ.K) (a : Rho × Mat) (w : Win) (R : St G → Front.State D → Core.State G → Prop)
    (bare : ∀ t f c, R t f c → Bare t f c)
    (step : ∀ m t T f c, R t f c → t.Fine → Sim a.2 key (answer D a key m (t, T)) (Front.answer D a m) (world T f c)
      fun r b s => ¬ r.2.1.Fine ∨ r.1 = b ∧ ∃ f c, s = world r.2.2 f c ∧ R r.2.1 f c)
    (start : R .start ⟨fun _ => none, none, none, [], fun _ => none, 0⟩ ⟨none, fun _ => .empty, .empty⟩) (p) :
    midWin D a key w p ≤ coreWin D a key w p := by
  have all (p : Prog (Move G) (Move.Reply D) Forgery) (t : St G) (T : Table D) (f : Front.State D) (c : Core.State G) (L : R t f c) (s : t.Fine) :
      mean (lawWith (answer D a key) p (t, T)) (fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1) ≤
      mean (lawWith (under (coreHost a.2 key D) (Front.answer D a)) p (world T f c)) fun r => mean (lawWith hashHost (r.2.2.1.key.elim
        (pure False) fun v => forged call (.of a v) r.1 (RimeCapped.Core.New w r.2.2.1.log.aimed r.2.2.1.log.flagged)) r.2.2.2) fun r => ind r.1 := by
    induction p generalizing t T f c with
    | ret o => simp only [lawWith, mean_pure]; exact judge_le a w (bare _ _ _ L) T o
    | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b t T f c L s
    | ask m k ih =>
      simp only [lawWith, mean_bind, under, mean_map]
      refine le_trans (mean_mono _ fun r hr => ?_) (step m t T f c L s (fun r => if r.2.1.Fine then
        mean (lawWith (answer D a key) (k r.1) r.2) fun r => mean (run (judge' D a w r.1 r.2.1) r.2.2) fun r => ind r.1 else 0)
        (fun b s => mean (lawWith (under (coreHost a.2 key D) (Front.answer D a)) (k b) s) _) ?_)
      · have kp := hk G hn hK D a key m t T r hr
        split_ifs with q
        · exact le_rfl
        · exact (run_zero hk hn hK a w (k r.1) (kp.1 fun u hu => (s.2.well u hu).stage).1 (fun z => q ⟨z, kp.2.1 s.2 z⟩) r.2.2).le
      rintro ⟨b, t', T'⟩ _ _ (bad | ⟨rfl, f', c', rfl, L'⟩)
      · exact (if_neg bad).le.trans zero_le
      · split_ifs with q
        · exact ih b t' T' f' c' L' q
        · exact zero_le
  refine (all p _ _ _ _ start ⟨by constructor <;> simp [St.start], sane_start⟩).trans_eq ?_
  rw [coreWin, law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map, Core.run]
  refine Eq.symm ((mean_lawWith_seq hashHost _ _ _ _).trans ?_)
  rw [mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  rfl
/-- With no party there is no session. -/
theorem bare_sim [IsEmpty (Party G)] (a : Rho × Mat) (m : Move G) (T : Table D) (L : Bare t f c) :
    Sim a.2 key (answer D a key m (t, T)) (Front.answer D a m) (world T f c)
      fun r b s => ¬ r.2.1.Fine ∨ r.1 = b ∧ ∃ f c, s = world r.2.2 f c ∧ Bare r.2.1 f c := by
  have none {β : Type} (h n : ℕ) (step : Rec G → Dig → PMF (Done D β)) (step') : Sim a.2 key (take t T h n step) (Front.take D h n step') (world T f c)
      fun r b s => ¬ r.2.1.Fine ∨ r.1 = b ∧ ∃ f c, s = world r.2.2 f c ∧ Bare r.2.1 f c := fun F Φ hF => by
    rw [Front.take, after_bind, after_get, take]
    rcases t.sessions[h]? with _ | u
    · rcases (world T f c).1.sessions[h]? with _ | u
      · simp only [Option.elim_none, mean_pure', after_pure]; exact hF _ _ _ (.inr ⟨rfl, f, c, rfl, L⟩)
      · exact isEmptyElim u.i
    · exact isEmptyElim u.i
  cases m with
  | hash y =>
    intro F Φ hF; simp only [answer, Front.answer, mean_map']
    rw [Mirrors.hash]; exact mean_mono _ fun r _ => hF _ _ _ (.inr ⟨rfl, f, c, rfl, L⟩)
  | ask z =>
    intro F Φ hF; simp only [answer, Front.answer, mean_map']
    rw [Mirrors.look]; exact mean_mono _ fun r _ => hF _ _ _ (.inr ⟨rfl, f, c, rfl, L⟩)
  | deal rest =>
    intro F Φ hF
    simp only [answer, Front.answer, mean_pure', after_bind, after_modify, after_pure]
    rw [after_core]
    simp only [Core.answer, mean_lawWith_pure, world, L.key₂, L.key₁]
    rcases e : t.key with _ | v
    · refine hF _ _ _ (.inr ⟨rfl, { f with key := some (image a.2 (nearest (key.piece G.C)) + rest) },
        { c with key := some (image a.2 (nearest (key.piece G.C)) + rest) }, rfl, ?_⟩)
      exact { L with key₁ := rfl, key₂ := rfl }
    · refine hF _ _ _ (.inr ⟨rfl, f, c, ?_, L⟩)
      simp [world, L.key₁, e]
  | name g =>
    intro F Φ hF
    simp only [answer, Front.answer, mean_pure', after_modify, world, L.key₁, L.gid]
    split_ifs with q
    · exact hF _ _ _ (.inr ⟨rfl, { f with gid := g }, c, by simp [world, L.key₁], { L with gid := rfl }⟩)
    · exact hF _ _ _ (.inr ⟨rfl, f, c, by simp [world, L.key₁, L.gid], L⟩)
  | commit i => exact isEmptyElim i
  | expire h =>
    intro F Φ hF
    simp only [answer, Front.answer, mean_map', after_discard]
    exact none h 0 _ _ _ _ fun v b s m => hF _ _ _ (m.imp_right fun m => ⟨rfl, m.2⟩)
  | _ => exact none _ _ _ _
theorem link_of (hk : Keeps) (step : ∀ G : Sharing, 1 ≤ G.ρ.ns → G.ρ.ns ≤ G.ρ.K → 0 ≤ G.ρ.η * G.ρ.V0 → 0 ≤ G.ρ.η * G.ρ.VB → 0 ≤ G.ρ.P →
    ∀ (D : Draws G) a key m ν t T (f : Front.State D) c, Tied key ν t f c → t.Fine →
      Sim a.2 key (answer D a key m (t, T)) (Front.answer D a m) (world T f c) (Moved key)) : Link := by
  intro G hn hK h1 h2 hP D a key w p
  rcases isEmpty_or_nonempty (Party G) with _ | ⟨⟨i⟩⟩
  · exact link_run hk hn hK a w Bare (fun _ _ _ => id) (fun m t T f c L _ => bare_sim a m T L) (by constructor <;> simp [St.start, Core.Record.empty]) p
  refine link_run hk hn hK a w (fun t f c => ∃ ν, Tied key ν t f c) (fun _ _ _ ⟨_, L⟩ => ⟨L.key₁, L.key₂, L.gid, L.aimed, L.flagged⟩)
    (fun m t T f c ⟨ν, L⟩ s F Φ hF => step G hn hK h1 h2 hP D a key m ν t T f c L s F Φ fun v b s' z =>
      hF v b s' (z.imp_right fun ⟨e, ν', f', c', e', L'⟩ => ⟨e, f', c', e', ν', L'⟩)) ⟨⟨0, fun _ => (i, 0)⟩, ?_⟩ p
  constructor <;> simp [St.start, Books.empty, Core.Record.empty, Owed, Listed, Tags]
end RimeCapped.Levers.Any.Middle
