import RobustTables.Proof.Chain.Over.Basic

/-! # The two sides agree on replies and roots of a run -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ α β : Type}
open MoulinCores (coupled_seq)
namespace Replying
variable {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds}
  {ω : Drawn F} {l : HallL E R σ} {r : HallR E R σ} {j : p.Party} {b : Name}

/-- A move of the run that ends in no pass changes the views and the tools alone. -/
theorem quiet {z : R.Turn C} (no : ∀ y, ¬ Fails g key (.run z) l y) {B : PMF (z.Reply × HallR E R σ)}
    (h : Coupled (fun a b => a.1.2.2 = none ∧ a.1.1 = b.1 ∧ Ties X code g key c υ ω ({ l.1 with track := a.1.2.1 }, a.2) b.2) 1 0
      (lawWith (beside (hostL X g) sd) (running ports code key l.1.home l.1.track z) l.2) B) :
    Coupled (fun a b => Dead c a.2.2.1.2 ∨ Won a.2 b.2 ∨ (a.1 = b.1 ∧ Ties X code g key c υ ω a.2 b.2)) 1 0 (marked X N code g sd key υ (.run z) l) B := by
  rw [marked, actL, PMF.map_comp, act, lawWith_seq, PMF.map_bind, ← PMF.bind_pure B]
  refine coupled_seq h ?_
  rintro ⟨⟨y, T, _⟩, s⟩ b ⟨rfl, e, t⟩
  show Coupled _ 1 0 ((PMF.pure _).map _) _
  rw [PMF.pure_map]
  exact Coupled.pure (.inr (.inr ⟨e, { t with whole := fun w => w.elim t.whole (no y) }⟩))
variable (t : Ties X code g key c υ ω l r)
include t
theorem runs_iff : Runs r.1.1.home j b ↔ Runs l.1.home j b := by
  simp only [Runs, show r.1.1.home.front.stage = l.1.home.front.stage from t.base.copied.stage, show r.1.1.home.takers = l.1.home.takers from t.base.copied.takers]
/-- New views with the same named values, and a new state of the tools. -/
theorem ties_put {T T' : R.Track} {K} (u : σ) (a : T.known = l.1.track.known) (a' : T'.known = r.2.track.known) (o : T.offers = l.1.track.offers)
    (o' : T'.offers = r.2.track.offers) (s : T'.string = r.2.track.string) (e : T'.runs = T.runs)
    (k : ∀ j b u ph, T.runs j b = some (u, ph) → ph ≠ .over → (u.said = [] ∧ ph = .talking) ∨
      (u.said ≠ [] ∧ K j b = u.first.2 ∧ u.first.2 ⊆ (Y.firm.attempts b).toFinset)) :
    Ties X code g key c υ ω ({ l.1 with track := T }, l.2.1, u) (r.1, ⟨K, T', r.2.broken, u, r.2.cut⟩) :=
  { t with
    side := rfl, known := a'.trans (t.known.trans a.symm), runs := e, sets := k
    offers := fun b => by rw [show T'.offers b = _ from congrFun o' b, t.offers b, ← o]
    offered := fun b h => t.offered b (o ▸ h)
    string := fun b x h => t.string b x (s ▸ h) }
omit t in
theorem own_no (h : ¬ Runs l.1.home j b) (no : α) (f) :
    lawWith (beside (hostL X g) sd) (onOwn (C' := C') key l.1.home l.1.track j b no f) l.2 = .pure (no, l.2) := by
  refine (beside_onOwn _ _ _ _ _ _ l.2.1 l.2.2).trans ?_
  split
  · exact if_neg h
  · rfl
/-- A step on own points and the step on values and named points. -/
theorem own_both (gr : r.2.cut b ≠ none → ∀ k o (u : R.Sight), let G := ground C' key k o (readPieces l.1.home j (piecesOf C' g.hidden l.1.home b)) (readPoints l.1.home j) j
      let G' : R.Ground := ⟨(trueUnder key r.1.2.2.2).less Y.firm r.2.cut, k, offerOn l.1.home ((r.2.cut b).getD ∅) o.1, o.2,
        fun a => (unnamed r.1.2.1 r.2.cut).at' (some (.attempt a))⟩
      u.sending C {j} G b j = u.sending C C'.1 G' b j ∧ entering C' u G b j = u.entering C G' b j C')
    (run : Runs l.1.home j b) {Rel : α → β → Prop} {no no'} (h₀ : Rel no no') {f} {f' : R.Ground → R.Over C (Cells Y) Cells.Val β}
    (h : ∀ G G', (∀ u : R.Sight, u.sending C {j} G b j = u.sending C C'.1 G' b j ∧ entering C' u G b j = u.entering C G' b j C') → Alike Rel (f G) (f' G')) :
    Coupled (fun a b => Rel a.1 b.1 ∧ a.2 = (l.2.1, b.2)) 1 0 (lawWith (beside (hostL X g) sd) (onOwn (C' := C') key l.1.home l.1.track j b no f) l.2)
      (lawWith (sided g.right sd) (onBatch (unnamed r.1.2.1 r.2.cut) ((trueUnder key r.1.2.2.2).less Y.firm r.2.cut) r.2.track j b (pure no') f') r.2.side) := by
  rw [show l.2 = (l.2.1, l.2.2) from rfl, beside_onOwn, onBatch, t.known, t.offers b, t.side]
  rcases l.1.track.known with _ | k
  · exact Coupled.pure ⟨h₀, rfl⟩
  rcases ho : l.1.track.offers b with _ | o
  · exact Coupled.pure ⟨h₀, rfl⟩
  simp only [Option.map_some]
  rw [if_pos run, if_pos (show (unnamed r.1.2.1 r.2.cut).stage j b = .ready from (t.base.fronts.stage j b).2.1.2 run.1)]
  exact (h _ _ (gr (t.offered b (ho.trans_ne nofun)).2 k o)).run _ _ _ _ _
theorem refused {γ : Type} (y : γ) : Coupled (fun (a : (γ × R.Track × Option (p.Party × Name × R.Sight)) × Eng E × σ) (b : γ × HallR E R σ) =>
    a.1.2.2 = none ∧ a.1.1 = b.1 ∧ Ties X code g key c υ ω ({ l.1 with track := a.1.2.1 }, a.2) b.2) 1 0 (.pure ((y, l.1.track, none), l.2)) (.pure (y, r)) :=
  Coupled.pure ⟨rfl, rfl, t⟩

omit t in
theorem put_runs (T : R.Track) (u ph j' b') : (T.put j b u ph).runs j' b' = if j' = j ∧ b' = b then some (u, ph) else T.runs j' b' := by
  show update T.runs j _ j' b' = _
  by_cases e : j' = j
  · subst e; simp [update_apply]
  · simp [e]
omit t in
theorem firsts_off (K) (y : R.Reply) (a) {j' b'} (h : ¬ (j' = j ∧ b' = b)) : firsts (C := C) K (.reply j b y) a j' b' = K j' b' := by
  rcases a with _ | a
  · cases y <;> rfl
  cases y with
  | first e k =>
    show update K j _ j' b' = _
    by_cases d : j' = j
    · subst d; rw [update_self, update_of_ne fun q => h ⟨rfl, q⟩]
    · rw [update_of_ne d]
  | _ => rfl
omit t in
theorem firsts_none (K) (y : R.Reply) : firsts (C := C) K (.reply j b y) none = K := by cases y <;> rfl
/-- The set of the first reply stays noted. -/
theorem set_kept {u : R.Sight} {y d cs} {a : Option (R.Msg ⊕ R.Dg)} (e : l.1.track.runs j b = some (u, .talking)) (tk : u.Takes b y) (ha : a ≠ none) :
    let v : R.Sight := { u with last := d, said := u.said ++ [(y, cs)] }
    v.said ≠ [] ∧ firsts (C := C) r.2.K (.reply j b y) a j b = v.first.2 ∧ v.first.2 ⊆ (Y.firm.attempts b).toFinset := by
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 ha
  refine ⟨by simp, ?_⟩
  rcases t.sets j b u _ e nofun with ⟨n, -⟩ | ⟨n, k, s⟩
  · cases y with
    | first e' K =>
      have f : Sight.first { u with last := d, said := u.said ++ [(Reply.first e' K, cs)] } = (e', K) := by simp only [Sight.first, n]; rfl
      rw [f]
      exact ⟨by simp only [firsts, update_self], tk.2⟩
    | level => exact absurd tk.1 (by simp [n])
    | opened => exact absurd tk.1 (by simp [n])
  · have f : Sight.first { u with last := d, said := u.said ++ [(y, cs)] } = u.first := by
      obtain ⟨x, xs, h⟩ := List.exists_cons_of_ne_nil n
      simp only [Sight.first, h]; rfl
    rw [f]
    refine ⟨Eq.trans ?_ k, s⟩
    cases y with
    | first => exact absurd (List.length_eq_zero_iff.1 tk.1) n
    | _ => rfl
end Replying
open Replying

theorem onReply_of (h : Grounds) : OnReply := by
  intro p F Y C C' E R _ _ X code N ε J g σ sd key c υ ω x _ hx l r t
  have gr (j b) (run : Runs l.1.home j b) (cut k o u) := h p F Y C C' E R X code N ε J g key c υ ω (l.1.home, l.2.1) r.1 j b k o u _ t.base run t.cuts cut
  rcases x with _ | x | _ <;> try exact hx.elim
  cases x with
  | root j b ρ =>
    refine quiet (fun _ => id) ?_
    rw [formBy, runBy, running]
    by_cases run : Runs l.1.home j b
    swap
    · rw [own_no run, if_neg (mt (runs_iff t).1 run)]; exact refused t _
    rw [if_pos ((runs_iff t).2 run), inGame, Course.running, ← PMF.map_id (lawWith (beside _ _) _ _)]
    refine Coupled.map ((own_both t (gr j b run) run (Rel := fun a b => a.1 = b.1 ∧ a.2 = (l.1.track, none) ∧ b.2 = (r.2.track, none)) ⟨rfl, rfl, rfl⟩
      fun _ _ _ => ?_).mono ?_ le_rfl le_rfl)
    · rw [t.runs]
      rcases l.1.track.runs j b with _ | ⟨u, _ | _ | _⟩
      case some.committed => exact (Alike.onTool _).map fun _ _ e => ⟨e, rfl, rfl⟩
      all_goals exact .pure ⟨rfl, rfl, rfl⟩
    · rintro ⟨⟨y, _⟩, _⟩ ⟨⟨_, _⟩, u⟩ ⟨e, e'⟩
      dsimp only at e e'
      subst e'
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨rfl, rfl, ties_put t u rfl rfl rfl rfl rfl t.runs t.sets⟩
  | reply j b y =>
    refine quiet (fun _ => id) ?_
    rw [formBy, runBy, running]
    by_cases run : Runs l.1.home j b
    swap
    · rw [own_no run, if_neg (mt (runs_iff t).1 run)]; exact refused t _
    rw [if_pos ((runs_iff t).2 run), inGame, Course.running, PMF.map_comp, ← PMF.map_id (lawWith (beside _ _) _ _)]
    refine Coupled.map ((own_both t (gr j b run) run (Rel := fun a a' => a.1 = a'.1 ∧ (a.1 = none ∧ a.2 = (l.1.track, none) ∧ a'.2 = (r.2.track, none) ∨
      ∃ u d cs ph, l.1.track.runs j b = some (u, .talking) ∧ u.Takes b y ∧ (ph ≠ .over → a.1 ≠ none) ∧
        let v : R.Sight := { u with last := d, said := u.said ++ [(y, cs)] }
        a.2 = (l.1.track.put j b v ph, none) ∧ a'.2 = (r.2.track.put j b v ph, none))) ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩ fun G G' e => ?_).mono ?_ le_rfl le_rfl)
    · rw [t.runs]
      rcases q : l.1.track.runs j b with _ | ⟨u, _ | _ | _⟩
      case some.talking =>
        refine .ite .rfl (fun tk => (Alike.onExtra _).bind ?_) fun _ => .pure ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
        rintro a _ rfl
        refine .ite .rfl (fun _ => .pure ⟨rfl, .inr ⟨u, a.1, a.2, .over, rfl, tk, fun n => (n rfl).elim, rfl, rfl⟩⟩) fun _ => .ite .rfl (fun _ => ?_) fun _ => ?_
        · rw [(e _).1]
          refine (Alike.onTool _).bind ?_
          rintro m _ rfl
          exact .pure ⟨rfl, .inr ⟨u, a.1, a.2, .talking, rfl, tk, fun _ => nofun, rfl, rfl⟩⟩
        · rw [(e _).2]
          refine (Alike.onTool _).bind ?_
          rintro m _ rfl
          refine .pure ⟨rfl, .inr ⟨u, a.1, a.2, _, rfl, tk, fun n => ?_, rfl, rfl⟩⟩
          rcases m with _ | m
          exacts [(n (if_pos rfl)).elim, nofun]
      all_goals exact .pure ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨⟨a, _⟩, _⟩ ⟨⟨_, _⟩, s⟩ ⟨e₀, e'⟩
      dsimp only at e₀ e'
      subst e'
      obtain ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨u, d, cs, ph, q, tk, some', rfl, rfl⟩⟩ := e₀
      · exact ⟨rfl, rfl, ties_put t s rfl rfl rfl rfl rfl t.runs fun j' b' => by rw [firsts_none]; exact t.sets j' b'⟩
      refine ⟨rfl, rfl, ties_put t s (T := l.1.track.put j b _ ph) (T' := r.2.track.put j b _ ph) (K := firsts (C := C) r.2.K (.reply j b y) a) rfl rfl rfl rfl rfl
        (by simp only [Track.put, t.runs]) fun j' b' v ph' e n => ?_⟩
      rw [put_runs] at e
      split_ifs at e with w
      · obtain ⟨rfl, rfl⟩ := w
        cases e
        exact .inr (set_kept t q tk (some' n))
      · rw [firsts_off _ _ _ w]; exact t.sets j' b' v ph' e n
  | _ => exact hx.elim

end RobustTables.Chain.Onto
