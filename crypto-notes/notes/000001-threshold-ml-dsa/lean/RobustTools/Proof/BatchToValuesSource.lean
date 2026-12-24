import RobustTools.Proof.BatchToPlan
import RobustTools.Proof.Tallies
import RobustTools.Proof.Keys
/-! From true entries to drawn entries: the world is a caller of the game on entries. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} (X : G.Profile) (M : G.Program → G.Matching)

namespace Source
variable (E) in
abbrev Q₀ := Ask₁ E ⊕ E.tallies.Ask
variable (E) in
abbrev R₀ : Q₀ E → Type := Two (Ans₁ E) Tallying.Ask.Ans
def emb (c : Ask₁ E) : Prog (Q₀ E) (R₀ E) (Ans₁ E c) := call (R := R₀ E) (.inl c)
def asks (x : E.tallies.Ask) : Prog (Q₀ E) (R₀ E) x.Ans := call (R := R₀ E) (.inr x)
/-- The core that calls for entries and blinds. -/
def asking : E.Core (Q₀ E) (R₀ E) (Hy E) :=
  let k := hyb (E := E) X M up₁ (truly peek₁)
  { fix a b s := (k.fix a b s).via emb
    draw i s := (k.draw i s).via emb
    start i x priv s := (k.start i x priv s).via emb
    go i n s := (k.go i n s).via emb
    reply i n e s := (k.reply i n e s).via emb
    entry m i n check u s := do
      let κ := tag check u.view
      let a := frame (E := E) X check u.req.prog u.view
      let y ← (k.goal m.runs (m.tally.Others κ a.P i) (m.tally.Split κ a) i n check u s).via emb
      let real ← peek₁.via emb
      let r ← asks (.enter κ i a (ownOf X y.2.sim real i n check u))
      pure ((r, True), y.2)
    finish i n s := (k.finish i n s).via emb
    result i n s := (k.result i n s).via emb
    shows m i n u s := do
      let r ← (opensH X M up₁ (truly peek₁) u s.sim).via emb
      let β ← asks (.open (u.view.rid, true))
      (doneH up₁ s (pure (shownH m.runs i n u r β))).via emb
    pads i r g u s := k.pads i r g u s }

variable {τ : Type} (src : (x : E.tallies.Ask) → τ → PMF (x.Ans × τ))
/-- The source answers its calls. -/
def tr : (x : Q₀ E) → τ → Prog (Ask₁ E) (Ans₁ E) (R₀ E x × τ)
  | .inl c, L => (·, L) <$> call c
  | .inr a, L => sample (src a L)

theorem serve_emb {α : Type} (p : Prog (Ask₁ E) (Ans₁ E) α) (L : τ) : (p.via emb).serve (tr src) L = (·, L) <$> p := by
  rw [serve_via, show (fun x s => (emb x).serve (tr src) s) = fun x s => (·, s) <$> call x from by
    funext x s; rw [emb, serve_call]; rfl, serve_still, via_self]
theorem serve_asks (x : E.tallies.Ask) (L : τ) : (asks x).serve (tr src) L = sample (src x L) := by rw [asks, serve_call]; rfl
theorem via_emb {Z α : Type} {V : Z → Type} (p : Prog Z V α) (k : (z : Z) → Prog (Ask₁ E) (Ans₁ E) (V z)) (L : τ) :
    (p.via fun z => (k z).via emb).serve (tr src) L = (·, L) <$> p.via k := by rw [← via_via, serve_emb]

theorem commits_eq (m i n check u y) (L : τ) :
    (commits' X (fun z => (hash₁ z).via emb) (asking X M) m i n check u y).serve (tr src) L =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> commits' X hash₁ (sourced X M up₁ peek₁ src) m i n check u (y, L) := by
  unfold commits'
  dsimp only
  split_ifs
  · simp only [asking, sourced, serve_seq, serve_emb, via_emb, serve_pure, bind_map_left, map_bind, bind_assoc, pure_bind, map_pure]
    exact bind_congr fun _ => bind_congr fun _ => congrArg (· >>= _) (serve_asks src _ L)
  · rfl

theorem front_eq (s : Prop) (c : E.Call) (m : E.Mem) (y : Hy E) (L : τ) :
    (Extra.front X (fun z => (up₁ (.hash z)).via emb) (fun z => (hash₁ z).via emb) (asking X M) s c (m, y)).serve (tr src) L =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$>
        Extra.front X (fun z => up₁ (.hash z)) hash₁ (sourced X M up₁ peek₁ src) s c (m, y, L) := by
  have lat (m a) (L : τ) : (latches (fun z => (hash₁ z).via emb) s m a).serve (tr src) L = (·, L) <$> latches hash₁ s m a := by
    simp only [latches, serve_map, via_emb, Functor.map_map]
  rcases c with (z | z) | c
  · simp only [Extra.front, serve_map, serve_emb, Functor.map_map]
  · simp only [Extra.front, serve_map, serve_emb, Functor.map_map]
  cases c with
  | fix => simp only [Extra.front, asking, sourced, serve_map, serve_emb, Functor.map_map]
  | draw => simp only [Extra.front, asking, sourced, serve_map, serve_emb, Functor.map_map]
  | result => simp only [Extra.front, asking, sourced, serve_map, serve_emb, Functor.map_map]
  | start i x priv =>
    simp only [Extra.front, serve_seq, map_bind]
    rw [show ((asking X M).start i x priv y).serve (tr src) L = _ from serve_emb src _ L]
    simp only [sourced, bind_map_left]
    refine bind_congr fun r => ?_
    rcases r with ⟨_ | ⟨n, q, rid⟩, y'⟩
    · rfl
    · simp only [serve_map, commits_eq, Functor.map_map]; rfl
  | root i n ρ =>
    simp only [Extra.front]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]; split_ifs <;> rfl
  | pads i n r =>
    simp only [Extra.front]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]; split_ifs <;> rfl
  | entry i n =>
    simp only [Extra.front]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]; split_ifs <;> rfl
  | list i n l =>
    simp only [Extra.front]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      all_goals
        simp only [serve_seq, via_emb, bind_map_left, map_bind]
        refine bind_congr fun r => ?_
        split_ifs <;> first | rfl | simp only [asking, sourced, serve_seq, serve_map, serve_emb, serve_pure, lat, bind_map_left, map_bind,
          map_pure, Functor.map_map]
  | reply i n e =>
    simp only [Extra.front]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      all_goals
        simp only [serve_seq, map_bind]
        rw [show ((asking X M).reply i n e y).serve (tr src) L = _ from serve_emb src _ L]
        simp only [sourced, bind_map_left]
        refine bind_congr fun r => ?_
        rcases r with ⟨_ | ⟨v, _ | q⟩, y'⟩
        · rfl
        · simp only [serve_map, commits_eq, Functor.map_map]; rfl
        · rfl
  | ready i n pre =>
    simp only [Extra.front]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      simp only [serve_seq, lat, bind_map_left, map_bind]
      refine bind_congr fun r => ?_
      split_ifs <;> first | rfl | simp only [asking, sourced, serve_map, serve_emb, Functor.map_map]
  | «open» i n =>
    simp only [Extra.front]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      simp only [asking, sourced, serve_map, serve_seq, serve_emb, bind_map_left, map_bind, Functor.map_map]
      exact bind_congr fun _ => congrArg (· >>= _) (serve_asks src _ L)

/-- The world as a caller of the source, from the hidden streams `t`. -/
def caller {α : Type} (A : Prog E.Call (Call.Ans E) α) (t : G.Table) : Prog E.tallies.Ask Tallying.Ask.Ans (α × Hy E) :=
  (fun r => (r.1.1, r.1.2.2)) <$> (A.serve (Extra.front X (fun z => (up₁ (.hash z)).via emb) (fun z => (hash₁ z).via emb) (asking X M) False)
    (.start, hyFirst E)).serve (Lock.inside (below X M)) (((realFirst t, Tape.first), .start), fun _ => none)

theorem caller_eq {α : Type} (A : Prog E.Call (Call.Ans E) α) (t : G.Table) (L : τ) (φ : α → Hy E → τ → ℝ≥0∞) :
    mean (lawWith src (caller X M A t) L) (fun r => φ r.1.1 r.1.2 r.2) =
      mean (lawWith (hostOf X M (sourced X M up₁ peek₁ src) False) A ((.start, hyFirst E, L), ((realFirst t, Tape.first), .start), fun _ => none))
        fun r => φ r.1 r.2.1.2.1 r.2.1.2.2 := by
  have swap (x : Q₀ E) (s : τ × RS G × Tb₁ E) : (under (below X M) (tr src) x s).map (fun r => (r.1, r.2.2, r.2.1)) =
      Lock.beside (below X M) src x (s.2, s.1) := by
    refine ext_mean fun g => ?_
    rcases x with x | x <;> simp only [under, tr, Lock.beside, mean_map, mean_lawWith_map, lawWith_call, mean_lawWith_sample]
  let F := Extra.front X (fun z => (up₁ (.hash z)).via emb) (fun z => (hash₁ z).via emb) (asking (E := E) X M) False
  have step (c : E.Call) (s : (E.Mem × Hy E × τ) × RS G × Tb₁ E) :
      (hostOf X M (sourced X M up₁ peek₁ src) False c s).map (fun r => (r.1, (r.2.1.1, r.2.1.2.1), r.2.2, r.2.1.2.2)) =
        under (Lock.beside (below X M) src) F c ((s.1.1, s.1.2.1), s.2, s.1.2.2) := by
    refine ext_mean fun g => ?_
    have a := lawWith_abs (h := under (below X M) (tr src)) (fun s : τ × RS G × Tb₁ E => (s.2, s.1)) swap (F c (s.1.1, s.1.2.1)) (s.1.2.2, s.2)
    simp only [under, mean_map, hostOf] at a ⊢
    rw [← a, mean_map]
    have b := mean_lawWith_serve (below X M) (tr src) (F c (s.1.1, s.1.2.1)) s.1.2.2 s.2 fun r => g (r.1.1.1, r.1.1.2, r.2, r.1.2)
    rw [show F c (s.1.1, s.1.2.1) = _ from rfl, front_eq, mean_lawWith_map] at b
    exact b
  have a := lawWith_abs (fun s : (E.Mem × Hy E × τ) × RS G × Tb₁ E => ((s.1.1, s.1.2.1), s.2, s.1.2.2)) step A
    ((.start, hyFirst E, L), ((realFirst t, Tape.first), .start), fun _ => none)
  rw [caller, mean_lawWith_map, mean_lawWith_serve, Lock.under_inside, mean_lawWith_serve]
  exact (congrArg (mean · fun r => φ r.1 r.2.1.2 r.2.2.2) a).symm.trans (mean_map _ _ _)
end Source

/-- Drawn entries. -/
def world₂ {α : Type} (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  worth₁ X M (sourced X M up₁ peek₁ Tallying.ideal) False (hyFirst E, .start) (fun x => x.2.foul ∨ x.1.bad) A g

theorem tallies_ok (ok : Fine E X M) (few : G.f < Fintype.card G.H) : E.tallies.Ok :=
  ⟨(allHide _ _ _ ((card_le_card ok.ok.within).trans G.plus.2.le) few).1, ok.least, nofun⟩

theorem world₁_le (ok : E.tallies.Ok) {α : Type} (A : Prog E.Call (Call.Ans E) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    world₁ X M A g ≤ world₂ X M A g := by
  unfold world₁ world₂ worth₁
  rw [mean_comm]
  refine mean_mono _ fun t _ => ?_
  have h := entries _ _ E.tallies ok _ (Source.caller X M A t) (fun r => if r.2.bad then 1 else g r.1) fun r => by
    split_ifs; exacts [le_rfl, hg _]
  rw [add_zero, mean_bind] at h
  refine le_trans (le_of_eq (mean_congr _ fun w _ => ?_)) (h.trans (le_of_eq ?_))
  · rw [fixed_eq_lawWith, mean_map]
    exact (Source.caller_eq X M (fun x (_ : Unit) => .pure (Tallying.real w x, ())) A t () fun a y _ => if y.bad then 1 else g a).symm
  · refine (Source.caller_eq X M Tallying.ideal A t .start fun a y L => if L.foul then 1 else if y.bad then 1 else g a).trans ?_
    refine mean_congr _ fun r _ => ?_
    by_cases a : r.2.1.2.2.foul <;> by_cases b : r.2.1.2.1.bad <;> simp [a, b]

end RobustTools.Proof.Batch
