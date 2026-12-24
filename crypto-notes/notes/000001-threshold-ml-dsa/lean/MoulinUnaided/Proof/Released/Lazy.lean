import MoulinUnaided.Statement.ReleasedJoined
import MoulinUnaided.Proof.Joined.Steps
import MoulinUnaided.Proof.Joined.Top
/-! # The game with late notes, with the draw at the naming of a session -/
noncomputable section
namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
variable {Q : Caps} {C : Finset ℕ}
attribute [local irreducible] Prog.Same

/-- The change of notes after a step from the state `g`. -/
def mend (i n : ℕ) (x : Command τ ⊕ In) (g : Cfg Q) (r : (Move.step (S := scheme Q) i n x).Reply × Cfg Q) :
    (Move.step (S := scheme Q) i n x).Reply × Cfg Q := r.1.elim r fun y => let l := Released.notes n x (g.state i) y.2
  (some (y.1, l), { r.2 with log := g.log.add (.step i n x y.1 l) })
theorem answer_step (i n x) (g : Cfg Q) : answer Q (.step i n x) g = mend i n x g <$> (model Q).answer (.step i n x) g := rfl
def early (Q : Caps) (C : Finset ℕ) : (x : Move (scheme Q)) → Cfg Q → Prog Oracle Oracle.Answer (x.Reply × Cfg Q)
  | .step i n x, g => answer Q (.step i n x) g
  | x, g => eager Q C x g
theorem early_of {x : Move (scheme Q)} (h : ¬ Move.names x) : early Q C x = answer Q x := by
  funext g
  rcases x with _ | _ | _ | ⟨c, (_ | _) | _⟩ <;> first | rfl | exact absurd trivial h
theorem early_name (c sid t N) (g : Cfg Q) : early Q C (.ideal c (.inl (.name sid t N))) g = if ∀ i ∈ c, g.log.Corrupt i then
    if Takes Q C g.prep sid t then (fun f => (some (), g.enter C sid t N f)) <$> sample (drawOf (· ∈ C) g.key t N)
    else pure (some (), g) else pure (none, g) := rfl
theorem late_kept (hN : NoName) {x : Move (scheme Q)} (h : ¬ Move.names x) (g : Cfg Q) :
    Leaves (fun r => Kept' g.shared r.2.shared ∧ ∀ i, r.2.log.Corrupt i ↔ g.log.Corrupt i) (answer Q x g) := by
  cases x
  case step => exact Leaves.map _ ((answer_kept hN h g).mono fun ⟨y, c⟩ hr => by
    cases y; exacts [hr, ⟨hr.1, fun j => by simp [mend, Log.Corrupt, Log.add]⟩])
  all_goals exact answer_kept hN h g
theorem late_comm (hN : NoName) {x : Move (scheme Q)} (h : ¬ Move.names x) (L) (g : Cfg Q) (hc : ∀ i, g.log.Corrupt i ↔ i ∈ C) :
    Comm (fillCfg C L) (answer Q x) g := by
  cases x
  case step i n x =>
    have := (comm_answer hN h L g hc).then fun r => pure (mend i n x g r)
    simp only [Comm, answer_step, bind_map_left]
    refine .trans (Prog.Same.right _ fun ⟨y, c⟩ => ?_) (this.trans ?_)
    · refine .trans ((map_sample ..).symm.map _) (.trans ?_ (Prog.Same.sample_map ..).symm)
      cases y <;> simp only [Functor.map_map, bind_pure_comp] <;> exact .refl _
    · exact .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.right _ fun z => .of_eq (bind_pure_comp ..))
        (Prog.Same.sample_map (fillSh (· ∈ C) L g.shared) g.setSh (answer Q (.step i n x))).symm)
  all_goals exact comm_answer hN h L g hc
theorem late_step {live} {g g' : Cfg Q} (r : Rel C live g g') (x) (ho : Open Q live x) : Lock (fun a b => b.1 = patch Q live x a.1 ∧ Rel C live a.2 b.2 ∧
    (Cfg.prep b.2).named = g'.prep.named ∧ (Cfg.prep b.2).count = g'.prep.count) (answer Q x g) (answer Q x g') := by
  cases x
  case step i n x =>
    by_cases c : i ∈ C
    · rw [answer_step, answer_step, step_eq, step_eq, if_neg fun e => e.1 ((r.corrupt i).2 c), if_neg fun e => e.1 (r.log ▸ (r.corrupt i).2 c)]
      exact .ret ⟨rfl, r, rfl, rfl⟩
    refine (r.step _ ho).map fun ⟨y, a⟩ ⟨_, b⟩ ⟨e, s, t⟩ => ?_
    cases (e : _ = y)
    have same : Released.notes n x (g'.state i) = Released.notes n x (g.state i) := by
      rw [(r.machines i c).eq]; funext l; unfold Released.notes
      rw [show Released.releases n x _ = Released.releases n x (g.state i) by rcases x with _ | v; rfl; cases v <;> rfl]
    cases y
    · exact ⟨rfl, s, t⟩
    · simp only [mend, Option.elim, same, r.log]
      exact ⟨rfl, ⟨rfl, fun j => by simpa [Log.Corrupt, Log.add] using r.corrupt j, s.shared, s.machines, s.dead⟩, t⟩
  all_goals exact r.step _ ho
theorem simulates (Q : Caps) (C : Finset ℕ) : Simulates C Q (Rel C) := {
  start s s' := ⟨rfl, fun i => by simp [Cfg.start, Log.Corrupt], ⟨rfl, rfl, fun _ => rfl, rfl, rfl, nofun, rfl, nofun⟩,
    fun _ _ => ⟨rfl, fun _ _ _ => rfl, nofun, nofun⟩, fun _ _ _ => id⟩
  key _ _ r := let s := r.shared
    ⟨r.log, r.corrupt, ⟨rfl, rfl, s.named, s.count, s.fetched, s.drawn, s.board, s.quiet⟩, r.machines, r.dead⟩
  log r := ⟨r.log, r.corrupt⟩
  names r := ⟨r.shared.count.symm, fun sid => by
    have n := r.shared.named sid
    refine ⟨by rw [← Option.map_eq_none_iff (f := Prod.fst), ← Option.map_eq_none_iff (f := Prod.fst) (x := Prep.named _ sid)]; exact n ▸ .rfl,
      fun c => ?_⟩
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨f, d, -⟩ := r.shared.drawn sid x.1 (n.symm.trans (congrArg _ e))
    exact fun c' => nomatch d.symm.trans c'⟩
  step x r ho := r.step x ho
  enter sid t N L f r h := r.enter sid t N L f h }
/-- The two games give each adversary one result. -/
theorem lazy_eager (hN : NoName) {α β : Type} (k : α → Log (scheme Q) → Prog Oracle Oracle.Answer β)
    (p : Prog (Move (scheme Q)) Move.Reply α) (g : Cfg Q) (L) (hc : ∀ i, g.log.Corrupt i ↔ i ∈ C)
    (hL : ∀ sid ∈ L, g.prep.named sid ≠ none) (hd : ∀ sid, g.prep.named sid = none → g.prep.drawn sid = none) :
    (p.serve (answer Q) g >>= fun r => k r.1 r.2.log).Same
      (sample (fillCfg C L g) >>= fun g' => p.serve (early Q C) g' >>= fun r => k r.1 r.2.log) := by
  induction p generalizing g L with
  | ret a =>
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    exact (Prog.Same.sample_const _ (k a g.log)).symm
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun b => ih b g L hc hL hd) ?_
    exact Prog.Same.sample_comm d _ fun b g' => (f b).serve (early Q C) g' >>= fun r => k r.1 r.2.log
  | ask x f ih =>
    have e (h) (g : Cfg Q) : ((Prog.ask x f).serve h g >>= fun r => k r.1 r.2.log) =
        h x g >>= fun r => (f r.1).serve h r.2 >>= fun r => k r.1 r.2.log := LawfulMonad.bind_assoc (h x g) _ _
    simp only [e]
    by_cases hn : Move.names x
    swap
    · rw [early_of hn]
      refine .trans (same_leaves (late_kept hN hn g) fun r hr => ih r.1 r.2 L (fun i => (hr.2 i).trans (hc i))
        (fun sid h => hr.1.1 ▸ hL sid h) fun sid h => ?_) ((late_comm hN hn L g hc).then fun r => (f r.1).serve (early Q C) r.2 >>= fun r => k r.1 r.2.log)
      have h' : g.prep.named sid = none := hr.1.1 ▸ h
      exact ((hr.1.2.2.2 sid).1 h').trans (hd sid h')
    rcases x with _ | _ | _ | ⟨c, (⟨sid, t, N⟩ | _) | _⟩ <;> first | exact hn.elim | skip
    have hb : g.log.Corrupt = (· ∈ C) := funext fun i => propext (hc i)
    have open' (L) (g : Cfg Q) (F : Cfg Q → Prog Oracle Oracle.Answer β) : (sample (fillCfg C L g) >>= F).Same
        (sample (fill (· ∈ C) g.key L g.prep) >>= fun b => F (g.setSh ((b, g.key), g.shared.2))) :=
      .trans (Prog.Same.sample_map ..) (Prog.Same.sample_map ..)
    refine .trans ?_ (open' ..).symm
    rw [show answer Q (.ideal c (.inl (.name sid t N))) g = _ from answer_name c sid t N g]
    by_cases h1 : ∀ i ∈ c, g.log.Corrupt i
    swap
    · rw [if_neg h1]
      refine ((ih none g L hc hL hd).trans (open' ..)).trans (Prog.Same.right _ fun b => .of_eq ?_)
      rw [early_name, if_neg (by exact h1)]; rfl
    rw [if_pos h1, hb, pure_bind]
    have tk (b) (hb : b ∈ (fill (· ∈ C) g.key L g.prep).support) : Takes Q C b sid t ↔ Takes Q C g.prep sid t :=
      takes_congr (fun j => by rw [(fill_keeps L _ b hb).1]) (fill_keeps L _ b hb).2.1
    by_cases h2 : Takes Q C g.prep sid t
    swap
    · rw [name_of_not N h2]
      refine ((ih (some ()) g L hc hL hd).trans (open' ..)).trans (Prog.Same.sample_right _ fun b hb => .of_eq ?_)
      rw [early_name, if_pos (by exact h1), if_neg (by exact mt (tk b hb).1 h2)]; rfl
    have nk := name_keeps (Q := Q) (bad := (· ∈ C)) g.prep sid t N
    refine ((ih (some ()) (g.setSh ((g.prep.name Q (· ∈ C) sid t N, g.key), g.shared.2)) (sid :: L) hc (fun j hj => ?_) fun j hj => ?_).trans (open' ..)).trans ?_
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact fun e => nomatch ((takes_iff N).1 h2).2.symm.trans e
      · exact (nk.2 j).1 (hL j hj)
    · exact (congrFun nk.1 j).trans (hd j ((nk.2 j).2 hj))
    show (sample (fill (· ∈ C) g.key (sid :: L) (g.prep.name Q (· ∈ C) sid t N)) >>= _).Same _
    rw [fill, name_fill L _ hL, PMF.bind_map]
    refine .trans (Prog.Same.sample_bind ..) (Prog.Same.sample_right _ fun b hb => ?_)
    have h3 := (takes_iff N).1 ((tk b hb).2 h2)
    have h4 : (b.name Q (· ∈ C) sid t N).drawn sid = none := (congrFun (name_keeps b sid t N).1 sid).trans
      (((fill_keeps L _ b hb).2.2.2.1 sid h2.1).trans (hd sid h2.1))
    rw [comp_apply, fillOne_draw h3.2 h4, early_name, if_pos (by exact h1), if_pos (by exact (tk b hb).2 h2), bind_map_left]
    refine .trans (Prog.Same.sample_map ..) (Prog.Same.right _ fun f => .of_eq ?_)
    simp only [setDrawn, (name_keeps b sid t N).1]; rfl
end MoulinUnaided.Joined.Late
