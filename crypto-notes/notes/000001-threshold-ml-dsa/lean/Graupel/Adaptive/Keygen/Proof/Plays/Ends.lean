import Graupel.Adaptive.Keygen.Proof.Plays.Moves
import Graupel.Keygen.Whole.Proof.Front
/-! # The layer that plays all parties but h: the start, the hand-over of rows, the verdicts, and whole runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View honest lead)
open Graupel.Keygen.Whole.Early (mean_indep_update)
open Graupel.Release (Entry)
open _root_.Graupel.Adaptive.Keygen.One (mem_fallen fallen_first signing_falls Falls)
open scoped ENNReal
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

/-! ## The start -/
variable (T N F) in
def opening (ω : Party → D.Ω) (x : Party → Party → Point) (K : Party × Party → Key) : Real T N D F :=
  (ω, .start (D.read ∘ ω) x K, first T N F, [])
variable (T N F) in
def lonely (f : Draw) (x : Party → Point) (K : Party × Party → Key) : Lone T N F := (K, .start f x 0, first T N F, [])
variable (h) in
def desk (ω : Party → D.Ω) (x : Party → Party → Point) : Desk D :=
  ⟨ω, .start (update (D.read ∘ ω) h ⟨0, 0, 0, 0, 0, 0, 0⟩) (update x h 0) 0, ∅⟩
variable (T N D F) in
/-- The first states of Game. -/
def Real.law : PMF (Real T N D F) := do pure (opening T N F (← indep fun _ => D.law) (← unif _) (← unif _))
variable (T N F) in
/-- The first states of the game with one party. -/
def Lone.law : PMF (Lone T N F) := do pure (lonely T N F (← Draw.law) (← unif _) (← unif _))
theorem mean_host {α : Type} (k : Unit × Real T N D F → Code α) (t : Answers) (φ) :
    mean (lawWith (ro dist) (((host T N loads D F c).init : Code _) >>= k) t) φ =
      mean (Real.law T N D F) fun a => mean (lawWith (ro dist) (k ((), a)) t) φ := by
  simp only [Real.law, mean_bind', mean_pure']
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem mean_solo {α : Type} (k : Unit × Lone T N F → Code α) (t : Answers) (φ) :
    mean (lawWith (ro dist) (((solo T N h F c).init : Code _) >>= k) t) φ =
      mean (Lone.law T N F) fun b => mean (lawWith (ro dist) (k ((), b)) t) φ := by
  simp only [Lone.law, mean_bind', mean_pure']
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem tied_first (ω : Party → D.Ω) (u : D.Ω) (x : Party → Party → Point) (y : Party → Point) (K) :
    Tied T N h D F (opening T N F (update ω h u) (update x h y) K) (desk h ω x) (lonely T N F (D.read u) y K) := by
  refine ⟨fallen_first ▸ notMem_empty h, fallen_first.symm, fun j e => (update_of_ne e ..).symm, rfl,
    ⟨nofun, nofun, nofun, nofun⟩, ⟨0, 0, 0, ?_, fun _ => rfl, fun _ => rfl, nofun, nofun, nofun⟩,
    ⟨congrArg D.read (update_self h u ω).symm, rfl, (update_self h y x).symm, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩,
    rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩
  simp only [desk, opening, masked, Run.start, comp_update, update_idem,
    show update (0 : Party → Held) h 0 = 0 from update_eq_self h 0, show update (0 : Party → Moulin.F) h 0 = 0 from update_eq_self h 0]
/-- **The start.** The first states of the two games can be drawn so that they are tied, and all parties wait. -/
theorem tied_start : Coupled (fun a (u : Desk D × Lone T N F) => Tied T N h D F a u.1 u.2 ∧ ∀ j, a.2.1.round j = 21) 1 0
    (Real.law T N D F) ((Desk.law h D).bind fun k => (Lone.law T N F).map (k, ·)) := fun G G' _ le => by
  rw [one_mul, add_zero, Real.law, Desk.law, Lone.law, ← D.fits]
  simp only [mean_bind', mean_pure', mean_bind, mean_map]
  rw [mean_indep_update _ h, mean_comm]
  refine mean_mono _ fun ω _ => ?_
  rw [mean_comm]
  rw [unif_pi (α := Party → Point), mean_each_update _ h, ← unif_pi, mean_comm]
  refine mean_mono _ fun x _ => ?_
  rw [mean_comm]
  exact mean_mono _ fun u _ => mean_mono _ fun y _ => mean_mono _ fun K _ => le _ _ ⟨tied_first ω u x y K, fun _ => rfl⟩

/-! ## The hand-over of rows -/
/-- **The hand-over.** While all parties wait, Game takes the rows x, the game with one party takes the row of h, and the layer
takes the others. -/
theorem tied_enter (fit : Fit T N h) {a k b} (tied : Tied T N h D F a k b) (waits : ∀ j, a.2.1.round j = 21) (x : Party → Held) :
    Tied T N h D F (a.1, { a.2.1 with held := x, round := fun _ => 22 }, a.2.2)
      { k with run := { k.run with held := update x h 0, round := fun _ => 22 } } (b.1, { b.2.1 with held := x h, round := 22 }, b.2.2) := by
  have none (j ι) : a.2.1.sent j ι = none := Option.eq_none_iff_forall_ne_some.2 fun v e => by
    have := tied.order.range j ι v e; have := waits j; omega
  have open' : a.2.1.handle = Option.none := Option.not_isSome_iff_eq_none.1 fun st => by
    obtain ⟨v, -, all⟩ := tied.games.after st
    exact nomatch (none h 31).symm.trans (all h (lead_honest fit tied.safe)).1
  obtain ⟨y, K, z, run, cover⟩ := tied.cover
  refine ⟨tied.safe, tied.fallen, tied.coins, tied.record, ⟨fun j ι v e => (nomatch (none j ι).symm.trans e), nofun,
    fun v e => (nomatch (none h 31).symm.trans e), nofun⟩, ⟨y, K, z, by rw [run]; rfl, cover.share, cover.early, nofun, cover.vow, nofun⟩,
    ⟨tied.sync.draw, rfl, tied.sync.given, tied.sync.lift, tied.sync.changed, tied.sync.sent, fun _ _ => rfl,
      fun v e => (nomatch (none h 31).symm.trans e)⟩,
    tied.games.log, fun j _ => tied.games.idle j (by rw [waits j]; nofun), tied.games.before, fun st => ?_⟩
  exact nomatch open'.symm.trans (Option.some_get st).symm

/-! ## The verdicts -/
/-- **The verdicts** of tied states are one program. -/
theorem tied_last {a k b} (tied : Tied T N h D F a k b) (f : Forgery types) :
    (host T N loads D F c).last f a = (solo T N h F c).last f b := by
  show (a.2.1.handle.isSome ∧ ·) <$> onQuery ((model F T N).forged 4 (c.new T N F a.2.2.2) f a.2.2.1) =
    (b.2.1.changed ∧ ·) <$> onQuery ((model F T N).forged 4 (c.new T N F b.2.2.2) f b.2.2.1)
  simp only [Model.forged, tied.sync.changed, tied.record, tied.games.log]

/-! ## What each answer of Game keeps -/
/-- How an answer of Game moves the fallen parties and the rounds. -/
theorem real_moves {x : Call T N F} {a : Real T N D F} {t : Answers} {r} (hr : r ∈ (lawWith (ro dist) (real loads c x a) t).support) :
    fallen T N F a.2.2.1 ⊆ fallen T N F r.1.2.2.2.1 ∧ (#(fallen T N F a.2.2.1) < T → #(fallen T N F r.1.2.2.2.1) < T) ∧
      ((∀ j, a.2.1.round j = 21) → ∀ j, r.1.2.2.1.round j = 21) := by
  have falls {x} {g g' : Config (scheme F T N)} (e : Falls x g g') :
      fallen T N F g ⊆ fallen T N F g' ∧ (#(fallen T N F g) < T → #(fallen T N F g') < T) := by
    rcases e with e | ⟨i, -, lt, new, e⟩ <;> rw [e]
    exacts [⟨Subset.rfl, id⟩, ⟨subset_insert .., fun _ => by rwa [card_insert_of_notMem new]⟩]
  obtain ⟨ω, s, g, l⟩ := a
  rcases x with x | z | ⟨i, x, O, pad⟩ | i
  · change r ∈ (lawWith _ (ite _ _ _) t).support at hr
    split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact and_assoc.1 ⟨falls (signing_falls hy).1, id⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨Subset.rfl, id, id⟩
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨Subset.rfl, id, id⟩
  · rw [real, answer_reply] at hr
    split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      have same : fallen T N F (stores g i y.1.1) = fallen T N F g := by unfold stores; cases y.1.1.bind Sum.getRight? <;> rfl
      refine ⟨same.ge, fun lt => same ▸ lt, fun waits => ?_⟩
      rw [step_none O (by rw [show s.round i = 21 from waits i]; cases x <;> rfl)] at hy
      rw [mem_lawWith_pure.1 hy]; exact waits
    · rw [mem_lawWith_pure.1 hr]; exact ⟨Subset.rfl, id, id⟩
  · change r ∈ (lawWith _ (ite _ _ _) t).support at hr
    split_ifs at hr
    · rw [mem_lawWith_pure.1 hr]; exact ⟨Subset.rfl, id, id⟩
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact and_assoc.1 ⟨falls (signing_falls hy).1, id⟩

/-! ## The layer names no shares in its answers -/
section
variable {β Q' : Type} {R' : Q' → Type} {σ : Type}
/-- The program makes calls of the game alone. -/
def Left {α : Type} : Solo.Caller T N F α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Left (k b)
  | .ask x k => x.isLeft ∧ ∀ v, Left (k v)
theorem Left.bind {α : Type} {p : Solo.Caller T N F α} {f : α → Solo.Caller T N F β} (e : Left p) (e' : ∀ a, Left (f a)) :
    Left (p >>= f) := by
  show Left (p.bind f)
  induction p with
  | ret a => exact e' a
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨e.1, fun v => ih v (e.2 v)⟩
theorem Left.map {α : Type} {p : Solo.Caller T N F α} {f : α → β} (e : Left p) : Left (f <$> p) := e.bind fun _ => trivial
theorem left_ask (x : Solo.Call T N F) : Left (ask T N F x) := ⟨rfl, fun _ => trivial⟩
theorem left_via {α : Type} (p : Code α) : Left (p.via (toSolo T N F)) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact Left.bind (by cases z <;> exact left_ask _) ih
theorem left_ite {α : Type} {e : Prop} {_ : Decidable e} {p q : Solo.Caller T N F α} (a : Left p) (b : Left q) : Left (ite e p q) := by
  split_ifs <;> assumption
theorem left_playing (x : Call T N F) (k : Desk D) : Left (playing T N h F loads D x k) := by
  rcases x with x | z | ⟨i, x, O, pad⟩ | i
  · exact left_ite (left_ask _).map trivial
  · exact (left_ask _).map
  · refine left_ite trivial (Left.map (Left.bind (left_ite trivial (left_ask _).map) fun s => (left_via _).bind ?_))
    rintro ⟨_ | m | p, s'⟩
    exacts [trivial, left_ite trivial (left_ask _).map, left_ite trivial (left_ask _).map]
  · refine left_ite trivial ((left_ask _).bind ?_)
    rintro (_ | u)
    exacts [trivial, (left_ask _).map]
/-- Two hosts that agree on the calls of the game, through a map of states, serve such a program alike. -/
theorem Left.serve {α τ : Type} {p : Solo.Caller T N F α} (e : Left p) (abs : σ → τ)
    {H : (x : Solo.Call T N F ⊕ Names) → σ → Prog Q' R' (Tamper.Named (Solo.Call.Ans T N F) Names x × σ)}
    {H' : (x : Solo.Call T N F ⊕ Names) → τ → Prog Q' R' (Tamper.Named (Solo.Call.Ans T N F) Names x × τ)}
    (same : ∀ x s, H' (.inl x) (abs s) = (fun r => (r.1, abs r.2)) <$> H (.inl x) s) (s : σ) :
    p.serve H' (abs s) = (fun r => (r.1, abs r.2)) <$> p.serve H s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (e b) s)
  | ask x k ih =>
    rcases x with x | x
    · rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, same, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (e.2 _) r.2)
    · exact nomatch e.1
end
end Graupel.Adaptive.Keygen.Plays
