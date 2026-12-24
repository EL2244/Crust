import Ml87.Glaze.Moulin.Proof.Engine.RunShape
import Ml87.Glaze.Moulin.Proof.Engine.RunInv
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Counts
import Ml87.Glaze.Groups.Proof.Engine.Machine
import Ml87.Glaze.Groups.Statement.Engine
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Act` for keys on small groups.
/-! # A move of the engine's game as one draw, whatever lies above it -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Moulin (Fp)
open Moulin.Engine (Setup Face Mode World Crs Top Mid Halt Next PartyProg Steps Moves advance inTop)
open MoulinUnaided.Joined (ofCoins_bind')
attribute [local irreducible] Prog.Same
variable {G : Setup} {α β L σ O : Type} {RO : O → Type}

/-- A party's code up to its next message or its end. -/
def upTo (exact : Bool) : PartyProg G α → PMF (Halt G α)
  | .ret a => .pure (.inl a)
  | .coin n k => (Common.unif (Fin (n + 1))).bind fun i => upTo exact (k i)
  | .ask (.draw l) k => (l.pmf exact).bind fun z => upTo exact (k z)
  | .ask (.send m) k => .pure (.inr (m, k))
theorem next_upTo {exact : Bool} {p : PartyProg G α} {y} (h : y ∈ (upTo exact p).support) : Next p y := by
  induction p with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .ret a
  | coin n k ih => obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .coin i (ih i h)
  | ask x k ih => cases x with
    | draw l => obtain ⟨z, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw z (ih z h)
    | send m => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .fly m k
theorem upTo_quiet {exact : Bool} {p : PartyProg G α} (h : Moulin.Engine.Quiet p) : upTo exact p = (Moulin.Engine.lawD exact p).map .inl := by
  rw [Moulin.Engine.lawD_eq]
  induction p with
  | ret b => exact (PMF.pure_map _ b).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i (h i))).trans (PMF.map_bind _ _ _).symm
  | ask x k ih => cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext fun i => ih i (h.2 i))).trans (PMF.map_bind _ _ _).symm
    | send m => exact absurd h.1 (by simp)
/-- The toss for a dealing, which no game here gives. -/
def fourth (w : World G) (d : Moulin.Engine.Digest G) : Moulin.Engine.Coin × World G := match w.fours.lookup d.near with
  | some g => (g, w) | none => (0, { w with fours := (d.near, 0) :: w.fours })
theorem fourth_spec (w : World G) (d) : w.Fourth d (fourth w d).1 (fourth w d).2 := by
  unfold fourth; split
  · next e => exact .inl ⟨e, rfl⟩
  · next e => exact .inr ⟨e, rfl⟩
variable (ρ : Moulin.Engine.Rules G) (s : Crs G) (μ : Mode (bare G)) (pass : World G → Moulin.Engine.Run G → L → PMF (Option Unit × L))
def settled (w : World G) (c : ℕ) (a : Moulin.Engine.Run G) (p : Steps G (Moulin.Engine.Kept G)) : PMF (Moulin.Engine.Seen G × World G) :=
  (upTo (decide a.Leads && μ.exact c) p.run).map (w.after μ c a)
/-- The reply to a waiting run. -/
def replied (c : ℕ) (x : Moulin.Engine.Common G) (held : Fin 192 → Moulin.Engine.Cell → Fp) (w : World G) : PMF (Moulin.Engine.Seen G × World G) :=
  (do let a ← w.runs[c]?; pure (a, ← a.wait) : Option _).elim (.pure (none, w)) fun (a, e, k) => if w.Admits c a e x then
    let y := if e = some .four then fourth w a.dg else (0, w); settled μ y.2 c (y.2.heard μ a e x 0) (k (y.2.got μ a e x held 0 y.1)) else .pure (none, w.drop c a)
def Gate (w : World G) (c : ℕ) (a : Moulin.Engine.Run G) : Prop := w.runs[c]? = some a ∧ a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg
/-- One move, where `pass` acts on the state `l` above. -/
def acted : (x : Act G) → World G → L → PMF (x.Reply × World G × L)
  | .start j t, w, l => if w.Starts ρ j t then (Moulin.Engine.lawD (decide ((Moulin.Engine.honest t.old).head? = some j) && μ.exact w.runs.length) (Moulin.Engine.drawn j)).bind fun x =>
      (settled μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) (μ.steps ρ s w.runs.length j t x)).map fun y => (y.1, y.2, l) else .pure (none, w, l)
  | .reply c x held, w, l => (replied μ c x held w).map fun y => (y.1, y.2, l)
  | .coin e d, w, l => .pure (if (e.pieces d.1 \ G.C).Nonempty ∧ (∀ j ∈ e.pieces d.1 \ G.C, (w.tag e d j).isSome) ∧ (e = .four → w.NearTagged .one d.rid) then
      if e = .four then (some (w.coin e d, (fourth w d).1), (fourth w d).2, l) else (some (w.coin e d, 0), w, l) else (none, w, l))
  | .pass c, w, l => w.runs[c]?.elim (.pure (none, w, l)) fun a => if Gate w c a then
      (pass w a l).map fun y => (y.1, if y.1.isSome then { w with passed := c :: w.passed } else w, y.2) else .pure (none, w, l)
  | .look, w, l => .pure (w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), w, l)

section
variable {F : Face G} {ν : Mode F} {v : F.W} {k : (y : Top F) → σ → Prog O RO (y.Reply F × σ)} {put : L → σ} {ρ s μ pass}
/-- The host `k` draws, gives no toss, and passes a session as `pass` does. -/
structure Hosts (ν : Mode F) (v : F.W) (k : (y : Top F) → σ → Prog O RO (y.Reply F × σ)) (put : L → σ) (μ : Mode (bare G))
    (pass : World G → Moulin.Engine.Run G → L → PMF (Option Unit × L)) : Prop where
  (code : ν.code = μ.code) (exact : ν.exact = μ.exact) (read : ν.read = μ.read) (stops : ν.stops = μ.stops)
  draw : ∀ e d u, (k (.draw e d) u).Same ((·, u) <$> sample (d.pmf e))
  toss : ∀ r p l, ((ofCoins (inTop F (F.box none (.toss r p)))).serve k (put l)).Same (pure (none, put l))
  pass : ∀ w c a l, Gate w c a → ((fun y => (y.1.map fun _ => (), y.2)) <$> (ofCoins (ν.pass w c a v)).serve k (put l)).Same
    ((fun y => (y.1, put y.2)) <$> sample (pass w a l))
theorem ofCoins_map {Q : Type} {R : Q → Type} (f : α → β) (p : Coin.Prog Q R α) : ofCoins (f <$> p) = f <$> ofCoins p := ofCoins_bind' p _
theorem ofCoins_pure {Q : Type} {R : Q → Type} (a : α) : ofCoins (pure a : Coin.Prog Q R α) = pure a := rfl
theorem sure {γ δ : Type} (a : γ) (f : γ → δ) : (pure (f a) : Prog O RO δ).Same (f <$> sample (.pure a)) :=
  (Prog.Same.sample_pure a fun y => pure (f y)).symm
theorem mapped {γ δ ε : Type} (q : PMF γ) (f : γ → δ) (g : δ → ε) : ((fun a => g (f a)) <$> (sample q : Prog O RO γ)).Same (g <$> sample (q.map f)) :=
  (Prog.Same.sample_map q f fun y => pure (g y)).symm
/-- Reply, world and the state above, as a host keeps them. -/
abbrev shape (put : L → σ) (y : α × World G × L) : (α × World G) × σ := ((y.1, y.2.1), put y.2.2)
variable (h : Hosts ν v k put μ pass)
include h
theorem Hosts.advance (e : Bool) (p : PartyProg G α) (u : σ) : ((ofCoins (advance (F := F) e p)).serve k u).Same ((·, u) <$> sample (upTo e p)) := by
  rw [← bind_pure_comp]
  induction p with
  | ret a => exact (Prog.Same.sample_pure (Sum.inl a) fun y => pure (y, u)).symm
  | coin n f ih => exact (Prog.Same.right (sample _) ih).trans (Prog.Same.sample_bind ..).symm
  | ask x f ih => cases x with
    | draw l =>
      refine .trans (.of_eq (show _ = k (.draw e l) u >>= fun r => (ofCoins (Moulin.Engine.advance e (f r.1))).serve k r.2 from rfl)) ?_
      refine ((h.draw e l u).left _).trans ?_
      rw [bind_map_left]
      exact (Prog.Same.right (sample _) ih).trans (Prog.Same.sample_bind ..).symm
    | send m => exact (Prog.Same.sample_pure (Sum.inr (m, f)) fun y => pure (y, u)).symm
theorem Hosts.settle (w : World G) (c a p) (u : σ) : ((ofCoins (w.settle ν c a p)).serve k u).Same ((·, u) <$> sample (settled μ w c a p)) := by
  have e : w.after ν c a = w.after μ c a := by funext y; unfold World.after; rw [h.stops]
  rw [Moulin.Engine.settle_eq, ofCoins_map, serve_map, h.exact, e]
  refine ((h.advance _ _ u).map _).trans ?_
  rw [Functor.map_map, settled]
  exact mapped _ _ (·, u)
theorem Hosts.four (w : World G) (d) (l : L) : ((ofCoins (w.four ν d)).serve k (put l)).Same (pure (fourth w d, put l)) := by
  unfold World.four fourth
  cases w.fours.lookup d.near
  · rw [ofCoins_map, serve_map]; exact (h.toss _ _ l).map _
  · exact .refl _
theorem Hosts.acted (x : Act G) (w : World G) (l : L) :
    (((x.on v).serve (fun y w => ofCoins (Moulin.Engine.answer ρ s ν y w)) w).serve k (put l)).Same
      (shape put <$> sample (OnEngine.acted ρ s μ pass x w l)) := by
  cases x with
  | start j t =>
    simp only [Act.on, serve_call, OnEngine.acted]
    by_cases hs : w.Starts ρ j t
    swap; · rw [Moulin.Engine.answer_start_not _ _ _ hs, if_neg hs]; exact sure (none, w, l) (shape put)
    rw [Moulin.Engine.answer_start _ _ _ hs, if_pos hs, ofCoins_bind', serve_seq, h.exact]
    refine ((h.advance _ _ _).left _).trans ?_
    rw [bind_map_left, upTo_quiet (Moulin.Engine.Quiet.drawn j), ← bind_pure_comp]
    refine (Prog.Same.sample_map ..).trans (.trans (Prog.Same.right _ fun x => ?_) (Prog.Same.sample_bind ..).symm)
    rw [bind_pure_comp, ← show ν.steps ρ s w.runs.length j t x = μ.steps ρ s w.runs.length j t x by unfold Mode.steps; rw [h.code]]
    exact (h.settle ..).trans (mapped _ (fun y : _ × World G => (y.1, y.2, l)) (shape put))
  | reply c x held =>
    simp only [Act.on, serve_call, OnEngine.acted]
    refine .trans ?_ (mapped _ (fun y : _ × World G => (y.1, y.2, l)) (shape put))
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [Moulin.Engine.answer_reply_idle _ _ _ _ _ _ hi, show replied μ c x held w = .pure (none, w) by
        unfold replied; cases e : w.runs[c]? with | none => rfl | some a => simp [hi a e]]
      exact sure (none, w) (·, put l)
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, f⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw]
    simp only [replied, show w.runs[c]? = some a from ha, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some]
    split
    swap; · exact sure (none, w.drop c a) (·, put l)
    have hh (w : World G) : w.heard ν a e x 0 = w.heard μ a e x 0 := by unfold World.heard; rw [h.read]
    have hg (w : World G) (g) : w.got ν a e x held 0 g = w.got μ a e x held 0 g := by unfold World.got; rw [hh]
    rw [ofCoins_bind', serve_seq]
    simp only [hh, hg]
    unfold World.fourFor
    split
    · exact ((h.four ..).left _).trans (h.settle ..)
    · exact h.settle ..
  | coin e d =>
    simp only [Act.on, serve_call, OnEngine.acted, Moulin.Engine.answer]
    refine .trans ?_ (sure _ (shape put))
    split_ifs
    · rw [ofCoins_map, serve_map]; exact (h.four ..).map _
    · exact .refl _
    · exact .refl _
  | pass c =>
    simp only [Act.on, serve_map, serve_call, OnEngine.acted, Moulin.Engine.answer]
    cases ha : w.runs[c]? with
    | none => exact sure (none, w, l) (shape put)
    | some a =>
      simp only [Option.elim_some]
      by_cases g : Gate w c a
      swap
      · rw [if_neg g, if_neg fun q => g ⟨ha, q⟩]; exact sure (none, w, l) (shape put)
      rw [if_pos g, if_pos g.2, ofCoins_map, serve_map, Functor.map_map]
      refine .trans (.of_eq ?_) (((h.pass w c a l g).map fun y : Option Unit × σ => ((y.1, if y.1.isSome then { w with passed := c :: w.passed } else w), y.2)).trans ?_)
      · simp only [Functor.map_map, Option.isSome_map]
      · rw [Functor.map_map]
        exact mapped _ (fun y : Option Unit × L => (y.1, if y.1.isSome then { w with passed := c :: w.passed } else w, y.2)) (shape put)
  | look => exact sure (_, w, l) (shape put)
end

end Glaze.Game.Joined.OnEngine
