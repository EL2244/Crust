import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # The notes on picked points, read against the memory -/
noncomputable section
namespace Graupel.Adaptive.Strong.Mirroring
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Falls.Mirror Graupel.Proof
open Graupel.Falls.Wide (Memory Fixed Seeds Good)
open Graupel.Falls.Mirror.Steady (below go_message)
open Graupel.OneMore (unpack)
open Graupel.Release.Marks.Up (pointVal yields_point)
open scoped ENNReal
variable {E : Evaluator} (G : World E)

/-- The oracles of the static game at the fixed tables. -/
abbrev ora (z : Oracle) : z.Ans := G.D.query (.inl z)
/-- Party k took the attempt, and z is the point that the openers o give on its view. -/
def Gives (m : Memory E) (k : Party) (B : Fixed E) (a : Attempt) (o : Seeds) (z : Bytes) : Prop :=
  ∃ w ∈ (m.tries k B a).asked, pointVal (ora G) G.P.T.A w.1.μ B.t.signers (B.rid G.P) w.1.x o a = some z
/-- The point of an attempt that is freed, at its least signer that is not corrupted. -/
def Spent (m : Memory E) (z : Bytes) : Prop := ∃ k B a o, Gives G m k B a o z ∧ Freed G.P G.κ m B a o ∧
  IsLeast {j | j ∈ B.t.signers ∧ j ∉ m.book.marked} k
/-- The list holds a point outside S, and no flag is up. -/
def Beats (S : Bytes → Prop) (o : Wide.Output) (s : Steady.Floor E) : Prop :=
  (∃ f ∈ o, ∃ e ∈ unpack f.2.ct, ¬ S (G.D.mu G.P.T.pk f.1 ++ w1Encode e.1)) ∧ ¬ s.1.bad ∧ ¬ s.1.book.bad ∧ ¬ s.2.1.bad
/-- The verdict on notes at the fixed tables. -/
def ending (o : Wide.Output × List (Note E)) (s : Steady.Floor E) : ℝ≥0∞ := fixed G.D.low ((keyed G.F G.T G.N noted).last o (G.κ, s)) true
variable {G}
theorem ending_one {o s} (h : Beats G (fun z => ∃ k B a c, (k, B, a, c, z) ∈ o.2 ∧ Freed G.P G.κ s.1 B a c ∧
    IsLeast {j | j ∈ B.t.signers ∧ j ∉ s.1.book.marked} k) o.1 s) : ending G o s = 1 := by
  obtain ⟨o, l⟩ := o
  obtain ⟨⟨f, rfl, win⟩, flags⟩ := h
  have nd : NoDraw ((keyed G.F G.T G.N noted).last (some f, l) (G.κ, s)) := fun _ _ => trivial
  refine (congrArg (· true) (fixed_eval _ nd)).trans ((congrArg (PMF.pure · true) (?_ : _ = true)).trans (PMF.pure_apply_self _))
  exact Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) win, @decide_eq_true _ (_) flags⟩
theorem below_ora (z : Oracle) (s : Steady.Floor E) : below G (.inl (.ora (.inl z))) s = (ora G z, s) := by cases z <;> rfl
theorem below_step (x : Wide.Call E) (s : Steady.Floor E) : Wide.Step G.P s.1 (below G (.inl x) s).2.1 := by
  obtain ⟨m, γ, v⟩ := s
  by_cases h : x.isOra
  · cases x <;> try cases h
    exact (congrArg (fun r : _ × Wide.Dealt × Steady.Floor E => Wide.Step G.P m r.2.2.1)
      ((eval_map ..).trans (congrArg _ (eval_map ..)))).mpr .same
  · rw [go_message h]; exact G.ask_step m γ x
theorem below_ask {j B x I msg μ} {s : Steady.Floor E} (h : (below G (.inl (.ask j B x I msg)) s).1 = some μ) (a) (u : a ∈ I) :
    ((below G (.inl (.ask j B x I msg)) s).2.1.tries j B a).asked = some (⟨B, x, I, μ⟩, msg) := by
  obtain ⟨m, γ, v⟩ := s
  rw [go_message (x := .ask j B x I msg) Bool.false_ne_true] at h ⊢
  by_cases g : m.Free j ∧ I.Nonempty ∧ ∀ a ∈ I, (m.tries j B a).asked = none ∧
    On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2
  · simp only [World.ask, ans_ask _ _ _ _ _ _ _ _ _ _ g] at h ⊢
    cases h; simp [u]
  · simp only [World.ask, ans, Wide.Code.serve, if_neg g] at h; cases h
attribute [local irreducible] each rankedPoints firstGood in
theorem noDraw_point (A μ S rid x o a) : NoDraw (pointOf (E := E) A μ S rid x o a) := by
  have sh (y) : NoDraw (shake (E := E) y) := noDraw_call _
  refine noDraw_bind (noDraw_openAll _ (fun _ _ => noDraw_call _) ..) fun y => ?_
  cases y
  · trivial
  dsimp only
  with_reducible refine noDraw_bind (noDraw_each fun _ => sh _) fun _ => ?_
  with_reducible exact noDraw_bind (noDraw_each fun _ => noDraw_map _ (sh _)) fun _ => noDraw_pure _
theorem go_point (μ S rid x o a) (s : Steady.Floor E) : NoDraw (openly G.F (pointOf G.P.T.A μ S rid x o a)) ∧
    go (below G) (openly G.F (pointOf G.P.T.A μ S rid x o a)) s = (pointVal (ora G) G.P.T.A μ S rid x o a, s) := by
  refine ⟨noDraw_via (noDraw_point ..) fun y => ?_, ?_⟩
  · cases y <;> first | exact noDraw_call _ | trivial
  have := yields_point (g := ora G) (ev := fun p : Code E (Option Bytes) => go (below G) (openly G.F p) s)
    (fun z k => (go_bind _ (Falls.wide (.ora (.inl z))) (fun r => openly G.F (k r)) s).trans (by
      rw [show go (below G) (Falls.wide (.ora (.inl z))) s = _ from (go_call ..).trans (below_ora z s)])) G.P.T.A μ S rid x o a pure
  rwa [bind_pure] at this
variable (G) in
/-- What the layer has noted agrees with the memory. -/
structure Agrees (t : Table × Taken E × List (Note E)) (m : Memory E) : Prop where
  (table : t.1 = G.P.T) (good : Good G.P m)
  taken : ∀ j B a, ∀ y ∈ t.2.1 j B a, ∃ w ∈ (m.tries j B a).asked, w.1.x = y.1 ∧ w.1.μ = y.2
  notes : ∀ k B a o z, (k, B, a, o, z) ∈ t.2.2 → Gives G m k B a o z
theorem Agrees.step {t m m'} (h : Agrees G t m) (s : Wide.Step G.P m m') : Agrees G t m' :=
  have g := h.good.grows s
  ⟨h.table, h.good.step s, fun j B a y u => let ⟨w, c, d⟩ := h.taken j B a y u; ⟨w, (g.tries ..).asked _ c, d⟩,
    fun k B a o z u => let ⟨w, c, d⟩ := h.notes k B a o z u; ⟨w, (g.tries ..).asked _ c, d⟩⟩
/-- A request under the layer gets the reply and the state that it gets without the layer. -/
theorem Agrees.host {t} {s : Steady.Floor E} (h : Agrees G t s.1) (x : Wide.Call E) : ∃ t', Agrees G t' (below G (.inl x) s).2.1 ∧
    lawWith (fun y u => PMF.pure (below G y u)) ((noting G.F G.T G.N).host x t) s =
      .pure (((below G (.inl x) s).1, t'), (below G (.inl x) s).2) := by
  have h' := h.step (below_step x s)
  have one {β : Type} (k : x.Reply → Falls.Lower E β) : lawWith (fun y u => PMF.pure (below G y u)) (Falls.wide x >>= k) s =
    lawWith (fun y u => PMF.pure (below G y u)) (k (below G (.inl x) s).1) (below G (.inl x) s).2 := PMF.pure_bind ..
  cases x
  case ask j B x I msg =>
    refine ⟨_, ?_, one _⟩
    cases e : (below G (.inl (.ask j B x I msg)) s).1 with
    | none => exact h'
    | some μ =>
      refine { h' with taken := fun j' B' a y u => ?_ }
      simp only [Option.elim] at u
      split_ifs at u with c
      · obtain ⟨rfl, rfl, c⟩ := c
        cases u; exact ⟨_, below_ask e a c, rfl, rfl⟩
      · exact h'.taken _ _ _ y u
  case steer j B a o =>
    refine (one _).symm ▸ ?_
    generalize below G (.inl (.steer j B a o)) s = r at h' ⊢
    obtain ⟨r, s'⟩ := r
    obtain ⟨T, taken, l⟩ := t
    obtain rfl : T = G.P.T := h.table
    rcases r with _ | _ | p
    · exact ⟨_, h', rfl⟩
    · exact ⟨_, h', rfl⟩
    cases e : taken j B a with
    | none => exact ⟨_, h', by dsimp only; rw [e]; rfl⟩
    | some y =>
      obtain ⟨nd, run⟩ := go_point (G := G) y.2 B.t.signers (B.rid G.P) y.1 o a s'
      refine ⟨(G.P.T, taken, (pointVal (ora G) G.P.T.A y.2 B.t.signers (B.rid G.P) y.1 o a).toList.map (j, B, a, o, ·) ++ l),
        { h' with notes := fun k B' a' o' z u => ?_ }, ?_⟩
      · rcases List.mem_append.1 u with u | u
        swap; · exact h'.notes _ _ _ _ _ u
        obtain ⟨_, c, ⟨⟩⟩ := List.mem_map.1 u
        obtain ⟨w, w1, w2, w3⟩ := h'.taken _ _ _ y e
        exact ⟨w, w1, by rw [w2, w3]; exact Option.mem_toList.1 c⟩
      · dsimp only; rw [e]
        exact (lawWith_map ..).trans ((congrArg _ ((lawWith_go _ nd _).trans (congrArg _ run))).trans (PMF.pure_map ..))
  all_goals exact ⟨t, h', one _⟩
variable (G) in
/-- The notes spend no point that the memory does not spend. -/
theorem noting_le (one : 1 ≤ G.T) (fit : Fits G.D G.κ.1) (B : Wide.Caller E) :
    val (fun x s => PMF.pure (below G (.inl x) s)) (fun o s => ind (Beats G (Spent G s.1) o s)) (B G.κ.1.table.toPublic) (.start, .start, 0) ≤
      val (fun x s => PMF.pure (below G (.inl x) s)) (ending G) ((noting G.F G.T G.N).run B G.κ.1.table.toPublic) (.start, .start, 0) := by
  refine le_of_le_of_eq ?_ ((val_aside _ (fun y s => .pure (below G y s)) ..).trans (val_seq ..)).symm
  have first : lawWith (fun y s => PMF.pure (below G y s)) ((noting G.F G.T G.N).first G.κ.1.table.toPublic) (.start, .start, 0) =
      .pure ((G.κ.1.table.toPublic, G.P.T, fun _ _ _ => none, []), .start, .start, 0) := by
    refine (lawWith_go _ (p := (noting G.F G.T G.N).first _) (fun _ _ _ => trivial) _).trans (congrArg _ ?_)
    show go _ (.ask _ fun _ => .ask _ fun _ => .ask _ _) _ = _
    simp only [go, below_ora]
    obtain ⟨a, b, c⟩ := fit
    exact congrArg (fun T => ((G.κ.1.table.toPublic, T, fun _ _ _ => none, []), Memory.start, Gate.Record.start, 0))
      (congrArg Table.above (congr (congr (congrArg (Up.Table.mk _) a.symm) b.symm) c.symm))
  show _ ≤ avg (lawWith _ _ _) _
  rw [first, avg_pure]
  refine le_of_le_of_eq ?_ ((val_seq ..).trans (val_served ..)).symm
  refine val_le_rel (fun s (t : _ × Steady.Floor E) => t.2 = s ∧ Agrees G t.1 s.1) ?_ ?_ _ _ _
    ⟨rfl, rfl, Wide.good_start one, nofun, nofun⟩
  · rintro o _ ⟨t, s⟩ ⟨rfl, h⟩
    refine le_of_le_of_eq ?_ (Eq.symm (val_ret ..))
    by_cases win : Beats G (Spent G s.1) o s
    · refine (ind_le_one _).trans (ending_one (o := (o, t.2.2)) ⟨?_, win.2⟩).ge
      obtain ⟨f, c, e, d, n⟩ := win.1
      exact ⟨f, c, e, d, fun ⟨k, B, a, z, u, v⟩ => n ⟨k, B, a, z, h.notes _ _ _ _ _ u, v⟩⟩
    · rw [ind_neg win]; exact zero_le
  · rintro x _ ⟨t, s⟩ F F' ⟨rfl, h⟩ next
    obtain ⟨t', h', e⟩ := h.host x
    dsimp only
    rw [e, PMF.pure_map, avg_pure]
    exact le_of_le_of_eq (next _ _ (t', _) ⟨rfl, h'⟩) (avg_pure ..).symm
end Graupel.Adaptive.Strong.Mirroring
