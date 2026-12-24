import Graupel.Adaptive.Quantum.Proof.Strong.MirrorLast
/-! # The strong forms: from the real game to single attempts -/
noncomputable section
namespace Graupel.Adaptive.Strong.Mirroring
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Falls.Mirror Graupel.Proof
open Graupel.Falls.Wide (Ground Dealt names)
open Graupel.Falls.Mirror.World
open Graupel.Falls.Mirror.Steady (Cached)
open scoped ENNReal
variable {E : Evaluator}

/-! ## At fixed tables -/
/-- A property of the outputs may be put into the verdict. -/
theorem val_leaves {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) {P : α → Prop} {p : Prog Q R α}
    (u : Leaves P p) : ∀ s, val h fin p s = val h (fun a s => if P a then fin a s else 0) p s := by
  induction p with
  | ret a => intro s; rw [val_ret, val_ret, if_pos (show P a from u)]
  | draw q k ih => intro s; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b (u b) s)
  | ask x k ih => intro s; rw [val_ask, val_ask]; exact congrArg _ (funext fun r => ih r.1 (u r.1) r.2)
theorem run_le {G : World E} (fits : G.Fits) (p : Prog (Move (scheme G.F G.T G.N)) (Moves G.F G.T G.N) (Forgery types))
    (few : Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) p) :
    val (fun x s => fixed G.D.query (host G.F G.T G.N x s)) (fun f s => fixed G.D.query (leftLast G.F G.T G.N f s) true) p
      (realStart G.F G.T G.N G.D G.κ) ≤ val (Steady.right G.F G.T G.N G.rel G.D G.κ) (fun f s => ind (Beats G (Spent G s.2.1)
        (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) s.2)) p (thinStart G.F G.T G.N G.D G.κ, .start, .start, 0) := by
  have steps : Stepped fun _ _ => True := fun E G s h m γ i run x₀ x z S _ =>
    (Classical.em (Signing ((h.state i).run run) x)).elim (sign_steps E G s h m γ i run x₀ x z S) (batch_steps E G s h m γ i run x₀ x z S)
  rw [val_leaves _ _ few]
  refine val_le_spoiled (fun s t => (G.Rel s t.1 t.2.1 t.2.2.1 ∧ Cached G t.2.1 t.2.2.2) ∧ Kept s) Spoiled (fun x _ => spoiled_stays _ x)
    (fun f s b => ?_) ?_ ?_ p _ _ ⟨⟨rel_start fits, nofun⟩, fun _ _ u => (u rfl).elim, nofun, nofun, nofun, nofun, nofun⟩
  · rw [fixed_last, decide_eq_false fun c => b ⟨c.2.1, c.2.2.1⟩]; simp
  · rintro f s ⟨h, m, γ, v⟩ r
    split_ifs with c
    exacts [(last_le r.1.1 r.2 v f c).trans_eq (by rw [if_pos c]), zero_le]
  · rintro x s ⟨h, m, γ, v⟩ F F' r good dead next
    refine le_trans (avg_le_avg (F' := fun y => if Kept y.2 then F y else 0) fun y u => (if_pos (r.2.move _ x y u)).ge)
      (Steady.move r.1.1 r.1.2 steps fits good x _ F' (fun y s' b => ?_) fun y s' t' u => ?_)
    · rw [dead y s' b, ite_self]
    · dsimp only; split_ifs with c
      exacts [next y s' t' ⟨u, c⟩, zero_le]

/-! ## From fixed tables to the games -/
variable (F : Primitives E) (T N : ℕ)
/-- The real run on the keys K. -/
def leftRun (A : Adversary F T N) (K : Party × Party → Key) : Prog Query Query.Ans Bool :=
  keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
    (A (κ.table, fun _ => none)).serve (host F T N)
      (realStart F T N ⟨fun z => z.law.support_nonempty.some, fun _ x => x.dist.support_nonempty.some, K⟩
        (below κ, shares T (ringElement κ.ok) a)) >>= fun r => leftLast F T N r.1 r.2
theorem checked_chance (A : Adversary F T N) : (checked F T N).chance A =
    (((unif (Party × Party → Key)).bind fun K => lazy Query.law (leftRun F T N A K) fun _ => none) true).toReal := by
  refine (chance_on _ _ (host F T N) (leftLast F T N) A).trans (congrArg ENNReal.toReal ?_)
  have e (g : (z : Query) → z.Ans) : fixed g (play ((fun d => ((d.1, fun _ => none),
      (⟨⟨⟨d.1, []⟩, d.2.1, ()⟩, [], [], []⟩ : Real F T N))) <$> (scheme F T N).setup) (host F T N) (leftLast F T N) A) =
      fixed g (sample (unif (Party × Party → Key)) >>= leftRun F T N A) := by
    show _ = (unif _).bind fun K => fixed g (leftRun F T N A K)
    have s : (scheme F T N).setup = keyGen.via (fun z => call (R := Query.Ans) (.inl z)) >>= fun κ =>
        sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
          pure (κ.table, (realStart F T N ⟨fun z => z.law.support_nonempty.some, fun _ x => x.dist.support_nonempty.some, K⟩
            (below κ, shares T (ringElement κ.ok) a)).g.state, ()) := by
      show _ <$> (deal F T N).via _ = _
      simp only [deal, Common.via_bind, Common.via_sample, Common.via_pure]
      rfl
    rw [s]
    refine (congrArg (fixed g) ((congrArg (Prog.bind · _) (Law.bind_assoc ..)).trans (Law.bind_assoc ..))).trans ?_
    refine (fixed_bind ..).trans (Eq.trans ?_ (congrArg (PMF.bind _) (funext fun K => (fixed_bind ..).symm)))
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun κ => ?_)
    exact PMF.bind_comm ..
  exact le_antisymm (lazy_le_at _ _ (sample (unif (Party × Party → Key)) >>= leftRun F T N A) _ fun g _ => (congrArg (· true) (e g)).le)
    (lazy_le_at _ (sample (unif (Party × Party → Key)) >>= leftRun F T N A) _ _ fun g _ => (congrArg (· true) (e g)).ge)
theorem left_eq (A : Adversary F T N) (D : Data) : fixed D.query (leftRun F T N A D.K) true =
    avg (fixed (fun z => D.ground (.top z)) (Two.Up.start engine)) fun k => avg (unif (Fin (T - 1) → RQ)) fun a =>
      val (fun x s => fixed D.query (host F T N x s)) (fun f s => fixed D.query (leftLast F T N f s) true)
        (A (Mirror.table (k, shares T (ringElement k.x') a), fun _ => none)) (realStart F T N D (k, shares T (ringElement k.x') a)) := by
  rw [← keyGen_below, avg_map, leftRun, fixed_bind, bind_true]
  refine congrArg _ (funext fun κ => (bind_true _ _).trans (congrArg _ (funext fun a => ?_)))
  exact fixed_run ..
/-- The last step on notes, and the run of the game on single attempts on one family of tables. -/
def lowLast (o : Wide.Output × List (Note E)) (s : Dealt × Steady.Floor E) : Prog (Keyed.Call Key names ⊕ Ground) Low Bool :=
  (keyed F T N noted).last o s
def rightRun (B : Asker E (Wide.Output × List (Note E))) : Prog Mirror.Joint Mirror.Joint.Ans Bool :=
  play ((fun r => (r.1.1, r.1.2, r.2)) <$> (Steady.lowFirst F T N true).serve (under Ground.Ans keys) ())
    (Law.nest (Steady.lowHost F T N true) (under Ground.Ans keys))
    (fun a s => (lowLast F T N a s.1).serve (under Ground.Ans keys) s.2 >>= fun r => pure r.1) B
theorem early_eq (B : Asker E (Wide.Output × List (Note E))) : (early F T N noted).chance B =
    (lazy Mirror.Joint.law (rightRun F T N B) (fun _ => none) true).toReal := by
  refine (chance_comp ..).trans ?_
  rw [early_keys]
  exact (comp_on ..).trans (chance_on ..)
theorem right_le (κ : Dealt) (G : (z : Mirror.Joint) → z.Ans) (p : Prog (Wide.Call E) Wide.Call.Reply (Wide.Output × List (Note E)))
    (s : Steady.Floor E) : val (fun x s => PMF.pure (Steady.reply F T N true (data G) κ (.inl x) s))
      (fun o s => fixed (data G).low (lowLast F T N o (κ, s)) true) p s ≤
    val (fun x s => fixed G (Law.nest (Steady.lowHost F T N true) (under Ground.Ans keys) x s)) (fun a s => fixed G
      ((lowLast F T N a s.1).serve (under Ground.Ans keys) s.2 >>= fun r => pure r.1) true) p ((κ, s), ()) := by
  refine val_le_rel (fun s t => t = ((κ, s), ())) (fun o s t e => le_of_eq ?_) (fun x s t f f' e h => ?_) p s _ rfl
  · subst e
    rw [fixed_bind, fixed_right, PMF.bind_map]
    simp only [comp_def, fixed_pure, PMF.bind_pure]
  · subst e
    unfold Law.nest
    rw [fixed_map, fixed_right, Steady.fixed_reply, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact h _ _ _ rfl
end Graupel.Adaptive.Strong.Mirroring

namespace Graupel.Adaptive.Strong
open Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Falls.Mirror
set_option maxRecDepth 8000 in
theorem mirrors : Mirrors := fun E F T N A _ h1 h2 h3 _ few => by
  rw [Mirroring.checked_chance, Mirroring.early_eq, ← lazy_named]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [bind_true, bind_true]
  refine avg_le_avg fun K _ => ?_
  rw [← lazy_left K]
  refine lazy_le_at _ _ _ _ fun G hG => ?_
  obtain rfl : (data G).K = K := funext fun h => hG (.inr (.name h)) _ rfl
  rw [fixed_left, Mirroring.left_eq, Mirroring.rightRun, play, fixed_bind, bind_true, fixed_map, fixed_right, avg_map, avg_map]
  have first : fixed (data G).low (Mirror.Steady.lowFirst F T N true) =
      ((fixed (fun z => (data G).ground (.top z)) (Two.Up.start engine)).bind fun k => (unif (Fin (T - 1) → RQ)).map fun a =>
        (k.table.toPublic, ((k, shares T (ringElement k.x') a) : Wide.Dealt), (Wide.Memory.start : Wide.Memory E), Gate.Record.start)).map
        fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, 0) :=
    (fixed_map ..).trans (congrArg _ ((fixed_bind ..).trans (congrArg₂ PMF.bind (fixed_route (fun _ => rfl) _) rfl)))
  rw [first, avg_map, avg_seq]
  refine avg_le_avg fun k hk => ?_
  refine le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_map ..).symm
  let W : World E := ⟨F, T, N, true, data G, k, shares T (ringElement k.x') a⟩
  refine (Mirroring.run_le (G := W) ⟨h1, h2, h3, a, rfl⟩ (A (Mirror.table (k, shares T (ringElement k.x') a), fun _ => none)) (few _)).trans ?_
  refine le_of_eq_of_le (Mirror.Steady.front_eq F T N true (data G) W.κ A (start_fits _ k hk)
    fun o s => ind (Mirroring.Beats W (Mirroring.Spent W s.1) o s)).symm ?_
  exact (Mirroring.noting_le W h1 (start_fits _ k hk) _).trans ((Mirroring.right_le ..).trans (le_of_eq (fixed_run ..).symm))
end Graupel.Adaptive.Strong
