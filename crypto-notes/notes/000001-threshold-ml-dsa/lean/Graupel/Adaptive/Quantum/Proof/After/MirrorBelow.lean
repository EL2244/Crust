import Graupel.Adaptive.Quantum.Proof.After.MirrorStep
import Graupel.Adaptive.Quantum.Proof.Mirror
/-! # After influenced keys: the layer front over the steady steps, after the change, at fixed tables -/
noncomputable section
namespace Graupel.Adaptive.After.Steady.Lift
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After.Mirror (still beside_still keysOver same_value sim_run leaves_law Holds hold moved)
open Graupel.Falls.Mirror (Data Low)
open Graupel.Falls.Mirror.Steady (Floor reply)
open Graupel.Falls.Wide (Setting Memory Dealt Ground Follows names pair)
open Graupel.Falls.Wide.Steady (Cache message serve_message Agree)
open Graupel.Proof.Up (Fix beside)
open scoped ENNReal
variable {E : Evaluator} {Q Q' α β σ τ τ' : Type} {R : Q → Type} {R' : Q' → Type}
attribute [local irreducible] deal

theorem sim_leaves {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {w} {p : Prog Q R α} {p' : Prog Q' R' β} {post}
    {P : α → Prop} (h : (simJudge H H').J w p p' post) (l : Leaves P p) : (simJudge H H').J w p p' fun a b w => P a ∧ post a b w :=
  fun F F' u => Sim.supp (Rel := fun (a : α × τ) (b : β × τ') => post a.1 b.1 (a.2, b.2)) (p := lawWith H p w.1) (p' := lawWith H' p' w.2)
    h F F' fun a b r => u a b ⟨leaves_law l _ a r.1, r.2⟩
/-- No request but an oracle call reads a gate value by the code. -/
theorem tests_value (c : Wide.Code R E σ) (f stem L o) : ∀ l s, ({ c with value := f } : Wide.Code R E σ).tests stem L o l s = c.tests stem L o l s
  | [], _ => rfl
  | _ :: l, _ => bind_congr fun r => congrArg _ (tests_value c f stem L o l r.2)
theorem serve_value (P : Setting E) (c : Wide.Code R E σ) (f) {x : Wide.Call E} (h : ¬ x.isOra) (s) :
    ({ c with value := f } : Wide.Code R E σ).serve P x s = c.serve P x s := by
  obtain ⟨m, s⟩ := s
  cases x
  case ora => exact absurd rfl h
  all_goals simp only [Wide.Code.serve, tests_value]
  all_goals rfl
theorem show_reads (s : Falls.Gate.Record) (e e') (h : s.read e') : (s.show e).read e' := by
  unfold Falls.Gate.Record.show
  split_ifs
  · exact h
  · dsimp only; rw [update_apply]; split_ifs; exacts [rfl, h]
theorem gate_reads {value mask} (x) (s : Falls.Gate.Record) :
    Leaves (fun r => ∀ e, s.read e → r.2.read e) (Falls.Gate.realHost (V := R) value mask x s) := by
  have fold {f : Party → Falls.Gate.Edge} (e) : ∀ (l : List Party) (t : Falls.Gate.Record), t.read e →
      (l.foldl (fun s j => s.show (f j)) t).read e := fun l => by
    induction l with
    | nil => exact fun _ => id
    | cons j l ih => exact fun t u => ih _ (show_reads t _ _ u)
  cases x
  · exact leaves_map _ fun _ _ => id
  · exact leaves_map _ fun _ => show_reads s _
  · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ e u => fold e _ _ ?_
    split_ifs <;> exact u
  · exact fun _ => id

variable (D : Data) (K : Picked)
/-- The picked keys are shown, and the gate values of their pairs count as read. -/
def Kept (v : Picked) : Prop := ∀ p k, K p = some k → v p = some k
def Seen (γ : Falls.Gate.Record) : Prop := ∀ e, (K e.1).isSome → γ.read e
/-- The first cache holds the values of these pairs, and the two caches agree on all others. -/
def Twin (v v' : Cache) : Prop := ∀ e, if (K e.1).isSome then v e = (keysOver D K).value e else v e = v' e
abbrev judge := simJudge (flat (keysOver D K).low) (flat D.low)
theorem tools_follow (P : Setting E) (κ : Dealt) : Follows (judge D K) (Wide.plain P κ Falls.Mirror.tools)
    (Wide.plain P κ (keyedTools K)) (fun _ v s s' _ => s = s' ∧ Kept K v.1 ∧ Seen K s) .zero := by
  have prf {T} (x : PrfInput) : (judge D K).Still (fun _ => T) 0 (Falls.Mirror.prf x)
      ((keyedTools K).prf x) := same_value (D.prf ((K (pair x)).getD (D.K (pair x))) x) rfl (by
    simp only [keyedTools]; cases K (pair x) <;> rfl)
  refine Wide.plain_follows P κ (fun _ _ _ _ _ _ _ => id) (fun _ _ _ _ => same_value _ rfl rfl) (fun _ _ _ _ => same_value _ rfl rfl)
    (fun _ _ _ _ => same_value _ rfl rfl) (fun _ _ _ _ _ _ _ => prf _) (fun _ _ _ _ => prf _) (fun _ _ _ _ _ _ => same_value _ rfl rfl)
    (fun _ _ _ _ _ _ _ => same_value _ rfl rfl) ?_ ?_ fun _ _ _ _ _ _ => id
  · rintro v x k s _ w ⟨rfl, u, seen⟩
    exact Judge.mono _ (sim_leaves (P := fun r => ∀ e, s.read e → r.2.read e) (Judge.Still.gateReal (j := judge D K) (T := fun _ _ => True) (fun _ _ _ _ => id)
      (fun e => prf (.gate e.1.1 e.1.2 e.2.1 e.2.2))
      (mask := fun z => call (Sum.inr (Ground.mask z))) (mask' := fun z => call (Sum.inr (Ground.mask z)))
      (fun _ => same_value _ rfl rfl) x s 0 w trivial) (by dsimp only [Falls.Mirror.tools]; exact gate_reads x s)) fun _ _ _ e => e.2.1 ▸ ⟨rfl, rfl, u, fun y c => e.1 y (seen y c)⟩
  · rintro v i k s _ w ⟨rfl, u, seen⟩
    refine Judge.mono _ (sim_leaves (Judge.Still.each0 (j := judge D K) (T := fun _ _ => True) (fun _ _ _ _ => id) (fun a => ?_) 0 w trivial)
      (Wide.leaves_each (q := fun a y => ∀ k ∈ v.1 (min i a, max i a), y = k) fun a => ?_)) fun y _ _ e => ⟨e.2.1, rfl, fun p k q => ?_, seen⟩
    · cases e : v.1 (min i a, max i a)
      · refine same_value (D.K (min i a, max i a)) (congrArg PMF.pure ?_) rfl
        cases c : K (min i a, max i a)
        · simp only [Data.low, keysOver, c]; rfl
        · exact nomatch e.symm.trans (u _ _ c)
      · exact same_value _ rfl rfl
    · cases v.1 (min i a, max i a)
      · exact fun _ _ h => nomatch h
      · rintro _ ⟨⟩; rfl
    · have := u p k q
      unfold Wide.shownKeys; dsimp only
      split_ifs with c c
      · exact congrArg some (e.1 _ _ (by rwa [min_eq_left c.2, max_eq_right c.2, ← c.1]))
      · exact congrArg some (e.1 _ _ (by rwa [min_eq_right c.2, max_eq_left c.2, ← c.1]))
      · exact this
/-- The code after the change. -/
def code (P : Setting E) (κ : Dealt) : Wide.Code Low E Falls.Gate.Record := { Wide.plain P κ (keyedTools K) with
  value e γ := if (K e.1).isSome then pure (0, γ) else (keyedTools K).gate (.edge e) γ }
theorem both {p : Prog _ Low α} {p' : Prog _ Low β} {post w} (a : α) (b : β) (e : fixed (keysOver D K).low p = .pure a)
    (e' : fixed D.low p' = .pure b) (h : post a b ((), ())) : (judge D K).J w p p' post :=
  sim_of (.pure ()) (fun _ => (a, ())) (fun _ => (b, ())) ((lawWith_flat ..).trans ((congrArg _ e).trans ((PMF.pure_map ..).trans
    (Eq.symm (PMF.pure_map ..))))) ((lawWith_flat ..).trans ((congrArg _ e').trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))) fun _ => h
theorem gather_sim (P : Setting E) (κ : Dealt) (m : Memory E) : ∀ (l : List Falls.Gate.Edge) γ v v' w, Seen K γ → Twin D K v v' →
    (judge D K).J w (Wide.Steady.gather (Wide.plain P κ Falls.Mirror.tools) m l (γ, v)) (Wide.Steady.gather (code K P κ) m l (γ, v'))
      fun a b _ => a.1 = b.1 ∧ Seen K a.1 ∧ Twin D K a.2 b.2
  | [], _, _, _, _, s, t => Judge.ret _ ⟨rfl, s, t⟩
  | e :: l, γ, v, v', w, s, t => by
    refine Judge.bind _ (mid := fun a b _ => a.1 = b.1 ∧ Seen K a.1 ∧ Twin D K a.2 b.2) ?_ ?_
    swap; · rintro ⟨a, u⟩ ⟨_, u'⟩ w ⟨rfl, s, t⟩; exact gather_sim P κ m l a u u' w s t
    split_ifs
    swap; · exact Judge.ret _ ⟨rfl, s, t⟩
    have twin (y) (h : ¬ (K e.1).isSome → y = (keysOver D K).value e) : Twin D K (update v e ((keysOver D K).value e)) (update v' e y) := fun e' => by
      by_cases q : e' = e
      · subst q; rw [update_self, update_self]; split_ifs with c; exacts [rfl, (h c).symm]
      · rw [update_of_ne q, update_of_ne q]; exact t e'
    cases c : K e.1 with
    | some k =>
      refine both D K (γ.show e, update v e ((keysOver D K).value e)) (γ, update v' e 0) rfl (by simp only [code, c]; rfl)
        ⟨if_pos (s e (by rw [c]; rfl)), fun y u => show_reads _ _ _ (s y u), twin _ fun n => absurd (by rw [c]; rfl) n⟩
    | none =>
      refine both D K (γ.show e, update v e ((keysOver D K).value e)) (γ.show e, update v' e (D.value e)) rfl ?_
        ⟨rfl, fun y u => show_reads _ _ _ (s y u), twin _ fun _ => ?_⟩
      · have c' : K (pair (.gate e.1.1 e.1.2 e.2.1 e.2.2)) = none := c
        simp only [code, c, keyedTools, Falls.Gate.realHost, c']; rfl
      · show D.prf (D.K e.1) _ = D.prf ((K e.1).getD (D.K e.1)) _
        rw [c]; rfl
/-- The states below front on both sides. -/
def Pair (s s' : Floor E) : Prop := s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ Kept K s.1.keys ∧ Seen K s.2.1 ∧ Twin D K s.2.2 s'.2.2

variable (S : Source) (F : Primitives E) (T N : ℕ) (rel : Bool) (h : Digest) (κ : Dealt)
/-- The real game on single attempts at these tables, its state after the change, and its host there. -/
abbrev floor := (still D).under (keyed S F T N rel) D.ground
def after (b : Bool) (s : Floor E) : (floor D S F T N rel).σ := (.inr (b, (h, K), κ, s), ())
def lateHost (x : Wide.Call E) (s : Floor E) : PMF (x.Reply × Floor E) := let P : Setting E := ⟨named F h, T, N, .above κ.1.table⟩
  fixed D.low (Wide.Steady.serve P (code K P κ) (keyedExtra K) x s)
theorem floor_after (b x s) : (floor D S F T N rel).host (.inl (.inl x)) (after D K S F T N rel h κ b s) =
    (lateHost D K F T N h κ x s).map fun r => (r.1, after D K S F T N rel h κ b r.2) := by
  refine (congrArg (PMF.map _) ((congrArg (lawWith · _ _) (beside_still D)).trans (lawWith_flat ..))).trans ?_
  refine (PMF.map_comp ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans (congrArg _ (fixed_map ..)))))).trans ?_)
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
theorem reply_sim (x) (s s' : Floor E) (u : Pair D K s s') : Sim (fun a b => a.1 = b.1 ∧ Pair D K a.2 b.2)
    (.pure (reply (named F h) T N rel (keysOver D K) κ (.inl x) s)) (lateHost D K F T N h κ x s') := fun G G' l => by
  let P : Setting E := ⟨named F h, T, N, .above κ.1.table⟩
  obtain ⟨m, γ, v⟩ := s
  obtain ⟨_, _, v'⟩ := s'
  obtain ⟨⟨⟩, ⟨⟩, kept, seen, twin⟩ := u
  dsimp only at kept seen twin
  have step : (judge D K).J ((), ()) (Falls.Mirror.Steady.lowHost (named F h) T N rel x (κ, m, γ, v))
      (Wide.Steady.serve P (code K P κ) (keyedExtra K) x (m, γ, v')) fun a b _ => a.1 = b.1 ∧ Pair D K a.2.2 b.2 := by
    refine Judge.mapL _ (mid := fun a b _ => a.1 = b.1 ∧ Pair D K a.2 b.2) ?_ fun _ _ _ e => e
    by_cases hx : x.isOra
    · cases x <;> try cases hx
      refine Judge.map _ (Agree.oracle (j := judge D K) (T := fun _ _ => True) (c := 0) P m ⟨fun _ => same_value _ rfl rfl,
        fun _ _ => same_value _ rfl rfl, fun _ => same_value _ rfl rfl, fun _ _ _ _ => same_value _ rfl rfl, fun _ _ _ => same_value _ rfl rfl,
        fun k y e => ?_⟩ (fun _ _ _ _ => id) _ 0 _ trivial) fun _ _ _ e => ⟨e.1, rfl, rfl, kept, seen, twin⟩
      rcases y with _ | ⟨i, j, d, t⟩ | _
      · exact same_value _ rfl rfl
      swap; · exact same_value _ rfl rfl
      have c := twin ((i, j), d, t)
      refine same_value (v ((i, j), d, t)) rfl ?_
      simp only [keyedExtra, Wide.Steady.Extra.only]
      split_ifs at c ⊢ with q
      · obtain ⟨k', q⟩ := Option.isSome_iff_exists.1 q
        obtain rfl : k' = k := Option.some.inj ((kept _ _ q).symm.trans e)
        rw [c]
        show PMF.pure (D.prf k' _) = PMF.pure (D.prf ((K (i, j)).getD _) _)
        rw [show K (i, j) = some k' from q]; rfl
      · rw [c]; rfl
    rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
    refine Judge.bind _ (mid := fun a b _ => a = γ ∧ b = γ) (Judge.ret _ ⟨rfl, rfl⟩) ?_
    rintro _ _ w ⟨rfl, rfl⟩
    have same (a) : (code K P κ).serve P x a = (Wide.plain P κ (keyedTools K)).serve P x a := serve_value P _ _ hx a
    rw [same]
    refine Judge.bind _ ((tools_follow D K P κ).serve (P := P) x m 0 _ _ w ⟨rfl, kept, seen⟩) ?_
    rintro ⟨y, m', γ'⟩ ⟨_, _, _⟩ w ⟨rfl, rfl, rfl, kept, seen⟩
    refine Judge.bind _ (mid := fun a b _ => a = γ' ∧ b = γ') (Judge.ret _ ⟨rfl, rfl⟩) ?_
    rintro _ _ w ⟨rfl, rfl⟩
    refine Judge.map _ (mid := fun a b _ => a.1 = b.1 ∧ Seen K a.1 ∧ Twin D K a.2 b.2) ?_ fun _ _ _ e => ⟨rfl, rfl, e.1, kept, e.2⟩
    split_ifs
    exacts [gather_sim D K P κ m' _ _ v v' w seen twin, Judge.ret _ ⟨rfl, seen, twin⟩]
  have := step (fun a => G (a.1.1, a.1.2.2)) (fun a => G' a.1) fun a b r => l _ _ r
  rw [lawWith_flat, lawWith_flat, avg_map, avg_map, Falls.Mirror.Steady.fixed_reply, avg_pure] at this
  rw [avg_pure]; exact this
variable {F T N h}
/-- The layer front over the steady answers at the new data lies below the last stage of the layer in three stages. -/
theorem front_le (e : (z : Empty) → Common.Nothing z) (p) (g : Holding F T N) (s s' : Floor E) (u : Holds h g) (v : Pair D K s s') :
    val (Falls.Mirror.Steady.right (named F h) T N rel (keysOver D K) κ) (Falls.Mirror.Steady.ending (named F h) T N rel (keysOver D K) κ)
      (moved F _ T N p) (hold F _ T N g, s) ≤ rest (beside e (floor D S F T N rel).host) (floor D S F T N rel).fin
        (fun x g => (fronting F T N x g).via widen)
        (fun f _ => pure (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)) p g (after D K S F T N rel h κ true s') := by
  rw [Mirror.val_moved]
  refine val_le_rel (fun a b => ∃ g s s', a = (hold F _ T N g, s) ∧ b = (g, after D K S F T N rel h κ true s') ∧ Holds h g ∧ Pair D K s s')
    ?_ ?_ p _ _ ⟨g, s, s', rfl, rfl, u, v⟩
  · rintro f _ _ ⟨g, ⟨m, γ, c⟩, ⟨_, _, c'⟩, rfl, rfl, -, ⟨⟩, ⟨⟩, -⟩
    refine le_of_le_of_eq ?_ (Eq.symm (val_ret ..))
    rw [Falls.Mirror.Steady.ending, Falls.Mirror.rightEnd]; dsimp only
    generalize (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none : Sign.Output) = o
    exact Mirror.end_le D K S F T N rel h κ o (m, γ)
  rintro x _ _ G G' ⟨g, s, s', rfl, rfl, u, v⟩ l
  rw [Falls.Mirror.Steady.right, Mirror.fronting_moved x g u, lawWith_map, avg_map, avg_map, avg_map, avg_map]
  refine le_of_le_of_eq ?_ ((congrArg (avg · _) (lawWith_widen _ (floor_after D K S F T N rel h κ true) e _ s')).trans (avg_map ..)).symm
  refine (sim_run (Pair D K) ?_ (fronting F T N x g) s s' v).supp _ _ ?_
  · rintro (y | y) a b v
    exacts [reply_sim D K F T N rel h κ y a b v, y.elim]
  · rintro ⟨a, s⟩ ⟨_, s'⟩ ⟨m, rfl, v⟩
    refine le_of_eq_of_le (congrArg (fun r => G (r, _)) (Mirror.back_forth x a.1)) (l _ _ _ ⟨_, _, _, rfl, rfl, ?_, v⟩)
    exact leaves_law (Mirror.fronting_holds x g u) _ _ m
end Graupel.Adaptive.After.Steady.Lift
