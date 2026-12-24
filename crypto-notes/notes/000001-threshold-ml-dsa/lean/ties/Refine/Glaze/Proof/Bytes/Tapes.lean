import Refine.Glaze.Proof.Bytes.Masks
import Refine.Glaze.Proof.Bytes.World
import Glaze.Game.Proof.Spools.Fresh
/-! # The values of Pool1 on a tape -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}
open scoped ENNReal

abbrev Idx (Y : Setup) := B32 × B32 × Party Y.ρ
abbrev Vals (Y : Setup) (B : ℕ) := (Fin (B * Y.ρ.K) → Streams.Fixing) × (Fin B → B32) × (Fin (B * Y.ρ.K) → B24) × (Fin 2 → B32)
abbrev Rows₇ (Y : Setup) := (B : Fin (2 ^ 16)) → Vals Y B
def valsLaw (Y : Setup) (B : ℕ) : PMF (Vals Y B) := do
  pure (← Common.each _ fun _ => do pure (← Common.each 257 fun _ => normalWord, ← Common.unif _), ← Common.unif _, ← Common.unif _, ← Common.unif _)
/-- A tape holds the values for each count of blocks, and the first bytes. -/
structure Tape₇ (Y : Setup) where (rows : Rows₇ Y) (pre : Pre Y)
instance : MeasurableSpace (Tape₇ Y) := ⊤
instance : DiscreteMeasurableSpace (Tape₇ Y) := ⟨fun _ => trivial⟩
instance : Countable (Tape₇ Y) := Function.Injective.countable (f := fun t : Tape₇ Y => (t.rows, t.pre)) (by rintro ⟨⟩ ⟨⟩ e; cases e; rfl)
abbrev tapeOf (law : PMF (Tape₇ Y)) : Spools.Spool Y.G :=
  ⟨Tape₇ Y, law, fun B t => if h : B < 2 ^ 16 then .pure (t.1 ⟨B, h⟩) else valsLaw Y B⟩
theorem tape_fair {law : PMF (Tape₇ Y)} (h : ∀ B, law.map (·.1 B) = valsLaw Y B) : (tapeOf law).Fair Y.N := fun _ _ _ B => by
  show law.bind (fun t => if h : B < 2 ^ 16 then .pure (t.1 ⟨B, h⟩) else valsLaw Y B) = valsLaw Y B
  by_cases c : B < 2 ^ 16
  · simp only [dif_pos c]; exact h ⟨B, c⟩
  · simp only [dif_neg c]; exact PMF.bind_const _ _
/-- The table g with the values of Pool1 from the tapes. -/
def put (τ : Idx Y → Tape₇ Y) (g : Y.Tables) : Y.Tables
  | .inr (.pool s id i B) => if h : B < 2 ^ 16 then (τ (s, id, i)).1 ⟨B, h⟩ else g (.inr (.pool s id i B))
  | z => g z
theorem put_other (τ) (g : Y.Tables) {z} (h : atPool z = false) : put τ g z = g z := by
  unfold put
  split
  exacts [(nomatch h), rfl]
theorem fixed_put (τ) (g : Y.Tables) (p : OnPoints Y α) (h : p.Calls atPool 0) : fixed (put τ g) p = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask z k ih =>
    have : atPool z = false := by have := h.1; revert this; cases atPool z <;> simp
    show fixed (put τ g) (k (put τ g z)) = fixed g (k (g z))
    rw [put_other τ g this]
    exact ih _ (Common.Ladder.calls_mono (h.2 _) (Nat.sub_le ..))

/-! ## Steps that read no value of Pool1 -/
def pool₅ : Y.Point ⊕ Ask₃ Y.G → Bool | .inl z => atPool z | _ => false
theorem link_pool (bad i) {p : Streams.Calls₅ (Γ := Y.G) Y.N α} (h : p.Calls pool₅ 0) (z) : (p.serve (Y.S.link bad i) z).Calls atPool 0 :=
  c_serve (c := 1) (o := pool₅) (fun y z => by
    rcases y with y | y
    · exact c_map (c_call (by simp [pool₅]))
    · exact c_sample _ _) _ 0 _ h
theorem rest_pool (u : Streams.Supply (Γ := Y.G) Y.N) (i run x s) : (Spools.rest u i run x s).Calls pool₅ 0 := by
  have up {γ : Type} (p : Calls₃ Y.G γ) : (Streams.raised Y.N p).Calls pool₅ 0 :=
    c_via (o := fun _ => false) (fun y => by rcases y with _ | _ <;> exact c_call le_rfl) _ _ (c_none p)
  refine c_map (c_serve (c := 0) (o := fun _ => false) (fun y s => ?_) _ 0 _ (c_none _))
  rcases y with y | y
  · exact up _
  cases y
  case commit => exact c_bind (c_each₀ fun _ => c_call le_rfl) fun _ => up _
  all_goals exact up _
theorem answer_pool (x : Common.Threshold.Move Y.S) (o : ¬ x.isOracle) (st : ¬ Spools.Starts x) (c) : (Y.model.answer x c).Calls atPool 0 := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩ <;> unfold Common.Threshold.Model.answer
  · exact (o rfl).elim
  · dsimp only
    split
    swap; · trivial
    refine c_bind (c_sample _ _) fun seed => c_then (link_pool _ _ ?_ _) fun _ => trivial
    split
    · trivial
    rename_i ne
    refine c_bind ?_ fun u => rest_pool u i run x _
    rcases x with x | ⟨x, os⟩
    · trivial
    cases x with
    | pool1 id S B =>
      cases B
      exacts [(ne rfl).elim, (st trivial).elim]
    | _ => first | exact c_map (c_call le_rfl) | trivial
  · trivial
  · dsimp only
    split
    · exact c_map (c_sample _ _)
    · trivial
theorem win_pool (f c) : (Y.model.unapproved 0 f c).Calls atPool 0 :=
  c_then (c_then (c_via (o := fun y => atPool (Y := Y) (.inl y)) (fun _ => c_call le_rfl) _ 0 (c_none _)) fun _ => trivial) fun _ => trivial

/-! ## An adversary that also asks for tapes -/
abbrev Taping (Y : Setup) := Prog (Common.Threshold.Move Y.S ⊕ Idx Y) (Two Common.Threshold.Move.Reply fun _ => Pre Y)
/-- Calls that the tapes do not serve. -/
def offTape : Common.Threshold.Move Y.S → Bool
  | .oracle z => atPool z
  | .step _ _ (.inr (.pool1 _ _ B, _)) => 2 ^ 16 ≤ B
  | .corrupt _ => true
  | _ => false
variable {law : PMF (Tape₇ Y)} (g : Y.Tables)
abbrev Spun₇ (law : PMF (Tape₇ Y)) := Common.Threshold.Move (Spools.scheme (Γ := Y.G) Y.N (tapeOf law))
def upT : (y : Common.Threshold.Move Y.S ⊕ Idx Y) → Prog (Spun₇ law) Common.Threshold.Move.Reply (Two Common.Threshold.Move.Reply (fun _ => Pre Y) y)
  | .inl (.oracle z) => call (Q := Spun₇ law) (.oracle (.inl z))
  | .inl (.step i run x) => call (Q := Spun₇ law) (.step i run x)
  | .inl (.ideal c x) => call (Q := Spun₇ law) (.ideal c x)
  | .inl (.corrupt _) => pure none
  | .inr z => Tape₇.pre <$> call (Q := Spun₇ law) (R := Common.Threshold.Move.Reply) (.oracle (.inr z))
def ansT (b : Idx Y → Pre Y) : (y : Common.Threshold.Move Y.S ⊕ Idx Y) → Below Y (Two Common.Threshold.Move.Reply (fun _ => Pre Y) y)
  | .inl x => call x
  | .inr z => pure (b z)
theorem tape_still (τ : Idx Y → Tape₇ Y) (p : OnPoints Y α) : fixed τ (p.via (Spools.still g (tapeOf law))) = fixed g p :=
  fixed_through (fun _ => rfl) p
theorem before_move (τ : Idx Y → Tape₇ Y) (y) (ok : y.elim offTape (fun _ => false) = false) (c) :
    fixed τ ((upT (law := law) y).serve (Spools.hostBefore g Y.n Y.Qr) c) = fixed (put τ g) ((ansT (fun z => (τ z).2) y).serve Y.model.answer c) := by
  rcases y with x | z
  swap; · rfl
  rw [ansT, Common.serve_call]
  have plain (x : Common.Threshold.Move Y.S) (o : ¬ x.isOracle) (st : ¬ Spools.Starts x) :
      fixed τ ((Spools.drawing Y.n Y.Qr x c).via (Spools.still g (tapeOf law))) = fixed (put τ g) (Y.model.answer x c) := by
    rw [tape_still, Spools.drawing_other _ _ st, fixed_put _ _ _ (answer_pool x o st c)]
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨j, x⟩ <;> rw [upT]
  · show PMF.pure (g z, c) = PMF.pure (put τ g z, c)
    rw [put_other τ g ok]
  · rw [Common.serve_call]
    by_cases st : Spools.Starts (.step i run x : Common.Threshold.Move Y.S)
    swap
    · refine Eq.trans ?_ (plain (.step i run x) Bool.false_ne_true st)
      rcases x with x | ⟨x, os⟩
      · rfl
      cases x with
      | pool1 id S B => cases B <;> first | rfl | exact (st trivial).elim
      | _ => rfl
    obtain ⟨_, _, id, S, B, os, e⟩ := st.form
    cases e
    have less : B < 65535 := by simpa [offTape] using ok
    have small : B + 1 < 2 ^ 16 := by omega
    rw [Spools.hostBefore, Common.Threshold.Model.answer]
    split
    swap; · rfl
    rw [fix_bind, fix_bind, fix_bind]
    show (PMF.bind (PMF.bind (Common.unif B32) PMF.pure) _).bind _ = (PMF.bind (Common.unif B32) PMF.pure).bind _
    rw [PMF.bind_bind, PMF.bind_pure]
    refine congrArg _ (funext fun seed => ?_)
    show (PMF.pure (τ (seed, id, i))).bind _ = _
    rw [PMF.pure_bind, fix_bind]
    show (PMF.bind (if h : B + 1 < 2 ^ 16 then PMF.pure ((τ (seed, id, i)).1 ⟨B + 1, h⟩) else valsLaw Y (B + 1)) PMF.pure).bind _ = _
    rw [dif_pos small, PMF.pure_bind, PMF.pure_bind, tape_still, ← fixed_put τ g _ (c_map (link_pool _ _ (rest_pool ..) _))]
    dsimp only
    rw [if_neg (show ¬ Empty₃ (Γ := Y.G) (.inr (.pool1 id S (B + 1), os)) from fun e => nomatch e)]
    have : (τ (seed, id, i)).1 ⟨B + 1, small⟩ = put τ g (.inr (.pool seed id i (B + 1))) := by rw [put, dif_pos small]
    rw [this]
    rfl
  · cases ok
  · rw [Common.serve_call]; exact plain (.ideal j x) Bool.false_ne_true fun x => x
theorem before_run (τ : Idx Y → Tape₇ Y) (R : Taping Y α) (ok : Common.Law.Calls (·.elim offTape fun _ => false) R 0) : ∀ c,
    fixed τ ((R.via (upT (law := law))).serve (Spools.hostBefore g Y.n Y.Qr) c) = fixed (put τ g) ((R.via (ansT fun z => (τ z).2)).serve Y.model.answer c) := by
  induction R with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun c => bind_same fun b hb => ih b (ok b hb) c
  | ask y k ih =>
    intro c
    have o : y.elim offTape (fun _ => false) = false := by
      have : (y.elim offTape fun _ => false).toNat ≤ 0 := ok.1
      revert this
      generalize y.elim offTape (fun _ => false) = b
      cases b <;> simp
    rw [show (Prog.ask y k).via (upT (law := law)) = upT y >>= fun r => (k r).via upT from rfl,
      show (Prog.ask y k).via (ansT fun z => (τ z).2) = ansT _ y >>= fun r => (k r).via (ansT _) from rfl,
      Common.serve_seq, Common.serve_seq, fix_bind, fix_bind, before_move g τ y o]
    exact congrArg _ (funext fun r => ih _ (Common.Law.calls_mono (ok.2 _) (Nat.sub_le ..)) _)
def taped : Spun₇ law → Bool | .oracle (.inr _) => true | _ => false
/-- As Spools.near_tape, where the calls of tapes alone are counted. -/
theorem near_taped (fair : (tapeOf law).Fair Y.N) {V : α → Config Y.S → Spools.Taped (tapeOf law) Prop} (calm : ∀ a c, Streams.Calm (V a c))
    (p : Prog (Spun₇ law) Common.Threshold.Move.Reply α) {q : ℕ} (hp : Common.Law.Calls taped p q) (c) :
    Streams.Near (V := fun _ : Idx Y => Tape₇ Y) (fun _ => law) (·.2) ((2 : ℝ≥0∞) ^ 256)⁻¹ (Spools.Spun c.shared) q
      (p.serve (Spools.hostBefore g Y.n Y.Qr) c >>= fun r => V r.1 r.2) (p.serve (Spools.hostAfter g Y.n Y.Qr) c >>= fun r => V r.1 r.2) := by
  induction p generalizing q c with
  | ret a => exact (Streams.Near.calm (calm a c) fun a => .pure a).congr (congrArg _ (bind_pure (V a c)).symm) (congrArg _ (bind_pure (V a c)).symm)
  | draw l k ih => exact .draw l fun b hb => ih b (hp b hb) c
  | ask x k ih =>
    rw [Prog.ask_eq, Common.serve_seq, Common.serve_seq, Common.serve_call, Common.serve_call, bind_assoc, bind_assoc]
    by_cases o : x.isOracle
    · rcases x with (y | z) | _ | _ | _ <;> try cases o
      · exact (ih _ (hp.2 _) c).mono subset_rfl (Nat.sub_le ..)
      · have l : 1 ≤ q := hp.1
        simp only [Spools.hostBefore, Spools.hostAfter, Spools.reading₆, bind_map_left]
        refine (Streams.Near.read (n := q - 1) z fun v => ?_).mono subset_rfl (Nat.sub_add_cancel l).le
        exact ih v (hp.2 v) c
    · exact Spools.spin_move g Y.n Y.Qr fair x o c q _ _ fun r S m => (ih r.1 (hp.2 _) r.2).mono m (Nat.sub_le ..)
theorem up_calls {R : Taping Y α} {q} (h : Common.Law.Calls Sum.isRight R q) : Common.Law.Calls taped (R.via (upT (law := law))) q :=
  Common.Law.calls_mono (Common.Hop.calls_via (k := 1) h fun y => by
    rcases y with (_ | _ | _ | _) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (by omega)
/-- With tapes read by the signers, or values drawn at the call: the chances differ by guesses of seeds. -/
theorem tape_near (fair : ∀ B, law.map (·.1 B) = valsLaw Y B) (R : Taping Y α) (ok : Common.Law.Calls (·.elim offTape fun _ => false) R 0)
    {q} (h : Common.Law.Calls Sum.isRight R q) (win : α → Config Y.S → OnPoints Y Prop)
    (hw : ∀ a c, (win a c).Calls atPool 0) (c) :
    ∫⁻ τ, fixed (put τ g) ((R.via (ansT fun z => (τ z).2)).serve Y.model.answer c >>= fun r => win r.1 r.2) True
      ∂Common.Threshold.Witness.drawn (fun _ : Idx Y => law) ≤
    Common.lazy (fun _ : Idx Y => law) ((R.via (upT (law := law))).serve (Spools.hostAfter g Y.n Y.Qr) c >>= fun r =>
      (win r.1 r.2).via (Spools.still g (tapeOf law))) (fun _ => none) True + q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have := (near_taped g (tape_fair fair) (V := fun a c => (win a c).via (Spools.still g (tapeOf law)))
    (fun _ _ => Spools.calm_still ..) _ (up_calls h) c).start
  rw [Streams.val_eq_lazy, Streams.val_eq_lazy, lazy_eq_lintegral] at this
  refine le_trans (le_of_eq (lintegral_congr fun τ => ?_)) this
  erw [fix_bind, fix_bind, before_run g τ R ok c]
  exact congrArg (fun p : PMF Prop => p True) (congrArg (PMF.bind _) (funext fun r => (fixed_put τ g _ (hw r.1 r.2)).trans (tape_still g τ _).symm))

end Refine.Glaze.Play
