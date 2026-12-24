import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.Gates
/-! # After influenced keys: the gate's keys are drawn late, against calls in superposition -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Common (Layer Nothing Gains Sends onBelow)
open Graupel.Proof.Sign (eSeed)
open Graupel.Proof.Whole (sided costs_map costs_add costs_call costs_via costs_each costs_elim)
namespace GateHop

/-! ## The box -/
section
open Falls.Gate After.Gate
open Graupel.Tamper (erase)
/-- The caller of the games on hidden keys, as a layer whose state is empty until the values are given. -/
def middle : Layer Unit (Named Falls.Gate.Call.Reply Values) Bool Unit
    (Keyed.Call.Reply (N := Key) (fun _ : Falls.Gate.Rest => Opener) may) Bool :=
  ⟨Option Falls.Gate.Mid, Empty, Nothing, fun e => e.elim, fun _ => pure ((), none), fun
    | .inl x, none => (·, none) <$> up (Gate.early x)
    | .inl x, some m => (fun r => (r.1, some r.2)) <$> up (mid x m)
    | .inr v, m => pure ((), some (m.getD (begun v))),
    fun b m => pure (m.elim false fun m => b && !m.1.bad)⟩
theorem run_middle (B : Hop.Caller (Named Falls.Gate.Call.Reply Values)) : middle.run B = fun _ => walk (B ()) := funext fun _ => by
  have late (p : Prog _ (Named Falls.Gate.Call.Reply Values) Bool) : ∀ m, (p.serve middle.host (some m) >>= fun r => middle.last r.1 r.2) =
      up ((fun r => r.1 && !r.2.1.bad) <$> (erase p).serve mid m) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw d k ih => exact fun m => congrArg _ (funext fun b => ih b m)
    | ask y k ih =>
      intro m
      rcases y with x | v
      swap; · exact ih () m
      refine (LawfulMonad.bind_assoc ..).trans ((bind_map_left ..).trans ((bind_congr fun r : x.Reply × Falls.Gate.Mid => ih r.1 r.2).trans ?_))
      exact (Common.via_bind ..).symm.trans (congrArg up (_root_.map_bind ..).symm)
  have soon (p : Prog _ (Named Falls.Gate.Call.Reply Values) Bool) :
      (p.serve middle.host none >>= fun r => middle.last r.1 r.2) = up (walk p) := by
    induction p with
    | ret a => rfl
    | draw d k ih => exact congrArg _ (funext ih)
    | ask y k ih =>
      rcases y with x | v
      swap; · exact late _ _
      exact (LawfulMonad.bind_assoc ..).trans ((bind_map_left ..).trans ((bind_congr fun r : x.Reply => ih r).trans (Common.via_bind ..).symm))
  exact (congrArg (aside middle.ν) (soon (B ()))).trans (aside_up ..)
theorem middle_profile : middle.Profile (onBelow Falls.Gate.Call.isAsk) asks id := by
  rintro (x | v) s hx
  swap; · cases hx
  cases x <;> try cases hx
  cases s <;> exact ⟨call (Sum.inl (Keyed.Call.ask ..)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem middle_own {B : Hop.Caller (Named Falls.Gate.Call.Reply Values)} {k : ℕ} (h : Law.Calls (onBelow Falls.Gate.Call.isSend) (B ()) k) :
    middle.Own (onBelow Falls.Gate.Call.isAsk) (onBelow asks) B (56 * k) := by
  have step (y s) (n : ¬ onBelow Falls.Gate.Call.isAsk y) :
      Law.Calls (onBelow asks) (middle.host y s) (56 * (onBelow Falls.Gate.Call.isSend y).toNat) := by
    rcases y with x | v
    swap; · trivial
    cases s with
    | none => cases x <;> first | exact absurd rfl n | trivial
    | some m =>
      have c := calls_up (calls_mid x m)
      rw [show x.isAsk = false from Bool.eq_false_iff.2 n, Bool.toNat_false, zero_add] at c
      exact Law.calls_map.2 c
  have mine (p : Prog _ (Named Falls.Gate.Call.Reply Values) Bool) : ∀ s k, Law.Calls (onBelow Falls.Gate.Call.isSend) p k →
      middle.Mine (onBelow Falls.Gate.Call.isAsk) (onBelow asks) p s (56 * k) := by
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw d f ih => exact fun s k u b hb => ih b s k (u b hb)
    | ask x f ih =>
      intro s k u
      by_cases hx : onBelow Falls.Gate.Call.isAsk x = true
      · exact (if_pos hx).mpr fun r => ih r s k (Law.calls_mono (u.2 r) (Nat.sub_le ..))
      · have u1 := u.1
        exact (if_neg hx).mpr (Law.spends_of_calls (step x s hx) (by omega) fun r m l => Pass.mine_mono (ih r.1 r.2 _ (u.2 _)) (by omega))
  exact fun _ => mine _ _ _ h
/-- A key is hidden until its last value is shown, for a caller with gains v that sends k messages. -/
theorem near (B : Hop.Caller (Named Falls.Gate.Call.Reply Values)) (v : Gains) (k : ℕ) (a : v.Bounds (onBelow Falls.Gate.Call.isAsk) B)
    (b : Law.Calls (onBelow Falls.Gate.Call.isSend) (B ()) k) :
    Common.Near (Game.chance Gate.real B) (Game.chance Gate.late B) (v.hideX 1 (56 * k) eSeed) (v.hideE 1 (56 * k) eSeed) := by
  have g := (Pass.passes _ _ _ _ _ _ _ _ middle _ _ _ middle_profile).1 ⟨none⟩ B v _ (middle_own b) a
  rw [run_middle] at g
  have h := keysApart Key Falls.Gate.Handle Falls.Gate.Rest (fun _ => Opener) may (fun _ => unif Opener) (fun _ => walk (B ()))
    (v.under id (56 * k)) (fun _ _ _ u v => u.trans v.symm) (by convert g using 2 with x; cases x <;> rfl)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  simp only [Gains.under, id, zero_add, one_mul, c] at h
  exact (Real.sqrt_le_sqrt (Gate.early_le B)).trans (h.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (Gate.late_le B) _)) _))
end

/-! ## The rules under a routing of the calls -/
open Graupel.Falls.Wide Graupel.Falls.Wide.Entry After.Entry
open Graupel.Falls.Wide.Steady (Cache Extra shownBy serve_message message_follows j_step st_ask weigh_oracle weigh_cell)
variable {E : Evaluator}
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (P : Setting E)
theorem oracle_via (t : Wide.Steady.Reads R) (m : Memory E) (z) : (t.oracle P m z).via r = (t.via r).oracle P m z := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  any_goals first | rfl | exact Common.via_map ..
  simp only [Wide.Steady.Reads.oracle, via_ite]
  refine congrArg₂ _ ?_ rfl
  rcases x with _ | _ | ⟨i, t, u, x⟩
  · rfl
  · rfl
  · cases u <;> first | rfl | exact via_elim ..
theorem gather_via (c : Wide.Code R E σ) (m : Memory E) : ∀ l s, (Wide.Steady.gather c m l s).via r = Wide.Steady.gather (c.via r) m l s
  | [], _ => rfl
  | e :: l, s => by
    simp only [Wide.Steady.gather, Common.via_bind, via_ite, Common.via_map, Common.via_pure, gather_via c m l]
    rfl
theorem serve_via (c : Wide.Code R E σ) (q : Extra R E σ) (x : Wide.Call E) (s) :
    (Wide.Steady.serve P c q x s).via r = Wide.Steady.serve P (c.via r) (q.via r) x s := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact (Common.via_map ..).trans (congrArg _ (oracle_via ..))
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  simp only [Wide.Steady.message, Common.via_bind, via_ite, Common.via_map, Common.via_pure, gather_via, Code.serve_via]
  rfl
theorem before_message (c : Wide.Code R E σ) (q : Extra R E σ) {x : Wide.Call E} (h : ¬ x.isOra) (s) :
    Steady.before P c q x s = beforeChange P c x s := by cases x <;> first | rfl | exact absurd rfl h
end
/-- The routines of the three layers. -/
def extraL : Extra RL E Unit := .only fun _ _ v =>
  { up := Wide.gatedTools.up, commit st o := Wide.gatedTools.seal (st, o), coin := Wide.gatedTools.toss
    gate d i κ a := call (Sum.inl (Falls.Gate.Call.ask d i κ a)), other := Wide.gatedTools.other
    shown := shownBy (fun z => Wide.table (.pad z)) v }
def extraL' : Extra RL' E Unit := .only fun _ _ v =>
  { up z := Wide.table (.top z), commit st o := Wide.table (.seal (st, o)), coin p := Wide.table (.coin p)
    gate d i κ a := call (Sum.inl (Sum.inl (Falls.Gate.Call.ask d i κ a))), other k x := Wide.table (.prf k x)
    shown := shownBy (fun z => Wide.table (.pad z)) v }
def extraR : Extra RR E Falls.Gate.State := .only fun _ s v =>
  { up z := box (.ora (.inl z)), commit st o := box (.ora (.inr (st, o))), coin p := Wide.table (.coin p)
    gate d i κ a := s.ask (fun z => Wide.table (.gate z)) d i κ a, other k x := Wide.table (.prf k x)
    shown := shownBy (fun z => Wide.table (.pad z)) v }
theorem extra_eq : (extraL' : Extra RL' E Unit) = extraL.via Tamper.widen := by
  unfold extraL' extraL Extra.via Extra.only Wide.Steady.Reads.via
  congr 1
  funext m s v
  congr 1
  funext k x
  rcases x with _ | _ | _ <;> rfl
variable (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool)

/-! ## The counts -/
theorem gated_profile {o : Falls.Gate.Call ⊕ Gate.Values → Bool} (h : ∀ d i κ a, o (.inl (.ask d i κ a))) :
    (gated S F n N rel).Profile (isOra S) o (max · 1) := by
  have all (r : (y : (Falls.Gate.Call ⊕ Gate.Values) ⊕ Table') → Prog _ RL' (RL' y)) (k) (below : ∀ x, r (.inl x) = call (Sum.inl x))
      (cell : ∀ z, Weigh o k (r (.inr z)) (max k 1)) (P : Setting E) (m v z) :
      Weigh o k ((((extraL' (E := E)).via r).reads m () v).oracle P m z) (max k 1) := by
    have one {z} : Weigh o k ((Wide.table (R := Named Falls.Gate.Call.Reply Gate.Values) z).via r) (max k 1) := by
      rw [Wide.table, Common.via_call]; exact cell z
    refine weigh_oracle P m (fun _ => one) (fun _ _ => one) (fun _ => one) (fun _ _ _ _ => ?_) (fun _ _ => one) (fun _ x => ?_) z
    · show Weigh o k ((call (Sum.inl (Sum.inl (Falls.Gate.Call.ask ..)))).via r) _
      rw [Common.via_call, below]; exact Wide.Steady.weigh_below (h ..) (le_max_left ..)
    · rcases x with _ | _ | _
      · show Weigh o k (Prog.via r (_ <$> _)) _
        rw [Common.via_map]; exact Wide.Steady.weigh_map _ one
      · trivial
      · exact one
  rintro ((x | _) | _) s hx <;> try cases hx
  cases x <;> try cases hx
  rename_i z
  rcases s with ⟨b, κ, m, s⟩ | ⟨b, g, κ, m, s, v⟩
  · refine ⟨_, (congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..), fun k => ?_⟩
    exact weigh_oracle _ m (fun _ => weigh_cell (le_max_right ..)) (fun _ _ => weigh_cell (le_max_right ..))
      (fun _ => weigh_cell (le_max_right ..)) (fun _ _ _ _ => Wide.Steady.weigh_below (h ..) (le_max_left ..)) (fun _ _ => weigh_cell (le_max_right ..))
      (fun _ x => by
        rcases x with _ | _ | _
        exacts [Wide.Steady.weigh_map _ (weigh_cell (le_max_right ..)), trivial, weigh_cell (le_max_right ..)]) z
  · refine ⟨_, (congrArg _ ((congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..))).trans (Functor.map_map ..), fun k => ?_⟩
    exact all (ahead (written g.2)) k (fun _ => rfl) (fun _ => Wide.Steady.weigh_elim (weigh_cell (le_max_right ..)) fun _ => trivial) _ m v z
theorem gated_own (c : Falls.Gate.Call ⊕ Gate.Values → Bool) (b : ℕ) (given : ∀ v, c (.inr v) = false)
    (edge : ∀ e, c (.inl (.edge e)) = false) (free : ∀ d i a o, c (.inl (.free d i a o)) = false)
    (send : ∀ d i P I r, (c (.inl (.send d i P I r))).toNat ≤ b) {B : Asker S E} {m : ℕ} (h : Sends (isOra S) B m) :
    (gated S F n N rel).Own (isOra S) (onBelow c) B (b * m) := by
  let w' (y : Falls.Gate.Call ⊕ Gate.Values) : ℕ := (c y).toNat
  let w (x : Falls.Gate.Call) : ℕ := w' (.inl x)
  have wide {α : Type} {p : Prog _ RL α} {k} (u : Whole.Costs (sided w 0) p k) : Whole.Costs (sided w' 0) (p.via Tamper.widen) k :=
    costs_via (fun | .inl _ => costs_call _ le_rfl | .inr _ => costs_call _ le_rfl) u
  have read (W) {α : Type} {p : Prog _ RL' α} {k} (u : Whole.Costs (sided w' 0) p k) : Whole.Costs (sided w' 0) (p.via (ahead W)) k :=
    costs_via (fun | .inl _ => costs_call _ le_rfl | .inr _ => costs_elim (costs_call _ le_rfl) fun _ => trivial) u
  have f (P : Setting E) (κ) := follows (w := w) P κ (o := 1) (b := b) (Wide.plain P κ tools).gate
    (fun _ _ _ _ _ => costs_map (costs_map (costs_call _ (Bool.toNat_le _)))) (fun e => by simp [w, w', edge])
    (fun _ _ _ _ => by simp [w, w', free]) send
  have late (P : Setting E) (κ x m v) (hx : ¬ Wide.Call.isOra x) :
      Whole.Costs (sided w' 0) (Wide.Steady.serve P (Wide.plain P κ tools') extraL' x (m, (), v)) b := by
    rw [plain_eq, extra_eq, ← serve_via, serve_message _ _ _ hx]
    refine wide (Spent.costs (message_follows (P := P) (q := extraL) (q' := extraL) (f P κ)
      (fun _ e => moves_of (costs_map (costs_call _ (by simp [w, w', edge])))) (a := 0) (b := 0) x
      (fun _ => goes_of (by exact trivial)) (fun _ => goes_of (by exact trivial)) m 0 () () v b ?_))
    rw [Rates.of, if_neg hx]; simp
  have up (z) : (countJudge (sided w' 0)).Still (0 + · ≤ ·) 0 (Wide.table (R := Named Falls.Gate.Call.Reply Gate.Values) (.top z))
      (Wide.table (.top z)) := still_count (costs_call _ le_rfl)
  have less : ∀ k k' n : ℕ, k ≤ k' → 0 + k' ≤ n → 0 + k ≤ n := fun _ _ _ => by omega
  have all {ι β : Type} [_root_.Finite ι] {f : ι → Prog _ RL' β} (u : ∀ i, Whole.Costs (sided w' 0) (f i) 0) :
      Whole.Costs (sided w' 0) (After.everywhere f) 0 := costs_map (costs_each (n := 0) fun _ => u _)
  have step (x s) (hx : ¬ isOra S x) : Whole.Costs (sided w' 0) ((gated S F n N rel).host x s) b := by
    rcases x with (x | d) | y
    · rcases s with ⟨_, κ, m, s⟩ | ⟨_, g, κ, m, s, v⟩
      · refine costs_map (costs_map ?_)
        cases x
        case ora => exact absurd rfl hx
        case mark i => exact costs_map (Whole.costs_ite (fun _ => trivial) trivial)
        all_goals trivial
      · refine costs_map (costs_map (costs_map ?_))
        exact (congrArg (Whole.Costs _ · b) (serve_via ..)).mp (read _ (late _ κ x m v hx))
    · rcases s with ⟨_ | _, κ, m, s⟩ | s
      exacts [trivial, costs_map (costs_map (Whole.Costs.mono (n := 0) (costs_add (m := 0) (all fun _ => costs_elim trivial fun _ =>
        costs_map (costs_call _ le_rfl)) fun _ => costs_add (m := 0) (all fun _ => costs_elim trivial fun _ => costs_map (costs_call _ le_rfl))
        fun _ => costs_map (costs_call _ (congrArg Bool.toNat (given _)).le)) zero_le)), trivial]
    · rcases s with ⟨_ | _, κ, m, s⟩ | s
      exacts [fun _ _ => trivial, trivial, trivial]
  refine own_run (gated S F n N rel) (isOra S) (w := fun _ => b) (w' := sided w' 0) (by rintro (_ | _) <;> exact le_rfl)
    (fun k _ n => k ≤ n) (b := 0) (K := b * m) (fun _ _ _ _ => le_trans)
    (fun x k s n hx l => spent_of (step x s hx) (leaves_true _) (by omega) fun _ _ _ _ => by omega) ?_
    (fun i => costs_sends (h i) b fun _ _ => le_rfl) fun _ => spent_of (c := 0) ?_ (leaves_true _) zero_le fun _ _ _ _ => by omega
  · rintro o (_ | ⟨_ | _, s⟩) k -
    exacts [trivial, trivial, (costs_map (Spent.costs (Judge.Still.forges less up _ o _ 0 (0 : ℕ) le_rfl))).mono zero_le]
  · exact costs_map (costs_map (costs_add (m := 0) (Spent.costs (Judge.Still.start less up 0 (0 : ℕ) le_rfl)) fun _ _ _ => trivial))

/-! ## The entry into the games on commitments -/
section
variable {P₁ P : Setting E} {s : Falls.Gate.State}
theorem early_reads (C : Finset Party) : Wide.Steady.Agree j' (fun _ => Early P₁ s) 0 (extraL'.reads (fresh (E := E) C) () 0)
    (extraR.reads (fresh (E := E) C) s 0) (fresh (E := E) C).keys := by
  refine ⟨fun z => early_table (st_up z), fun _ _ => early_table (st_seal _), fun _ => early_table (st_coin _),
    fun d i k a => After.Entry.early (fun u => ?_) (st_ask d i k a), fun _ _ _ => early_table (st_prf _ _), nofun⟩
  refine (lawWith_call ..).trans ?_
  rw [law_box none _ (.inr rfl) _ rfl, lawWith_call, HL, Falls.joint, PMF.map_comp]; rfl
theorem loads {C : Finset Party} (few : #C < P.n) (d : Change) {w} (r : Early P₁ s w) :
    j'.J w (padsAt (picked d C) >>= fun W => valuesAt (picked d C) >>= fun v =>
        (W, ·, fun e => (v e).getD 0) <$> call (Sum.inl (Sum.inr v)))
      (padsAt (picked d C) >>= fun W => valuesAt (picked d C) >>= fun v => (W, ·, fun e => (v e).getD 0) <$> pure { s with value := v })
      fun a b w => a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ Entry.Late P (fresh C (picked d C)) b.2.1 (written a.1) w := by
  have less : ∀ (k k' : ℕ) w, k ≤ k' → Early P₁ s w → Early P₁ s w := fun _ _ _ _ => id
  refine j'.bind (After.still_everywhere (j := j') (T := fun _ => Early P₁ s) less (fun z => ?_) 0 w r) ?_
  · exact .elim (.pure less _) fun _ => .map _ (early_table (st_prf _ _))
  rintro W _ w ⟨rfl, r⟩
  refine j'.bind (After.still_everywhere (j := j') (T := fun _ => Early P₁ s) less (fun z => ?_) 0 w r) ?_
  · exact .elim (.pure less _) fun _ => .map _ (early_table (st_prf _ _))
  rintro v _ ⟨_, T', k, G'⟩ ⟨rfl, ⟨T, s, G⟩, rfl, -, e, l⟩
  dsimp only at e l; subst e
  refine sim_of (.pure ()) (fun _ => ((W, (), fun e => (v e).getD 0), T, (some true, { s with value := v }), G))
    (fun _ => ((W, { s with value := v }, fun e => (v e).getD 0), T', k, G')) ?_ (Eq.symm (PMF.pure_map ..)) fun _ => ?_
  · exact (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans ((PMF.map_comp ..).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..)))))
  have none {P : Setting E} {C K p h} : ¬ Owner P (fresh C K) p h := by
    rintro (⟨_, _, _, a, _⟩ | ⟨_, _, _, _, a, _⟩) <;> cases a
  refine ⟨rfl, rfl, (fun z => (written W z).or (T z), _, G), (fun z => (written W z).or (T' z), k, G'), ⟨rfl, rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ => rfl⟩, (good_fresh P few d).2, rfl, fun z _ => ?_, fun _ _ o => (none o).elim, l.fresh,
    fun p a _ _ => l.unread p a nofun fun _ => none (C := ∅)⟩
  have := l.cells z fun _ _ o => (none (C := ∅) o).elim
  cases z <;> first | exact this | exact congrArg (Option.or _) this
end
attribute [local irreducible] Tamper.Change.passes in
theorem entry (h : 1 ≤ n) (B : Asker S E) :
    Game.chance Gate.late ((gated S F n N rel).run B) ≤ (Commit.real _).chance ((committed S F n N rel).run B) := by
  let fin (b : Bool) (s : Option Bool × Falls.Gate.State) : Bool := b && s.1 == some true
  have e0 : Game.chance Gate.late ((gated S F n N rel).run B) = (Game.on (fun _ : Falls.Gate.Cell => unif Opener) (pure ((), none, .start)) giving
      fun b s => pure (fin b s)).chance ((gated S F n N rel).run B) := by
    refine Tamper.late_on.trans ?_
    unfold Tamper.lateOn
    congr 2
    funext b ⟨o, s⟩
    rcases o with _ | _ | _ <;> cases b <;> simp [Tamper.lastL, fin]
  have e1 := chance_joint (fun _ : Falls.Gate.Cell => unif Opener) (gated S F n N rel) giving (none, .start) fin B
  have e2 := chance_joint (laws Wide.Entry.S.νO fun _ => unif (Commit.Value Wide.Entry.S)) (committed S F n N rel) (Commit.realHost Wide.Entry.S)
    (fun _ => .new) (fun b _ => b) B
  rw [e0, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let P₁ : Setting E := ⟨F, n, N, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩
  let Both (a : (gated S F n N rel).σ) (b : (committed S F n N rel).σ) (w : WL' × WR) : Prop :=
    (∃ c κ C s, #C < n ∧ a = .inl (c, κ, fresh C, ()) ∧ b = .inl (c, κ, fresh C, s) ∧ Early P₁ s w) ∨
    ∃ c h W κ m s v, a = .inr (c, (h, W), κ, m, (), v) ∧ b = .inr (c, (h, W), κ, m, s, v) ∧
      Entry.Late ⟨named F h, n, N, .above κ.1.table⟩ m s (written W) w
  have first : j'.J (marked none (fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((gated S F n N rel).first ())
      ((committed S F n N rel).first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    have s := Judge.Still.start (j := j') (T := fun _ => Early P₁ .start) (fun _ _ _ _ r => r) (fun z => early_table (st_up z)) 0
      (marked none (fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ⟨_, rfl, link_start h⟩
    refine j'.map (j'.map (j'.bind s (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, ()) ∧ b.2 = (κ, fresh ∅, .start) ∧ Early P₁ .start w) ?_)
      (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, ()) ∧ b.2 = (κ, fresh ∅, .start) ∧ Early P₁ .start w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j'.draw _ fun a _ => j'.ret ⟨_, rfl, rfl, r⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨rfl, .inl ⟨_, κ, ∅, _, h, rfl, rfl, r⟩⟩
  have host (x a b w) (r : Both a b w) :
      j'.J w ((gated S F n N rel).host x a) ((committed S F n N rel).host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨c, κ, C, s, few, rfl, rfl, u⟩ | ⟨c, g, W, κ, m, s, v₀, rfl, rfl, u, v, a, b, l⟩ := id r
    · rcases x with (x | d) | y
      · let P : Setting E := ⟨F, n, N, .above κ.1.table⟩
        have t : j'.J w (Steady.before P (Wide.plain P κ tools') extraL' x (fresh C, ())) (Steady.before P (sealing P κ) extraR x (fresh C, s))
            fun a a' w => a.1 = a'.1 ∧ ∃ C', #C' < P.n ∧ a.2.1 = fresh C' ∧ a'.2.1 = fresh C' ∧ Early P₁ a'.2.2 w := by
          by_cases hx : x.isOra
          · cases x <;> try cases hx
            exact j'.map ((early_reads C).oracle P _ (fun _ _ _ _ r => r) _ 0 w u) fun _ _ _ e => ⟨e.1, C, few, rfl, rfl, e.2⟩
          · rw [before_message _ _ _ hx, before_message _ _ _ hx]
            exact (After.Entry.before (P₁ := P₁) _ κ).serve P (k := 0) rfl x few u
        refine j'.map (j'.map t (post := fun a b w => a.1 = b.1 ∧
          ∃ C s, #C < n ∧ a.2 = (κ, fresh C, ()) ∧ b.2 = (κ, fresh C, s) ∧ Early P₁ s w) ?_) ?_
        · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨e, C, few, rfl, rfl, u⟩; exact ⟨e, C, _, few, rfl, rfl, u⟩
        · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, C, s, few, rfl, rfl, u⟩; exact ⟨e, .inl ⟨c, κ, C, s, few, rfl, rfl, u⟩⟩
      · cases c
        · exact j'.ret ⟨rfl, r⟩
        let g := handle F n N d (d.table (.above κ.1.table)); let κ' : Dealt := (d.low κ.1, κ.2 + d.shares)
        refine j'.map (j'.map (loads (P := ⟨named F g, n, N, .above κ'.1.table⟩) few d u) (post := fun a b w => ∃ W s v,
          a = (d.passes κ.1, (g, W), κ', fresh C (picked d C), (), v) ∧ b = (d.passes κ.1, (g, W), κ', fresh C (picked d C), s, v) ∧
            Entry.Late ⟨named F g, n, N, .above κ'.1.table⟩ (fresh C (picked d C)) s (written W) w) ?_) ?_
        · rintro ⟨W, _, v⟩ ⟨_, s, _⟩ w ⟨rfl, rfl, u⟩; exact ⟨W, s, v, rfl, rfl, u⟩
        · rintro _ _ w ⟨W, s, v, rfl, rfl, u⟩; exact ⟨rfl, .inr ⟨_, g, W, κ', _, s, v, rfl, rfl, u⟩⟩
      · cases c
        exacts [j'.draw _ fun y _ => j'.ret ⟨rfl, .inl ⟨true, _, C, s, few, rfl, rfl, u⟩⟩, j'.ret ⟨rfl, r⟩]
    · rcases x with (x | d) | y
      swap; · exact j'.ret ⟨rfl, r⟩
      swap; · exact j'.ret ⟨rfl, r⟩
      let P : Setting E := ⟨named F g, n, N, .above κ.1.table⟩
      have t := After.Entry.late a b (j_step κ x v₀ l (q := extraL) (q' := extraR) rfl rfl)
      rw [serve_via, serve_via, serve_via, ← plain_eq, ← extra_eq] at t
      refine j'.map (j'.map (j'.map t
        (post := fun a b w => a.1 = b.1 ∧ ∃ m s v, a.2 = (κ, m, (), v) ∧ b.2 = (κ, m, s, v) ∧ Entry.Late P m s (written W) w) ?_)
        (post := fun a b w => a.1 = b.1 ∧ ∃ m s v, a.2 = ((g, W), κ, m, (), v) ∧ b.2 = ((g, W), κ, m, s, v) ∧
          Entry.Late P m s (written W) w) ?_) ?_
      · rintro ⟨_, m, _, c⟩ ⟨_, _, s, _⟩ w ⟨u, v, a, b, e, rfl, rfl, l⟩; exact ⟨e, m, s, c, rfl, rfl, u, v, a, b, l⟩
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, v, rfl, rfl, l⟩; exact ⟨e, m, s, v, rfl, rfl, l⟩
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, v, rfl, rfl, l⟩; exact ⟨e, .inr ⟨c, g, W, κ, m, s, v, rfl, rfl, l⟩⟩
  have last (o a b w) (r : Both a b w) : j'.J w ((gated S F n N rel).last o a) ((committed S F n N rel).last o b) fun b b' _ => b = b' := by
    obtain ⟨c, κ, C, s, few, rfl, rfl, u⟩ | ⟨_ | _, g, W, κ, m, s, v, rfl, rfl, l⟩ := r
    exacts [j'.ret rfl, j'.ret rfl, j'.map (Judge.Still.forges (fun _ _ _ _ => id) (late_up W) _ o _ 0 w l) fun _ _ _ r => r.1 ▸ rfl]
  refine j'.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j'.bind (Judge.serve host (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · exact indB_le fun c => (show a.1 = b.1 from e) ▸ (Bool.and_eq_true_iff.1 c).1
end GateHop
open GateHop in
theorem gates_le : Gates := fun S _ F n N rel B h _ _ v m _ gains sends => by
  have g := (Pass.passes _ _ _ _ _ _ _ _ (gated S F n N rel) _ _ _
    (gated_profile S F n N rel (o := onBelow Falls.Gate.Call.isAsk) fun _ _ _ _ => rfl)).1
    ⟨.inl (false, ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0), .start, ())⟩ B v _
    (gated_own S F n N rel _ 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl) sends) gains
  have own := gated_own S F n N rel (fun x => !!onBelow Falls.Gate.Call.isSend x) 1 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_rfl) sends
  have c := Pass.sends_layer (gated_profile S F n N rel (o := fun x => !onBelow Falls.Gate.Call.isSend x) fun _ _ _ _ => rfl) own ()
  simp only [Bool.not_not, one_mul] at c
  have near := GateHop.near _ _ m g c
  simp only [Gains.under, max_self, zero_mul, mul_zero, add_zero] at near
  exact near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (GateHop.entry S F n N rel h B) _)) _)
end Graupel.Adaptive.After.Steady
