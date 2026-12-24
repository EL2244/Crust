import Graupel.Adaptive.Quantum.Proof.StrongAfter.KeysTools
/-! # After influenced keys: the gate's keys are drawn late, for any verdict -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Common (Sends onBelow)
open Graupel.Adaptive.Strong (Verdict)
open Graupel.Proof.Whole (sided costs_map costs_add costs_call costs_via costs_each costs_elim)
variable {α : Type} {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
namespace Upper
open Graupel.Falls.Wide Graupel.Falls.Wide.Entry After.Entry
open Graupel.Falls.Wide.Steady (serve_message message_follows j_step)
open Graupel.Falls.Wide.Steady.Ended (still_plain)
open Graupel.Adaptive.After.Steady.GateHop (before_message extraL extraL' extraR extra_eq early_reads loads)
theorem gated_own (c : Falls.Gate.Call ⊕ Gate.Values → Bool) (b : ℕ) (given : ∀ v, c (.inr v) = false)
    (edge : ∀ e, c (.inl (.edge e)) = false) (free : ∀ d i a o, c (.inl (.free d i a o)) = false)
    (send : ∀ d i P I r, (c (.inl (.send d i P I r))).toNat ≤ b) 
    (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) {B : Asking S E α} {m : ℕ} (h : Sends (isOra S) B m) :
    (gated S F n N fin).Own (isOra S) (onBelow c) B (b * m) := by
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
    rw [plain_eq, extra_eq, ← Steady.GateHop.serve_via, serve_message _ _ _ hx]
    refine wide (Spent.costs (message_follows (P := P) (q := extraL) (q' := extraL) (f P κ)
      (fun _ e => moves_of (costs_map (costs_call _ (by simp [w, w', edge])))) (a := 0) (b := 0) x
      (fun _ => goes_of (by exact trivial)) (fun _ => goes_of (by exact trivial)) m 0 () () v b ?_))
    rw [Rates.of, if_neg hx]; simp
  have up (z) : (countJudge (sided w' 0)).Still (0 + · ≤ ·) 0 (Wide.table (R := Named Falls.Gate.Call.Reply Gate.Values) (.top z))
      (Wide.table (.top z)) := still_count (costs_call _ le_rfl)
  have less : ∀ k k' n : ℕ, k ≤ k' → 0 + k' ≤ n → 0 + k ≤ n := fun _ _ _ => by omega
  have all {ι β : Type} [_root_.Finite ι] {f : ι → Prog _ RL' β} (u : ∀ i, Whole.Costs (sided w' 0) (f i) 0) :
      Whole.Costs (sided w' 0) (After.everywhere f) 0 := costs_map (costs_each (n := 0) fun _ => u _)
  have step (x s) (hx : ¬ isOra S x) : Whole.Costs (sided w' 0) ((gated S F n N fin).host x s) b := by
    rcases x with (x | d) | y
    · rcases s with ⟨_, κ, m, s⟩ | ⟨_, g, κ, m, s, v⟩
      · refine costs_map (costs_map ?_)
        cases x
        case ora => exact absurd rfl hx
        case mark i => exact costs_map (Whole.costs_ite (fun _ => trivial) trivial)
        all_goals trivial
      · refine costs_map (costs_map (costs_map ?_))
        exact (congrArg (Whole.Costs _ · b) (Steady.GateHop.serve_via ..)).mp (read _ (late _ κ x m v hx))
    · rcases s with ⟨_ | _, κ, m, s⟩ | s
      exacts [trivial, costs_map (costs_map (Whole.Costs.mono (n := 0) (costs_add (m := 0) (all fun _ => costs_elim trivial fun _ =>
        costs_map (costs_call _ le_rfl)) fun _ => costs_add (m := 0) (all fun _ => costs_elim trivial fun _ => costs_map (costs_call _ le_rfl))
        fun _ => costs_map (costs_call _ (congrArg Bool.toNat (given _)).le)) zero_le)), trivial]
    · rcases s with ⟨_ | _, κ, m, s⟩ | s
      exacts [fun _ _ => trivial, trivial, trivial]
  refine own_run (gated S F n N fin) (isOra S) (w := fun _ => b) (w' := sided w' 0) (by rintro (_ | _) <;> exact le_rfl)
    (fun k _ n => k ≤ n) (b := 0) (K := b * m) (fun _ _ _ _ => le_trans)
    (fun x k s n hx l => spent_of (step x s hx) (leaves_true _) (by omega) fun _ _ _ _ => by omega) ?_
    (fun i => costs_sends (h i) b fun _ _ => le_rfl) fun _ => spent_of (c := 0) ?_ (leaves_true _) zero_le fun _ _ _ _ => by omega
  · rintro o (_ | ⟨_ | _, s⟩) k -
    exacts [trivial, trivial, (costs_map (Spent.costs (still_plain less up (plain _ _ _ o) 0 (0 : ℕ) le_rfl))).mono zero_le]
  · exact costs_map (costs_map (costs_add (m := 0) (Spent.costs (Judge.Still.start less up 0 (0 : ℕ) le_rfl)) fun _ _ _ => trivial))

attribute [local irreducible] Tamper.Change.passes in
theorem gate_entry (h : 1 ≤ n) (B : Asking S E α) :
    Game.chance Gate.late ((gated S F n N fin).run B) ≤ (Commit.real _).chance ((committed S F n N fin).run B) := by
  let verdict (b : Bool) (s : Option Bool × Falls.Gate.State) : Bool := b && s.1 == some true
  have e0 : Game.chance Gate.late ((gated S F n N fin).run B) = (Game.on (fun _ : Falls.Gate.Cell => unif Opener) (pure ((), none, .start)) giving
      fun b s => pure (verdict b s)).chance ((gated S F n N fin).run B) := by
    refine Tamper.late_on.trans ?_
    unfold Tamper.lateOn
    congr 2
    funext b ⟨o, s⟩
    rcases o with _ | _ | _ <;> cases b <;> simp [Tamper.lastL, verdict]
  have e1 := chance_joint (fun _ : Falls.Gate.Cell => unif Opener) (gated S F n N fin) giving (none, .start) verdict B
  have e2 := chance_joint (laws Wide.Entry.S.νO fun _ => unif (Commit.Value Wide.Entry.S)) (committed S F n N fin) (Commit.realHost Wide.Entry.S)
    (fun _ => .new) (fun b _ => b) B
  rw [e0, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let P₁ : Setting E := ⟨F, n, N, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩
  let Both (a : (gated S F n N fin).σ) (b : (committed S F n N fin).σ) (w : WL' × WR) : Prop :=
    (∃ c κ C s, #C < n ∧ a = .inl (c, κ, fresh C, ()) ∧ b = .inl (c, κ, fresh C, s) ∧ Early P₁ s w) ∨
    ∃ c h W κ m s v, a = .inr (c, (h, W), κ, m, (), v) ∧ b = .inr (c, (h, W), κ, m, s, v) ∧
      Entry.Late ⟨named F h, n, N, .above κ.1.table⟩ m s (written W) w
  have first : j'.J (marked none (fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((gated S F n N fin).first ())
      ((committed S F n N fin).first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    have s := Judge.Still.start (j := j') (T := fun _ => Early P₁ .start) (fun _ _ _ _ r => r) (fun z => early_table (st_up z)) 0
      (marked none (fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ⟨_, rfl, link_start h⟩
    refine j'.map (j'.map (j'.bind s (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, ()) ∧ b.2 = (κ, fresh ∅, .start) ∧ Early P₁ .start w) ?_)
      (post := fun a b w => ∃ κ, a = (b.1, κ, fresh ∅, ()) ∧ b.2 = (κ, fresh ∅, .start) ∧ Early P₁ .start w) ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j'.draw _ fun a _ => j'.ret ⟨_, rfl, rfl, r⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨κ, rfl, rfl, r⟩
    · rintro _ ⟨_, _⟩ w ⟨κ, rfl, rfl, r⟩; exact ⟨rfl, .inl ⟨_, κ, ∅, _, h, rfl, rfl, r⟩⟩
  have host (x a b w) (r : Both a b w) :
      j'.J w ((gated S F n N fin).host x a) ((committed S F n N fin).host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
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
      rw [Steady.GateHop.serve_via, Steady.GateHop.serve_via, Steady.GateHop.serve_via, ← plain_eq, ← extra_eq] at t
      refine j'.map (j'.map (j'.map t
        (post := fun a b w => a.1 = b.1 ∧ ∃ m s v, a.2 = (κ, m, (), v) ∧ b.2 = (κ, m, s, v) ∧ Entry.Late P m s (written W) w) ?_)
        (post := fun a b w => a.1 = b.1 ∧ ∃ m s v, a.2 = ((g, W), κ, m, (), v) ∧ b.2 = ((g, W), κ, m, s, v) ∧
          Entry.Late P m s (written W) w) ?_) ?_
      · rintro ⟨_, m, _, c⟩ ⟨_, _, s, _⟩ w ⟨u, v, a, b, e, rfl, rfl, l⟩; exact ⟨e, m, s, c, rfl, rfl, u, v, a, b, l⟩
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, v, rfl, rfl, l⟩; exact ⟨e, m, s, v, rfl, rfl, l⟩
      · rintro ⟨_, _⟩ ⟨_, _⟩ w ⟨e, m, s, v, rfl, rfl, l⟩; exact ⟨e, .inr ⟨c, g, W, κ, m, s, v, rfl, rfl, l⟩⟩
  have last (o a b w) (r : Both a b w) : j'.J w ((gated S F n N fin).last o a) ((committed S F n N fin).last o b) fun b b' _ => b = b' := by
    obtain ⟨c, κ, C, s, few, rfl, rfl, u⟩ | ⟨_ | _, g, W, κ, m, s, v, rfl, rfl, l⟩ := r
    exacts [j'.ret rfl, j'.ret rfl, j'.map (Judge.Still.via (fun _ _ _ _ => id) (late_up W)
      (fin ⟨named F g, n, N, .above κ.1.table⟩ κ m o) 0 w l) fun _ _ _ r => r.1 ▸ rfl]
  refine j'.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j'.bind (Judge.serve host (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · exact indB_le fun c => (show a.1 = b.1 from e) ▸ (Bool.and_eq_true_iff.1 c).1
end Upper
theorem gates : Gates := fun S _ F n N _ fin B h _ _ plain v m _ gains sends => by
  have g := (Pass.passes _ _ _ _ _ _ _ _ (gated S F n N fin) _ _ _
    (Steady.GateHop.gated_profile S F n N true (o := onBelow Falls.Gate.Call.isAsk) fun _ _ _ _ => rfl)).1
    ⟨.inl (false, ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0), .start, ())⟩ B v _
    (Upper.gated_own S F n N fin _ 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl) plain sends) gains
  have own := Upper.gated_own S F n N fin (fun x => !!onBelow Falls.Gate.Call.isSend x) 1 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_rfl) plain sends
  have c := Pass.sends_layer (L := gated S F n N fin)
    (Steady.GateHop.gated_profile S F n N true (o := fun x => !onBelow Falls.Gate.Call.isSend x) fun _ _ _ _ => rfl) own ()
  simp only [Bool.not_not, one_mul] at c
  have near := Steady.GateHop.near _ _ m g c
  simp only [Gains.under, max_self, zero_mul, mul_zero, add_zero] at near
  exact near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (Upper.gate_entry S F n N fin h B) _)) _)
end Graupel.Adaptive.After.Strong
