import Graupel.Adaptive.Keygen.Witness.RoundsEngine
import Graupel.Adaptive.Keygen.Witness.WireAll
import Graupel.Keygen.Whole.Proof.Costs
/-! # All rounds on real messages: the later rounds -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds.Control
open Classical Finset Function Common Common.Threshold Common.Hop MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map sure_serve_bind chance_pos chance_one)
open Moulin.Engine (Crs Echo Coins)
open Graupel.Keygen.Whole (Names View honest)
open Graupel.Keygen.Whole.Counting (serve_one)
open Graupel.Keygen.Links.Relay (Walk)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve)
open Wire.Control (At Fits Own Mine order turn asks seeing down mem_down)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first signing_corrupt)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {n : ℕ} {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z}
  {s : Crs (Base N)} {α : Type}

/-! ## The later rounds pass through -/
def lateOn : (x : Wire.Call J.late T N F ⊕ Names) → Player T J F (Tamper.Named (Wire.Call.Ans J.late T N F) Names x)
  | .inl x => move T J F (.late x) | .inr _ => pure ()
/-- The calls that the game changes, if the parties outside D went on with the name a and the replies d. -/
def odd (D : Finset Party) (a : Nonces N) (d : Net.Digest N) : Wire.Call J.late T N F ⊕ Names → Bool
  | .inr _ | .inl (.seat ..) => true | .inl (.order i (.begin a' d' k _)) => ¬ (i ∉ D ∧ a' = a ∧ d' = d ∧ k = default) | _ => false
def Went (D : Finset Party) (a : Nonces N) (d : Net.Digest N) (u : Front J) : Prop := ∀ i ∉ D,
  if i.val < N then ∃ l, u.went i = some (l, d) ∧ l.nonces = some a ∧ l.names = default else u.went i = none
theorem sure_late {D a d} {u : Front J} (went : Went D a d u) {z} {p : Wire.Control.Player J.late T N F α} (even : Law.Calls (odd D a d) p 0)
    {v C P} (h : Sure (fun x => g (.inl x)) (p.serve (Wire.answer J.late T N (fun _ => True) F) v) P) :
    Sure g ((p.via lateOn).serve (top T F n s) ((u, C), v, z)) fun r => P (r.1, r.2.2.1) ∧ r.2.2.2 = z := by
  induction p generalizing v C with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (even b m) (h b m)
  | ask x k ih =>
    have go (x : Wire.Call J.late T N F) (ne : ∀ j y, x ≠ .seat j y) {P} (h : Sure (fun x => g (.inl x))
        (Wire.answer J.late T N (fun _ => True) F (.inl x) v) P) : Sure g (((·, u) <$> (own T J F s).later x).serve (base T F) (v, z))
          fun r => r.1.2 = u ∧ P (r.1.1, r.2.1) ∧ r.2.2 = z := by
      rw [serve_map]; exact sure_map.2 ((sure_later x ne h).mono fun _ q => ⟨rfl, q⟩)
    rcases x with x | x
    swap; · cases even.1
    have step : Sure g ((moves n (own T J F s) C (.late x) u).serve (base T F) (v, z)) fun r => r.1.2 = u ∧
        Sure (fun x => g (.inl x)) ((k r.1.1).serve (Wire.answer J.late T N (fun _ => True) F) r.2.1) P ∧ r.2.2 = z := by
      replace h := sure_bind.1 h
      rcases x with x | x | x | ⟨i, ⟨a', d', k', keys⟩ | _⟩ | x | x | _
      case seat => cases even.1
      case order.begin =>
        obtain ⟨good, rfl, rfl, rfl⟩ : i ∉ D ∧ a' = a ∧ d' = d ∧ k' = default := by simpa [odd] using even.1
        have := went i good
        simp only [moves]
        split_ifs at this with lt
        · obtain ⟨l, e, e₁, e₂⟩ := this
          rw [e, Option.elim_some, e₁, e₂]
          exact go _ (fun _ _ e => by cases e) h
        · obtain ⟨b, t, w, c, l⟩ := v
          rw [this]
          simp only [Wire.answer] at h
          rw [if_pos fun m => lt (mem_filter.1 m).2.1] at h
          exact ⟨rfl, h, rfl⟩
      all_goals exact go _ (fun _ _ e => by cases e) h
    refine sure_serve_bind.2 ?_
    rw [lateOn, move, serve_call, top, tracked, serve_map]
    refine sure_map.2 (sure_map.2 (step.mono ?_))
    rintro ⟨⟨y, _⟩, v', _⟩ ⟨rfl, q, rfl⟩
    exact ih y (Law.calls_mono (even.2 y) (Nat.zero_sub _).le) q
section
variable {D : Finset Party} {a : Nonces N} {d : Net.Digest N}
theorem any_zero {Q : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := (Prog.Calls.none p 0).law
theorem even_each {k} {f : Fin k → Wire.Control.Player J.late T N F α} (h : ∀ i, Law.Calls (odd D a d) (f i) 0) :
    Law.Calls (odd D a d) (each k f) 0 := calls_each (n := 0) h
theorem even_seeing (z) : Law.Calls (odd D a d) (seeing J.late T N F z) 0 := by
  rcases z with (z | z) | z | z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem even_order {b i o} (h : b i = none → odd (T := T) (F := F) D a d (.inl (.order i o)) = false) : Law.Calls (odd D a d) (order J.late T N F b i o) 0 := by
  unfold order
  rcases e : b i with _ | _
  · exact ⟨(congrArg Bool.toNat (h e)).le, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_one (fun x w => ?_) (any_zero _) _)
  rcases x with (x | x) | x
  exacts [Law.calls_map.2 (even_seeing _), Law.calls_map.2 (even_seeing _), Law.calls_map.2 (calls_via (k := 0) (n := 0) (any_zero _)
    fun z => by rcases z with ((z | z) | z) | z | z <;> exact even_seeing _)]
theorem even_falls (when ι b) : Law.Calls (odd D a d) (Wire.Control.falls J.late T N F when ι b) 0 :=
  even_each fun _ => calls_ite trivial ⟨le_rfl, fun _ => trivial⟩
theorem even_fold {β ι : Type} {f : β → ι → Wire.Control.Player J.late T N F β} (h : ∀ y x, Law.Calls (odd D a d) (f y x) 0) :
    ∀ (l : List ι) y, Law.Calls (odd D a d) (l.foldlM f y) 0
  | [], _ => trivial
  | x :: l, y => by rw [List.foldlM_cons]; exact calls_add (n := 0) (m := 0) (h y x) (even_fold h l)
theorem even_asks (p : Keygen.Whole.Code α) : Law.Calls (odd D a d) (asks J.late T N F p) 0 :=
  calls_via (k := 0) (n := 0) (any_zero _) fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem even_turn (when y ι) : Law.Calls (odd D a d) (turn J.late T N F when y ι) 0 :=
  calls_add (n := 0) (m := 0) (even_falls ..) fun _ => Law.calls_map.2 (even_each fun _ => even_order fun _ => rfl)
attribute [local irreducible] turn Wire.Control.falls in
theorem even_all (when msg) {b : Wire.Control.Board J.late} (out : ∀ i, b i = none → i ∉ D) :
    Law.Calls (odd D first d) (closing T F J.late N when msg first d b) 0 := by
  unfold closing
  refine calls_add (n := 0) (m := 0) (even_each fun i => even_order fun e => decide_eq_false (not_not.2 ⟨out i e, rfl, rfl, rfl⟩)) fun _ => ?_
  refine calls_add (n := 0) (m := 0) (even_turn _ _ _) fun _ => calls_add (n := 0) (m := 0) (even_fold (fun _ _ => even_turn _ _ _) _ _) fun _ => ?_
  refine calls_add (n := 0) (m := 0) (even_falls _ _ _) fun _ => calls_add (n := 0) (m := 0) (even_fold (fun _ _ => even_asks _) _ _) fun _ => ?_
  exact Law.calls_map.2 (even_asks _)
end

/-! ## The forger wins in the later rounds -/
section
open Graupel.Keygen.Links.Trim (Near)
variable {Λ : Keygen.Links.Tools} {g : (z : Wire.Cell Λ) → z.Ans} {W : Walk Λ}
/-- The calls of party i, where it names no key of its own. -/
def Bare (i : Party) : (Oracle ⊕ Keygen.Whole.Stream) ⊕ Keygen.Links.Prim Λ → Prop | .inr (.link _ _ k) => k = 0 | x => Own i x
theorem bare_begin (s : Keygen.Links.Seat Λ) (a d k) : Keygen.Links.Trim.Calm (Bare s.me) (s.step T N (fun _ => True) (.begin a d k 0)) := by
  have up {β} {p : Keygen.Links.Steps Λ β} (h : Keygen.Links.Trim.Calm (Own s.me) p) : Keygen.Links.Trim.Calm (Bare s.me) p := by
    induction p with
    | ret a => trivial
    | draw q k ih => exact fun b => ih b (h b)
    | ask x k ih => exact ⟨by rcases x with _ | x; exacts [trivial, by cases x <;> first | exact h.1.elim | exact h.1], fun r => ih r (h.2 r)⟩
  refine Near.ite (fun _ => trivial) fun _ => ⟨rfl, fun _ => up ?_⟩
  exact Near.ite (fun _ => ⟨rfl, fun _ => Wire.Control.calm_map (Wire.Control.own_speak { s with hist := _, draw := _ } 23)⟩)
    fun _ => Wire.Control.calm_map (Wire.Control.own_speak { s with hist := _, draw := _ } 23)
theorem running_bare {Q : Type} {R : Q → Type} {read : (z : Wire.Cell Λ) → Prog Q R z.Ans} {i} (C) {p : Keygen.Links.Steps Λ α}
    (h : Keygen.Links.Trim.Calm (Bare i) p) (w) : Wire.running N read C p w = Wire.running N read ∅ p w := by
  unfold Wire.running
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b) w)
  | ask x k ih =>
    refine (serve_seq _ (call x) k w).trans (Eq.trans ?_ (serve_seq _ (call x) k w).symm)
    simp only [serve_call, ih _ (h.2 _)]
    rcases x with (_ | _) | x
    iterate 2 rfl
    cases x <;> try rfl
    obtain rfl : _ = 0 := h.1
    simp
theorem plays_begin (f : Fits g W) {D A} {b : Wire.Control.Board Λ} {u : Wire.Stage Λ W.T W.N F} (h : At W D A u) {i a d k m a'}
    (kept : Wire.Control.Kept W D i (A i) (b i)) (me : (A i).seat.me = i) (none : a'.kept = none)
    (does : if i.val < W.N then W.Does W.T (W.view 32).table i (.begin a d k 0) (A i) m a' else m = {}) :
    Wire.Control.Plays F g W (order Λ W.T W.N F b i (.begin a d k 0)) u fun r u' => r.1 = m ∧ Wire.Control.Kept W D i a' r.2 ∧ At W D (update A i a') u' := by
  have calm := bare_begin (T := W.T) (N := W.N) (A i).seat a d k
  rw [me] at calm
  have other {j} (e : j ≠ i) : update A i a' j = A j := update_of_ne e ..
  by_cases hi : i.val < W.N
  swap
  · obtain ⟨_, s, w, c, l⟩ := u
    rw [if_neg hi] at does
    rw [order, show b i = .none from (if_neg fun e => hi e.1).mp kept]
    exact sure_bind.2 (Keygen.Whole.Relay.sure_pos (fun m => hi (mem_filter.1 m).2.1)
      ⟨does.symm, (if_neg fun e => hi e.1).mpr rfl, h.congr fun j l => other fun e => hi (e ▸ l)⟩)
  rw [if_pos hi] at does
  by_cases m : i ∈ D
  · obtain ⟨⟨s, ⟨w, x⟩, k⟩, e, ⟨rfl, names, vowed⟩, rfl⟩ := (if_pos ⟨hi, m⟩).mp kept
    rw [order, Option.mem_def.1 e]
    refine Wire.Control.Plays.map (Sure.mono (Wire.Control.sure_running (A := Mine i) (Wire.Control.seen (h.fallen ▸ m)) (fun _ => trivial)
      (G := Bare i) (fun x c => ⟨.inl rfl, fun w => ?_⟩) calm (f.runs (does w names vowed))) ?_)
    · cases x <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩ | exact (show _ = i from c) ▸ Wire.Control.mine_answer _ w
    rintro ⟨⟨y, w', x'⟩, _⟩ ⟨⟨⟨e₁, e₂, -⟩, -, names', vowed', -⟩, out, rfl⟩
    exact ⟨e₁, (if_pos ⟨hi, m⟩).mpr ⟨_, rfl, ⟨e₂, fun _ => names', vowed'⟩, out⟩, h.fallen, h.quiet, h.out,
      fun j l n => other (j := j) (fun e => n (e ▸ m)) ▸ h.honest j l n⟩
  obtain ⟨_, s, ⟨w, x⟩, c, l⟩ := u
  obtain ⟨⟨seat, names, vowed⟩, -⟩ := h.honest i hi m
  obtain rfl : x = fun _ => ∅ := h.out
  have fell : fallen W.T W.N F c = D := h.fallen
  rw [order, show b i = .none from (if_neg fun e => m e.2).mp kept]
  refine sure_bind.2 (Keygen.Whole.Relay.sure_neg (not_not.2 (mem_filter.2 ⟨mem_univ _, hi, fell ▸ m⟩)) (sure_map.2 ?_))
  rw [show s i = (A i).seat from seat, running_bare _ calm]
  refine (Wire.Control.sure_real (G := fun _ => True) (fun _ _ => .inl rfl) (Wire.Control.calm_true _) (f.runs (does w names vowed))).mono ?_
  rintro ⟨⟨y, k, s'⟩, w', x'⟩ ⟨⟨⟨e₁, e₂, e₃⟩, -, names', vowed', frame⟩, out⟩
  obtain rfl : k = .none := e₃.trans none
  refine ⟨e₁, (if_neg fun e => m e.2).mpr rfl, fell, h.quiet, out, fun j lt n => ?_⟩
  by_cases q : j = i
  · subst q
    rw [update_self]
    exact ⟨⟨(update_self ..).trans e₂, fun _ => names', vowed'⟩, fun p m => by rw [none] at m; cases m⟩
  · rw [other q]
    obtain ⟨⟨a₁, a₂, a₃⟩, a₄⟩ := h.honest j lt n
    exact ⟨⟨(update_of_ne q ..).trans a₁, fun n => (frame j q).1.trans (a₂ n), (frame j q).2.trans a₃⟩, a₄⟩
attribute [local irreducible] turn Wire.Control.falls in
theorem wins (f : Fits g W) (h : W.Tied) (hd : W.d ∈ Keygen.Whole.Drawn.law.support) (bit : W.d.made.bit = 1)
    (sizes : Keygen.Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P) {when} (skip : ∀ j, when j ≠ 30)
    (few : #(Wire.Control.falling W.N when) < W.T) {u : Wire.Stage Λ W.T W.N F} {b : Wire.Control.Board Λ} (hu : At W (down when W.N 24 0) W.start u)
    (kept : ∀ i, Wire.Control.Kept W (down when W.N 24 0) i (W.start i) (b i)) (c : Count) (msg) :
    Wire.Control.Plays F g W (closing W.T F Λ W.N when msg W.name W.past b) u fun (a : Forgery types) v =>
      Sure g (((∃ i, (v.2.1 i).round = 32) ∧ ·) <$>
        Wire.onAsk Λ (onQuery ((model F W.T W.N).forged 4 (c.new W.T W.N F v.2.2.2.2) a v.2.2.2.1))) id := by
  have fine (ι a b) := Keygen.Links.Relay.Walk.fine h bit sizes (ι := ι) a b
  let Goes (k : ℕ) (y : Wire.Control.Stand Λ) (u : Wire.Stage Λ W.T W.N F) := y.1 = W.parts k ∧ y.2.1 = W.said (23 + k) ∧
    (∀ i, Wire.Control.Kept W (down when W.N (23 + k) 0) i (W.spot (23 + k) i) (y.2.2 i)) ∧ At W (down when W.N (23 + k) 0) (W.spot (23 + k)) u
  have round {k D u} {b : Wire.Control.Board Λ} (hk : k < 9) (kept : ∀ i, Wire.Control.Kept W D i (W.spot (23 + k) i) (b i)) (hu : At W D (W.spot (23 + k)) u) :=
    Wire.Control.plays_round (F := F) f hu (A' := W.spot (23 + k + 1)) (m := W.said (23 + k + 1)) kept (fun _ => rfl)
      (o := fun i => .reply (W.part (23 + k)) (fun j => (W.said (23 + k) j).sealed i) fun j => (W.said (23 + k) j).tags i)
      (.inr fun _ => ⟨_, _, _, rfl⟩) fun i => by
        split_ifs with l
        exacts [by rw [Keygen.Links.Relay.Walk.said, if_pos l]; exact Keygen.Links.Relay.Walk.does_round h (by omega) (by omega) l (fine _ (by omega) (by omega)), if_neg l]
  have turns (k) (hk : k ≤ 8) {y u} (e : Goes 1 y u) :
      Wire.Control.Plays F g W ((List.range' 24 k).foldlM (turn Λ W.T W.N F when) y) u (Goes (1 + k)) := by
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [List.range'_1_concat, List.foldlM_append]
      refine (ih (by omega)).bind ?_
      rintro ⟨_, _, b⟩ u ⟨rfl, rfl, kept, hu⟩
      rw [List.foldlM_cons, show 24 + k = 23 + (1 + k) by omega, turn]
      refine Wire.Control.Plays.bind (P := _) ((Wire.Control.plays_falls f (by omega) (by omega) skip few hu kept).bind fun b u e =>
        Wire.Control.Plays.map ?_) fun _ _ => id
      rw [Keygen.Links.Relay.Walk.sums_eq h (by omega) (by omega)]
      exact (round (by omega) (fun i => (e.2 i).1) e.1).mono fun r u e =>
        And.intro (Keygen.Links.Relay.Walk.parts_succ (1 + k)).symm (And.intro e.1 (Wire.Control.down_next when _ _ ▸ e.2))
  unfold closing
  refine Wire.Control.Plays.bind (W := W) (P := fun r u => (fun i => (r i).1) = W.said 23 ∧ (∀ i, Wire.Control.Kept W (down when W.N 24 0) i (W.spot 23 i) (r i).2) ∧
    At W (down when W.N 24 0) (W.spot 23) u) ?_ fun r u e => ?_
  on_goal 2 =>
    refine Wire.Control.Plays.bind (P := Goes 1) ?_ fun y u e => ?_
    on_goal 2 =>
      refine (turns 8 le_rfl e).bind fun y u e => ?_
      refine (Wire.Control.plays_falls f (ι := 32) (by omega) le_rfl skip few e.2.2.2 e.2.2.1).bind fun _ s x => ?_
  · refine Sure.mono (Keygen.Whole.Relay.sure_each (I := fun k u => At W (down when W.N 24 0) (fun j => if j.val < k then W.spot 23 j else W.start j) u)
      (P := fun i r _ => r.1 = W.said 23 i ∧ Wire.Control.Kept W (down when W.N 24 0) i (W.spot 23 i) r.2) (fun i u hu => ?_) hu) fun r e =>
        ⟨funext fun i => (e.2 i).1, fun i => (e.2 i).2, e.1.congr fun i _ => (if_pos i.isLt).symm⟩
    have e : (if i.val < i.val then W.spot 23 i else W.start i) = W.start i := if_neg (lt_irrefl _)
    refine Sure.mono (plays_begin f hu (a' := W.spot 23 i) (by rw [e]; exact kept i) (by rw [e]; rfl) rfl ?_) fun r x =>
      ⟨x.2.2.congr fun j _ => ?_, ⟨x.1, x.2.1⟩, fun _ _ _ => id⟩
    · rw [e]
      split_ifs with l
      · have := Keygen.Links.Relay.Walk.does_first h (j := i) (t := (W.view 32).table) (keys := 0)
        rw [f.names] at this
        rw [Keygen.Links.Relay.Walk.said, if_pos l]; exact this
      · exact if_neg l
    · by_cases c : j = i
      · rw [c, update_self, if_pos (Nat.lt_succ_self _)]
      · rw [update_of_ne c]; exact if_congr (by have := Fin.val_ne_of_ne c; omega) rfl rfl
  · rw [turn, Wire.Control.falls]
    simp only [ne_eq, OfNat.zero_ne_ofNat, not_false_eq_true, true_or, if_true, each_pure, pure_bind, fun j => congrFun e.1 j]
    refine Wire.Control.Plays.map ?_
    rw [Keygen.Links.Relay.Walk.sums_eq h (by omega) (by omega)]
    exact (round (k := 0) (by omega) e.2.1 e.2.2).mono fun r u e => And.intro (Keygen.Links.Relay.Walk.parts_succ 0).symm e
  have hs : At W (Wire.Control.falling W.N when) (W.spot 32) s := by
    have : down when W.N 32 128 = Wire.Control.falling W.N when := Finset.ext fun j => by
      have := j.isLt; simp only [mem_down, Wire.Control.falling, mem_filter, mem_univ, true_and]; omega
    exact this ▸ x.1
  rw [e.1]
  refine (Wire.Control.plays_view f.g h le_rfl s).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨i, hi⟩ : (honest W.N (Wire.Control.falling W.N when)).Nonempty := ⟨_, (Keygen.Plays.lead_mem h.room h.most few).1⟩
  have at' := hs.honest i (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2
  have o := epsilon_spec (p := Graupel.Control.Opens (W.view 32).table.pk) ⟨_, Keygen.Whole.Relay.opens_at (x := W.streams) (K := 0) hd sizes⟩
  let g' (z : Ask) : z.Ans := g (.inl z)
  refine Wire.Control.Plays.map ((Wire.Control.plays_asks f.g (P := fun σ => Sure (Adaptive.Control.oraOf (Keygen.Control.onSigning g'))
    (accepts (fun x => call (Oracle.H x)) 55 _ msg σ) id) (Sure.via (g := Adaptive.Control.oraOf (Keygen.Control.onSigning g')) (g' := W.shown)
      (r := fun z => call (Sum.inl z)) (fun z => congrFun f.g (.inl (.inl (.inl z))))
      ((Reuse.sure_signZero _).mono fun _ e => e ▸ Reuse.signedZero_accepted o)) _).mono ?_)
  rintro σ ⟨b, s, w, k, l⟩ ⟨valid, rfl⟩
  exact sure_map.2 (Sure.via (g := g') (fun _ => rfl) ((Keygen.Control.sure_counts hs.quiet (congrArg Table.pk (at'.2 _ rfl).2)
    (hs.fallen ▸ few) c _ valid).mono fun _ v => ⟨⟨i, congrArg Keygen.Links.Seat.round at'.1.1⟩, v⟩))
end
end Graupel.Adaptive.Keygen.Rounds.Control
