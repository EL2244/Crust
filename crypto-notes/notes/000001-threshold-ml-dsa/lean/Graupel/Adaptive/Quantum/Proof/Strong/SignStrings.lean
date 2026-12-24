import Graupel.Adaptive.Quantum.Proof.Strong.SignBase
open Common.Hop
/-! # With the record of picked points: unlock strings are drawn when they are shown -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Graupel.Adaptive.Strong (next pointed)
open Graupel.Falls.Signer.Steady (past past_layer someHolder own_steps mean_le_sent late_sent isAsk profile_keys)
open Graupel.Release.Marks (Points via_ending)
open Graupel.Proof.Sign.Boxed (serve_late)
open Graupel.Lock (with_map with_call)
open Common.Hop.Key (avg_add earlyCall lateCall shownAt avg_mono)
open Common (Game Gains Sends onBelow)
open scoped ENNReal
set_option maxRecDepth 8000
variable (C : Caps) (E : Engine)

/-! ## The layer over hidden names -/
/-- The signer with no lock secret and with the record, over the games on hidden names. -/
def toKeys := pointed (κ := Holder) (Signer.toKeys C E true) id (·.pk) fun o (s : State ..) n => (ending (quiet C E) (·.pk) o (s, n)).via side
/-- Its host. -/
def named (x : Call Inner (Fin 8)) (s : State Holder E.Block Cover × Points) : Over (InReply C x × State Holder E.Block Cover × Points) :=
  (fun r => (r.1, r.2, next s.2 s.1.1.pk.A s.1.2.1.1 r.2.2.1.1 x r.1)) <$> naming C E x s.1
/-- The run of a caller on the layer over a game on names with the host h. -/
def boxed {τ : Type} (t : τ)
    (h : (x : Named) → τ → Prog (Keyed.Cell Key Handle Handle) (Keyed.Cell.Ans fun _ : Handle => Fine) (x.Reply × τ))
    (B : Given → Prog (Call Inner (Fin 8)) (InReply C) Output) : Prog Cells Cells.Ans Bool :=
  play ((fun y => (y.1, (y.2, Points.start), t)) <$> sample (begun E)) (Law.nest (named C E) (Hop.under Rest.Ans h))
    (fun o s => ((ending (quiet C E) (·.pk) o s.1).via side).serve (Hop.under Rest.Ans h) s.2 >>= fun r => pure r.1) B
theorem box_chance {τ : Type} (t : τ) (h) (B) : (Hop.box (V := Keyed.Cell.Ans fun _ : Handle => Fine)
    (Keyed.Cell.law fun _ => unif Fine) t h fun _ => True).chance ((toKeys C E).run B) =
    (lazy Sign.Inner.dist (Signer.drawn (boxed C E t h B)) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on, ← lazy_drawn]
  simp only [decide_true, Bool.and_true]
  rfl
theorem fixed_box {τ : Type} (t : τ) (h) (B) (G K U) : fixed (joined G K U) (boxed C E t h B) true =
    avg (holders E) fun k => val (fun x s => (beneath (joined G K U) h (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
      (fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true) (B k.given) (((k, (.start, fun _ => none), .start), .start), t) := by
  rw [boxed, Lock.fixed_play, fixed_map, Labels.fixed_sample, Lock.avg_push, begun, Lock.avg_push]
  refine congrArg _ (funext fun y => Lock.val_congr (fun x s => (fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..)))
    (fun o s => ?_) ..)
  rw [fixed_bind, Lock.fixed_serve]
  refine (congrArg (fun p : PMF _ => p.bind _ true) (beneath_side ..)).trans ?_
  rw [PMF.bind_map, ← fixed_blank, via_ending, routed_quiet]
  simp only [comp_def, fixed_pure]
  exact congrArg (· true) (PMF.bind_pure _)
theorem early_le (B) : (tried C E .set true).chance B ≤
    (Keyed.early (N := Key) Eq fun _ : Handle => unif Fine).chance ((toKeys C E).run B) := by
  have e : Keyed.early (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) () (earlyCall Eq) fun _ => True := by unfold Keyed.early; congr 1
  rw [e, box_chance, tried, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_add _ fun G => le_add_right ?_).trans_eq (add_zero _))
  rw [fixed_drawn, Lock.fixed_play, fixed_map, Labels.fixed_sample, avg_push]
  simp only [fixed_box]
  refine (avg_const (unif (Handle × Handle → Fine)) _).symm.trans_le (avg_mono _ fun U => ?_)
  rw [mean_swap]
  refine avg_mono _ fun k => val_le_mean (unif (Handle → Key))
    (h' := fun K x s => (beneath (joined G K U) (earlyCall Eq) (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fin' := fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true)
    (fun s : State Holder E.Block Cover × Points => (((s.1.1, s.1.2.1, s.1.2.2.bare), s.2), ())) (fun s => s.1.2.2.fit) (fun o s => ?_)
    (fun x s F F' h => ?_) _ ((k, (.start, fun _ => none), .start), .start)
  · simp only [decide_true, Bool.and_true, id_map']
    exact le_rfl
  · have := early_step G U x s.1 (fun r => F (r.1, r.2, next s.2 s.1.1.pk.A s.1.2.1.1 r.2.2.1.1 x r.1))
      (fun K r => F' K (r.1, (r.2.1, next s.2 s.1.1.pk.A s.1.2.1.1 r.2.1.2.1.1 x r.1), r.2.2)) fun r s' => h r (s', _)
    simp only [keeping, named, fixed_map, with_map, avg_push] at this ⊢
    exact this

/-! ## The static game with both records -/
/-- The static rules with the list of values μ and the record of points. -/
def both (y : Sign.Call Inner (Fin 8)) (u : Low E × Points) : Prog Inner Sign.Inner.Ans (Sign.InReply y × Low E × Points) :=
  (fun r => (r.1, r.2, u.2.next u.1.1.1.pk.A u.1.1.2.1 r.2.1.2.1 y r.1)) <$> lowHost C E y u.1
def twice : Game Given Sign.InReply Output := .on Sign.Inner.dist
  ((fun k => (k.given, ((k, .start, fun _ => none), .start), .start)) <$> sample (holders E)) (both C E)
  fun o s => Release.Marks.ending (code C E .hidden) (·.pk) o (s.1.1, s.2)
theorem twice_eq (B) : (twice C E).chance B = (Release.Marks.tried C E .hidden).chance B := by
  refine (SetAt.on_live _ (fun s : Low E × Points => (s.1.1, s.2)) (fun _ => True) (fun g => ?_) (fun g x t _ => ?_) (fun g o t => ?_)
    (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) B).symm
  · rw [fixed_map, fixed_map, PMF.map_comp]; rfl
  · rw [both, lowHost, Release.noting, Release.Marks.noting, fixed_map, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]; rfl
  · simp only [decide_true, Bool.and_true, id_map']
variable {C E} (G : (z : Inner) → z.Ans) (K : Handle → Key) {α : Type}
/-- A program of the layer late. -/
abbrev Above := Prog (Sign.Call Inner (Fin 8) ⊕ Empty) (Two Sign.InReply Nothing)
variable (C E) in
/-- Its law over these rules. -/
abbrev lowest (p : Above α) (u : Low E × Points) : PMF (α × Low E × Points) := lawWith (fun y u => fixed G (Boxed.down (both C E) y u)) p u
/-- The program calls oracles alone. -/
def Reads : Above α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Reads (k b) | .ask x k => (∃ z, x = .inl (.ora z)) ∧ ∀ r, Reads (k r)
theorem lowest_ask (y k u) : lowest C E G (.ask (.inl y) k : Above α) u = (fixed G (lowHost C E y u.1)).bind fun r =>
    lowest C E G (k r.1) (r.2, u.2.next u.1.1.1.pk.A u.1.1.2.1 r.2.1.2.1 y r.1) :=
  (congrArg (PMF.bind · _) (fixed_map ..)).trans (PMF.bind_map ..)
theorem lower_ask (y k u) : Signer.lower C E G (.ask (.inl y) k : Above α) u =
    (fixed G (lowHost C E y u)).bind fun r => Signer.lower C E G (k r.1) r.2 := rfl
theorem lower_ret {β : Type} (a : α) (u) (f : _ → β) : (Signer.lower C E G (.ret a : Above α) u).map f = .pure (f (a, u)) := PMF.pure_map ..
theorem lowest_reads {p : Above α} (h : Reads p) (u n) : lowest C E G p (u, n) = (Signer.lower C E G p u).map fun r => (r.1, r.2, n) := by
  induction p generalizing u with
  | ret a => rw [lower_ret]; rfl
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b) u)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    obtain ⟨⟨z, rfl⟩, h⟩ := h
    rw [lowest_ask, lower_ask, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (h _) r.2)
/-- The layer late asks for a lock below. -/
def Passes (L : Late) (τ : Name) (H : Finset Party) : Prop := ∃ p, L.sealed τ = some p ∧ ¬ L.locked τ ∧ H ⊆ p.1
/-- The record below after a step of the layer late from the states L and u to the tries t'. -/
def under (n : Points) (L : Late) (u : Low E) (t' : Tries E.Block) : (x : Call Inner (Fin 8)) → InReply C x → Points
  | .moment y, r => n.used u.1.1.pk.A u.1.2.1 t' (.moment y) r
  | .round (.lock τ l' _ H), _ => if Passes L τ H then n.used u.1.1.pk.A u.1.2.1 t' (.lock (asking τ l')) none else n
  | _, _ => n
attribute [local irreducible] decoded in
theorem lowest_late (x) (L : Late) (u n) : lowest C E G ((late C E).host x L) (u, n) =
    (Signer.lower C E G ((late C E).host x L) u).map fun r => (r.1, r.2, under n L u r.2.1.2.1 x r.1.1) := by
  rcases x with ((y | ⟨τ, j, sd⟩) | z) | x | x | ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩
  · refine lowest_reads G ?_ u n; exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
  · refine lowest_reads G ?_ u n
    simp only [late]
    split
    · split
      exacts [trivial, ⟨⟨_, rfl⟩, fun _ => trivial⟩]
    · exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
  · refine lowest_reads G ?_ u n; exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
  · simp only [late]
    rw [lowest_ask, lower_ask, PMF.map_bind]
    exact congrArg _ (funext fun r => by rw [lower_ret]; rfl)
  · simp only [late]
    rw [lowest_ask, lower_ask, PMF.map_bind]
    exact congrArg _ (funext fun r => by rw [lower_ret]; rfl)
  · refine lowest_reads G ?_ u n
    simp only [late]
    split
    exacts [fun _ => trivial, trivial]
  · refine lowest_reads G ?_ u n
    simp only [late]
    split
    · split
      exacts [fun _ => trivial, trivial]
    · trivial
  by_cases y : Passes L τ H
  · simp only [under, if_pos y]
    obtain ⟨⟨H₀, Z⟩, e, ok⟩ := y
    have asks : (late C E).host (.round (.lock τ l' S H)) L = .ask (.inl (.use (.lock (asking τ l')))) fun y =>
        answering C E τ l' S H H₀ Z { L with locked := update L.locked τ true } (y.bind fun y => (decoded y.1).map (·, y.2)) := by
      simp only [late, e, if_pos ok]; rfl
    rw [asks]
    refine (lowest_ask ..).trans (Eq.trans ?_ ((congrArg (PMF.map _) (lower_ask ..)).trans (PMF.map_bind ..)).symm)
    refine congrArg _ (funext fun r => lowest_reads G ?_ ..)
    generalize Option.bind _ _ = o
    rcases o with _ | ⟨sd, m⟩
    exacts [fun _ => trivial, ⟨⟨_, rfl⟩, fun _ _ _ => trivial⟩]
  · simp only [under, if_neg y]
    refine lowest_reads G ?_ u n
    simp only [late]
    split
    · rename_i e; rw [if_neg fun ok => y ⟨_, e, ok⟩]; trivial
    · trivial
/-- The record above after a step from the state s to the state s'. -/
def aloft (n : Points) (s s' : State Holder E.Block Cover) : (x : Call Inner (Fin 8)) → InReply C x → Points
  | .moment y, r => n.used s.1.pk.A s.2.1.1 (closed s'.2.2.locked s'.2.1.1) (.moment y) r
  | .round (.lock τ l' S H), _ => if Locks s.2.1.1.stage s.2.2 τ H then rounded (C := C) n s.2.1.1.stage (.lock τ l' S H) (some 0) else n
  | _, _ => n
theorem named_aloft (x) (s : State Holder E.Block Cover) (n) (h : ∀ τ, s.2.2.locked τ → Ready s.2.1.1 τ) :
    named C E x (s, n) = (fun r => (r.1, r.2, aloft n s r.2 x r.1)) <$> naming C E x s := by
  rcases x with ((y | ⟨τ, j, sd⟩) | z) | x | x | ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩
  any_goals rfl
  · simp only [named, naming, noting, Hop.via_map, Functor.map_map]
    by_cases l : s.2.2.locked x.τ
    · rw [serve_late _ _ fun ⟨b, o⟩ => by obtain ⟨_, _, _, e⟩ := h _ l; rw [o.2.1] at e; cases e]; rfl
    refine congrArg (· <$> _) (funext fun ⟨r, t⟩ => ?_)
    rcases r with _ | w
    · rfl
    · have e : (closed s.2.2.locked t.1).stage x.τ = t.1.stage x.τ := if_neg l
      simp only [next, aloft, Points.used, Strings.note, e]
      rfl
  · simp only [named, naming, next_round, aloft, Functor.map_map]
    by_cases y : Locks s.2.1.1.stage s.2.2 τ H
    · simp only [if_pos y]
      obtain ⟨⟨c, a, z, r⟩, ⟨H₀, sd⟩, o, ok⟩ := y
      simp only [keyed, r, o, if_pos ok, Functor.map_map]
      rfl
    · simp only [if_neg y, keyed_unlocked E y]; rfl
theorem aloft_under {s s' l l' L L' u u' d d'} (j : Joins (E := E) (s, l) (L, u) d) (j' : Joins (s', l') (L', u') d') (n x) (r : InReply C x) :
    aloft n s s' x r = under n L u u'.1.2.1 x r := by
  obtain ⟨rfl, tr, -⟩ := j
  obtain ⟨rfl, -, -⟩ := j'
  rcases x with _ | _ | x | _ | _ | ⟨τ, l', S, H⟩
  any_goals rfl
  · cases r <;> rfl
  have same := tr.sealed τ
  simp only [aloft, under]
  by_cases y : Locks s.2.1.1.stage s.2.2 τ H
  · rw [if_pos y]
    obtain ⟨⟨c, a, z, r⟩, p, o, ok⟩ := y
    obtain ⟨p', e, q⟩ := Option.map_eq_some_iff.1 (same.trans (congrArg _ o))
    have r' : (closed s.2.2.locked s.2.1.1).stage τ = .ready c a z := (if_neg ok.1).trans r
    rw [if_pos ⟨p', e, tr.locked ▸ ok.1, q ▸ ok.2⟩]
    simp only [rounded, Points.used, lowered, asking, r, r', Opens, Sign.Released]
    congr
  · refine (if_neg y).trans (if_neg fun ⟨p, e, ok⟩ => ?_).symm
    obtain ⟨p', e', q⟩ := Option.map_eq_some_iff.1 (same.symm.trans (congrArg _ e))
    exact y ⟨tr.ready τ (by simp [e]), p', e', tr.locked ▸ ok.1, q ▸ ok.2⟩
omit G K
variable (C E)
theorem late_le (B) (n : ℕ) (b : Sends Call.isOra B n) :
    (Keyed.late (N := Key) Eq fun _ : Handle => unif Fine).chance ((toKeys C E).run B) ≤
      (Release.Marks.tried C E .hidden).chance ((late C E).run B) + n / 2 ^ 960 := by
  have e : Keyed.late (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) [] (lateCall Eq) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, box_chance, ← twice_eq, twice]
  refine le_of_le_of_eq ?_ (congrArg (· + _) ((Boxed.bare_on (fun e => e.elim) (late C E).first (late C E).host (late C E).last
    _ _ _ B).trans (chance_on ..)).symm)
  rw [show (n / 2 ^ 960 : ℝ) = (n * (2 ^ 960)⁻¹ : ℝ≥0∞).toReal by simp [div_eq_mul_inv]]
  refine toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) (lazy_add _ fun G => ?_)
  rw [fixed_drawn, mean_swap, Lock.fixed_play]
  refine mean_le _ fun K _ => ?_
  simp only [fixed_box]
  rw [mean_swap]
  refine ((avg_mono _ fun k => ?_).trans_eq (avg_add _ _ fun _ => n * (2 ^ 960)⁻¹)).trans_eq
    (congrArg₂ _ (avg_push ..).symm (avg_const ..))
  refine le_of_eq_of_le (congrArg _ (funext fun U => ?_)) ((mean_le_sent Call.isOra (unif Masks)
    (h := fun U x s => (beneath (joined G K U) (lateCall Eq) (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := fun x t => (lowest C E G ((late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
    (fin := fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true)
    (fin' := fun o t => fixed G (Release.Marks.ending (code C E .hidden) (·.pk) o (t.2.1.1, t.2.2)) true)
    (fun s t d => Joins (s.1.1, s.2) (t.1, t.2.1) d ∧ s.1.2 = t.2.2) (fun s t d => fitted (target s.1.1.2.1.1) t.1 d) (2 ^ 960)⁻¹
    (fun _ _ => PMF.coe_le_one ..) ?_ ?_ (B k.given) n (((k, (.start, fun _ => none), .start), .start), [])
    (⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, ((k, .start, fun _ => none), .start), .start) 0 (b _)
    ⟨⟨rfl, ⟨by simp [Ready, Sign.Tries.start], fun _ => rfl, rfl, rfl, fun _ n => (n rfl).elim, nofun, fun _ => .inl fun _ n => (n rfl).elim⟩,
      by simp, nofun, fun _ _ _ => rfl⟩, rfl⟩).trans_eq (congrArg (· + _) (Lock.val_congr (fun x t => ?_) (fun _ _ => rfl) ..)))
  · refine Lock.val_congr (fun x s => congrArg _ (late_diagonal G K ?_ ..)) (fun _ _ => rfl) ..
    exact fun _ => rfl
  · rintro o ⟨⟨s, p⟩, l⟩ ⟨L, _, _⟩ d ⟨⟨rfl, -⟩, rfl⟩
    exact le_rfl
  · rintro x ⟨⟨s, p⟩, l⟩ ⟨L, u, _⟩ d F F' ⟨j, rfl⟩ one h
    have := late_sent G K x (s, l) (L, u) d (fun U r => F U (r.1, (r.2.1, aloft p s r.2.1 x r.1), r.2.2))
      (fun r => F' (r.1, r.2.1, r.2.2, under p L u r.2.2.1.2.1 x r.1)) j (fun _ _ => one ..)
      fun r s' t' d' j' => h r ((s'.1, _), s'.2) (t'.1, t'.2, _) d' ⟨j', aloft_under j j' p x r⟩
    simp only [named_aloft x s p fun τ l => j.2.1.ready τ (j.2.1.after τ l), with_map, avg_push] at this ⊢
    rw [lowest_late G x L u p, avg_push]
    exact this
  · exact ((fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))).symm
theorem own_keys {B n} (b : Sends Call.isOra B n) : (toKeys C E).Own Call.isOra (onBelow isAsk) B (0 + 0 * n + 0) := by
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) : Law.Calls (onBelow isAsk) (p.via side) 0 := by
    refine Lock.calls_none (fun z => ?_) p
    rcases z with (_ | _) | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  have all (τ) (l : List Party) : ∀ sd, Law.Calls (onBelow isAsk) (showAll τ l sd) 0 := by
    induction l with
    | nil => exact fun _ => trivial
    | cons j l ih => exact fun sd => ⟨le_rfl, fun _ => ih _⟩
  refine own_steps (toKeys C E) (fun _ => Law.calls_map.2 (calls_sample _)) (fun x s hx => Law.calls_map.2 ?_) (fun _ _ => none ..) b
  rcases x with _ | _ | _ | x
  · exact (hx rfl).elim
  · exact none ..
  · exact none ..
  refine Law.calls_map.2 ?_
  rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩ <;> simp only [keyed] <;> split
  · split
    · refine Law.calls_map.2 (calls_each (n := 0) fun j => ?_)
      split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · trivial
  · trivial
  · split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
  · split
    · refine Law.calls_map.2 ?_
      split; exacts [calls_add (m := 0) (all ..) fun _ => Law.calls_map.2 (calls_sample _), calls_sample _]
    · trivial
  · trivial
set_option exponentiation.threshold 1000 in
theorem hop10 {B} {v : Gains} {m : ℕ} (g : (past v 0).Bounds Call.isOra B) (s : Sends Call.isOra B m) :
    Common.Near ((tried C E .set true).chance B) ((Release.Marks.tried C E .hidden).chance ((late C E).run B)) (v.hideX 1 0 eSeed)
      (v.hideE 1 0 eSeed + m / 2 ^ 960) := by
  have near := keysApart Key Handle Handle (fun _ => Fine) Eq (fun _ => unif Fine) ((toKeys C E).run B) (past v 0)
    (fun _ _ _ a b => a.trans b.symm) (by
      convert past_layer (L := toKeys C E) (b := 0) (pointed_profile (profile_keys C E true))
        ((someHolder E, (.start, fun _ => none), .start), .start) (own_keys C E s) g (by omega) using 2 with x
      cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_pi]; norm_num
  simp only [Gains.under, card, max_self, mul_zero, add_zero] at near
  have d := late_le C E B m s
  exact (Real.sqrt_le_sqrt (early_le C E B)).trans (chains.2.2.1 _ _ _ _ _ _ _ (by unfold eSeed; linarith) le_rfl near)
end Graupel.Falls.Signer.Pointed
