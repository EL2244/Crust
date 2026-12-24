import Graupel.Keygen.Joins.Witness.OwnLate
/-! # Steps of the network over the game with many sessions and one later game -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Control
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins Links.Many
open Keygen.Joins.Control (Closer)
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Played (Walk)
open MoulinUnaided.EngineWire.Played (seen Ended)
open MoulinUnaided.EngineWire.Single (During walk_only)
open MoulinUnaided.Engine.Witness.Small (lone lone_mem)
open Moulin.Engine (Crs nth scene)
open Program (rules)
open Cut (session)
open Links.Control (task named near path tied fixedOn keyAt Serves Quiet)
attribute [local irreducible] Program.layout Program.held
variable {T N R : ℕ} (J : Joint (Program.setup T N ∅ R)) {α : Type} (F : After J.late.Hist α) (Q n : ℕ) (c : Coins) (k : Fin N × Fin N → Key)
  {X U β : Type} {RX : X → Type}

/-! ## The hosts -/
abbrev Next := Own.Later J (fun _ => True) F Q
abbrev Below (RX : X → Type) (U : Type) := MoulinUnaided.Played.Host (Two (Next J F Q).V (Two RX fun _ : Read (Program.setup T N ∅ R) => Wide.Ans J.engine)) U
def route : (y : (Next J F Q).Z ⊕ X ⊕ Read (Program.setup T N ∅ R)) → Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two Outer.Ans RX) fun _ => Broad)
    (Two (Next J F Q).V (Two RX fun _ => Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
  | .inr (.inl z) => .ask (.inl (.inr z)) .ret
  | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1
variable {J F Q}
/-- The host answers the oracles and the streams of the session. -/
structure Feeds (h : Below J F Q RX U) (u : U) : Prop where
  late : ∀ z, Under (named J) z → Many.Apart N z → h (.inl z) u (fixedOn J c k z) u
  early : ∀ y : Read _, (session y.2).1 = named J → (session y.2).2.1 < (session y.2).2.2 →
    h (.inr (.inr y)) u (J.wider.F (k (session y.2).2) (J.engine.flat y.2)) u
variable {c k} {u : U}
theorem feeds {h} (s : Serves (RX := RX) J h u c k) : Feeds c k (fun y a r b => Walk h (route J F Q y) a r b) u := by
  refine ⟨?_, fun y name lt => .ask _ u (s.reads _ (.inl y.2) _ _ lt (by rw [← name]; rfl)) (.ret _ _)⟩
  rintro (z | ⟨y, a, b, x⟩ | y) name apart
  · exact .ask _ u (s.outer (.inl z)) (.ret _ _)
  · have lt : a.val < N ∧ b.val < N := ⟨apart.1, apart.2.1⟩
    have e : x.name = named J := by cases x <;> exact name
    rw [fixedOn, keyAt, dif_pos lt]
    refine .ask _ u (s.reads _ (.inr (a, b, x)) _ _ (min_lt_max.2 fun q => apart.2.2 (Fin.ext (congrArg Fin.val q).symm)) ?_) (.ret _ _)
    show Option.map (·, false) (pairIn x.name a b) = _
    rw [e, pairIn, dif_pos lt]; rfl
  · exact .ask _ u (s.outer (.inr y)) (.ret _ _)
variable (h : Below J F Q RX U) (s : Crs (Program.setup T N ∅ R))
abbrev ground := MoulinUnaided.Played.atop h (Named.atop (Next J F Q))
abbrev net := MoulinUnaided.Played.atop (ground h) (Named.lines J.wider (rules T N ∅ R n) ⟨0, 0⟩ s)
abbrev hosted := MoulinUnaided.Played.atop h (Named.host J.wider (rules T N ∅ R n) ⟨0, 0⟩ s (Next J F Q))
variable {n h s}
theorem to_hosted {x v r v'} (m : net n h s x v r v') : hosted n h s (.inl x) ((v.1, v.2.1), v.2.2) r ((v'.1, v'.2.1), v'.2.2) :=
  (Walk.serve m).map _
theorem lift_near (f : Feeds c k h u) {past x d} {p : Prog _ _ β} {a} (m : Walk (near (path J c k past x d)) p () a ()) :
    Walk h (p.via fun y => .ask (.inl y) .ret) u a u := by
  obtain ⟨_, m, rfl⟩ := m.sim (h' := fun y a r b => Walk h (.ask (.inl y) .ret) a r b) (I := fun _ v => v = u)
    (by rintro z _ _ _ _ rfl ⟨q, rfl⟩; exact ⟨_, .ask _ _ (f.late z q.1 q.2) (.ret _ _), rfl⟩) u rfl
  exact m.via
theorem calm (f : Feeds c k h u) {z l r} (m : seen (named J) (fun y => J.wider.F (k y.1.2) y.2) () z l r l) (v) : ground h z (v, u) r (v, u) := by
  rcases z with (x | ⟨ex, d⟩ | ⟨v, e⟩) | y
  · exact m.elim
  · exact .draw r m.1 (.ret _ _)
  · exact absurd m.2.symm (List.cons_ne_self _ _)
  · refine .ask r u (m.2.2.1 ▸ ?_) (.ret _ _)
    obtain ⟨_, (⟨_, _, _, _, _⟩ | ⟨_, _, _⟩) | ⟨_, _, _⟩⟩ := y <;> exact f.early _ m.1 m.2.1
theorem base_step {x w m r m' τ} (p : Walk h (((many J.late T N ∅ (fun _ => True) F Q).answer x m).via fun y => .ask (.inl y) .ret) u (r, m') u) :
    net n h s (.inl (.base (.inl x))) (w, (m, τ), u) (some r) (w, (m', τ), u) := by
  rw [net, MoulinUnaided.Played.atop, Played.lines_base rfl]
  refine .ask r ((m', τ), u) ?_ (.ret _ _)
  exact Eq.mpr (congrArg (Walk h · u _ u) (via_map ..)) (p.map _)

/-! ## One session beside the later game -/
abbrev One (J : Joint (Program.setup T N ∅ R)) (F : After J.late.Hist α) := (wire J.late T N ∅ (fun _ => True) F).S
/-- The state of the game with many sessions for the state y of its one session, where o names the session whose stores count. -/
def lain (l : J.late.Name) (o : Option J.late.Name) (y : One J F) :
    (J.late.Name × Option J.late.Name × F.S) × List (J.late.Name × Sitting J.late) :=
  ((l, o, y.1.2.2), [(named J, ((y.1.1, y.1.2.1), y.2))])
/-- The session is named once a party has stored. -/
def Owns (o : Option J.late.Name) (y : One J F) : Prop := (∀ x ∈ o, x = named J) ∧ ((∃ i, (y.1.1 i).round = 32) → o.isSome)
theorem stores_round (z : Call J.late F) (fits : z.Fits (named J)) (y : One J F) : Only (fun _ => True)
    (fun r => (∃ i, (r.2.1.1 i).round = 32) ∨ r.2.1.2.2 = y.1.2.2) ((wire J.late T N ∅ (fun _ => True) F).answer z y) := by
  obtain ⟨⟨s, g, l⟩, w⟩ := y
  refine Only.map (Only.serve (ok := fun _ => True) (P := fun r : _ × Floor J.late F => (∃ i, (r.2.1 i).round = 32) ∨ r.2.2.2 = l) ?_
    (fun _ _ _ => asks_all _) w) fun _ u => u
  rcases z with x | z | x | ⟨i, o⟩
  · exact fits.elim
  · exact ⟨trivial, fun _ => .inr rfl⟩
  · exact ⟨trivial, fun _ => .inr rfl⟩
  refine Only.ite (fun _ => .inr rfl) fun _ => (Joins.Many.step_round (s i) o).map ?_
  rintro ⟨a, _ | p, b⟩ u
  exacts [.inr rfl, .inl ⟨i, (congrArg Seat.round (update_self i b s)).trans (u.1 rfl)⟩]
theorem within_step (f : Feeds c k h u) {past x d z y r y' w l o τ} (fits : Call.Fits (named J) z) (own : Owns o y)
    (m : Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer z y) () (r, y') ()) : ∃ o', Owns o' y' ∧
    net n h s (.inl (.base (.inl (.within (named J) z)))) (w, (lain l o y, τ), u) (some (some r)) (w, (lain l o' y', τ), u) := by
  have same := (walk_only m (stores_round z fits y)).1
  refine ⟨if ∃ i, (y'.1.1 i).round = 32 then some (named J) else o, ⟨?_, fun e => by rw [if_pos e]; rfl⟩, base_step ?_⟩
  · split_ifs
    exacts [fun _ e => (Option.some.inj e).symm, own.1]
  simp only [many, lain, List.lookup_cons_self, if_pos fits, sit]
  refine Eq.mp (congrArg (Walk h _ u · u) ?_) (lift_near f ((m.map _).map _))
  rw [List.map_singleton, if_pos rfl]
  refine congrArg (fun t => (some r, (l, t), [(named J, (y'.1.1, y'.1.2.1), y'.2)])) ?_
  by_cases e : ∃ i, (y'.1.1 i).round = 32
  · exact (if_pos ⟨own.1, e⟩).trans (congrArg (·, y'.1.2.2) (if_pos e).symm)
  · exact (if_neg (mt And.right e)).trans (congrArg₂ Prod.mk (if_neg e).symm (same.resolve_left e).symm)
theorem later_step (f : Feeds c k h u) {past x d z y r y' w l o τ} (own : Owns o y)
    (m : Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer (.inl z) y) () (r, y') ()) : Owns o y' ∧
    net n h s (.inl (.base (.inl (.later z)))) (w, (lain l o y, τ), u) (some r) (w, (lain l o y', τ), u) := by
  obtain ⟨⟨s, g, e⟩, v⟩ := y
  simp only [wire, front, serve_map, Functor.map_map] at m
  rw [Joins.Many.oracles_below, Functor.map_map] at m
  obtain ⟨a, _, m, q⟩ := Walk.split m
  cases q
  exact ⟨own, base_step (lift_near f (m.map _))⟩
theorem last_step (f : Feeds c k h u) {past x d a y l o τ} (own : Owns o y)
    (m : Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).last a y) () True ()) :
    Walk h ((· = true) <$> ((Next J F Q).last a (lain l o y, τ)).via fun y => .ask (.inl y) .ret) u True u := by
  obtain ⟨b, _, m, q⟩ := Walk.split m
  have e : (∃ i, (y.1.1 i).round = 32) ∧ b := by generalize hx : True = t at q; cases q; exact cast hx trivial
  have := (lift_near f ((m.map fun w => o.isSome ∧ w ∨ Twice N ∅ (lain l o y).2).map fun b => @decide b (propDecidable b))).map (· = true)
  exact Eq.mp (congrArg (Walk h _ u · u) (eq_true (@decide_eq_true _ (propDecidable _) (Or.inl ⟨own.2 e.1, e.2⟩)))) this

/-! ## Rounds 0 to 22 -/
/-- The session reaches the last echo with true rows. -/
theorem opened_path (rows : Links.Control.Rows) (hs : Program.Sized T N ∅) (hn : N ≤ n) (f : Feeds c k h u) : ∃ y, let s := lone y
    ∃ d ∈ Whole.Drawn.law.support, d.made.bit = 1 ∧ (∀ p, 2 * |d.made.value p| < Checks.P') ∧ ∃ a out z st, ∃ x : Party → Held,
    (∀ i : Fin N, x (.ofNat 128 i) = Program.held (Program.unlisted (out.held.map ((scene (rules T N ∅ R n) s task).share i (a i).σ)))) ∧
    ∑ j with j.val < N, x j = d.whole ∧ (∀ j, (a j).out = some out) ∧
    Ended (F := face J (fun _ => True) F Q) ⟨J.wider, rules T N ∅ R n, ⟨0, 0⟩, s, fun y => J.wider.F (k y.1.2) y.2, fun _ => True⟩ task 0 a z st ∧
    ∀ v, Walk (fun x w r w' => During (named J) x ∧ net n h s x (w, v, u) r (w', v, u)) (Played.opening J.wider task 0 s (rules T N ∅ R n) 21)
      (Program.Fixed.start ⟨0, 0⟩ s) z st.whole := by
  obtain ⟨cells, out, d, hd, bit, small, go⟩ := rows
  have ht : (task (T := T) (N := N) (R := R)).Ok := ⟨nofun, Program.Witness.on_zero.ge, by simpa using hs.2.1, by decide⟩
  have ok := Program.setup_ok (R := R) hs
  obtain ⟨a, out, z, st, ⟨rfl, exact⟩, outs, p, ended, i, -⟩ := Played.opens (n := 14)
    (W := ⟨J.wider, rules T N ∅ R n, ⟨0, 0⟩, lone _, fun y => J.wider.F (k y.1.2) y.2, fun _ => True⟩)
    (F := face J (fun _ => True) F Q) (w₀ := ⟨.init, Program.Fixed.desk ⟨0, 0⟩ 0, ⟨[], [], 0⟩, .init _, fun _ _ => none⟩)
    ⟨⟨rfl, nofun, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, nofun, nofun, rfl, ⟨nofun, nofun, fun _ => rfl, nofun⟩, fun _ _ => .inl fun _ => rfl, nofun⟩
    ok ht rfl ((Nat.zero_add _).trans_le (Played.crowd_length.trans_le ((card_le_univ _).trans ((Fintype.card_fin _).trans_le hn))))
    (Program.Witness.desk_zero (L := ⟨0, 0⟩) rfl) (Program.fits ..) (Program.Witness.plain (empty_subset _)) (fun _ _ _ _ _ => trivial)
    (Program.Witness.ends_exact ok ht (Program.fits ..) (Program.Witness.plain (empty_subset _)) (go _ _).1)
  obtain ⟨-, p⟩ := Played.seen_opening (fun t _ => Program.fits _ t) (w := Program.Fixed.start ⟨0, 0⟩ (lone _))
    ⟨fun _ => nofun, fun _ => nofun, fun _ _ => nofun, fun _ _ => nofun⟩ (p () [])
  let s : Crs (Program.setup T N ∅ R) := lone fun k => Moulin.Engine.uncell fun c => cells (k, c)
  let own (i : Fin N) : Held := Program.held (Program.unlisted (out.held.map ((scene (rules T N ∅ R n) s task).share i (a i).σ)))
  let x : Party → Held := fun j => nth own j
  have whole : ∑ i, own i = d.whole := (go _ task).2 (scene (rules T N ∅ R n) s task) a rfl ⟨i, mem_univ i⟩ exact
  refine ⟨_, d, hd, bit, small, a, out, z, st, x, ?own, ?sum, fun j => outs j (mem_univ j), ended, fun v => p.mono fun x w r w' q => ⟨q.1, ?calm⟩⟩
  case own =>
    exact fun i => (congrArg (nth own) (Nat.mod_eq_of_lt (i.2.trans_le hs.2.2.1))).trans (dif_pos i.2)
  case sum =>
    rw [← whole, ← Program.Witness.sum_nth hs.2.2.1 own, sum_filter]
    exact sum_congr rfl fun j _ => ite_eq_left_iff.2 fun l => (show nth own j = 0 from dif_neg l).symm
  case calm =>
    obtain ⟨_, m, -, rfl⟩ := q.2.sim (h' := ground h) (I := fun l t => l = [] ∧ t = (v, u))
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨m, rfl⟩; exact ⟨_, calm f m v, rfl, rfl⟩) _ ⟨rfl, rfl⟩
    exact m

/-! ## Rounds 23 to 32 -/
variable (J F Q) in
def inward : (x : Call J.late F ⊕ Names) → Played.Player (face J (fun _ => True) F Q) J.engine (Tamper.Named (Call.Ans J.late F) Names x)
  | .inl (.inl x) => .ask (.inl (.base (.inl (.later x)))) fun r => .ret (r.getD (idle J F (.inl x)))
  | .inl x => .ask (.inl (.base (.inl (.within (named J) x)))) fun r => .ret (r.join.getD (idle J F x))
  | .inr _ => pure ()
/-- The last rounds are a path under any host that follows the game, from a state in which the parties wait with true rows. -/
theorem last_rounds (hs : Program.Sized T N ∅) (q : Quiet c) (past) {x : Party → Held} {d} (hd : d ∈ Whole.Drawn.law.support)
    (bit : d.made.bit = 1) (small : ∀ p, 2 * |d.made.value p| < Checks.P') (sum : ∑ j with j.val < N, x j = d.whole) (keys : Party → Party → Key)
    {y₀ : One J F} (seats : ∀ i, (y₀.1.1 i).me = i ∧ (y₀.1.1 i).round ≤ 22 ∧
      (i.val < N → y₀.1.1 i = { Seat.blank i with held := x i, round := 22 })) (rest : y₀.1.2.2 = F.init ∧ ∀ i, y₀.2.vowed i = none)
    {σ : Type} {H : MoulinUnaided.Played.Host (Asking (face J (fun _ => True) F Q) J.engine) σ} {I : One J F → σ → Prop}
    (later : ∀ z y r y' v, I y v → Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer (.inl z) y) () (r, y') () →
      ∃ v', H (.inl (.base (.inl (.later z)))) v (some r) v' ∧ I y' v')
    (other : ∀ z y r y' v, Going (F := F) (.inl (.inr z)) → I y v →
      Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer (.inr z) y) () (r, y') () →
      ∃ v', H (.inl (.base (.inl (.within (named J) (.inr z))))) v (some (some r)) v' ∧ I y' v')
    (first : ∀ i y r y' v, I y v → Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer
      (.inr (.inr (.inr (i, .begin (named J) past (fun _ => some i) (keys i))))) y) () (r, y') () → ∀ a b c d,
      ∃ v' o, H (.inl (ordered J (fun _ => True) F Q (named J) i (.begin a b c d))) v o v' ∧ o.join.join = r ∧ I y' v')
    {v₀} (i₀ : I y₀ v₀) {p} (sure : Keygen.Joins.Control.SureAll F N p) : ∃ a y v, Walk H (lastRounds J F Q p) v₀ a v ∧ I y v ∧
      Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).last a y) () True () := by
  obtain ⟨a, y, v, m, i, last⟩ := late (W := path J c k past x d) (tied J c k hs q _ sum) rfl rfl bit (Whole.Relay.Rates.sizes T N ∅ small ..) hd keys
    (y₀ := y₀) ⟨⟨[], rest.1, nofun, fun _ _ => nofun⟩, fun i l => ⟨(seats i).2.2 l, fun n => absurd rfl n, rest.2 i,
      fun c => absurd (show 29 ≤ 22 from c) (by decide)⟩⟩
    ⟨fun i => ⟨fun l => absurd (l.trans (seats i).2.1) (by decide), fun l => absurd (l.trans (seats i).2.1) (by decide)⟩, fun i => (seats i).1⟩
    (H := fun x v r v' => Walk H (inward J F Q x) v r v') (fun _ _ => .ret _ _)
    (fun z y r y' v go i m => by
      rcases z with z | z
      · exact (later z y r y' v i m).imp fun _ p => ⟨.ask _ _ p.1 (.ret _ _), p.2⟩
      · exact (other z y r y' v go i m).imp fun _ p => ⟨.ask _ _ p.1 (.ret _ _), p.2⟩) (fun j y r y' v i m => by
      exact (first j y r y' v i m ..).imp fun v' ⟨o, p, e, i'⟩ => ⟨.ask o _ p (e ▸ by rcases o with _ | _ | _ <;> exact .ret _ _), i'⟩) i₀ sure
  exact ⟨a, y, v, Eq.mpr (congrArg (fun g => Walk H (Prog.via g _) v₀ a v) (funext fun z => by rcases z with (_ | _) | _ <;> rfl)) m.via, i, last⟩
end Graupel.Keygen.Links.Joins.Control
