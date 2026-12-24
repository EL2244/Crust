import Graupel.Keygen.Links.Witness.JoinedPlan
import Graupel.Keygen.Links.Witness.JoinedOpens
import Graupel.Keygen.Links.Witness.JoinedLate
/-! # Steps of the network over the game with many sessions -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole Many
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Played (Walk)
open MoulinUnaided.EngineWire.Played (seen Ended)
open MoulinUnaided.EngineWire.Single (During)
open MoulinUnaided.Engine.Witness.Small (lone lone_mem)
open Moulin.Engine (Crs nth scene)
open Program (rules)
open Cut (session)
attribute [local irreducible] Program.layout Program.held
variable {T N R : ℕ} (J : Joint (Program.setup T N ∅ R)) {E : Evaluator} (F : Primitives E) (Q n : ℕ) (c : Coins) (k : Fin N × Fin N → Key)
  {X U β : Type} {RX : X → Type}

/-! ## The answers in rounds 23 to 32 -/
def keyAt (a b : Party) : Key := if h : a.val < N ∧ b.val < N then k (min ⟨a, h.1⟩ ⟨b, h.2⟩, max ⟨a, h.1⟩ ⟨b, h.2⟩) else 0
def fixedOn : (z : Public ⊕ J.late.Secret J.late.Name J.late.Hist) → Two Public.Ans (Tools.Secret.Ans J.late) z
  | .inl z => shown z | .inr (.inl y) => J.late.pair (keyAt k y.2.1 y.2.2.1) (J.late.hashed y.2) | .inr (.inr _) => c
@[reducible] def path (past : List J.late.Past) (x : Party → Held) (d : Whole.Drawn) : Relay.Walk J.late :=
  ⟨⟨fixedOn J c k, N, fun i _ => some i, fun _ => False, True⟩, T, named J, past, x, d, fun _ => Relay.Rates.still, d.coin,
    shown (.inl (.inl (.expandA ((d.coin 0).bytes 10)))),
    (shown (.inl (.inl (.halvesSk ((d.coin 0).bytes 12)))), shown (.inl (.inl (.halvesOk ((d.coin 0).bytes 12))))), 0, 0,
    shown (.inl (.inr (.forms (d.coin 3))))⟩
theorem tied (h : Program.Sized T N ∅) (q : Quiet c) (past) {x : Party → Held} {d : Whole.Drawn}
    (sum : ∑ j with j.val < N, x j = d.whole) : (path J c k past x d).Tied :=
  ⟨h.2.2.2, h.2.1, h.2.2.1, fun _ _ _ _ _ => rfl, sum, fun _ _ => q.1, fun _ _ => q.2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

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
  late : ∀ z, Under (named J) z → Apart N z → h (.inl z) u (fixedOn J c k z) u
  early : ∀ y : Read _, (session y.2).1 = named J → (session y.2).2.1 < (session y.2).2.2 →
    h (.inr (.inr y)) u (J.wider.F (k (session y.2).2) (J.engine.flat y.2)) u
variable {c k} {u : U}
theorem Serves.feeds {h} (s : Serves (RX := RX) J h u c k) : Feeds c k (fun y a r b => Walk h (route J F Q y) a r b) u := by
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
theorem within_step (f : Feeds c k h u) {past x d z y r y' w l τ} (fits : Call.Fits (named J) z)
    (m : Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer z y) () (r, y') ()) :
    net n h s (.inl (.base (.inl (.within (named J) z)))) (w, ((l, [(named J, y)]), τ), u) (some (some r))
      (w, ((l, [(named J, y')]), τ), u) := by
  refine base_step ?_
  simp only [many, List.lookup_cons_self, if_pos fits]
  have := lift_near f (m.map fun r => (some r.1, l, [(named J, y)].map fun z => if z.1 = named J then (named J, r.2) else z))
  rwa [List.map_singleton, if_pos rfl] at this
theorem last_step (f : Feeds c k h u) {past x d a y l τ}
    (m : Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).last a y) () True ()) :
    Walk h ((· = true) <$> ((Next J F Q).last a ((l, [(named J, y)]), τ)).via fun y => .ask (.inl y) .ret) u True u := by
  have := (lift_near f (((m.bind (f := fun b => pure [b]) (.ret _ _)).map (∃ ok ∈ ·, ok)).map fun b => @decide b (propDecidable b))).map (· = true)
  exact Eq.mp (congrArg (Walk h _ u · u) (eq_true (@decide_eq_true _ (propDecidable _) ⟨True, .head _, trivial⟩))) this

/-! ## Rounds 0 to 22 -/
theorem walk_draws {Q' : Type} {R' : Q' → Type} {h : MoulinUnaided.Played.Host R' U} (p : Moulin.Engine.M β) :
    ∀ a ∈ (Moulin.Engine.distM 0 p).support, Walk h (Moulin.Engine.draws p) u a u := by
  induction p with
  | ret b => intro a h; cases (PMF.mem_support_pure_iff ..).1 h; exact .ret _ _
  | coin n k ih => intro a h; obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
  | ask x k ih =>
    intro a h
    cases x with
    | hash x => exact ih _ a h
    | _ => obtain ⟨i, hi, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw i hi (ih i a h)
attribute [local irreducible] Moulin.Engine.crs matrix Common.each in
theorem walk_constants {G : Moulin.Engine.Setup} {Q' : Type} {R' : Q' → Type} {h : MoulinUnaided.Played.Host R' U} (y) :
    Walk h constants u (lone (G := G) y) u := by
  have hs := lone_mem (G := G) y
  have hW : (lone (G := G) y).W = 0 := rfl
  generalize lone (G := G) y = s at hs hW
  refine Walk.bind (walk_draws _ s (by rwa [Moulin.Engine.lawM_string])) (Walk.bind (.sample Witness.matrices_zero u) ?_)
  rw [show (fun j => nth (0 : Matrices) (G.point j - 1)) = s.W by rw [hW]; funext j; unfold nth; split_ifs <;> rfl]
  exact .ret _ _
variable (T N F) in
/-- The later game once the rows x have entered. -/
def entered (Λ : Tools) (x : Party → Held) : (wire Λ T N ∅ (fun _ => True) F).S :=
  ((fun i => { Seat.blank i with held := x i, round := 22 }, firstConfig T N ∅ F, []), ⟨default, 0, fun _ => none⟩)
/-- The session reaches the last echo with true rows, and the least party can pass. -/
theorem opened_path (rows : Rows) (hs : Program.Sized T N ∅) (hQ : 0 < Q) (hn : N ≤ n) (f : Feeds c k h u) : ∃ y, let s := lone y
    ∃ d ∈ Whole.Drawn.law.support, d.made.bit = 1 ∧ (∀ p, 2 * |d.made.value p| < Checks.P') ∧ ∃ a out z st, ∃ x : Party → Held,
    (∀ i : Fin N, x (.ofNat 128 i) = Program.held (Program.unlisted (out.held.map ((scene (rules T N ∅ R n) s task).share i (a i).σ)))) ∧
    ∑ j with j.val < N, x j = d.whole ∧ (∀ j, (a j).out = some out) ∧
    Ended (F := J.face (fun _ => True) F Q) ⟨J.wider, rules T N ∅ R n, ⟨0, 0⟩, s, fun y => J.wider.F (k y.1.2) y.2, fun _ => True⟩ task 0 a z st ∧
    (∀ v, Walk (fun x w r w' => During (named J) x ∧ net n h s x (w, v, u) r (w', v, u)) (Played.opening J.wider task 0 s (rules T N ∅ R n) 21)
      (Program.Fixed.start ⟨0, 0⟩ s) z st.whole) ∧
    ∃ i w, (Moulin.Engine.honest (task (T := T) (N := N) (R := R)).old).head? = some i ∧
      net n h s (.inl (.pass 0 () (Witness.tagsFor task z.y i))) (st.whole, ((named J, []), []), u) (some ())
        (w, ((named J, [(named J, entered T N F J.late x)]), []), u) := by
  obtain ⟨cells, out, d, hd, bit, small, go⟩ := rows
  have ht : (task (T := T) (N := N) (R := R)).Ok := ⟨nofun, Program.Witness.on_zero.ge, by simpa using hs.2.1, by decide⟩
  have ok := Program.setup_ok (R := R) hs
  obtain ⟨a, out, z, st, ⟨rfl, exact⟩, outs, p, ended, i, e, w, head, te, shares, pass⟩ := Played.opens (n := 14)
    (W := ⟨J.wider, rules T N ∅ R n, ⟨0, 0⟩, lone _, fun y => J.wider.F (k y.1.2) y.2, fun _ => True⟩)
    (F := J.face (fun _ => True) F Q) (w₀ := ⟨.init, Program.Fixed.desk ⟨0, 0⟩ 0, ⟨[], [], 0⟩, .init _, fun _ _ => none⟩)
    ⟨⟨rfl, nofun, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, nofun, nofun, rfl, ⟨nofun, nofun, fun _ => rfl, nofun⟩, fun _ _ => .inl fun _ => rfl, nofun⟩
    ok ht rfl ((Nat.zero_add _).trans_le (Played.crowd_length.trans_le ((card_le_univ _).trans ((Fintype.card_fin _).trans_le hn))))
    (Program.Witness.desk_zero (L := ⟨0, 0⟩) rfl) (Program.fits ..) (Program.Witness.plain (empty_subset _)) (fun _ _ _ _ _ => trivial)
    (Program.Witness.ends_exact ok ht (Program.fits ..) (Program.Witness.plain (empty_subset _)) (go _ _).1)
  obtain ⟨alone, p⟩ := Played.seen_opening (fun t _ => Program.fits _ t) (w := Program.Fixed.start ⟨0, 0⟩ (lone _))
    ⟨fun _ => nofun, fun _ => nofun, fun _ _ => nofun, fun _ _ => nofun⟩ (p () [])
  let s : Crs (Program.setup T N ∅ R) := lone fun k => Moulin.Engine.uncell fun c => cells (k, c)
  let own (i : Fin N) : Held := Program.held (Program.unlisted (out.held.map ((scene (rules T N ∅ R n) s task).share i (a i).σ)))
  let x : Party → Held := fun j => nth own j
  have whole : ∑ i, own i = d.whole := (go _ task).2 (scene (rules T N ∅ R n) s task) a rfl ⟨i, mem_univ i⟩ exact
  refine ⟨_, d, hd, bit, small, a, out, z, st, x, ?own, ?sum, fun j => outs j (mem_univ j), ended, fun v => p.mono fun x w r w' q => ⟨q.1, ?calm⟩,
    i, w, head, ?pass⟩
  case own =>
    exact fun i => (congrArg (nth own) (Nat.mod_eq_of_lt (i.2.trans_le hs.2.2.1))).trans (dif_pos i.2)
  case sum =>
    rw [← whole, ← Program.Witness.sum_nth hs.2.2.1 own, sum_filter]
    exact sum_congr rfl fun j _ => ite_eq_left_iff.2 fun l => (show nth own j = 0 from dif_neg l).symm
  case calm =>
    obtain ⟨_, m, -, rfl⟩ := q.2.sim (h' := ground h) (I := fun l t => l = [] ∧ t = (v, u))
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨m, rfl⟩; exact ⟨_, calm f m v, rfl, rfl⟩) _ ⟨rfl, rfl⟩
    exact m
  have m := Played.seen_lines alone (.inr fun b hb => by
    obtain ⟨b', hb', -, dg, -⟩ := (ended.2.2 0 i (Played.crowd_head head)).2.1
    cases Option.mem_unique hb hb'
    exact dg ▸ ended.1) (Program.Witness.walk_suffix (fun x _ _ _ m => by
      rcases x with (x | x | x) | x
      exacts [m.elim, m.2 ▸ List.suffix_rfl, m.2 ▸ List.suffix_cons .., m.2.2 ▸ List.suffix_rfl]) (pass () ())).2
  obtain ⟨_, m, rfl⟩ := m.sim (h' := ground h) (I := fun l t => t = (((named J, l.map fun _ => (named J, entered T N F J.late x)), []), u)) (by
    rintro z l r l' _ rfl ⟨m, suffix⟩
    by_cases q : l' = l
    · subst q; exact ⟨_, calm f m _, rfl⟩
    rcases z with (x | ⟨ex, d⟩ | ⟨v, e'⟩) | y
    · exact m.elim
    · exact (q m.2).elim
    · obtain ⟨rfl, rfl⟩ := m
      cases (List.suffix_cons_iff.1 suffix).resolve_right (by simp)
      refine ⟨_, ?_, rfl⟩
      show Walk h (Prog.via _ ((Program.rest (many J.late T N ∅ (fun _ => True) F Q) T N ∅ R).handOver () e _)) _ _ _
      rw [Engine.Rest.handOver, if_pos (by exact te ▸ rfl)]
      simp only [Program.rest, many, List.map_nil, List.length_nil, List.lookup_nil, hQ, and_self, if_true]
      rw [show (fun i => Program.held (Program.unlisted ((Engine.honestPart e).shares i))) = _ from funext fun i => by
        have : i ∈ task.old \ (Program.setup T N ∅ R).C := by simp [task, Moulin.Engine.Task.old]
        rw [show (Engine.honestPart e).shares i = e.shares i from if_pos (te ▸ this), shares i this]]
      exact .ret _ _
    · exact (q m.2.2.2).elim) _ rfl
  exact m

/-! ## Rounds 23 to 32 -/
variable (J F Q) in
def inward : (x : Call J.late T N F ⊕ Names) → Played.Player (J.face (fun _ => True) F Q) J.engine (Tamper.Named (Call.Ans J.late T N F) Names x)
  | .inl x => .ask (.inl (.base (.inl (.within (named J) x)))) fun r => .ret (r.join.getD (lastRounds.idle J F x))
  | .inr _ => pure ()
/-- The last rounds are a path under any host that follows the later game, from a state in which the parties wait with true rows. -/
theorem last_rounds (hs : Program.Sized T N ∅) (q : Quiet c) (f : Feeds c k h u) (past) {x : Party → Held} {d} (hd : d ∈ Whole.Drawn.law.support)
    (bit : d.made.bit = 1) (small : ∀ p, 2 * |d.made.value p| < Checks.P') (sum : ∑ j with j.val < N, x j = d.whole) (keys : Party → Party → Key)
    {y₀ : (wire J.late T N ∅ (fun _ => True) F).S} (seats : ∀ i, (y₀.1.1 i).me = i ∧ (y₀.1.1 i).round ≤ 22 ∧
      (i.val < N → y₀.1.1 i = (entered T N F J.late x).1.1 i)) (rest : y₀.1.2 = (entered T N F J.late x).1.2 ∧ ∀ i, y₀.2.vowed i = none)
    {σ : Type} {H : MoulinUnaided.Played.Host (Asking (J.face (fun _ => True) F Q) J.engine) σ} {I : _ → σ → Prop}
    (other : ∀ z y r y' v, Going (.inl z) → I y v → Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer z y) () (r, y') () →
      ∃ v', H (.inl (.base (.inl (.within (named J) z)))) v (some (some r)) v' ∧ I y' v')
    (first : ∀ i y r y' v, I y v → Walk (near (path J c k past x d)) ((wire J.late T N ∅ (fun _ => True) F).answer
      (.inr (.inr (.inr (i, .begin (named J) past (fun _ => some i) (keys i))))) y) () (r, y') () → ∀ a b c d,
      ∃ v' o, H (.inl (ordered J (fun _ => True) F Q (named J) i (.begin a b c d))) v o v' ∧ o.join.join = r ∧ I y' v')
    {v₀} (i₀ : I y₀ v₀) (msg) : ∃ a y v, Walk H (lastRounds J F Q msg) v₀ a v ∧ I y v ∧ ∀ l τ,
      Walk h ((· = true) <$> ((Next J F Q).last a ((l, [(named J, y)]), τ)).via fun y => .ask (.inl y) .ret) u True u := by
  obtain ⟨a, y, v, m, i, last⟩ := late (W := path J c k past x d) (tied J c k hs q _ sum) rfl rfl bit (Relay.Rates.sizes T N ∅ small ..) hd keys
    (y₀ := y₀) ⟨congrArg (·.1.log.events) rest.1, fun i l => ⟨(seats i).2.2 l, fun n => absurd rfl n, rest.2 i, nofun⟩⟩
    (fun i => ⟨fun l => absurd (l.trans (seats i).2.1) (by decide), fun l => absurd (l.trans (seats i).2.1) (by decide)⟩) (fun i => (seats i).1)
    (H := fun x v r v' => Walk H (inward J F Q x) v r v') (fun _ _ => .ret _ _)
    (fun z y r y' v go i m => (other z y r y' v go i m).imp fun _ p => ⟨.ask _ _ p.1 (.ret _ _), p.2⟩) (fun j y r y' v i m => by
      exact (first j y r y' v i m ..).imp fun v' ⟨o, p, e, i'⟩ => ⟨.ask o _ p (e ▸ by rcases o with _ | _ | _ <;> exact .ret _ _), i'⟩) i₀ msg
  exact ⟨a, y, v, Eq.mpr (congrArg (fun g => Walk H (Prog.via g _) v₀ a v) (funext fun z => by cases z <;> rfl)) m.via, i, fun _ _ => last_step f last⟩
end Graupel.Keygen.Links.Control
