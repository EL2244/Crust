import Graupel.Keygen.Joins.Witness.OwnSteps
import Graupel.Keygen.Links.Witness.JoinedRows
/-! # The relay is a path of the game in which each party passes its own last echo -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Control
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins Links.Many
open Keygen.Joins.Control (Closer)
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Played (Walk)
open MoulinUnaided.EngineWire.Played (Ended crowd move)
open Moulin.Engine (Crs scene)
open Program (rules)
open Links.Control (task named Serves Quiet honest_all bought_nil carry walk_constants)
attribute [local irreducible] Program.layout Program.held Played.round
variable {T N R : ℕ} {J : Joint (Program.setup T N ∅ R)} {α : Type} {F : After J.late.Hist α} {Q n : ℕ} {c : Coins} {k : Fin N × Fin N → Key}
  {X U β : Type} {RX : X → Type} {u : U} {h : Below J F Q RX U} {s : Crs (Program.setup T N ∅ R)} {x : Party → Held}

theorem passes_eq (p y) : eachPasses J F Q p y = Played.opening J.wider task 0 s (rules T N ∅ R n) 21 >>= fun z =>
    Played.turn (crowd task) none (fun c i => move (.pass c () (Witness.tagsFor task z.y i))) >>= fun _ => lastRounds J F Q p := by
  simp only [eachPasses, Played.opening, bought_nil, LawfulMonad.bind_assoc, if_neg (honest_all _)]
  exact congrArg (_ >>= fun _ => Played.turn _ none · >>= _) (funext fun c => by rw [Nat.zero_add]; rfl)
variable (J x)
/-- The session once the parties in D have taken their rows. -/
def seatedBy (D : Party → Prop) : Sitting J.late :=
  ((fun i => if D i then { Seat.blank i with held := x i, round := 22 } else Seat.blank i, fun _ => none), ⟨fun _ _ => none, 0, fun _ => none⟩)
/-- The parties in D have passed on the replies cs. -/
def Passed (cs : List J.late.Past) (D : Party → Prop) (l : List (J.late.Name × Sitting J.late))
    (p : J.late.Name × Party → Option (List J.late.Past)) : Prop :=
  (∀ i, p (named J, i) = if D i then some cs else none) ∧ (l = [] ∧ (∀ i, ¬ D i) ∨ l = [(named J, seatedBy J x D)])
variable {J x}
theorem Passed.next (hQ : 0 < Q) {cs D l p} (e : Passed J x cs D l p) (i) :
    Passed J x cs (fun j => j = i ∨ D j) (Own.seat J Q (named J) i (x i) l) (update p (named J, i) cs) := by
  refine ⟨fun j => ?_, .inr ?_⟩
  · by_cases c : j = i
    · rw [c, update_self, if_pos (.inl rfl)]
    · rw [update_of_ne fun q => c (Prod.mk.inj q).2, e.1]; simp only [c, false_or]
  have seats : update (seatedBy J x D).1.1 i { (seatedBy J x D).1.1 i with held := x i, round := 22 } =
      (seatedBy J x fun j => j = i ∨ D j).1.1 := funext fun j => by
    by_cases c : j = i
    · subst c; simp only [update_self, seatedBy, true_or, if_true]; split_ifs <;> rfl
    · simp only [update_of_ne c, seatedBy, c, false_or]
  rcases e.2 with ⟨rfl, none⟩ | rfl
  · have blank : (seatedBy J x D).1.1 = Seat.blank := funext fun j => if_neg (none j)
    rw [blank] at seats
    simp only [Own.seat, Sitting.first, List.lookup_nil, List.length_nil, hQ, and_self, if_true, List.nil_append, List.map_singleton, seats]
    rfl
  · simp only [Own.seat, List.lookup_cons_self, reduceCtorEq, false_and, if_false, List.map_singleton, if_true, seats]
    rfl
variable (n h s) in
abbrev owning : MoulinUnaided.Played.Host (Asking (face J (fun _ => True) F Q) J.engine) (Own.State J (fun _ => True) F Q × U) := fun x =>
  MoulinUnaided.Played.atop h (Own.host J (fun _ => True) F Q ⟨0, 0⟩ n s) (.inl x)
theorem own_passes (hQ : 0 < Q) (hN : N ≤ 128) (f : Feeds c k h u) {a out z st l₀} (outs : ∀ j, (a j).out = some out)
    (own : ∀ i : Fin N, x (.ofNat 128 i) = Program.held (Program.unlisted (out.held.map ((scene (rules T N ∅ R n) s task).share i (a i).σ))))
    (ended : Ended (F := face J (fun _ => True) F Q) ⟨J.wider, rules T N ∅ R n, ⟨0, 0⟩, s, fun y => J.wider.F (k y.1.2) y.2, fun _ => True⟩
      task 0 a z st) : ∀ (runs : List (Fin N × ℕ)) D l p, (runs.map (·.1)).Nodup →
    (∀ y ∈ runs, (crowd (task (T := T) (R := R)))[y.2]? = some y.1 ∧ ¬ D (.ofNat 128 y.1)) → Passed J x z.cs D l p →
    ∃ v l' p', Walk (owning n h s) (runs.mapM fun y => move (.pass y.2 () (Witness.tagsFor task z.y y.1))) (((st.whole, (l₀, l), []), p), u) v
      (((st.whole, (l₀, l'), []), p'), u) ∧ Passed J x z.cs (fun i => (∃ y ∈ runs, i = .ofNat 128 y.1) ∨ D i) l' p'
  | [], D, l, p, _, _, e => ⟨_, l, p, .ret _ _, by simpa using e⟩
  | (i, m) :: runs, D, l, p, apart, fresh, e => by
    obtain ⟨v, l', p', rest, e'⟩ := own_passes hQ hN f (l₀ := l₀) outs own ended runs _ _ _ (List.nodup_cons.1 apart).2 (fun y hy =>
      ⟨(fresh y (.tail _ hy)).1, fun q => q.elim (fun q => (List.nodup_cons.1 apart).1 (List.mem_map.2 ⟨y, hy, Fin.ext (by
        have := congrArg Fin.val q
        simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (y.1.2.trans_le hN), Nat.mod_eq_of_lt (i.2.trans_le hN)] using this)⟩))
        (fresh y (.tail _ hy)).2⟩) (e.next hQ (.ofNat 128 i))
    refine ⟨some () :: v, l', p', ?_, by simpa only [List.exists_mem_cons_iff, or_assoc, or_left_comm] using e'⟩
    rw [List.mapM_cons]
    refine Walk.bind (.ask (some ()) _ ?_ (.ret _ _)) (rest.bind (.ret _ _))
    obtain ⟨-, ⟨b, hb, party, dg, kept⟩, tags⟩ := ended.2.2 m i (fresh _ (.head _)).1
    have name : nameOf (task, z.cs) = named J := ended.2.1
    simp only [owning, MoulinUnaided.Played.atop, Own.host, show st.whole.2.2.1.runs[m]? = some b from Nat.zero_add m ▸ hb, kept, outs, party, dg, name,
      Option.bind_some, Option.map_some, ← own]
    rw [if_pos ⟨rfl, rfl, (e.1 _).trans (if_neg (fresh _ (.head _)).2)⟩]
    refine (Walk.mapM (v := fun _ => True) _ fun j hj => ?_).bind (by rw [if_pos (by simp)]; exact .ret _ _)
    have ne := ne_of_mem_erase ((mem_sort _).1 hj)
    rw [Own.expected, if_neg (honest_all j), tags j (mem_erase.2 ⟨ne, mem_union_left _ (mem_univ j)⟩), Played.fl,
      if_neg fun q => q.elim (honest_all _) (honest_all _)]
    exact .ask _ u (f.early (i, .inl _) ((congrArg id (Apart.nameOf_between j i _)).trans name) (min_lt_max.2 ne))
      (Eq.mpr (congrArg (Walk _ _ _ · _) (eq_self _).symm) (.ret _ _))
/-- After further calls p, the relay is a path of the game. -/
theorem core (hs : Program.Sized T N ∅) (hQ : 0 < Q) (hn : N ≤ n) {w} (sure : Keygen.Joins.Control.SureAll F N w) {h} {u₀ u : U} (q : Quiet c)
    (serves : Serves J h u c k) (p : Prog _ (Two (Asking (face J (fun _ => True) F Q) J.engine) RX) β) (a)
    (pre : Walk (fun | .inl _ => fun _ _ _ => False | .inr z => h (.inl (.inr z))) p u₀ a u) :
    Walk h (Own.reading ⟨0, 0⟩ n fun y => p >>= fun _ => (eachPasses J F Q w y).via fun x => .ask (.inl x) .ret) u₀ True u := by
  let H : Below J F Q RX U := fun y a r b => Walk h (route J F Q y) a r b
  have f : Feeds c k H u := feeds serves
  obtain ⟨y, d, hd, bit, small, kept, out, z, st, x, own, sum, outs, ended, opening⟩ := opened_path (n := n) Links.Control.rows hs hn f
  let s : Crs (Program.setup T N ∅ R) := Engine.Witness.Small.lone y
  obtain ⟨_, l, passed, pass, e⟩ := own_passes (l₀ := (J.late.neN.default, none, F.init)) hQ hs.2.2.1 f outs own ended (crowd task).zipIdx
    (fun _ => False) [] (fun _ => none) (by rw [List.zipIdx_map_fst]; exact Played.crowd_nodup) (fun y hy => ⟨List.mem_zipIdx_iff_getElem?.1 hy, id⟩)
    ⟨fun _ => (if_neg id).symm, .inl ⟨rfl, fun _ => id⟩⟩
  have all (i : Party) : (∃ y ∈ (crowd (task (T := T) (N := N) (R := R))).zipIdx, i = .ofNat 128 y.1) ∨ False ↔ i.val < N := by
    refine (or_iff_left id).trans ⟨fun ⟨y, _, e⟩ => e ▸ (Nat.mod_le ..).trans_lt y.1.2, fun l => ?_⟩
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ((Played.mem_crowd (t := task) (j := ⟨i, l⟩)).2
      (mem_sdiff.2 ⟨mem_union_left _ (mem_univ _), honest_all _⟩))
    exact ⟨(⟨i, l⟩, m), List.mem_zipIdx_iff_getElem?.2 hm, Fin.ext (Nat.mod_eq_of_lt i.2).symm⟩
  rw [funext fun i => propext (all i)] at e
  obtain rfl := e.2.resolve_left fun q => q.2 0 (hs.2.2.2.trans_le hs.2.1)
  let y₀ := seatedBy J x fun i => i.val < N
  have low (i) : (y₀.1.1 i).me = i ∧ (y₀.1.1 i).round ≤ 22 ∧ (i.val < N → y₀.1.1 i = { Seat.blank i with held := x i, round := 22 }) := by
    simp only [y₀, seatedBy]; split_ifs with l; exacts [⟨rfl, le_rfl, fun _ => rfl⟩, ⟨rfl, Nat.le_succ _, fun c => absurd c l⟩]
  obtain ⟨r, y', _, m, ⟨o, owns, rfl⟩, last⟩ := last_rounds (Q := Q) (c := c) (k := k) hs q (closingReply :: z.cs) hd bit small sum
    (fun i j => if h : i.val < N ∧ j.val < N then st.whole.2.2.2.1.1 (keyOf (named J) ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
    (y₀ := ((y₀.1.1, y₀.1.2, F.init), y₀.2)) low ⟨rfl, fun _ => rfl⟩ (H := owning n H s)
    (I := fun y v => ∃ o, Owns o y ∧ v = (((st.whole, lain J.late.neN.default o y, []), passed), u)) (by
      rintro x y r y' _ ⟨o, owns, rfl⟩ m
      obtain ⟨owns, m⟩ := later_step (n := n) (s := s) f owns m
      refine ⟨_, ?_, o, owns, rfl⟩
      exact (to_hosted m).map _) (by
      rintro x y r y' _ go ⟨o, owns, rfl⟩ m
      obtain ⟨o, owns, m⟩ := within_step (n := n) (s := s) f (by rcases x with x | x | ⟨i, _ | _⟩ <;> first | exact go.elim | trivial) owns m
      refine ⟨_, ?_, o, owns, rfl⟩
      rcases x with x | x | ⟨i, _ | _⟩ <;> first | exact go.elim | exact (to_hosted m).map _) (by
      rintro i y r y' _ ⟨o, owns, rfl⟩ m _ _ _ _
      by_cases l : i.val < N
      · obtain ⟨o, owns, m⟩ := within_step (n := n) (s := s) f (by exact rfl) owns m
        refine ⟨_, some (some r), ?_, rfl, o, owns, rfl⟩
        simp only [owning, MoulinUnaided.Played.atop, ordered, Own.host, e.1, if_pos l]
        exact (to_hosted m).map _
      · simp only [wire, front, if_pos (mt Links.Relay.mem_all.1 l)] at m
        cases m
        refine ⟨_, some none, ?_, rfl, o, owns, rfl⟩
        simp only [owning, MoulinUnaided.Played.atop, ordered, Own.host, e.1, if_neg l]
        exact .ret _ _) ⟨none, ⟨nofun, fun ⟨i, e⟩ => absurd (e ▸ (low i).2.1) (by decide)⟩, rfl⟩ sure
  let start : Own.State J (fun _ => True) F Q := ((Program.Fixed.start ⟨0, 0⟩ s, ((J.late.neN.default, none, F.init), []), []), fun _ => none)
  refine Eq.mpr (congrArg (fun g => Walk h (Prog.via g _) u₀ True _) (?_ : _ = route J F Q)) (Walk.via ?_)
  · funext y; rcases y with (_ | _ | _) | _ | _ <;> rfl
  refine (walk_constants y).bind (Walk.bind (h := H) (Walk.serve (u := (start, u₀))
    (u' := (((st.whole, _), passed), u)) (a := r) ?_) (last_step (l := J.late.neN.default) (τ := []) f owns last))
  refine Walk.bind (a := a) (s' := (start, u)) ?_ (Walk.via (Walk.mono (h := owning n H s) (fun x t r t' m => .ask r t' m (.ret _ _)) ?_))
  · refine carry (fun t => (start, t)) pre ?_
    rintro (z | z) t r t' m
    exacts [m.elim, Walk.ask r t' (Walk.ask r t' m (.ret _ _)) (.ret _ _)]
  rw [passes_eq (s := s) (n := n)]
  refine Walk.bind (carry (fun w => (((w, start.1.2), start.2), u)) (opening start.1.2) ?_) (Walk.bind (pass.map _) m)
  rintro ((_ | _ | _ | _ | _ | _ | _) | _) w r w' ⟨during, m⟩ <;> first | exact during.elim | exact (to_hosted m).map _
end Graupel.Keygen.Links.Joins.Control
