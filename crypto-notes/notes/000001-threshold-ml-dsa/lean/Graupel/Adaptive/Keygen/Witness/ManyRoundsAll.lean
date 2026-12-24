import Graupel.Adaptive.Keygen.Witness.ManyRoundsBase
/-! # Many key generations on real messages: the last echoes, the later rounds and the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Control
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map sure_serve_bind chance_pos)
open Graupel.Keygen.Links.Many (asks_each)
open Graupel.Keygen.Links.Relay (Walk)
open Graupel.Keygen.Whole (Names)
open Moulin.Engine (Crs Coins)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve may_each Course Stop landed)
open Rounds (Nonces Tag Message rows unread cells)
open Rounds.Control (Ground Pot pot Sits odd lateOn sure_cells)
open Wire.Control (At)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E} {n Q : ℕ} {α : Type}
  {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z} {s : Crs (Base N)}

/-! ## The last echoes -/
theorem may_tested (zero : ∀ x, g (.inr x) = 0) (u C l i e d x) :
    May g ((Rounds.tested (own T J F s).tag C l i e d x 0).serve (base T F Q) u) (· = (True, u)) := by
  refine may_serve (may_mono (may_each (I := fun _ y => y = u) (P := fun _ a _ => a) (fun j y q => ?_) rfl) fun r q =>
    Prod.ext (eq_true q.2) q.1)
  split_ifs
  exacts [⟨q, zero _, fun _ _ _ => id⟩, ⟨q, trivial, fun _ _ _ => id⟩]
/-- The one session a, or no session yet. -/
def Holds (a : Nonces N) (l : List (Nonces N × Stage T J F)) (v : Stage T J F) : Prop := l = [(a, v)] ∨ l = [] ∧ v = fresh T J F []
theorem placed_one {a l v} (h : Holds (T := T) (J := J) (F := F) a l v) (one : 1 ≤ Q) (f) : placed Q l a (fresh T J F []) f = [(a, f v)] := by
  rcases h with rfl | ⟨rfl, rfl⟩ <;> simp [placed, List.lookup, show 0 < Q from one]
theorem may_passes (zero : ∀ x, g (.inr x) = 0) (most : N ≤ 128) (pos : 0 < N) (one : 1 ≤ Q) {r : ℕ → Seat N → Stop (Base N) (Option (Net.Ends N))} {τ a}
    (h : Course s r τ a) {d} {m : Seat N → Message N} (ne : d ≠ []) {u z b} {x : Seat N → List ℕ} {xs : Seat N → List (Moulin.Engine.Got (Base N))}
    (ready : ∀ j, Sits s u j d (r 21 j) (x j) (xs j)) (tags : ∀ j, (m j).tags = 0) :
    let name : Nonces N := fun _ => .inl 0
    May g (((each N fun j => Rounds.Control.move T J F (.pass j 0 fun k => (m k).tags j)).via (lifted T J F name)).serve (top T F Q n s)
      (⟨u, fun _ _ => none, fun _ _ => False, ∅⟩, (b, [], []), z)) fun w => ∃ b v, w.2.2.1 = (b, [], [(name, v)]) ∧ v.2.2 = (fresh T J F []).2.2 ∧
      (∀ i : Party, N ≤ i.val → w.2.1.went i name = none) ∧ ∀ j : Seat N, (∃ l, w.2.1.went j.party name = some (l, d) ∧ l.names = default) ∧
        v.2.1 j.party = { Keygen.Links.Seat.blank j.party with held := rows s j (a j), round := 22 } := by
  intro name
  rw [Common.via_each]
  refine may_mono (may_each (I := fun k w => w.1.fallen = ∅ ∧ w.1.front = u ∧ w.2.1.2.1 = [] ∧ (∀ j : Seat N, k ≤ j.val → ¬ w.1.gone j 0) ∧
      ∃ v, Holds name w.2.1.2.2 v ∧ (0 < k → w.2.1.2.2 = [(name, v)]) ∧ v.2.2 = (fresh T J F []).2.2 ∧
      ∀ i : Party, k ≤ i.val → w.1.went i name = none ∧ v.2.1 i = Keygen.Links.Seat.blank i)
    (P := fun (j : Seat N) _ w => (∃ l, w.1.went j.party name = some (l, d) ∧ l.names = default) ∧ ∃ v, w.2.1.2.2 = [(name, v)] ∧
      v.2.1 j.party = { Keygen.Links.Seat.blank j.party with held := rows s j (a j), round := 22 }) ?_
    ⟨rfl, rfl, rfl, fun _ _ => id, _, .inr ⟨rfl, rfl⟩, nofun, rfl, fun _ _ => ⟨rfl, rfl⟩⟩) ?_
  swap
  · rintro ⟨_, k, ⟨b, L, l⟩, z⟩ ⟨⟨-, -, rfl, -, v, -, e, same, rest⟩, all⟩
    obtain rfl := e pos
    exact ⟨b, v, rfl, same, fun i lt => (rest i lt).1, fun j => ⟨(all j).1, by obtain ⟨_, e, q⟩ := (all j).2; cases e; exact q⟩⟩
  rintro j ⟨⟨u', went, gone, _⟩, ⟨b, L, l⟩, z⟩ ⟨rfl, same', rfl, stay, v, held, -, same, rest⟩
  obtain rfl : u = u' := same'.symm
  have val := Net.Control.party_val most j
  obtain ⟨new, seat⟩ := rest (Seat.party j) val.ge
  dsimp only at new seat same rest stay held
  have run : u.world.runs j = _ := (ready j).run
  rw [Rounds.Control.move, Common.via_call, lifted, move, serve_call, top]
  refine may_bind ?_
  simp only [ownMoves, moves, run, h.last, landed, List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.elim_some,
    show (u.lines j 0).nonces = some name from (ready j).nonces, show (fun k => (m k).tags j) = 0 from funext fun k => congrFun (tags k) j]
  rw [if_neg (by simpa using stay j le_rfl)]
  refine may_serve (may_mono (may_tested zero ..) ?_)
  rintro _ rfl
  rw [if_neg (not_not.2 trivial)]
  have good : seated [] (Seat.party j) (rows s j (a j)) v =
      (v.1, update v.2.1 (Seat.party j) { v.2.1 (Seat.party j) with held := rows s j (a j), round := 22 }, v.2.2) :=
    if_pos ⟨Plays.mem_honest.2 ⟨val.trans_lt j.2, by simp⟩, by rw [seat]; rfl⟩
  have put : placed Q l name (fresh T J F []) (if some (Seat.party j) = none then id else seated [] (Seat.party j) (rows s j (a j))) = _ :=
    (placed_one held one _).trans (by rw [if_neg nofun, good])
  refine ⟨⟨rfl, rfl, rfl, fun k lt q => q.elim (stay k (by omega)) fun q => by rw [q.1] at lt; omega, _, .inl put, fun _ => put, same, fun i lt => ?_⟩,
    ⟨⟨_, (congrFun (update_self ..) _).trans (update_self ..), (ready j).names ne⟩, _, put, (update_self ..).trans (by rw [seat])⟩, fun k _ ne q => ?_⟩
  · have ne : i ≠ Seat.party j := fun e => by subst e; omega
    exact ⟨(congrFun (update_of_ne ne ..) _).trans (rest i (by omega)).1, (update_of_ne ne ..).trans (rest i (by omega)).2⟩
  · have ne' := (Net.Control.party_inj most).ne ne
    obtain ⟨⟨x, e₁, e₂⟩, v', e, q⟩ := q
    refine ⟨⟨x, (congrFun (update_of_ne ne' ..) _).trans e₁, e₂⟩, _, put, (update_of_ne ne' ..).trans ?_⟩
    rcases held with e' | ⟨e', -⟩ <;> cases e.symm.trans e'
    exact q

/-! ## The later rounds pass through -/
theorem shared_eq {x : Wire.Call J.late T N F} (sh : Shared x) {v v' : Stage T J F} (e : fallen T N F v.2.2.2.1 = fallen T N F v'.2.2.2.1) :
    Wire.answer J.late T N (fun _ => True) F (.inl x) v = (fun r => (r.1, v)) <$> Wire.answer J.late T N (fun _ => True) F (.inl x) v' := by
  obtain ⟨b, t, w, k, l⟩ := v
  obtain ⟨b', t', w', k', l'⟩ := v'
  rcases x with (z | _ | _ | _) | z | z | _ | _ | z | _ <;> try exact sh.elim
  · rw [Wire.answer, Wire.answer, if_pos (by trivial), if_pos (by trivial)]; rfl
  · rfl
  · rfl
  · simp only [Wire.answer, show fallen T N F k = fallen T N F k' from e]
    split_ifs <;> rfl
theorem sure_leaves {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ih _ (h _)
theorem sure_among (x : Among T J F) {H z P} (h : Sure (fun x => g (.inl x)) (halls T J (fun _ => True) F Q none x H) P) :
    Sure g ((call (R := Two (Among.Ans T J F) (Rounds.Below.Ans J)) (.inl x)).serve (base T F Q) (H, z)) fun r => P (r.1, r.2.1) ∧ r.2.2 = z :=
  (congrArg (Sure g · _) (serve_call ..)).mpr (sure_map.2 (sure_cells h))
theorem sure_late {a d} {went : Party → Nonces N → _} (gone : ∀ i : Party, if i.val < N then ∃ l, went i a = some (l, d) ∧ l.names = default
    else went i a = none) {z} {p : Wire.Control.Player J.late T N F α} (even : Law.Calls (odd ∅ a d) p 0) {u : Desk J} (same : u.went = went)
    {b L v P} (once : L.Nodup) (fell : fallen T N F v.2.2.2.1 = L.toFinset)
    (h : Sure (fun x => g (.inl x)) (p.serve (Wire.answer J.late T N (fun _ => True) F) v) P) :
    Sure g (((p.via lateOn).via (lifted T J F a)).serve (top T F Q n s) (u, (b, L, [(a, v)]), z)) fun r =>
      ∃ L v, r.2.2.1 = (b, L, [(a, v)]) ∧ P (r.1, v) ∧ r.2.2.2 = z := by
  induction p generalizing u v L with
  | ret a => exact ⟨_, _, rfl, h, rfl⟩
  | draw q k ih => exact fun b m => ih b (even b m) same once fell (h b m)
  | ask x k ih =>
    rcases x with x | x
    swap; · cases even.1
    replace h := sure_bind.1 h
    have next (y u L v) (same : u.went = went) := @ih y (Law.calls_mono (even.2 y) (Nat.zero_sub _).le) u same L v
    have inside (x : Wire.Call J.late T N F) (fits : Fits a x) {P} (h : Sure (fun x => g (.inl x))
        (Wire.answer J.late T N (fun _ => True) F (.inl x) v) P) : Sure (fun x => g (.inl x))
        (halls T J (fun _ => True) F Q none (.within a x) (b, L, [(a, v)])) fun r => ∃ y v', r = (some y, b, L, [(a, v')]) ∧ P (y, v') ∧
          fallen T N F v'.2.2.2.1 = L.toFinset := by
      by_cases sh : Shared x
      · rw [halls, if_pos sh]
        rw [shared_eq sh (fell.trans (fallen_fresh L).symm)] at h
        exact sure_map.2 ((sure_map.1 h).mono fun r q => ⟨_, v, rfl, q, fell⟩)
      · have still := sure_leaves (g := fun x => g (.inl x)) (Rounds.answer_still (loads := fun _ => True) (x := x) (by rintro i rfl; exact fits) v)
        simp only [halls, if_neg sh, List.lookup, beq_self_eq_true, Option.filter_some, fits, decide_true, if_true, Option.elim_some,
          List.map_cons, List.map_nil]
        exact sure_map.2 ((h.and still).mono fun r q => ⟨_, _, rfl, q.1, q.2.1.trans fell⟩)
    refine sure_serve_bind.2 ?_
    rcases x with x | x | x | ⟨i, ⟨a', d', k', keys⟩ | _⟩ | i | x | _
    case seat => cases even.1
    case fall =>
      obtain ⟨f, t, w, c, l⟩ := v
      rw [Rounds.answer_fall] at h
      rw [lifted, serve_map, move, serve_call, top]
      refine sure_map.2 (sure_map.2 ?_)
      simp only [ownMoves, moves, serve_map]
      have iff : (Many.Falls T N L i ∧ some i ≠ none) ↔ i.val < N ∧ #(fallen T N F c) + 1 < T ∧ i ∉ fallen T N F c := by
        rw [show fallen T N F c = _ from fell, List.toFinset_card_of_nodup once, List.mem_toFinset, Many.Falls]; simp; tauto
      refine sure_map.2 ((sure_among (.fall i) (P := fun r => r = if Many.Falls T N L i ∧ some i ≠ none then
        (some [shown i (f, t, w, c, l)], b, i :: L, [(a, ManyRounds.fell i (f, t, w, c, l))]) else (none, b, L, [(a, f, t, w, c, l)])) (H := (b, L, [(a, f, t, w, c, l)])) (by exact rfl)).mono ?_)
      rintro ⟨y, H, _⟩ ⟨e, rfl⟩
      split_ifs at e h with q q' q'
      · cases e
        exact next _ _ _ _ same (List.nodup_cons.2 ⟨q.1.2.1, once⟩) ((One.fallen_corrupt ..).trans (by rw [List.toFinset_cons]; exact congrArg _ fell)) h
      · exact absurd (iff.1 q) q'
      · exact absurd (iff.2 q') q
      · cases e; exact next _ _ _ _ same once fell h
    case order.begin =>
      obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ d' = d ∧ k' = default := by simpa [odd] using even.1
      have := gone i
      rw [lifted, serve_map, move, serve_call, top]
      rotate_left; · nofun
      refine sure_map.2 (sure_map.2 ?_)
      simp only [ownMoves, moves, same]
      split_ifs at this with lt
      · obtain ⟨l, e, e₂⟩ := this
        rw [e, Option.elim_some, e₂, serve_map]
        refine sure_map.2 ((sure_among _ (inside _ (by exact rfl) h)).mono ?_)
        rintro ⟨_, _, _⟩ ⟨⟨y, v', e, q, f⟩, rfl⟩
        cases e; exact next _ _ _ _ same once f q
      · obtain ⟨f, t, w, c, l⟩ := v
        rw [this]
        simp only [Wire.answer] at h
        rw [if_pos fun m => lt (mem_filter.1 m).2.1] at h
        exact next _ _ _ _ same once fell h
    all_goals
      rw [lifted, serve_map, move, serve_call, top]
      rotate_left; · nofun
      refine sure_map.2 (sure_map.2 ?_)
      simp only [ownMoves, moves, serve_map]
      refine sure_map.2 ((sure_among _ (inside _ (by exact trivial) h)).mono ?_)
      rintro ⟨_, _, _⟩ ⟨⟨y, v', e, q, f⟩, rfl⟩
      cases e; exact next _ _ _ _ same once f q

/-! ## The claims -/
theorem early_starts : Keygen.Links.Many.Asks Early (Rounds.Control.starts T J F) :=
  Keygen.Links.Many.Asks.bind (asks_each fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ =>
    Keygen.Links.Many.Asks.map (asks_each fun _ => by exact ⟨trivial, fun _ => trivial⟩)
theorem early_rounds (l : List ℕ) (z) : Keygen.Links.Many.Asks Early (l.foldlM (Rounds.Control.replying T J F ∅) z) := by
  induction l generalizing z with
  | nil => trivial
  | cons x l ih =>
    rw [List.foldlM_cons]
    refine Keygen.Links.Many.Asks.bind (p := Rounds.Control.replying T J F ∅ z x) (Keygen.Links.Many.Asks.bind ?_ fun _ =>
      Keygen.Links.Many.Asks.bind (asks_each fun j => Keygen.Links.Many.Only.ite (fun m => absurd m (notMem_empty _)) fun _ =>
        ⟨trivial, fun _ => trivial⟩) fun _ => trivial) ih
    cases Net.Control.opens x
    · trivial
    · refine Keygen.Links.Many.Asks.bind (asks_each fun k => ?_) fun _ => ⟨trivial, fun _ => trivial⟩
      exact ⟨trivial, fun _ => trivial⟩
theorem early_falls (z) : Keygen.Links.Many.Asks Early (Rounds.Control.falls T J F s ∅ z) :=
  Keygen.Links.Many.Asks.map (asks_each fun _ => Keygen.Links.Many.Only.ite (fun _ => trivial) fun m => absurd (notMem_empty _) m)
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem reached : Reached := fun T N J E F c n Q when msg two room most one cap skip few => by
  obtain ⟨s, hs, r, τ, a, h, d, hd, bit, small, sum⟩ := Net.Control.course (two.trans room) most
  obtain ⟨q, quiet⟩ := Keygen.Links.Control.quiet
  let g := Rounds.Control.simple (J := J) q
  let v₀ := fresh T J F []
  have early : Wire.Control.down when N 24 0 = ∅ := Finset.ext fun i => by
    have := (skip i).1; rw [Wire.Control.mem_down]; simp only [notMem_empty, iff_false]; omega
  refine chance_pos _ (Rounds.Control.simple_mem q) (may_bind (Rounds.Control.may_crs hs ?_))
  rw [serve_seq, flat, embedded, serve_map, Rounds.Control.forging]
  simp only [filter_false, (skip _).1, and_false, if_false, Nat.sub_self, List.range'_zero, List.foldlM_nil, pure_bind]
  rw [Common.via_bind]
  refine may_bind (may_bind (may_bind (may_serve (may_mono (may_early (u := .start J) (v := v₀) early_starts
    (Rounds.Control.may_starts h one ⟨nofun, nofun, fun _ => rfl, nofun⟩)) ?_))))
  rintro ⟨m, ⟨u, _, _, _⟩, _, z⟩ ⟨rfl, ⟨⟩, calm, ready⟩
  rw [Common.via_bind, List.range_eq_range']
  refine may_serve (may_mono (may_early (u := ⟨u, _, _, ∅⟩) (v := v₀) (early_rounds ..)
    (Rounds.Control.may_rounds (fun _ => rfl) h (by simp) 21 0 _ _ le_rfl calm ready)) ?_)
  rintro ⟨m, ⟨u, _, _, _⟩, _, z⟩ ⟨rfl, ⟨⟩, calm, ready⟩
  dsimp only at calm ready
  rw [Common.via_bind]
  refine may_serve (may_mono (may_early (u := ⟨u, _, _, ∅⟩) (v := v₀) (early_falls m) (Rounds.Control.may_falls (S := ∅) most (by simp; omega)
    (fallen_fresh []) (fun _ m => absurd m List.not_mem_nil) calm ready)) ?_)
  rintro ⟨m, ⟨u, _, _, _⟩, _, z⟩ ⟨rfl, ⟨⟩, -, -, ready, -⟩
  rw [Common.via_bind]
  let l := m.d
  refine may_serve (may_mono (may_passes (fun _ => rfl) most (by omega) cap h (fun e => by have := ready.len; rw [e] at this; cases this)
    (fun j => ready.sits j (notMem_empty j)) fun j => (ready.said j).tags) ?_)
  rintro ⟨_, k, _, z⟩ ⟨b, v, rfl, same, out, went⟩
  dsimp only at out went
  have party (i : Party) (lt : i.val < N) : Seat.party (⟨i, lt⟩ : Seat N) = i := Fin.ext (Net.Control.party_val most _)
  let y := Wire.Control.pull fun x => g (.inl x)
  let W : Walk J.late := ⟨⟨y, N, fun _ _ => default, fun _ => False, True⟩, T, fun _ => .inl 0, l,
    fun i => Moulin.Engine.nth (fun j => rows s j (a j)) i, d, fun _ => Keygen.Whole.Relay.Rates.still, d.coin,
    y (.inl (.inl (.inl (.expandA ((d.coin 0).bytes 10))))), (y (.inl (.inl (.inl (.halvesSk ((d.coin 0).bytes 12))))),
      y (.inl (.inl (.inl (.halvesOk ((d.coin 0).bytes 12)))))), 0, 0, y (.inl (.inl (.inr (.forms (d.coin 3)))))⟩
  have tied : W.Tied := ⟨by show 0 < T; omega, room, most, fun _ _ _ _ _ => rfl, ?_, fun _ _ => quiet.1, fun _ _ => quiet.2,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  swap
  · refine Eq.trans ?_ sum
    refine (sum_bij (fun (j : Seat N) _ => j.party) (fun j _ => mem_filter.2 ⟨mem_univ _, (Net.Control.party_val most j).trans_lt j.2⟩)
      (fun _ _ _ _ e => Net.Control.party_inj most e) (fun i m => ⟨_, mem_univ _, party i (mem_filter.1 m).2⟩) fun j _ => ?_).symm
    show _ = Moulin.Engine.nth (fun j => rows s j (a j)) (Seat.party j).val
    rw [Net.Control.party_val most, Moulin.Engine.nth, dif_pos j.2]; rfl
  have nobody : fallen T N F v.2.2.2.1 = ∅ := by rw [same]; exact fallen_fresh []
  have start : At W (Wire.Control.down when N 24 0) W.start v := by
    rw [early]
    obtain ⟨b, t, _⟩ := v
    obtain rfl := same
    refine ⟨nobody, nofun, rfl, fun i lt _ => ⟨⟨?_, fun n => absurd rfl n, rfl⟩, nofun⟩⟩
    have := (went ⟨i, lt⟩).2
    rw [party] at this
    refine this.trans ?_
    simp only [W, Keygen.Links.Relay.Walk.start, Moulin.Engine.nth, dif_pos (show i.val < N from lt)]
  refine Sure.may ?_
  refine (sure_late (fun i => ?_) (Rounds.Control.even_all (b := fun _ => none) when msg fun _ _ => notMem_empty _) rfl List.nodup_nil nobody (Rounds.Control.wins (W := W) ⟨rfl, rfl, rfl, rfl⟩
    tied hd bit (Keygen.Whole.Relay.Rates.sizes T N ∅ small ..) (fun j => (skip j).2) few start
      (fun i => by rw [early, Wire.Control.Kept, if_neg fun e => notMem_empty _ e.2]) c msg)).mono ?_
  · split_ifs with lt
    exacts [party i lt ▸ (went ⟨i, lt⟩).1, out i (not_lt.1 lt)]
  · rintro ⟨f, _, _, z'⟩ ⟨L, v, rfl, e, -⟩
    refine Rounds.Control.may_ret (Rounds.Control.may_ret ?_)
    simp only [W, won, List.lookup, show ((fun _ => .inl 0 : Nonces N) == Rounds.Control.first) = true from beq_self_eq_true _, Option.elim_some]
    exact may_mono (sure_cells (z := z') e).may fun _ q => q.1
theorem claims : Claims := ⟨reached, reaches, begins⟩
end Graupel.Adaptive.Keygen.ManyRounds.Control
