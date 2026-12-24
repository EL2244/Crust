import Graupel.Adaptive.Keygen.Witness.RoundsBase
import Graupel.Adaptive.Keygen.Witness.NetRounds
import Graupel.Adaptive.Keygen.Witness.KeysTrial
import Graupel.Adaptive.Keygen.Proof.Step
/-! # All rounds on real messages: rounds 0 to 22 along one path -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds.Control
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map)
open Moulin.Engine (Crs Echo Coins Got)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve may_each Course Stop landed stepped said bodies opens settle_eq advance_of_hops Traced code
  resume_advance party_val party_inj)
open _root_.Graupel.Adaptive.Keygen.One (signing_corrupt fallen_corrupt)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {n : ℕ} {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z}
  {s : Crs (Base N)} {v : Wire.Stage J.late T N F} {z : Pot J} {u : Front J} {C : Finset Party} {S : Finset (Seat N)}
  {r : ℕ → Seat N → Stop (Base N) (Option (Net.Ends N))} {τ : ℕ → Coins (Base N)} {a : Seat N → Net.Ends N}

def Nil (l : List ℕ) : Prop := ∀ k, l.getD k 0 = 0
/-- The toss of each echo. -/
def atEcho (τ : ℕ → Coins (Base N)) : Echo → Coins (Base N) | .one => τ 1 | .two => τ 17 | _ => τ 19
theorem atEcho_eq {i e} (h : opens i = some e) : atEcho τ e = τ i := by
  unfold opens at h; split_ifs at h <;> cases h <;> subst_vars <;> rfl
/-- The message of the stop y, with simple lists and tags. -/
structure Said (y : Stop (Base N) (Option (Net.Ends N))) (m : Message N) : Prop where
  (body : m.body = (said N y).getD {}) (zero : Nil m.listed) (tags : m.tags = 0)
variable (s) in
/-- The one run of party j stands at the stop y on the digest d, it listed x last, and its coins lead there through the replies xs. -/
structure Sits (u : Front J) (j : Seat N) (d : Net.Digest N) (y : Stop (Base N) (Option (Net.Ends N))) (x : List ℕ) (xs : List (Got (Base N))) : Prop where
  (run : u.world.runs j = [landed d y]) (listed : x = (u.lines j 0).listed) (nonces : (u.lines j 0).nonces = some first)
  (names : d ≠ [] → (u.lines j 0).names = default) (tape : ∃ l, u.world.tape j = l.reverse ∧ Traced (code N s j) l xs y)
theorem Sits.other {u u' : Front J} {j d y x xs} (h : Sits s u j d y x xs) (e : u'.world.runs j = u.world.runs j) (e' : u'.lines j = u.lines j)
    (e'' : u'.world.tape j = u.world.tape j) : Sits s u' j d y x xs := ⟨e.trans h.run, e' ▸ h.listed, e' ▸ h.nonces, e' ▸ h.names, e'' ▸ h.tape⟩
variable (s r) in
/-- The board z and the runs u before the replies to message i, where the coordinator plays S. -/
structure Placed (S : Finset (Seat N)) (i : ℕ) (z : Board N) (u : Front J) : Prop where
  (len : z.d.length = i) (root : ∀ x ∈ z.d.getLast?, ∀ k, Nil (x.aux k)) (said : ∀ j, Said (r i j) (z.m j)) (own : ∀ j ∈ S, z.own j = r i j)
  sits : ∀ j ∉ S, Sits s u j z.d (r i j) (z.m j).listed (z.past.map (· j))
/-- The parties of C have fallen, no party has gone on, the later rounds wait at v, and the tosses are simple. -/
def Calm (τ : ℕ → Coins (Base N)) (C : Finset Party) (v : Wire.Stage J.late T N F)
    (y : (Front J × Finset Party) × Wire.Stage J.late T N F × Pot J) : Prop :=
  y.1.2 = C ∧ y.2.1 = v ∧ Plain (atEcho τ) y.2.2 ∧ y.1.1.went = fun _ => none
theorem may_ret {α : Type} {P : α → Prop} {a} (h : P a) : May g (.ret a) P := h
theorem may_top {x : Move T J F} {C P} (late : ∀ y, x ≠ .late y) (h : May g ((moves n (own T J F s) C x u).serve (base T F) (v, z))
    fun y => P (y.1.1, (y.1.2, C), y.2)) : May g ((move T J F x).serve (top T F n s) ((u, C), v, z)) P := by
  rw [move, serve_call, top, tracked, serve_map]
  refine may_bind (may_bind (may_mono h fun y q => ?_))
  cases x <;> first | exact q | exact absurd rfl (late _)

theorem may_starts (h : Course s r τ a) (room : 1 ≤ n) (plain : Plain (atEcho τ) z) :
    May g ((starts T J F).serve (top T F n s) ((.start J, ∅), v, z)) fun y => Calm τ ∅ v y.2 ∧ Placed s r ∅ 0 y.1 y.2.1.1 := by
  let Begun (u : Front J) (j : Seat N) := u.world.runs j = [landed [] (r 0 j)] ∧ u.lines j 0 = ⟨(said N (r 0 j)).getD {}, none, default, []⟩ ∧
    ∃ l, u.world.tape j = l.reverse ∧ Traced (code N s j) l [] (r 0 j)
  refine may_serve (may_mono (may_each (I := fun k y => Calm τ ∅ v y ∧ ∀ j : Seat N, k ≤ j.val → y.1.1.world.runs j = [] ∧
    y.1.1.lines j 0 = ⟨{}, none, default, []⟩ ∧ y.1.1.world.tape j = []) (P := fun j _ y => Begun y.1.1 j) ?_
    ⟨⟨rfl, rfl, plain, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩) ?_)
  · rintro j ⟨⟨u, _⟩, _, z⟩ ⟨⟨rfl, rfl, plain, went⟩, rest⟩
    obtain ⟨runs, line, tape⟩ := rest j le_rfl
    dsimp only at runs line went rest plain tape
    obtain ⟨l, m⟩ := advance_of_hops (h.first j) (u.world.tape j)
    refine may_top nofun ?_
    simp only [moves, runs, List.length_nil]
    rw [if_neg (by simp; omega), serve_map]
    refine may_bind ⟨(said N (r 0 j), stepped (u.world.fresh j) j 0 [] (r 0 j, l)), ?_, ⟨⟨rfl, rfl, plain, went⟩, fun k lt => ?_⟩, ⟨?_, ?_, ?_⟩,
      fun k _ ne q => ⟨?_, ?_, ?_⟩⟩
    · rw [Net.begin, settle_eq]; exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
    · have ne : k ≠ j := fun e => by subst e; omega
      exact ⟨((update_of_ne ne ..).trans (update_of_ne ne ..)).trans (rest k (by omega)).1,
        (congrFun (update_of_ne ne ..) 0).trans (rest k (by omega)).2.1, (update_of_ne ne ..).trans (rest k (by omega)).2.2⟩
    · simp [Front.put, stepped, Net.World.put, Net.World.fresh, runs]
    · simp [Front.put, line]
    · obtain ⟨l', e, q⟩ := resume_advance m
      exact ⟨l', (update_self ..).trans (e.trans (by rw [tape, List.append_nil])), q⟩
    · exact ((update_of_ne ne ..).trans (update_of_ne ne ..)).trans q.1
    · exact (congrFun (update_of_ne ne ..) 0).trans q.2.1
    · exact q.2.2.imp fun _ e => ⟨(update_of_ne ne ..).trans e.1, e.2⟩
  rintro ⟨_, y⟩ ⟨⟨calm, -⟩, begun⟩
  refine may_serve (may_mono (may_each (I := fun k y => Calm τ ∅ v y ∧ ∀ j : Seat N, k ≤ j.val → Begun y.1.1 j)
    (P := fun j m y => Said (r 0 j) m ∧ Sits s y.1.1 j [] (r 0 j) m.listed []) ?_ ⟨calm, fun j _ => begun j⟩) fun _ q =>
      ⟨q.1.1, rfl, nofun, fun j => (q.2 j).1, nofun, fun j _ => (q.2 j).2⟩)
  rintro j ⟨⟨u, _⟩, _, z⟩ ⟨⟨rfl, rfl, plain, went⟩, rest⟩
  obtain ⟨runs, line, tape⟩ := rest j le_rfl
  dsimp only at runs line went rest plain
  rw [serve_map]
  refine may_bind (may_top nofun ?_)
  simp only [moves, runs, line]
  rw [if_neg (by simp [first])]
  obtain ⟨⟨_, z₁⟩, m₁, rfl, p₁⟩ := plain_commit plain (first, .one) j
  obtain ⟨⟨_, z₂⟩, m₂, rfl, p₂⟩ := plain_commit p₁ (first, .two) j
  obtain ⟨⟨_, z₃⟩, m₃, rfl, p₃⟩ := plain_commit p₂ (first, .three) j
  refine may_serve ⟨_, m₁, may_serve ⟨_, m₂, may_serve ⟨_, m₃, ⟨⟨rfl, rfl, p₃, went⟩, fun k lt => ?_⟩,
    ⟨⟨rfl, fun k => ?_, rfl⟩, runs, ?_, ?_, nofun, tape⟩, fun k _ ne q => ⟨q.1, q.2.other rfl (update_of_ne ne ..) rfl⟩⟩⟩⟩
  · have ne : k ≠ j := fun e => by subst e; omega
    exact ⟨(rest k (by omega)).1, (congrFun (update_of_ne ne ..) 0).trans (rest k (by omega)).2.1, (rest k (by omega)).2.2⟩
  · rcases k with _ | _ | _ | _ | _ | _ | _ <;> simp
  · simp [Front.put]
  · simp [Front.put]
theorem heads {m : Message N} (h : Nil m.listed) : ((m.listed.headD 0 : ℕ) : Moulin.Engine.Piece) = 0 := by
  have := h 0
  rcases e : m.listed with _ | _ <;> simp_all
theorem listing {d : Net.Digest N} (ne : d ≠ []) (root : ∀ x ∈ d.getLast?, ∀ k, Nil (x.aux k)) (s k) : (J.plan ∅).list s d k = (0, J.enc 0) := by
  have := root _ (List.getLast?_eq_some_getLast ne) k
  simp only [List.getLast?_eq_some_getLast ne, Option.elim_some, this _, Nat.cast_zero]
/-- The coordinator reads the toss from G. -/
theorem may_toss {e} {b : Board N} {y}
    (calm : Calm τ C v y) : May g ((toss T J F e b).serve (top T F n s) y) fun w => w.1 = atEcho τ e ∧ Calm τ C v w.2 ∧ w.2.1 = y.1 := by
  refine may_serve (may_mono (may_each (I := fun _ w => Calm τ C v w ∧ w.1 = y.1) (P := fun _ x _ => x = (0, 0)) ?_ ⟨calm, rfl⟩) ?_)
  · rintro k ⟨⟨u, _⟩, _, z⟩ ⟨⟨rfl, rfl, plain, went⟩, same⟩
    obtain ⟨z', m, p⟩ := plain_hash plain (first, e) k ((b.m k).listed.headD 0 : ℕ)
    exact may_top nofun ⟨_, m, ⟨⟨rfl, rfl, p, went⟩, same⟩, rfl, fun _ _ _ => id⟩
  rintro ⟨x, ⟨u, _⟩, _, z⟩ ⟨⟨⟨rfl, rfl, plain, went⟩, same⟩, all⟩
  obtain ⟨t, m, p⟩ := mem_value (μ := unif _) (f := fun x : (Nonces N × Echo) × _ => atEcho τ x.1.2) plain.toss ((first, e), _)
    (PMF.mem_support_uniformOfFintype _)
  exact may_top nofun ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, rfl, ⟨rfl, rfl, { plain with toss := p }, went⟩, same⟩
variable (zero : ∀ x, g (.inr x) = 0)
include zero
theorem may_emit (plain : Plain (atEcho τ) z) (j i l ns d y) : May g ((emit (own T J F s) u j i l ns d y).serve (base T F) (v, z))
    fun w => ∃ x, Nil x ∧ w = ((y.1.map (⟨·, x, 0⟩), u.put y.2 j i { l with listed := x }), v, z) := by
  unfold emit
  extract_lets e
  refine may_serve (may_mono (P := fun w => Nil w.1 ∧ w.2 = (v, z)) ?_ ?_)
  · cases Option.filter (fun e => decide (Net.Opens e)) e
    exacts [⟨fun _ => rfl, rfl⟩, ⟨(0, z), plain_reveal plain _ _ _, fun k => by cases k <;> simp, rfl⟩]
  rintro ⟨x, _⟩ ⟨nil, rfl⟩
  refine may_serve (may_mono (P := (· = (0, v, z))) ?_ fun _ q => q ▸ ⟨x, nil, rfl⟩)
  cases e
  exacts [rfl, may_tags zero ..]
theorem may_round (h : Course s r τ a) {i} (hi : i < 21) (fell : ∀ j : Seat N, j.party ∈ C ↔ j ∈ S) {b y} (calm : Calm τ C v y)
    (ready : Placed s r S i b y.1.1) :
    May g ((replying T J F S b i).serve (top T F n s) y) fun w => Calm τ C v w.2 ∧ Placed s r S (i + 1) w.1 w.2.1.1 := by
  have all : (fun j => (b.m j).body) = bodies (r i) := funext fun j => (ready.said j).body
  have full {e} (o : opens i = some e) : b.d ≠ [] := fun c => by have := ready.len; rw [c] at this; cases this; cases o
  let x := ((opens i).map fun _ => τ i).getD (0, 0, 1, 0)
  refine may_serve (may_mono (P := fun w => w.1 = x ∧ Calm τ C v w.2 ∧ w.2.1 = y.1) ?_ ?_)
  · rcases e : opens i with _ | e'
    · simp only [x, e]; exact ⟨rfl, calm, rfl⟩
    · simp only [x, e]; exact may_mono (may_toss calm) fun _ q => ⟨q.1.trans (atEcho_eq e), q.2⟩
  rintro ⟨_, y'⟩ ⟨rfl, calm, same⟩
  rw [← show y'.1 = y.1 from same] at ready
  let got := Net.Control.reply (fun j => (b.m j).body) ((opens i).map fun _ => τ i)
  refine may_serve (may_mono (may_each (I := fun k w => Calm τ C v w ∧ ∀ j : Seat N, k ≤ j.val → j ∉ S →
      Sits s w.1.1 j b.d (r i j) (b.m j).listed (b.past.map (· j)))
    (P := fun j x w => Said (r (i + 1) j) x.1 ∧ (j ∈ S → x.2 = r (i + 1) j) ∧ (j ∉ S →
      Sits s w.1.1 j (summed b.m :: b.d) (r (i + 1) j) x.1.listed (b.past.map (· j) ++ [got j]))) ?_ ⟨calm, fun j _ => ready.sits j⟩)
    fun _ q => ⟨q.1.1, congrArg (· + 1) ready.len, ?_, fun j => (q.2 j).1, fun j => (q.2 j).2.1, fun j m => ?_⟩)
  rotate_left
  · have root := ready.root
    rcases e : b.d with _ | ⟨x, d⟩ <;> rw [e] at root
    exacts [fun _ e k => by cases e; exact (ready.said k).zero, by rwa [List.getLast?_cons_cons]]
  · rw [List.map_append]; exact (q.2 j).2.2 m
  rintro j ⟨⟨u, C'⟩, v', z⟩ ⟨⟨e', e, plain, went⟩, rest⟩
  obtain rfl : v = v' := e.symm
  obtain rfl : C = C' := e'.symm
  dsimp only at went rest plain
  obtain ⟨m, k, e1, e2, go⟩ := h.next i hi j
  rw [← all] at go
  by_cases hS : j ∈ S
  · obtain ⟨l, q⟩ := advance_of_hops go []
    rw [if_pos hS, ready.own j hS, e1]
    refine may_serve ⟨_, q, may_ret (may_serve (may_mono (P := fun w => Nil (w.1.toList.map ZMod.val) ∧ w.2 = ((u, C), v, z)) ?_ ?_))⟩
    · cases opens (i + 1)
      · exact ⟨fun _ => rfl, rfl⟩
      refine may_top nofun ?_
      simp only [moves]
      rw [if_pos ((fell j).2 hS)]
      exact ⟨(0, z), plain_reveal plain _ _ _, fun k => by cases k <;> simp, rfl⟩
    rintro ⟨o, _⟩ ⟨nil, rfl⟩
    exact ⟨⟨⟨rfl, rfl, plain, went⟩, fun k lt => rest k (by omega)⟩, ⟨⟨rfl, nil, rfl⟩, fun _ => rfl, fun c => absurd hS c⟩, fun _ _ _ => id⟩
  have me := rest j le_rfl hS
  obtain ⟨l, q⟩ := advance_of_hops go (u.world.tape j)
  have sent : ∃ b, said N (r (i + 1) j) = some b := by
    by_cases lt : i + 1 < 21
    · obtain ⟨_, _, e, -⟩ := h.next _ lt j; rw [e]; exact ⟨_, rfl⟩
    · rw [show i + 1 = 21 by omega, h.last]; exact ⟨_, rfl⟩
  rw [if_neg hS, serve_map]
  refine may_bind (may_top nofun ?_)
  simp only [moves, me.run, e1, landed, List.getElem?_cons_zero, Option.bind_some, me.nonces, Option.map_some, Option.elim_some,
    show (fun k => (b.m k).tags j) = 0 from funext fun k => congrFun (ready.said k).tags j,
    show (summed b.m).nonces = first from rfl, ite_self]
  rw [if_neg (by simp [summed, me.listed, fell, hS])]
  refine may_serve (may_mono (P := (· = (True, v, z))) (by cases m.echo; exacts [rfl, may_tested zero ..]) ?_)
  rintro _ rfl
  rw [if_neg (not_not.2 trivial)]
  refine may_serve (may_mono (P := fun w => w.1 = some (x, ()) ∧ w.2.1 = v ∧ Plain (atEcho τ) w.2.2) ?_ ?_)
  · rw [e2, Net.Control.filter_opens]
    rcases e : opens i with _ | e'
    · simp only [x, e]; exact ⟨rfl, rfl, plain⟩
    obtain ⟨z', m', p'⟩ := plain_read plain (s := (first, e')) (listing (full e) ready.root _)
    rw [Option.elim_some, show (fun k => ((((summed b.m).aux k).headD 0 : ℕ) : Moulin.Engine.Piece)) = 0 from
      funext fun k => heads (ready.said k).zero]
    simp only [x, e]
    exact ⟨_, m', congrArg (fun y => some (y, ())) (atEcho_eq e), rfl, p'⟩
  rintro ⟨_, v', z'⟩ ⟨rfl, e, plain'⟩
  obtain rfl : v = v' := e.symm
  refine ⟨(said N (r (i + 1) j), stepped u.world j 0 (summed b.m :: b.d) (r (i + 1) j, l)), ?_, may_mono (may_emit zero plain' ..) ?_⟩
  · rw [Net.goes, Option.elim_some, settle_eq]
    exact (PMF.mem_support_map_iff ..).2 ⟨(r (i + 1) j, l), q, rfl⟩
  rintro _ ⟨x, nil, rfl⟩
  obtain ⟨c, sent⟩ := sent
  refine ⟨⟨⟨rfl, rfl, plain', went⟩, fun k lt good => ?_⟩, ⟨⟨?_, ?_, ?_⟩, fun c => absurd c hS, fun _ => ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩⟩,
    fun k _ ne q => ⟨q.1, q.2.1, fun good => (q.2.2 good).other (update_of_ne ne ..) (update_of_ne ne ..) (update_of_ne ne ..)⟩⟩
  · have ne : k ≠ j := fun e => by subst e; omega
    exact (rest k (by omega) good).other (update_of_ne ne ..) (update_of_ne ne ..) (update_of_ne ne ..)
  on_goal 4 => simp [Front.put, stepped, Net.World.put, me.run]
  on_goal 7 =>
    obtain ⟨l₀, tape, traced⟩ := me.tape
    obtain ⟨l', e, p⟩ := resume_advance q
    exact ⟨l₀ ++ l', (update_self ..).trans (e.trans (by rw [tape, List.reverse_append])), Traced.snoc (e1 ▸ traced) p⟩
  all_goals simp only [sent, Option.map_some, Option.getD_some, Front.put, update_self]
  · exact nil
  · split_ifs with c
    exacts [rfl, me.names c]
theorem may_rounds (h : Course s r τ a) (fell : ∀ j : Seat N, j.party ∈ C ↔ j ∈ S) : ∀ k i b y, i + k ≤ 21 → Calm τ C v y →
    Placed s r S i b y.1.1 → May g (((List.range' i k).foldlM (replying T J F S) b).serve (top T F n s) y) fun w =>
      Calm τ C v w.2 ∧ Placed s r S (i + k) w.1 w.2.1.1 := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ calm ready => ⟨calm, ready⟩
  | succ k ih =>
    intro i b y le calm ready
    rw [List.range'_succ, List.foldlM_cons]
    exact may_serve (may_mono (may_round zero h (by omega) fell calm ready) fun w q =>
      may_mono (ih (i + 1) _ _ (by omega) q.1 q.2) fun _ q => ⟨q.1, Nat.add_right_comm i 1 k ▸ q.2⟩)
omit zero in
/-- The falls change the log alone, and the coins give the stops again. -/
theorem may_falls (most : N ≤ 128) (few : #S < T) {i b y} (none : fallen T N F v.2.2.2.1 = ∅) (quiet : Keygen.Control.Quiet v.2.2.2.1.log)
    (calm : Calm τ ∅ v y) (ready : Placed s r ∅ i b y.1.1) : May g ((falls T J F s S b).serve (top T F n s) y) fun w => ∃ v', Calm τ
      (S.image Seat.party) v' w.2 ∧ Placed s r S i w.1 w.2.1.1 ∧ v'.2.1 = v.2.1 ∧ v'.2.2.1 = v.2.2.1 ∧
        fallen T N F v'.2.2.2.1 = S.image Seat.party ∧ Keygen.Control.Quiet v'.2.2.2.1.log := by
  let D (k : ℕ) := ({j ∈ S | j.val < k} : Finset _).image Seat.party
  refine may_serve (may_mono (may_each (I := fun k w => w.1.1 = y.1.1 ∧ w.2.2 = y.2.2 ∧ w.1.2 = D k ∧ w.2.1.2.1 = v.2.1 ∧
      w.2.1.2.2.1 = v.2.2.1 ∧ fallen T N F w.2.1.2.2.2.1 = D k ∧ Keygen.Control.Quiet w.2.1.2.2.2.1.log) (P := fun j x _ => j ∈ S → x = r i j) ?_
    ⟨rfl, rfl, by simp [D, calm.1], by rw [calm.2.1], by rw [calm.2.1], by simp [D, calm.2.1, none], calm.2.1 ▸ quiet⟩) ?_)
  · rintro j ⟨⟨u, C⟩, ⟨c, t, w, k, l⟩, z⟩ ⟨e₁, e₂, e₃, e₄, e₅, fell, calm'⟩
    dsimp only at e₁ e₂ e₃ e₄ e₅ fell calm'
    by_cases hS : j ∈ S
    swap
    · have : D (j + 1) = D j := congrArg (image Seat.party) (filter_congr fun k m => by
        have : k.val ≠ j.val := fun e => hS (Fin.ext e ▸ m); omega)
      rw [if_pos hS, this]
      exact ⟨⟨e₁, e₂, e₃, e₄, e₅, fell, calm'⟩, fun b => absurd b hS, fun _ _ _ => id⟩
    have step : ({k ∈ S | k.val < j.val + 1} : Finset _) = insert j {k ∈ S | k.val < j.val} := by
      ext k
      simp only [mem_filter, mem_insert, Fin.ext_iff]
      exact ⟨fun b => (Nat.lt_succ_iff_lt_or_eq.1 b.2).elim (.inr ⟨b.1, ·⟩) .inl,
        fun b => b.elim (fun e => ⟨Fin.ext e ▸ hS, by omega⟩) fun b => ⟨b.1, by omega⟩⟩
    have out : j ∉ ({k ∈ S | k.val < j.val} : Finset _) := fun m => (mem_filter.1 m).2.false
    have card : #{k ∈ S | k.val < j.val} + 1 ≤ #S := by rw [← card_insert_of_notMem out, ← step]; exact card_filter_le ..
    have next : D (j + 1) = insert (Seat.party j) (D j) := by simp only [D, step, image_insert]
    have e := signing_corrupt (T := T) (N := N) (F := F) (Seat.party j) k l
    rw [fell, if_pos ⟨(Nat.succ_le_succ card_image_le).trans_lt (card.trans_lt few), by rwa [(party_inj most).mem_finset_image]⟩] at e
    obtain ⟨-, -, -, -, l', tape, traced⟩ := ready.sits j (notMem_empty j)
    rw [if_neg (not_not.2 hS), next]
    refine may_serve (Sure.may ?_)
    rw [move, serve_call, top, tracked, serve_map]
    simp only [moves, serve_map]
    refine sure_map.2 (sure_map.2 (sure_map.2 ((sure_later (.fall (Seat.party j)) (fun _ _ e => by cases e) (P := fun y => y.1.isSome ∧
      y.2 = (c, t, w, { k with log := k.log.add (.corrupt (Seat.party j)) }, l)) ?_).mono ?_)))
    · refine Keygen.Whole.Relay.sure_neg (by rw [party_val most]; exact not_le.2 j.2) ?_
      erw [e]; exact ⟨rfl, rfl⟩
    rintro ⟨_ | f, _, _⟩ ⟨⟨some, rfl⟩, rfl⟩
    · cases some
    refine may_serve (may_top nofun ?_)
    simp only [moves, mem_insert_self, if_true]
    refine ⟨⟨e₁, e₂, congrArg (insert _) e₃, e₄, e₅, (fallen_corrupt ..).trans (congrArg (insert _) fell),
      fun x m => (List.mem_cons.1 m).elim (⟨_, ·⟩) (calm' x)⟩, fun _ => ?_, fun _ _ _ => id⟩
    dsimp only
    rw [e₁, tape, List.reverse_reverse, traced.replay]; rfl
  · rintro ⟨x, ⟨u, C⟩, v', z⟩ ⟨⟨rfl, rfl, e₃, e₄, e₅, fell, quiet⟩, got⟩
    have : D N = S.image Seat.party := congrArg (image Seat.party) (filter_true_of_mem fun j _ => j.2)
    exact ⟨v', ⟨e₃.trans this, rfl, calm.2.2⟩, ⟨ready.len, ready.root, ready.said, got, fun j _ => ready.sits j (notMem_empty j)⟩, e₄, e₅,
      fell.trans this, quiet⟩
/-- After the last echoes each party that has not fallen has gone on, and it holds its rows. -/
theorem may_passes (most : N ≤ 128) (h : Course s r τ a) (fell : ∀ j : Seat N, j.party ∈ C ↔ j ∈ S) {b y} (calm : Calm τ C v y)
    (ready : Placed s r S 21 b y.1.1) : May g ((each N fun j => move T J F (.pass j 0 fun k => (b.m k).tags j)).serve (top T F n s) y) fun w =>
      w.2.2.1.2.2 = v.2.2 ∧ (∀ i : Party, N ≤ i.val → w.2.1.1.went i = none) ∧ ∀ j ∉ S,
        (∃ l, w.2.1.1.went j.party = some (l, b.d) ∧ l.nonces = some first ∧ l.names = default) ∧
        w.2.2.1.2.1 j.party = { v.2.1 j.party with held := rows s j (a j), round := 22 } := by
  obtain ⟨⟨u, C'⟩, v', z⟩ := y
  obtain ⟨e', e, -, went⟩ := calm
  obtain rfl : v = v' := e.symm
  obtain rfl : C = C' := e'.symm
  refine may_mono (may_each (I := fun k w => w.1.2 = C ∧ w.1.1.world = u.world ∧ w.1.1.lines = u.lines ∧ w.2.1.2.2 = v.2.2 ∧
      ∀ i : Party, k ≤ i.val → w.1.1.went i = none ∧ w.2.1.2.1 i = v.2.1 i)
    (P := fun (j : Seat N) _ w => j ∉ S → (∃ l, w.1.1.went j.party = some (l, b.d) ∧ l.nonces = some first ∧ l.names = default) ∧
      w.2.1.2.1 j.party = { v.2.1 j.party with held := rows s j (a j), round := 22 }) ?_
    ⟨rfl, rfl, rfl, rfl, fun i _ => ⟨congrFun went i, rfl⟩⟩) fun _ q => ⟨q.1.2.2.2.1, fun i l => (q.1.2.2.2.2 i l).1, q.2⟩
  rintro j ⟨⟨⟨_, _, went⟩, C'⟩, ⟨c, t, v'⟩, z⟩ ⟨e', rfl, rfl, same, rest⟩
  obtain rfl : C = C' := e'.symm
  have val := party_val most j
  obtain ⟨new, seat⟩ := rest (Seat.party j) val.ge
  dsimp only at new seat same rest
  refine may_top nofun ?_
  by_cases hS : j ∈ S
  · simp only [moves, (fell j).2 hS, true_or, if_true]
    cases Option.bind _ _ <;> exact ⟨⟨trivial, rfl, rfl, same, fun i l => rest i (by omega)⟩, fun c => absurd hS c, fun _ _ _ => id⟩
  have me := ready.sits j hS
  have run : u.world.runs j = _ := me.run
  simp only [moves, run, h.last, landed, List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.elim_some, new,
    show (fun k => (b.m k).tags j) = 0 from funext fun k => congrFun (ready.said k).tags j]
  rw [if_neg (by simp [fell, hS])]
  refine may_serve (may_mono (may_tested zero ..) ?_)
  rintro _ rfl
  rw [if_neg (not_not.2 trivial)]
  refine ⟨⟨trivial, rfl, rfl, same, fun i l => ?_⟩, fun _ => ⟨⟨_, update_self .., me.nonces, me.names fun c => by
    have := ready.len; rw [c] at this; cases this⟩, (update_self ..).trans (by rw [seat])⟩, fun k _ ne q good => ?_⟩
  · have ne : i ≠ Seat.party j := fun e => by subst e; omega
    exact ⟨(update_of_ne ne ..).trans (rest i (by omega)).1, (update_of_ne ne ..).trans (rest i (by omega)).2⟩
  · have ne := (party_inj most).ne ne
    exact ⟨(q good).1.imp fun _ e => ⟨(update_of_ne ne ..).trans e.1, e.2⟩, (update_of_ne ne ..).trans (q good).2⟩
end Graupel.Adaptive.Keygen.Rounds.Control
