import Graupel.Keygen.Links.Witness.Rounds
/-! # A whole run of the relay from round 22, for fixed answers of all oracles and secret streams -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole Store
open Graupel.Control (Sure sure_map)
open _root_.Graupel.Keygen.Links.Control (Player order deliver common sums viewOf upTo)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {Λ : Tools} (T N : ℕ) {E : Evaluator} (F : Primitives E)

/-- The relay from the order to begin up to the messages of round 23 + k. -/
def begun (name : Λ.Name) (past : List Λ.Past) (names : Party → Party → Λ.KeyName) (keys : Party → Party → Key) (k : ℕ) :
    Player Λ T N F (List Part × (Party → Message)) :=
  (each 128 fun i => order Λ T N F i (.begin name past (names i) (keys i))) >>= fun m =>
    (List.range' 23 k).foldlM (fun y ι => common Λ T N F (sums ι) y) ([], m)
/-- The forger with unbounded time, after the parts l. -/
def breaking (msg : Bytes) (l : List Part) : Player Λ T N F (Forgery types) := viewOf Λ T N F l >>= fun v =>
  (Graupel.Control.breaker F T N v.table.pk msg).via fun x => .ask (.inl (.inl x)) .ret
variable {T N F}
theorem Store.plays_view {K : Store Λ} {w} {u : Stage Λ T K.N F} {l : List Part} {p : Part} {v v' : View}
    (h : K.Plays F w (viewOf Λ T K.N F l) u fun a u' => a = v ∧ u' = u)
    (moves : Whole.Relay.Moves K.shown v (23 + l.length) (p.reply 0 0 0 0 0) v') :
    K.Plays F w (viewOf Λ T K.N F (l ++ [p])) u fun a u' => a = v' ∧ u' = u := by
  obtain ⟨q, e, hq⟩ := moves
  rw [viewOf, List.zipIdx_append, List.foldlM_append]
  refine h.bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, zero_add, e, Option.getD_some, bind_pure]
  exact plays_code (fun _ => rfl) (fun _ => rfl) hq
theorem Store.plays_breaker {K : Store Λ} {w} {u : Stage Λ T K.N F} (pos : 0 < T) {t : Table} (e : u.2.1.2.1.log.pub = t)
    (events : u.2.1.2.1.log.events = (firstConfig T K.N ∅ F).log.events) {i} (hi : (u.2.1.1 i).round = 32) {s}
    (o : Graupel.Control.Opens t.pk s) (msg) : K.Plays F w ((Graupel.Control.breaker F T K.N t.pk msg).via fun x => .ask (.inl (.inl x)) .ret) u
      fun f u' => Sure K.g ((wire Λ T K.N ∅ (fun _ => True) F).last f u'.2) id := by
  subst e
  refine (plays_code (h := fun | .inl z => .ask (.inl (.inl (.oracle z))) .ret | .inr z => .ask (.inl (.inr (.inl z))) .ret)
    (fun _ => rfl) (fun _ => rfl) (Whole.Relay.sure_signing u.2.1.2.1.log.pub.pk _ msg)).mono ?_
  rintro _ u' ⟨rfl, e⟩
  subst u'
  exact sure_map.2 (Sure.via (g := fun z => K.shown (.inl z)) (fun _ => rfl)
    ((Whole.Relay.sure_goal (C := ∅) pos events (epsilon_spec ⟨_, o⟩) _).mono fun _ v => ⟨⟨i, hi⟩, v⟩))

namespace Walk
variable (W : Walk Λ)
def parts (k : ℕ) : List Part := (List.range' 23 k).map W.part
variable (F) in
/-- The log after the store. -/
def log : Log (scheme F W.T W.N) := ⟨(W.view 32).table, (firstConfig W.T W.N ∅ F).log.events⟩
variable {W} (h : W.Tied) {w : Held} {u : Stage Λ W.T W.N F} {k ι : ℕ}
theorem parts_succ (k) : W.parts (k + 1) = W.parts k ++ [W.part (23 + k)] := by rw [parts, List.range'_1_concat, List.map_append]; rfl
theorem parts_length (k) : (W.parts k).length = k := by rw [parts, List.length_map, List.length_range']
include h
theorem plays_parts (hk : k ≤ 9) : W.Plays F w (viewOf Λ W.T W.N F (W.parts k)) u fun a u' => a = W.view (23 + k) ∧ u' = u := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [parts_succ]
    exact plays_view (ih (by omega)) (by rw [parts_length]; exact moves h (by omega) (by omega))
theorem plays_deliver (low : 23 ≤ ι) (high : ι ≤ 31) (fine : W.Fine ι) (hu : W.At (W.log F) (W.spot ι) u) :
    W.Plays F w (deliver Λ W.T W.N F (fun _ => W.part ι) (W.said ι)) u fun m u' => m = W.said (ι + 1) ∧ W.At (W.log F) (W.spot (ι + 1)) u' :=
  plays_orders hu (fun i l => by rw [said, if_pos l]; exact does_round h low high l fine) fun _ l => if_neg l
/-- **The run of the relay**, from a state in which the parties of the committee wait at round 22. -/
theorem plays_begun {keys} (hk : k ≤ 9) (fine : ∀ ι, 23 ≤ ι → ι < 23 + k → W.Fine ι) (hu : W.At (W.log F) W.start u) :
    W.Plays F w (begun W.T W.N F W.name W.past W.names keys k) u fun y u' =>
      y = (W.parts k, W.said (23 + k)) ∧ W.At (W.log F) (W.spot (23 + k)) u' := by
  refine (plays_orders (m := W.said 23) (A' := W.spot 23) hu (fun i l => by rw [said, if_pos l]; exact does_first h)
    fun _ l => if_neg l).bind ?_
  rintro _ u ⟨rfl, hu⟩
  induction k with
  | zero => exact ⟨rfl, hu⟩
  | succ k ih =>
    rw [List.range'_1_concat, List.foldlM_append]
    refine (ih (by omega) fun ι a b => fine ι a (by omega)).bind ?_
    rintro _ u ⟨rfl, hu⟩
    rw [List.foldlM_cons, common, sums_eq h (by omega) (by omega), ← parts_succ]
    refine Plays.bind (P := fun y u' => y = (W.parts (k + 1), W.said (23 + (k + 1))) ∧ W.At (W.log F) (W.spot (23 + (k + 1))) u')
      (Plays.map ((plays_deliver h (by omega) (by omega) (fine _ (by omega) (by omega)) hu).mono fun _ _ e => ⟨e.1 ▸ rfl, e.2⟩)) fun _ _ => id
variable (bit : W.d.made.bit = 1) (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P)
include bit sizes
theorem plays_all {keys} (hk : k ≤ 9) (hu : W.At (W.log F) W.start u) :
    W.Plays F w (begun W.T W.N F W.name W.past W.names keys k) u fun y u' =>
      y = (W.parts k, W.said (23 + k)) ∧ W.At (W.log F) (W.spot (23 + k)) u' :=
  plays_begun h hk (fun _ a _ => fine h bit sizes a (by omega)) hu
omit bit
/-- All parties have stored the true t and true shares. -/
theorem stored (hu : W.At (W.log F) (W.spot 32) u) : (∀ i : Party, i.val < W.N → (u.2.1.1 i).round = 32) ∧
    u.2.1.2.1.log.pub.t = image u.2.1.2.1.log.pub.A W.d.made.s ∧
    TrueShares W.T W.d.made (honest W.N ∅) fun i => (State.secrets (u.2.1.2.1.state i)).share := by
  refine ⟨fun i l => congrArg Seat.round (hu.2 i l).1, ?_, Whole.Relay.Path.true_shares (ρ := W.path) (fit h)
    (Whole.Relay.Path.opened_ok (ρ := W.path) sizes) rfl fun i m => ?_⟩
  · rw [((hu.2 0 (h.pos.trans_le h.room)).2.2.2 _ rfl).2]
    exact (Whole.Relay.t_true (ρ := W.path) sizes).trans (add_zero _)
  · rw [((hu.2 i (mem_all.1 m)).2.2.2 _ rfl).1]; rfl
theorem plays_breaking (hd : W.d ∈ Whole.Drawn.law.support) (hu : W.At (W.log F) (W.spot 32) u) (msg) :
    W.Plays F w (breaking W.T W.N F msg (W.parts 9)) u fun f u' => Sure W.g ((wire Λ W.T W.N ∅ (fun _ => True) F).last f u'.2) id := by
  refine (plays_parts h le_rfl).bind ?_
  rintro _ u' ⟨rfl, e⟩
  subst u'
  have zero := hu.2 0 (h.pos.trans_le h.room)
  exact plays_breaker h.pos (zero.2.2.2 _ rfl).2 hu.1 (congrArg Seat.round zero.1)
    (Whole.Relay.opens_at (x := W.streams) (K := 0) hd sizes) msg
include bit in
/-- **The relay and then the forger win.** -/
theorem plays_forging (hd : W.d ∈ Whole.Drawn.law.support) {keys} (hu : W.At (W.log F) W.start u) (msg) :
    W.Plays F w (begun W.T W.N F W.name W.past W.names keys 9 >>= fun y => breaking W.T W.N F msg y.1) u fun f u' =>
      Sure W.g ((wire Λ W.T W.N ∅ (fun _ => True) F).last f u'.2) id :=
  (plays_all h bit sizes le_rfl hu).bind fun _ _ e => e.1 ▸ plays_breaking h sizes hd e.2 msg
omit h sizes in
/-- The parties wait at round 22 once the rows have entered the first state. -/
theorem waits (b : Bool) : W.At (W.log F) W.start (b, (fun i => { Seat.blank i with held := W.held i, round := 22 },
    firstConfig W.T W.N ∅ F, []), ⟨default, 0, fun _ => none⟩) := ⟨rfl, fun _ _ => ⟨rfl, fun n => absurd rfl n, rfl, nofun⟩⟩
end Walk

/-! ## With nothing cut -/
theorem cutting_none : cutting (Λ := Λ) (fun _ => False) True = prim := funext fun x => by
  cases x <;> first | rfl | exact if_neg not_false | exact if_pos trivial
theorem via_lower {α : Type} (p : Steps Λ α) : p.via (lower prim) = p :=
  (congrArg (p.via ·) (funext fun z => by cases z <;> rfl)).trans (via_self p)
variable (T N F) in
theorem answers_prim (w : Held) : answers T N F (prim (Λ := Λ)) w = Early.known N ∅ (wire Λ T N ∅ (fun _ => True) F) w := by
  funext x s
  rcases x with x | σ
  · simp only [answers, Early.known, via_lower, wire]
    exact (Functor.map_map (fun r : (_ × _) × _ => (r.1.1, r.1.2, r.2)) (fun r => (r.1, s.1, r.2)) _).symm
  · rfl
/-- **The same under the answers of the real game.** -/
theorem Walk.sure_forging {W : Walk Λ} (h : W.Tied) (mark : W.mark = fun _ => False) (pads : W.pads = True) (bit : W.d.made.bit = 1)
    (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P) (hd : W.d ∈ Whole.Drawn.law.support) {keys w} {u : Stage Λ W.T W.N F}
    (hu : W.At (W.log F) W.start u) (msg) : let H := wire Λ W.T W.N ∅ (fun _ => True) F
    Sure W.g ((begun W.T W.N F W.name W.past W.names keys 9 >>= fun y => breaking W.T W.N F msg y.1).serve (Early.known W.N ∅ H w) u)
      fun r => Sure W.g (H.last r.1 r.2.2) id := by
  have := Walk.plays_forging (w := w) (keys := keys) h bit sizes hd hu msg
  rwa [Plays, mark, pads, cutting_none, answers_prim] at this
end Graupel.Keygen.Links.Relay
