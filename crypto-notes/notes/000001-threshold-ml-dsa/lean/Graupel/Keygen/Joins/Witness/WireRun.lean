import Graupel.Keygen.Joins.Witness.WireOrders
import Graupel.Keygen.Joins.Witness.Tools
import Graupel.Keygen.Links.Witness.Run
/-! # A whole run of the relay from round 22 before any later game, for fixed answers -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Relay
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins Links.Relay Links.Relay.Store
open Graupel.Control (Sure sure_map sure_bind)
open _root_.Graupel.Keygen.Links.Joins.Control (order asks deliver common viewOf asMoves)
open _root_.Graupel.Keygen.Joins.Control (Closer closes Handed)
open Links.Control (sums)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {Λ : Tools} {T N : ℕ} {α : Type} (F : After Λ.Hist α)

/-- The relay from the order to begin up to the messages of round 23 + k. -/
def begun (name : Λ.Name) (past : List Λ.Past) (names : Party → Party → Λ.KeyName) (keys : Party → Party → Key) (k : ℕ) :
    Player F (List Part × (Party → Message)) :=
  (each 128 fun i => order F i (.begin name past (names i) (keys i))) >>= fun m =>
    (List.range' 23 k).foldlM (fun y ι => common F (sums ι) y) ([], m)
/-- The program p on the table after the parts l. -/
def closer (p : Table → Closer F) (l : List Part) : Player F α := viewOf F l >>= fun v => (p v.table).via (asMoves F)
variable {F}
theorem plays_view {K : Store Λ} {w} {u : Stage F} {l : List Part} {p : Part} {v v' : View}
    (h : Plays T F K w (viewOf F l) u fun a u' => a = v ∧ u' = u)
    (moves : Whole.Relay.Moves K.shown v (23 + l.length) (p.reply 0 0 0 0 0) v') :
    Plays T F K w (viewOf F (l ++ [p])) u fun a u' => a = v' ∧ u' = u := by
  obtain ⟨q, e, hq⟩ := moves
  rw [viewOf, List.zipIdx_append, List.foldlM_append]
  refine h.bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, zero_add, e, Option.getD_some, bind_pure]
  exact plays_code hq
theorem runs_oracles {K : Store Λ} {β : Type} {q : Prog Oracle Oracle.Ans β} {P} (h : Sure (fun z => K.shown (.inl z)) q P) (w : Ring Λ) :
    K.Runs (onOracles Λ q) w fun a w' => P a ∧ w' = w := by
  induction q with
  | ret _ => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem plays_closing {K : Store Λ} {w} {u : Stage F} {p : Closer F} {i} (hi : (u.2.1.1 i).round = 32)
    (h : Sure (fun z => K.shown (.inl z)) (p.serve (closes F) u.2.1.2.2) fun r => Sure (fun z => K.shown (.inl z)) (F.last r.1 r.2) id) :
    Plays T F K w (p.via (asMoves F)) u fun a u' => Sure K.g ((wire Λ T K.N ∅ (fun _ => True) F).last a u'.2) id := by
  induction p generalizing u with
  | ret a => exact sure_map.2 (Sure.via (g := fun z => K.shown (.inl z)) (fun _ => rfl) (Sure.mono h fun _ v => ⟨⟨i, hi⟩, v⟩))
  | draw q k ih => exact fun b m => ih b hi (h b m)
  | ask x k ih =>
    rcases x with x | z
    · obtain ⟨b, ⟨s, f, g⟩, r⟩ := u
      refine sure_bind.2 (sure_map.2 (show K.Runs (front Λ T K.N ∅ (fun _ => True) F (.inl x) (s, f, g)) r
        (fun y r' => Plays T F K w ((k y.1).via (asMoves F)) (b, y.2, r') fun a u' =>
          Sure K.g ((wire Λ T K.N ∅ (fun _ => True) F).last a u'.2) id) from runs_map ((runs_oracles (sure_bind.1 h) r).mono ?_)))
      rintro y _ ⟨v, rfl⟩
      exact ih y.1 hi v
    · exact ih _ hi h

namespace Walk
variable (W : Links.Relay.Walk Λ)
/-- The parties are as A says, on the table and the shares of the run. -/
abbrev At (A : Party → Spot Λ) (u : Stage F) : Prop := Relay.At W.toStore (W.path.share W.T W.N ∅) (W.view 32).table A u
variable (F) in
abbrev Plays {β : Type} (w : Held) (p : Player F β) := Relay.Plays W.T F W.toStore w p
variable {W} (h : W.Tied) {w : Held} {u : Stage F} {k ι : ℕ}
open Links.Relay.Walk
include h
theorem plays_parts (hk : k ≤ 9) : Plays F W w (viewOf F (W.parts k)) u fun a u' => a = W.view (23 + k) ∧ u' = u := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [parts_succ]
    exact plays_view (ih (by omega)) (by rw [parts_length]; exact moves h (by omega) (by omega))
theorem plays_deliver (low : 23 ≤ ι) (high : ι ≤ 31) (fine : W.Fine ι) (hu : At W (W.spot ι) u) :
    Plays F W w (deliver F (fun _ => W.part ι) (W.said ι)) u fun m u' => m = W.said (ι + 1) ∧ At W (W.spot (ι + 1)) u' := by
  refine plays_orders hu (fun i c => ?_) (fun i l => ⟨by rw [said, if_pos l]; exact does_round h low high l fine, if_neg (by omega), fun c => ?_⟩)
    fun _ l => if_neg l
  · have : ι + 1 = 32 := by_contra fun n => by rw [show (W.spot (ι + 1) i).kept = none from if_neg n] at c; cases c
    exact ⟨fun _ _ => show 29 ≤ ι by omega, fun _ _ => show 29 ≤ ι + 1 by omega⟩
  · by_cases e : ι = 28
    · subst e; exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl (show 29 ≤ ι by have : 29 ≤ ι + 1 := c; omega)
/-- **The run of the relay**, from a state in which the parties of the committee wait at round 22. -/
theorem plays_begun {keys} (hk : k ≤ 9) (fine : ∀ ι, 23 ≤ ι → ι < 23 + k → W.Fine ι) (hu : At W W.start u) :
    Plays F W w (begun F W.name W.past W.names keys k) u fun y u' => y = (W.parts k, W.said (23 + k)) ∧ At W (W.spot (23 + k)) u' := by
  refine (plays_orders (m := W.said 23) (A' := W.spot 23) hu nofun
    (fun i l => ⟨by rw [said, if_pos l]; exact does_first h, rfl, fun c => absurd (show 29 ≤ 23 from c) (by decide)⟩) fun _ l => if_neg l).bind ?_
  rintro _ u ⟨rfl, hu⟩
  induction k with
  | zero => exact ⟨rfl, hu⟩
  | succ k ih =>
    rw [List.range'_1_concat, List.foldlM_append]
    refine (ih (by omega) fun ι a b => fine ι a (by omega)).bind ?_
    rintro _ u ⟨rfl, hu⟩
    rw [List.foldlM_cons, common, sums_eq h (by omega) (by omega), ← parts_succ]
    refine Relay.Plays.bind (P := fun y u' => y = (W.parts (k + 1), W.said (23 + (k + 1))) ∧ At W (W.spot (23 + (k + 1))) u')
      (Relay.Plays.map ((plays_deliver h (by omega) (by omega) (fine _ (by omega) (by omega)) hu).mono fun _ _ e => ⟨e.1 ▸ rfl, e.2⟩))
      fun _ _ => id
variable (bit : W.d.made.bit = 1) (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P)
include bit sizes
theorem plays_all {keys} (hk : k ≤ 9) (hu : At W W.start u) :
    Plays F W w (begun F W.name W.past W.names keys k) u fun y u' => y = (W.parts k, W.said (23 + k)) ∧ At W (W.spot (23 + k)) u' :=
  plays_begun h hk (fun _ a _ => fine h bit sizes a (by omega)) hu
omit bit
/-- The stores hand on true values. -/
theorem handed {l} (hl : Lists W.toStore (W.path.share W.T W.N ∅) (W.view 32).table (W.spot 32) l) : Handed W.T W.N ∅ W.d.made l ∧
    ∀ y ∈ l, y.secrets.handle = Λ.group (Λ.digest y.origin, y.secrets.table.toPublished) := by
  have shares := Whole.Relay.Path.true_shares (ρ := W.path) (fit h) (Whole.Relay.Path.opened_ok (ρ := W.path) sizes) rfl fun _ _ => rfl
  refine ⟨⟨fun i m => (hl.2 i (mem_all.1 m) _ rfl).imp fun y v => ⟨v.1, congrArg Secrets.id v.2.1⟩, fun y m => ?_⟩, fun y m => ?_⟩
  all_goals
    obtain ⟨i, hi, kept, origin, table, formed⟩ := hl.1 y m
    have e : y.secrets = W.secrets W.T (W.seat 32 i) := (Option.some.inj kept).symm
  · refine ⟨?_, by rw [e]; exact formed i hi, fun j m => by rw [formed j (mem_all.1 m)]; rfl, fun many => ?_⟩
    · rw [table]; exact (Whole.Relay.t_true (ρ := W.path) sizes).trans (add_zero _)
    · exact (Keygen.Joins.Control.key_eq many fun j m => formed j (mem_all.1 m)).trans
        (congrArg _ (Keygen.Joins.Control.true_sum h.pos many shares))
  · rw [origin, e]; rfl
theorem plays_closer (hd : W.d ∈ Whole.Drawn.law.support) (hu : At W (W.spot 32) u) {p} (sure : Keygen.Joins.Control.SureAll F W.N p) :
    Plays F W w (closer F p (W.parts 9)) u fun a u' => Sure W.g ((wire Λ W.T W.N ∅ (fun _ => True) F).last a u'.2) id := by
  refine (plays_parts h le_rfl).bind ?_
  rintro _ u' ⟨rfl, e⟩
  subst u'
  have zero : (0 : Party).val < W.N := h.pos.trans_le h.room
  obtain ⟨⟨l, held, la, lb⟩, now⟩ := hu
  refine plays_closing (congrArg Seat.round (now 0 zero).1) ?_
  rw [held]
  exact sure.closes (Whole.Relay.opens_at (x := W.streams) (K := 0) hd sizes) (List.ne_nil_of_mem (lb 0 zero _ rfl).choose_spec.1)
    (fun i hi => (lb i hi _ rfl).imp fun y v => ⟨v.1, congrArg Secrets.id v.2.1⟩)
    (fun y m => (la y m).choose_spec.2.2.2.1) _
include bit in
/-- **The relay and then the program win.** -/
theorem plays_winning (hd : W.d ∈ Whole.Drawn.law.support) {keys} (hu : At W W.start u) {p} (sure : Keygen.Joins.Control.SureAll F W.N p) :
    Plays F W w (begun F W.name W.past W.names keys 9 >>= fun y => closer F p y.1) u fun a u' =>
      Sure W.g ((wire Λ W.T W.N ∅ (fun _ => True) F).last a u'.2) id :=
  (plays_all h bit sizes le_rfl hu).bind fun _ _ e => e.1 ▸ plays_closer h sizes hd e.2 sure
omit h sizes in
/-- The parties wait at round 22 once the rows have entered the first state. -/
theorem waits (b : Bool) (f : Formed) : At W W.start (b, (fun i => { Seat.blank i with held := W.held i, round := 22 }, f, F.init),
    ⟨default, 0, fun _ => none⟩) :=
  ⟨⟨[], rfl, nofun, fun _ _ => nofun⟩, fun _ _ => ⟨rfl, fun n => absurd rfl n, rfl, fun c => absurd (show 29 ≤ 22 from c) (by decide)⟩⟩
end Walk

variable (T N F) in
theorem answers_prim (w : Held) : answers T N F (prim (Λ := Λ)) w = Early.known N ∅ (wire Λ T N ∅ (fun _ => True) F) w := by
  funext x s
  rcases x with x | σ
  · simp only [answers, Early.known, via_lower, wire]
    exact (Functor.map_map (fun r : (_ × _) × _ => (r.1.1, r.1.2, r.2)) (fun r => (r.1, s.1, r.2)) _).symm
  · rfl
/-- **The same under the answers of the real game.** -/
theorem Walk.sure_winning {W : Links.Relay.Walk Λ} (h : W.Tied) (mark : W.mark = fun _ => False) (pads : W.pads = True) (bit : W.d.made.bit = 1)
    (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P) (hd : W.d ∈ Whole.Drawn.law.support) {keys w} {u : Stage F}
    (hu : Walk.At W W.start u) {p} (sure : Keygen.Joins.Control.SureAll F W.N p) : let H := wire Λ W.T W.N ∅ (fun _ => True) F
    Sure W.g ((begun F W.name W.past W.names keys 9 >>= fun y => closer F p y.1).serve (Early.known W.N ∅ H w) u)
      fun r => Sure W.g (H.last r.1 r.2.2) id := by
  have := Walk.plays_winning (w := w) (keys := keys) h bit sizes hd hu sure
  unfold Walk.Plays Relay.Plays at this
  rwa [mark, pads, cutting_none, answers_prim] at this
end Graupel.Keygen.Links.Joins.Relay
