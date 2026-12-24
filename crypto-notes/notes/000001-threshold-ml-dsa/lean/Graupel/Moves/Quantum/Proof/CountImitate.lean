import Graupel.Moves.Proof.NatCount
import Graupel.Moves.Quantum.Proof.CountSums
/-! # Across resharing with calls in superposition: the calls of the layer imitate -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady.Count
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
open Graupel.Proof.Whole (sided)
open Graupel.Falls.Wide (pay_less spent_and)
open Graupel.Falls.Wide.Steady (weigh_elim weigh_ite weigh_cell still_behind)
set_option maxRecDepth 8000
attribute [local irreducible] each
variable {α : Type} {E : Evaluator} {L : Line}
/-- The weight of a request, for the weights d, s and g below and e on private calls. -/
def rate (d s g e : ℕ) (x : Both E L) : ℕ := if looks x then max (max d s) (2 * e) else 37 * d + 256 * s + 3 * g + 17025 * e
variable (P : Setting E) (d s g e : ℕ)
/-- The weights below, and a count with φ set aside. -/
abbrev tolls : Sums.Call L ⊕ Cell L → ℕ := sided (Sums.Steady.Count.rate d s g) e
abbrev Paying (φ c : ℕ) (p : Below L α) : Prop := (countJudge (tolls d s g e)).Still (fun k n => φ + k ≤ n) c p p
variable {d s g e} {φ : ℕ}
theorem by_below (x : Sums.Call L) : Paying d s g e φ (Sums.Steady.Count.rate d s g x) (below x) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := tolls d s g e) (Sum.inl x) le_rfl)
theorem by_cell (z : Cell L) : Paying d s g e φ e (cell z) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := tolls d s g e) (Sum.inr z) le_rfl)
theorem by_top (z) : Paying d s g e φ d (top (L := L) z) := by_below (.ora z)
theorem by_looked (z : Place L) : Paying d s g e φ s (looked z) := (by_below (.look z)).map _
theorem by_sealed (z) : Paying d s g e φ (2 * e) (sealed (L := L) z) :=
  Still.mono pay_less (c := 0 + e + e) ((by_cell (.seal (.inl z))).bind fun _ => (by_cell (.seal (.inr _))).bind fun _ => .pure pay_less _) (by omega)
theorem by_read (c : Commit.State (seals caps engine)) (st o) : Paying d s g e φ (2 * e) (c.read (sealed (L := L)) st o) := by
  unfold Commit.State.read; cases c.place st o; exacts [.pure pay_less _, by_sealed _]
theorem by_ask (c : Gate.State) (a i κ x) : Paying d s g e φ e (c.ask (fun z => cell (L := L) (.gate z)) a i κ x) :=
  .ite (.elim (by_cell (.gate _)) fun _ => .pure pay_less _) (by_cell (.gate _))
theorem by_gate (c : Gate.State) (a i S I) : Paying d s g e φ (56 * e) (c.send (fun z => cell (L := L) (.gate z)) a i S I) := by
  unfold Falls.Gate.State.send; dsimp only
  split_ifs
  · exact Still.mono pay_less (Still.bind (c := 0) (c' := 0) (.map _ (.sample pay_less _)) fun _ => .map _ (.sample pay_less _)) (by omega)
  · exact Still.mono pay_less (Still.bind (c' := 0) (.map _ (Still.each pay_less fun _ => .ite (.map _ (by_ask c _ _ _ _)) (.pure pay_less _)))
      fun _ => .map _ (.sample pay_less _)) (by omega)
variable (t : Store E L) (m : Memory E L)
theorem by_pad (c z) : Paying d s g e φ e (t.pad c z) := .elim (by_cell (.pad c z)) fun _ => .pure pay_less _
theorem by_toward (x D j) : Paying d s g e φ (128 * e) (t.toward P x D j) :=
  (Still.each pay_less fun _ => .ite (by_pad t _ _) (.pure pay_less _)).map _
theorem by_total (x H) : Paying d s g e φ (x.price s g) (t.total P m x H) := by
  cases x
  · exact .pure pay_less _
  · exact (by_below (.tell ..)).map _
  · exact (by_below (.lock ..)).map _
  · refine Still.mono pay_less (c := 0 + 128 * (2 * s) + g) ((by_below (.seal ..)).bind fun _ =>
      (Still.each pay_less fun _ => ?_).bind fun _ => .pure pay_less _) (by simp only [Input.price]; omega)
    split
    exacts [.ite ((still_nonce pay_less P by_looked _ _).map _) (.pure pay_less _), .pure pay_less _]
theorem by_send (x j) : Paying d s g e φ (128 * e + x.price s g) (t.send P m x j) := by
  unfold Store.send; dsimp only
  split_ifs
  exacts [((by_total P t m x _).map _).bind fun _ => (by_toward P t _ _ _).map _,
    (Still.sample pay_less _).bind fun _ => (by_toward P t _ _ _).map _]
theorem by_settle (W a) : Paying d s g e φ (g + 16512 * e) (t.settle P m W a) :=
  Still.mono pay_less (c := 0 + g + 128 * e + 128 * (128 * e) + 0) ((Still.sample pay_less _).bind fun _ =>
    (Still.each pay_less fun _ => .ite (by_toward P t _ _ _) (.pure pay_less _)).bind fun _ =>
    (Still.each pay_less fun _ => .ite (still_behind pay_less (fun _ => by_cell _) _ _ _) (.pure pay_less _)).bind fun _ =>
    (by_below (.moment _)).bind fun _ => .pure pay_less _) (by omega)
theorem by_unseal (h u) : Paying d s g e φ (2 * s + 128 * e) (t.unseal P h u) :=
  Still.mono pay_less (c := 0 + (0 + 128 * e + 2 * s)) (Still.bind (.elim ((still_nonce pay_less P by_looked _ _).bind fun _ =>
    (by_toward P t _ _ _).bind fun _ => .pure pay_less _) fun _ => .pure pay_less _) fun _ => (Still.opens pay_less _ _ _).map _) (by omega)
theorem by_sync (x i) : Paying d s g e φ (5 * d + 256 * s + g) (t.sync P m x i) := by
  have := price_le (s := s) (g := g) x
  unfold Store.sync; dsimp only
  split_ifs
  · exact Still.mono pay_less (c := 0 + _) (((still_worth pay_less P by_looked by_top _ _ _ _).map _).bind fun _ =>
      (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + _) (((by_total P t m x _).map _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + 0) ((Still.sample pay_less _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
theorem by_pieces (c) (y : Job L × ByParty Digest) : Paying d s g e φ (128 * e) (pieces P c y fun z => cell (L := L) (.seal (.inr z))) :=
  (Still.each pay_less fun _ => .ite (still_behind pay_less (fun _ => by_cell _) _ _ _) (.pure pay_less _)).map _
theorem by_due (c kept tid l u) : Paying d s g e φ (128 * e) (m.due P c (fun z => cell (L := L) (.seal (.inr z))) kept tid l u) := by
  unfold Memory.due
  split; · exact .pure pay_less _
  split; · exact .pure pay_less _
  exact .ite (.map _ (Still.each pay_less fun _ => .ite (still_behind pay_less (fun _ => by_cell _) _ _ _) (.pure pay_less _))) (.pure pay_less _)

/-! ## The coins that may still come -/
/-- Their price. -/
def owed (g e : ℕ) (l : View L) (t : Store E L) : ℕ := (g + 128 * e) * waiting' l t
variable {t} {t' : Store E L} {l : View L}
theorem owed_toss {y u} (mem : y ∈ l) (un : t.tossed y = none) (h : t'.tossed = update t.tossed y (some u)) :
    owed g e l t' + (g + 128 * e) ≤ owed g e l t := by
  have : waiting' l t' + 1 ≤ waiting' l t := by
    refine card_lt_card ⟨fun x c => ?_, fun c => ?_⟩
    · simp only [mem_filter, h] at c ⊢
      by_cases q : x = y
      · exact ⟨c.1, q ▸ un⟩
      · exact ⟨c.1, (update_of_ne q ..).symm.trans c.2⟩
    · have := c (mem_filter.2 ⟨List.mem_toFinset.2 mem, un⟩)
      simp [h] at this
  exact (Nat.mul_succ ..).ge.trans (Nat.mul_le_mul_left _ this)
attribute [local irreducible] Falls.Gate.State.send in
theorem follows : Follows (countJudge (tolls (L := L) d s g e)) (imitating P) (imitating P) (fun k v t _ n => owed g e v t + k ≤ n)
    ⟨d, d + s + 129 * e, 129 * e, 2 * e, 5 * d + 256 * s + 2 * g + 16512 * e, 0, g + 128 * e⟩ := by
  have still {α : Type} {v : View L} {t : Store E L} {c c'} {p p' : Below L α} (h : Paying d s g e (owed g e v t) c p) (l : c ≤ c') :
      (countJudge (tolls d s g e)).Still (fun k n => owed g e v t + k ≤ n) c' p p' :=
    fun k n r => Spent.mono (h.mono pay_less l k n r) fun a _ e => ⟨a, rfl, e.choose_spec.2⟩
  have moves {α : Type} {v : View L} {c c'} {p : Store E L → Below L (α × Store E L)} (h : ∀ t, Paying d s g e (owed g e v t) c (p t))
      (u : ∀ t, Leaves (·.2.tossed = t.tossed) (p t)) (l : c ≤ c') :
      Turns (countJudge (tolls d s g e)) (fun k v t _ n => owed g e v t + k ≤ n) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).mono pay_less l k n r) (u t)) fun a _ e =>
      ⟨a, rfl, by simpa only [owed, waiting', e.2] using e.1.choose_spec.2⟩
  have goes {v : View L} {c c'} {p : Store E L → Below L (Store E L)} (h : ∀ t, Paying d s g e (owed g e v t) c (p t))
      (u : ∀ t, Leaves (·.tossed = t.tossed) (p t)) (l : c ≤ c') :
      Goes (countJudge (tolls d s g e)) (fun k v t _ n => owed g e v t + k ≤ n) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).mono pay_less l k n r) (u t)) fun a _ e =>
      ⟨a, by simpa only [owed, waiting', e.2] using e.1.choose_spec.2⟩
  have sent (t m x j) := (pay_send (d := 0) (s := 0) (g := 0) (φ := 0) (L := L) P t m x j).2
  have z {n : ℕ} : 0 ≤ n := Nat.zero_le n
  refine {
    less := fun _ _ _ _ _ _ => pay_less _ _ _, low := by dsimp only; omega, low' := by dsimp only; omega
    up := fun _ _ _ _ => still (by_top _) le_rfl
    commit := fun _ _ _ _ _ => still (by_read _ _ _) (by dsimp only; omega)
    gate := fun _ t _ a b c x => still (by_ask t.gate a b c x) (by dsimp only; omega)
    edge := fun _ _ _ _ _ _ => moves (fun t => (by_pad t _ _).map _) (fun _ => leaves_map _ fun _ => rfl) (by dsimp only; omega)
    value := fun _ _ => moves (fun _ => (Still.sample (c := 0) pay_less _).map _) (fun _ => leaves_map _ fun _ => rfl) z
    look := fun _ _ _ _ => still (by_looked _) (by dsimp only; omega)
    give := fun _ _ _ _ => goes (c := 0) (fun _ => .pure pay_less _) (fun _ => rfl) z
    enter := fun _ _ _ => goes (c := 0) (fun _ => .pure pay_less _) (fun _ => rfl) z
    lot := fun _ _ _ _ _ => moves (fun _ => (Still.lot pay_less _ _ _ _ _).map _) (fun _ => leaves_map _ fun _ => rfl) z
    fix := fun _ _ _ => moves (fun _ => (Still.lot pay_less _ _ _ _ _).map _) (fun _ => leaves_map _ fun _ => rfl) z
    bare := fun _ _ _ _ _ => moves (fun _ => (Still.sample (c := 0) pay_less _).bind fun _ => (Still.opens pay_less _ _ _).map _)
      (fun _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl) z
    «unseal» := fun _ _ _ => moves (fun t => by_unseal P t _ _) (fun t => (pay_unseal (d := 0) (s := 0) (g := 0) (φ := 0) P t _ _).2)
      (by dsimp only; omega)
    test := fun _ _ _ _ => moves (fun _ => Still.map _ (.ite (.pure pay_less _) (.map _ (by_read _ _ _))))
      (fun _ => leaves_map _ fun _ => rfl) le_rfl
    settle := fun m _ _ => goes (fun t => by_settle P t m _ _) (fun t => (pay_settle (d := 0) (s := 0) (g := 0) (φ := 0) P t m _ _).2)
      (by dsimp only; omega)
    free := fun _ _ _ _ _ => goes (c := 0) (fun _ => .pure pay_less _) (fun _ => rfl) z
    emit := fun _ _ _ _ => moves (fun t => (by_gate t.gate _ _ _ _).map _) (fun _ => leaves_map _ fun _ => rfl) (by dsimp only; omega)
    tell := fun m y => moves (c := 128 * e + g) (fun t => (by_send P t m (y.onValue P) _).map _)
      (fun t => leaves_bind (sent t m _ _) fun _ u => u) (by dsimp only; omega)
    close := fun m y v' l' => moves (c := 0 + (128 * e + g) + (128 * e + (g + 256 * s)))
      (fun t => (by_send P t _ (y.onResponse P v') _).bind fun r => (by_send P r.2 _ (y.onLock P v' l') _).bind fun _ => .pure pay_less _)
      (fun t => leaves_bind (sent t _ _ _) fun r u => leaves_bind (sent r.2 _ _ _) fun _ u' => u'.trans u) (by dsimp only; omega)
    mark := fun _ i => moves (fun _ => (by_below (.fall i)).map _) (fun _ => leaves_map _ fun _ => rfl)
      (by dsimp only [Sums.Steady.Count.rate]; omega)
    sync := fun m _ _ => goes (fun t => by_sync P t m _ _) (fun t => (pay_sync (d := 0) (s := 0) (g := 0) (φ := 0) P t m _ _).2)
      (by dsimp only; omega)
    grow := fun k v y t _ n r => ?_, frees := rfl, coin := fun m tid l u k t _ n r => ?_ }
  · refine Spent.bind (spent_and (by_due (φ := owed g e m.listed t) P m _ _ tid l u (k + e) n (by
      have : owed g e m.listed t + (k + 129 * e) ≤ n := r
      omega)) (due_new P m _ _ _ tid l u)) ?_
    rintro (_ | c | y) n ⟨⟨_, -, r⟩, new⟩
    · exact Spent.bind (by_cell (.coin _) k n r) fun a _ q => ⟨(a, t), rfl, q.choose_spec.2⟩
    · exact ⟨(c, t), rfl, pay_less _ _ _ (Nat.le_add_right ..) r⟩
    · obtain ⟨mem, un⟩ := new y rfl
      have drop (a : Digest) := owed_toss (g := g) (e := e) (t' := { t with
        tossed := update t.tossed y (some (u, a, t.made)), made := t.made + y.1.extra + 1 }) mem (Option.map_eq_none_iff.1 un) rfl
      have := drop 0
      refine ⟨show g ≤ n by omega, fun a => ⟨(a.getD 0, t), rfl, ?_⟩⟩
      exact (Nat.add_le_add_right (Nat.le_sub_of_add_le (drop (a.getD 0))) k).trans (show _ ≤ n - g by omega)
  · have : waiting' (y :: v) t ≤ waiting' v t + 1 := by
      unfold waiting'; rw [List.toFinset_cons, filter_insert]; split_ifs
      exacts [card_insert_le .., Nat.le_succ _]
    have := Nat.mul_le_mul_left (g + 128 * e) this
    simp only [owed] at r ⊢; rw [Nat.mul_succ] at this; omega
theorem spent_tosses (k : ℕ) : ∀ (l : View L) (t : Store E L) n, owed g e m.listed t + k ≤ n →
    Spent (tolls d s g e) (l.foldlM (fun t y => toss P m y t) t) n fun t' j => owed g e m.listed t' + k ≤ j
  | [], _, _, r => r
  | y :: l, t, n, r => by
    rw [List.foldlM_cons]
    refine Spent.bind (P := fun t' j => owed g e m.listed t' + k ≤ j) ?_ fun t' j => spent_tosses k l t' j
    unfold toss
    split_ifs with c
    swap; · exact r
    have drop (u : List Digest) (a : Digest) := owed_toss (g := g) (e := e) (t' := { t with
      tossed := update t.tossed y (some (u, a, t.made)), made := t.made + y.1.extra + 1 }) (List.mem_of_find?_eq_some c.1.1) c.2 rfl
    have := drop [] 0
    refine Spent.bind (by_pieces (φ := 0) P t.seals y (n - 128 * e) n (by omega)) ?_
    rintro u j ⟨_, -, l⟩
    refine ⟨show g ≤ j by omega, fun a => ?_⟩
    exact (Nat.add_le_add_right (Nat.le_sub_of_add_le (drop u (a.getD 0))) k).trans (show _ ≤ j - g by omega)

/-! ## Requests -/
/-- The routine that answers a call in superposition. -/
def reading (t : Store E L) : (x : Call E L) → Below L x.Reply
  | .ora z => oracle (imitating P) m ((eager P).coin m t) t z
  | .read r (.coins i string u x) => coinsAt P (imitating P) m t ⟨r, i, string, u, x⟩
  | x => pure (Tamper.any x)
theorem serve_reading {x : Call E L} (h : looks (.inl x)) : serve P (imitating P) (eager P) x (m, t) = (·, m, t) <$> reading P m t x := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h
theorem serve_other {x : Call E L} (h : ¬ looks (.inl x)) : serve P (imitating P) (eager P) x (m, t) =
    (imitating P).serve P x (m, t) >>= fun r => (r.1, r.2.1, ·) <$> (eager P).after x r.2.1 r.2.2 := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl h | rfl
theorem weigh_reading (x : Call E L) (k) : Weigh Sums.Steady.looks k (reading P m t x) (max k 2) := by
  have one : 1 ≤ max k 2 := by omega
  have up (z) : Weigh Sums.Steady.looks k (top (L := L) z) (max k 2) := weigh_below rfl (le_max_left ..)
  have commit (st o) : Weigh Sums.Steady.looks k (t.seals.read (sealed (L := L)) st o) (max k 2) := by
    unfold Commit.State.read; cases t.seals.place st o
    exacts [trivial, ⟨one, fun _ => ⟨by omega, fun _ => trivial⟩⟩]
  have look (z : Place L) : Weigh Sums.Steady.looks k (looked z) (max k 2) := weigh_map _ (weigh_below rfl (le_max_left ..))
  rcases x with z | ⟨r, _ | _ | ⟨i, a, u, x⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try trivial
  · cases z
    case coin => exact weigh_elim (weigh_cell (V := Cell.Ans) (z := .coin _) one) fun _ => trivial
    case gate a i κ x =>
      exact weigh_map _ (weigh_map _ (weigh_ite (weigh_elim (weigh_cell (V := Cell.Ans) (z := .gate _) one) fun _ => trivial)
        (weigh_cell (V := Cell.Ans) (z := .gate _) one)))
    all_goals first | exact weigh_map _ (weigh_map _ (up _)) | exact weigh_map _ (weigh_map _ (commit _ _))
  · refine weigh_ite (weigh_map _ ?_) trivial
    cases u <;> first | exact weigh_map _ (look _) | exact weigh_map _ (weigh_elim (look _) fun _ => trivial)
theorem by_reading (x : Call E L) : Paying d s g e φ (max (max d s) (2 * e)) (reading P m t x) := by
  have up {α : Type} {p : Below L α} {c} (h : Paying d s g e φ c p) (l : c ≤ max (max d s) (2 * e) := by omega) := h.mono pay_less l
  rcases x with z | ⟨r, _ | _ | ⟨i, a, u, x⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try exact .pure pay_less _
  · cases z
    case coin => exact up (.elim (by_cell (.coin _)) fun _ => .pure pay_less _)
    case gate a i κ x => exact up (((by_ask t.gate a i κ x).map _).map _)
    all_goals first | exact up (((by_top _).map _).map _) | exact up (((by_read _ _ _).map _).map _)
  · refine up (c := s) (.ite (.map _ ?_) (.pure pay_less _))
    cases u <;> first | exact (by_looked _).map _ | exact ((by_looked _).elim fun _ => .pure pay_less _).map _
theorem spent_serve (x : Call E L) (k j : ℕ) (r : owed g e m.listed t + k + rate d s g e (.inl x) ≤ j) :
    Spent (tolls d s g e) (serve P (imitating P) (eager P) x (m, t)) j fun y j => owed g e y.2.1.listed y.2.2 + k ≤ j := by
  unfold rate at r
  split_ifs at r with hx
  · rw [serve_reading P m hx]
    exact Spent.map ((by_reading (φ := owed g e m.listed t) P m x k j (by omega)).mono fun _ _ u => u.choose_spec.2)
  rw [serve_other P m hx]
  refine ((follows P).serve x m k t t j (by unfold Rates.of; split_ifs <;> dsimp only <;> omega)).bind ?_
  rintro ⟨y, m, t⟩ j ⟨_, -, -, r⟩
  refine Spent.map ?_
  cases x
  case reveal => exact spent_tosses P m k _ t j r
  case bare => exact spent_tosses P m k _ t j r
  all_goals exact r
omit P m
/-- The answers of imitate after the change. -/
def host (F : Primitives E) : (x : Both E L) → Table × Memory E L × Store E L → Below L (x.Reply × Table × Memory E L × Store E L)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> serve ⟨F, s.1⟩ (imitating ⟨F, s.1⟩) (eager ⟨F, s.1⟩) x s.2
  | .inr y, s => (fun r => (r, s.1, s.2.1.stored y r, s.2.2)) <$> below (.deal y)
theorem spent_host (F : Primitives E) (x : Both E L) (y k j) (r : owed g e y.2.1.listed y.2.2 + k + rate d s g e x ≤ j) :
    Spent (tolls d s g e) (host F x y) j fun y j => owed g e y.2.2.1.listed y.2.2.2 + k ≤ j := by
  rcases x with x | x
  · exact Spent.map (spent_serve _ _ x k j r)
  · have l : Sums.Steady.Count.rate d s g (.deal x) ≤ rate d s g e (E := E) (.inr x) := by
      show ite _ _ _ ≤ ite (x.reads = true) _ _
      split_ifs <;> omega
    refine ⟨show Sums.Steady.Count.rate d s g (.deal x) ≤ j by omega, fun a => ?_⟩
    obtain ⟨_, u⟩ := stored_held y.2.1 x a
    show owed g e (y.2.1.stored x a).listed y.2.2 + k ≤ j - Sums.Steady.Count.rate d s g (.deal x)
    rw [u]; dsimp only; omega
open Graupel.Adaptive.After.Steady.Count
variable (L) (S : Source) (F : Primitives E)
/-- What the steps of imitate cost, with the weight e on private calls. -/
theorem funded_imitate (d s g e : ℕ) : ∃ Inv ψ, Funded (imitate L S F) (After.rate (rate d s g e) g)
    (sided (After.rate (Sums.Steady.Count.rate d s g) g) e) Inv ψ (3 * d) 0 := by
  refine funded_through (host := host F) (early := fun x y => if x.isEarly then host F x y else pure (Tamper.any x, y))
    (φ := fun y => owed g e y.2.1.listed y.2.2) (φ₀ := fun y => owed g e y.2.1.listed y.2.2) le_rfl
    (fun i k => ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ =>
      show _ * 0 + k ≤ 3 * d + k - d - d - d by omega⟩⟩⟩)
    (spent_host F) (fun x y k j r => ?_) (fun _ _ => le_rfl) fun _ _ => le_rfl
  split_ifs
  exacts [spent_host F x y k j r, (Nat.le_add_right ..).trans r]
theorem profile_imitate : (imitate L S F).Profile (steady S) (Moves.Steady.middle S) (max · 2) := by
  have all : Keeps looks Sums.Steady.looks (max · 2) (host (L := L) F) := by
    rintro (x | y) ⟨T, m, t⟩ hx
    · exact ⟨_, (congrArg _ (serve_reading _ m hx)).trans (Functor.map_map ..), weigh_reading _ m x⟩
    · refine ⟨below (.deal y), ?_, fun k => weigh_below hx (le_max_left ..)⟩
      cases y <;> first | rfl | cases hx
  refine profile_through (host := host F) (early := fun x y => if x.isEarly then host F x y else pure (Tamper.any x, y)) all fun x s hx => ?_
  beta_reduce; split_ifs
  exacts [all x s hx, ⟨pure _, rfl, fun _ => trivial⟩]
end Graupel.Reshare.Moves.Wide.Steady.Count
