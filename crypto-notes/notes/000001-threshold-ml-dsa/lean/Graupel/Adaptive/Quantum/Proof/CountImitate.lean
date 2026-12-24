import Graupel.Adaptive.Quantum.Proof.CountBase
/-! # The calls of the layer imitate with steady oracle calls -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Graupel.Proof.Whole (sided)
set_option maxRecDepth 8000
attribute [local irreducible] each
section
variable {Q α β : Type} {R : Q → Type} {L : α → Prop}
/-- Each result that can occur meets L. -/
def Ends (L : α → Prop) : Prog Q R α → Prop
  | .ret a => L a
  | .draw p k => ∀ b ∈ p.support, Ends L (k b)
  | .ask _ k => ∀ r, Ends L (k r)
theorem ends_of {p : Prog Q R α} (l : Leaves L p) : Ends L p := by
  induction p with
  | ret a => exact l
  | draw q f ih => exact fun b _ => ih b (l b)
  | ask x f ih => exact fun r => ih r (l r)
theorem Spent.ends {w : Q → ℕ} {p : Prog Q R α} {n A} (h : Spent w p n A) (l : Ends L p) : Spent w p n fun a m => A a m ∧ L a := by
  induction p generalizing n with
  | ret a => exact ⟨h, l⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) (l b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem Ends.bind {M : β → Prop} {p : Prog Q R β} {f : β → Prog Q R α} (h : Ends M p) (k : ∀ b, M b → Ends L (f b)) : Ends L (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact fun r => ih r (h r)
end

/-! ## A gate value that was read stays -/
namespace Gate.State
/-- Each value that is unread in s' is unread in s. -/
def Kept (s s' : State) : Prop := ∀ x, s'.value x = none → s.value x = none
theorem kept_update (s : State) (e : Edge) (v : Key) {s' : State} (h : s'.value = update s.value e (some v)) : s.Kept s' := fun x u => by
  rw [h] at u
  by_cases c : x = e
  · subst c; simp at u
  · rwa [update_of_ne c] at u
theorem enter_value (s : State) {e : Edge} (v : Key) (h : s.value e = none) : (s.enter e v).value = update s.value e (some v) := by
  unfold enter; rw [if_neg (by simp [h])]; dsimp only
  split
  · split_ifs <;> rfl
  · rfl
theorem kept_edge (s : State) (e : Edge) : ∀ r ∈ (s.edge e).support, s.Kept r.2 := fun r h => by
  unfold edge at h
  cases u : s.value e with
  | some v => rw [u] at h; cases (PMF.mem_support_pure_iff ..).1 h; exact fun _ => id
  | none =>
    rw [u] at h
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    refine kept_update s e v ?_
    dsimp only
    split
    · split_ifs <;> rfl
    · rfl
theorem kept_edges (e : Party → Edge) : ∀ (l : List Party) (s : State), ∀ r ∈ (edges e l s).support, s.Kept r.2
  | [], s, r, h => by cases (PMF.mem_support_pure_iff ..).1 h; exact fun _ => id
  | j :: l, s, r, h => by
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact fun x u => kept_edge s _ a ha x (kept_edges e l a.2 b hb x u)
theorem kept_send {Z : Type} {V : Z → Type} (s : State) (cell : Cell → Prog Z V Opener) (d i S I) :
    Ends (fun r => s.Kept r.2) (s.send cell d i S I) := by
  unfold send; dsimp only
  split_ifs <;> exact Ends.bind (M := fun r => r.2.value = s.value) (ends_of (leaves_map _ fun _ => rfl))
    fun r e t ht x u => e ▸ kept_edges _ _ r.2 t ht x u
end Gate.State

namespace Wide.Steady
variable {α : Type} {E : Evaluator} (P : Setting E) (d s g e : ℕ)
/-- A count with the weight e on private calls, and with φ set aside. -/
abbrev Paying (φ c : ℕ) (p : Below α) : Prop := (countJudge (sided (Sums.Call.rate d s g) e)).Still (fun k n => φ + k ≤ n) c p p
variable {d s g e} {φ : ℕ}
theorem by_below (x : Sums.Call) : Paying d s g e φ (x.rate d s g) (below x) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := sided (Sums.Call.rate d s g) e) (Sum.inl x) le_rfl)
theorem by_cell (z : Cell) : Paying d s g e φ e (cell z) :=
  still_count (Whole.costs_call (R := Two Sums.Call.Reply Cell.Ans) (w := sided (Sums.Call.rate d s g) e) (Sum.inr z) le_rfl)
theorem by_top (z) : Paying d s g e φ d (top z) := by_below (.ora z)
theorem by_looked (z) : Paying d s g e φ s (looked z) := (by_below (.look z)).map _
theorem by_sealed (z) : Paying d s g e φ (2 * e) (sealed z) :=
  Still.mono pay_less (c := 0 + e + e) ((by_cell (.seal (.inl z))).bind fun _ => (by_cell (.seal (.inr _))).bind fun _ => .pure pay_less _) (by omega)
theorem by_read (c : Seals') (st o) : Paying d s g e φ (2 * e) (c.read sealed st o) := by
  unfold Commit.State.read; cases c.place st o; exacts [.pure pay_less _, by_sealed _]
theorem still_behind {Q : Type} {R : Q → Type} {j : Judge R R} {T : ℕ → j.W → Prop} {c : ℕ} (less : ∀ k k' w, k ≤ k' → T k' w → T k w)
    {r : Stem × Digest → Prog Q R (Digest × Rounded)} (h : ∀ z, j.Still T c (r z) (r z)) (a st x) :
    j.Still T c (behind a r st x) (behind a r st x) := by
  unfold behind; split_ifs; exacts [.pure less _, h _]
theorem by_ask (c : Gate.State) (a i κ x) : Paying d s g e φ e (c.ask (fun z => cell (.gate z)) a i κ x) :=
  .ite (.elim (by_cell (.gate _)) fun _ => .pure pay_less _) (by_cell (.gate _))
variable (t : Store E) (m : Memory E)
theorem by_pad (z) : Paying d s g e φ e (t.pad z) := .elim (by_cell (.pad z)) fun _ => .pure pay_less _
theorem by_gate (c : Gate.State) (a i S I) : Paying d s g e φ (56 * e) (c.send (fun z => cell (.gate z)) a i S I) := by
  unfold Gate.State.send; dsimp only
  split_ifs
  · exact Still.mono pay_less (Still.bind (c := 0) (c' := 0) (.map _ (.sample pay_less _)) fun _ => .map _ (.sample pay_less _)) (by omega)
  · exact Still.mono pay_less (Still.bind (c' := 0) (.map _ (Still.each pay_less fun _ => .ite (.map _ (by_ask c _ _ _ _)) (.pure pay_less _)))
      fun _ => .map _ (.sample pay_less _)) (by omega)
theorem by_toward (x D j) : Paying d s g e φ (128 * e) (t.toward P x D j) :=
  (Still.each pay_less fun _ => .ite (by_pad t _) (.pure pay_less _)).map _
theorem by_total (x H) : Paying d s g e φ (x.price s g) (t.total P m x H) := by
  cases x
  · exact .pure pay_less _
  · exact (by_below (.tell ..)).map _
  · exact (by_below (.lock ..)).map _
  · refine Still.mono pay_less (c := 0 + 128 * (2 * s) + g) ((by_below (.seal ..)).bind fun _ =>
      (Still.each pay_less fun _ => ?_).bind fun _ => .pure pay_less _) (by simp only [Input.price]; omega)
    split
    exacts [.ite ((Still.nonce pay_less P by_looked _ _).map _) (.pure pay_less _), .pure pay_less _]
/-- The coins and the gate stay as they are. -/
def Alike (t t' : Store E) : Prop := t'.tossed = t.tossed ∧ t'.gate = t.gate
theorem by_send (x j) : Paying d s g e φ (128 * e + x.price s g) (t.send P m x j) ∧ Leaves (fun r => Alike t r.2) (t.send P m x j) := by
  unfold Store.send; dsimp only
  split_ifs
  · exact ⟨((by_total P t m x _).map _).bind fun _ => (by_toward P t _ _ _).map _,
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨(Still.sample pay_less _).bind fun _ => (by_toward P t _ _ _).map _,
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
theorem by_settle (W a) : Paying d s g e φ (g + 16512 * e) (t.settle P m W a) ∧ Leaves (Alike t) (t.settle P m W a) :=
  ⟨Still.mono pay_less (c := 0 + g + 128 * e + 128 * (128 * e) + 0) ((Still.sample pay_less _).bind fun _ =>
    (Still.each pay_less fun _ => .ite (by_toward P t _ _ _) (.pure pay_less _)).bind fun _ =>
    (Still.each pay_less fun _ => .ite (still_behind pay_less (fun _ => by_cell _) _ _ _) (.pure pay_less _)).bind fun _ =>
    (by_below (.moment _)).bind fun _ => .pure pay_less _) (by omega),
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩⟩
theorem by_unseal (h u) : Paying d s g e φ (2 * s + 128 * e) (t.unseal P h u) ∧ Leaves (fun r => Alike t r.2) (t.unseal P h u) :=
  ⟨Still.mono pay_less (c := 0 + (0 + 128 * e + 2 * s)) (Still.bind (.elim ((Still.nonce pay_less P by_looked _ _).bind fun _ =>
    (by_toward P t _ _ _).bind fun _ => .pure pay_less _) fun _ => .pure pay_less _) fun _ => (Still.opens pay_less _ _ _).map _) (by omega),
  leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
theorem by_sync (x i) : Paying d s g e φ (5 * d + 256 * s + g) (t.sync P m x i) ∧ Leaves (Alike t) (t.sync P m x i) := by
  have := price_le (s := s) (g := g) x
  unfold Store.sync; dsimp only
  split_ifs <;> refine ⟨?_, leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
  · exact Still.mono pay_less (c := 0 + _) (((Still.worth pay_less P by_looked by_top _ _ _ _).map _).bind fun _ =>
      (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + _) (((by_total P t m x _).map _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
  · exact Still.mono pay_less (c := 0 + 0) ((Still.sample pay_less _).bind fun _ => (Still.sample pay_less _).map _) (by omega)
theorem by_pieces (c : Seals') (y) : Paying d s g e φ (128 * e) (pieces P c y fun z => cell (.seal (.inr z))) :=
  (Still.each pay_less fun _ => .ite (still_behind pay_less (fun _ => by_cell _) _ _ _) (.pure pay_less _)).map _
theorem by_due (c kept tid L u) : Paying d s g e φ (128 * e) (m.due P c (fun z => cell (.seal (.inr z))) kept tid L u) := by
  unfold Memory.due
  split; · exact .pure pay_less _
  split; · exact .pure pay_less _
  exact .ite (.map _ (Still.each pay_less fun _ => .ite (still_behind pay_less (fun _ => by_cell _) _ _ _) (.pure pay_less _))) (.pure pay_less _)

/-! ## What is set aside -/
/-- The points of S whose value is unread. -/
def unread (S : Finset Gate.Edge) (t : Store E) : ℕ := #{x ∈ S | t.gate.value x = none}
/-- The price of the coins that may still come, and of the values that may still be read. -/
def owed (g e : ℕ) (S : Finset Gate.Edge) (l : List (Task × ByParty Digest)) (t : Store E) : ℕ :=
  (g + 128 * e) * waiting' l t + e * unread S t
variable {t} {t' : Store E} {S : Finset Gate.Edge} {l : List (Task × ByParty Digest)}
theorem unread_le (h : t.gate.Kept t'.gate) : unread S t' ≤ unread S t :=
  card_le_card fun x u => mem_filter.2 ⟨(mem_filter.1 u).1, h x (mem_filter.1 u).2⟩
theorem owed_le (h : t'.tossed = t.tossed) (h' : t.gate.Kept t'.gate) : owed g e S l t' ≤ owed g e S l t := by
  unfold owed waiting'; rw [h]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (unread_le h')) _
theorem owed_toss {y u} (mem : y ∈ l) (un : t.tossed y = none) (h : t'.tossed = update t.tossed y (some u)) (h' : t'.gate = t.gate) :
    owed g e S l t' + (g + 128 * e) ≤ owed g e S l t := by
  have : waiting' l t' + 1 ≤ waiting' l t := by
    refine card_lt_card ⟨fun x c => ?_, fun c => ?_⟩
    · simp only [mem_filter, h] at c ⊢
      by_cases q : x = y
      · exact ⟨c.1, q ▸ un⟩
      · exact ⟨c.1, (update_of_ne q ..).symm.trans c.2⟩
    · have := c (mem_filter.2 ⟨List.mem_toFinset.2 mem, un⟩)
      simp [h] at this
  have := Nat.mul_le_mul_left (g + 128 * e) this
  unfold owed unread; rw [h']; rw [Nat.mul_succ] at this; omega
attribute [local irreducible] Gate.State.send in
theorem steady_follows (S : Finset Gate.Edge) : Follows (countJudge (sided (Sums.Call.rate d s g) e)) (imitating P) (imitating P)
    (fun k v t _ n => owed g e S v.2 t + k ≤ n)
    ⟨d, d + s + 129 * e, 129 * e, 2 * e, 5 * d + 256 * s + 2 * g + 16512 * e, 0, g + 128 * e⟩ := by
  have still {α : Type} {v : View} {t : Store E} {c c'} {p p' : Below α} (h : Paying d s g e (owed g e S v.2 t) c p) (l : c ≤ c') :
      (countJudge (sided (Sums.Call.rate d s g) e)).Still (fun k n => owed g e S v.2 t + k ≤ n) c' p p' :=
    fun k n r => Spent.mono (h.mono pay_less l k n r) fun a _ e => ⟨a, rfl, e.choose_spec.2⟩
  have moves {α : Type} {v : View} {c c'} {p : Store E → Below (α × Store E)} (h : ∀ t, Paying d s g e (owed g e S v.2 t) c (p t) ∧
      Ends (fun r => r.2.tossed = t.tossed ∧ t.gate.Kept r.2.gate) (p t)) (l : c ≤ c') :
      Moves (countJudge (sided (Sums.Call.rate d s g) e)) (fun k v t _ n => owed g e S v.2 t + k ≤ n) v c' p p :=
    fun k t _ n r => Spent.mono (Spent.ends ((h t).1.mono pay_less l k n r) (h t).2) fun a _ u =>
      ⟨a, rfl, (Nat.add_le_add_right (owed_le u.2.1 u.2.2) _).trans u.1.choose_spec.2⟩
  have same {α : Type} {t : Store E} {p : Below (α × Store E)} (h : Leaves (fun r => Alike t r.2) p) :
      Ends (fun r => r.2.tossed = t.tossed ∧ t.gate.Kept r.2.gate) p := ends_of (Hops.Keygen.leaves_mono h fun _ u => ⟨u.1, u.2 ▸ fun _ => id⟩)
  have goes {v : View} {c c'} {p : Store E → Below (Store E)} (h : ∀ t, Paying d s g e (owed g e S v.2 t) c (p t) ∧
      Leaves (fun r => r.tossed = t.tossed ∧ r.gate.value = t.gate.value) (p t)) (l : c ≤ c') :
      Goes (countJudge (sided (Sums.Call.rate d s g) e)) (fun k v t _ n => owed g e S v.2 t + k ≤ n) v c' p p :=
    fun k t _ n r => Spent.mono (spent_and ((h t).1.mono pay_less l k n r) (h t).2) fun a _ u =>
      ⟨a, (Nat.add_le_add_right (owed_le u.2.1 fun _ q => u.2.2 ▸ q) _).trans u.1.choose_spec.2⟩
  have weak {t : Store E} {p : Below (Store E)} (h : Leaves (Alike t) p) :
      Leaves (fun r => r.tossed = t.tossed ∧ r.gate.value = t.gate.value) p := Hops.Keygen.leaves_mono h fun _ u => ⟨u.1, u.2 ▸ rfl⟩
  have z {n : ℕ} : 0 ≤ n := Nat.zero_le n
  refine {
    less := fun _ _ _ _ _ _ => pay_less _ _ _, low := by dsimp only; omega, low' := by dsimp only; omega
    up := fun _ _ _ _ => still (by_top _) le_rfl
    commit := fun _ _ _ _ _ => still (by_read _ _ _) (by dsimp only; omega)
    gate := fun _ t _ a b c x => still (by_ask t.gate a b c x) (by dsimp only; omega)
    other := fun _ _ _ k x _ => still (by_cell (.prf k x)) (by dsimp only; omega)
    edge := fun _ _ _ _ _ => moves (fun t => ⟨(by_pad t _).map _, same (leaves_map _ fun _ => ⟨rfl, rfl⟩)⟩) (by dsimp only; omega)
    value := fun _ x => moves (fun t => ⟨(Still.sample (c := 0) pay_less _).map _, fun r h => ⟨rfl, t.gate.kept_edge x r h⟩⟩) z
    look := fun _ _ _ _ => still (by_looked _) (by dsimp only; omega)
    lot := fun _ _ _ _ _ => moves (fun _ => ⟨(Still.lot pay_less _ _ _ _ _).map _, same (leaves_map _ fun _ => ⟨rfl, rfl⟩)⟩) z
    fix := fun _ _ _ => moves (fun _ => ⟨(Still.lot pay_less _ _ _ _ _).map _, same (leaves_map _ fun _ => ⟨rfl, rfl⟩)⟩) z
    bare := fun _ _ _ _ _ => moves (fun _ => ⟨(Still.sample (c := 0) pay_less _).bind fun _ => (Still.opens pay_less _ _ _).map _,
      same (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl⟩)⟩) z
    «unseal» := fun _ _ _ => moves (fun t => (by_unseal P t _ _).imp_right same) (by dsimp only; omega)
    test := fun _ _ _ _ => moves (fun _ => ⟨Still.map _ (.ite (.pure pay_less _) (.map _ (by_read _ _ _))),
      same (leaves_map _ fun _ => ⟨rfl, rfl⟩)⟩) le_rfl
    settle := fun m _ _ => goes (fun t => (by_settle P t m _ _).imp_right weak) (by dsimp only; omega)
    free := fun _ _ _ _ _ => goes (c := 0) (fun _ => ⟨.pure pay_less _, rfl, rfl⟩) z
    emit := fun _ _ _ _ => moves (fun t => ⟨(by_gate t.gate _ _ _ _).map _,
      (t.gate.kept_send _ _ _ _ _).bind fun _ u => ⟨rfl, u⟩⟩) (by dsimp only; omega)
    tell := fun m y => moves (c := 128 * e + g) (fun t => ⟨(by_send P t m (y.onValue P) _).1.map _,
      same (leaves_bind (by_send (d := d) (s := s) (g := g) (e := e) (φ := 0) P t m _ _).2 fun _ u => u)⟩) (by dsimp only; omega)
    close := fun m y v' l' => moves (c := 0 + (128 * e + g) + (128 * e + (g + 256 * s)))
      (fun t => ⟨(by_send P t _ (y.onResponse P v') _).1.bind fun r => (by_send P r.2 _ (y.onLock P v' l') _).1.bind fun _ => .pure pay_less _,
      same (leaves_bind (by_send (d := d) (s := s) (g := g) (e := e) (φ := 0) P t _ _ _).2 fun r u =>
        leaves_bind (by_send (d := d) (s := s) (g := g) (e := e) (φ := 0) P r.2 _ _ _).2 fun _ u' => ⟨u'.1.trans u.1, u'.2.trans u.2⟩)⟩)
      (by dsimp only; omega)
    mark := fun _ i => moves (fun _ => ⟨(by_below (.fall i)).map _, same (leaves_map _ fun _ => ⟨rfl, rfl⟩)⟩)
      (by dsimp only [Sums.Call.rate]; omega)
    sync := fun m _ _ => goes (fun t => (by_sync P t m _ _).imp_right weak) (by dsimp only; omega)
    finish := fun v _ k t t' n r => still (v := v) (t := t) (Still.each0 pay_less fun _ =>
      .elim (.sample pay_less _) fun _ => .pure pay_less _) z k n r
    grow := fun k v y t _ n r => ?_, frees := rfl, coin := fun m tid L u k t _ n r => ?_ }
  · refine Spent.bind (spent_and (by_due (φ := owed g e S m.listed t) P m _ _ tid L u (k + e) n (by
      have : owed g e S m.listed t + (k + 129 * e) ≤ n := r
      omega)) (due_new P m _ _ _ tid L u)) ?_
    rintro (_ | c | y) n ⟨⟨_, -, r⟩, new⟩
    · exact Spent.bind (by_cell (.coin _) k n r) fun a _ q => ⟨(a, t), rfl, q.choose_spec.2⟩
    · exact ⟨(c, t), rfl, pay_less _ _ _ (Nat.le_add_right ..) r⟩
    · obtain ⟨mem, un⟩ := new y rfl
      have drop (a : Digest) := owed_toss (g := g) (e := e) (S := S) (t' := { t with
        tossed := update t.tossed y (some (u, a, t.made)), made := t.made + y.1.extra + 1 }) mem (Option.map_eq_none_iff.1 un) rfl rfl
      have := drop 0
      refine ⟨show g ≤ n by omega, fun a => ⟨(a.getD 0, t), rfl, ?_⟩⟩
      exact (Nat.add_le_add_right (Nat.le_sub_of_add_le (drop (a.getD 0))) k).trans (show _ ≤ n - g by omega)
  · have : waiting' (y :: v.2) t ≤ waiting' v.2 t + 1 := by
      unfold waiting'; rw [List.toFinset_cons, filter_insert]; split_ifs
      exacts [card_insert_le .., Nat.le_succ _]
    have := Nat.mul_le_mul_left (g + 128 * e) this
    simp only [owed] at r ⊢; rw [Nat.mul_succ] at this; omega

/-! ## The steps before and after a request -/
theorem spent_tosses (k : ℕ) : ∀ (L : List (Task × ByParty Digest)) (t : Store E) n, owed g e S m.listed t + k ≤ n →
    Spent (sided (Sums.Call.rate d s g) e) (L.foldlM (fun t y => toss P m y t) t) n fun t' j => owed g e S m.listed t' + k ≤ j
  | [], _, _, r => r
  | y :: L, t, n, r => by
    rw [List.foldlM_cons]
    refine Spent.bind (P := fun t' j => owed g e S m.listed t' + k ≤ j) ?_ fun t' j => spent_tosses k L t' j
    unfold toss
    split_ifs with c
    swap; · exact r
    have drop (u : List Digest) (a : Digest) := owed_toss (g := g) (e := e) (S := S) (t' := { t with
      tossed := update t.tossed y (some (u, a, t.made)), made := t.made + y.1.extra + 1 }) (List.mem_of_find?_eq_some c.1.1) c.2 rfl rfl
    have := drop [] 0
    refine Spent.bind (by_pieces (φ := 0) P t.seals y (n - 128 * e) n (by omega)) ?_
    rintro u j ⟨_, -, l⟩
    refine ⟨show g ≤ j by omega, fun a => ?_⟩
    exact (Nat.add_le_add_right (Nat.le_sub_of_add_le (drop u (a.getD 0))) k).trans (show _ ≤ j - g by omega)
/-- Each value that is entered costs one private call. c is e for points outside S, and 0 for points of S. -/
theorem spent_fill (k c : ℕ) : ∀ (L : List Gate.Edge) (t : Store E) n, (∀ x ∈ L, x ∈ S ∨ e ≤ c) → owed g e S l t + k + L.length * c ≤ n →
    Spent (sided (Sums.Call.rate d s g) e) (fill m L t) n fun t' j => owed g e S l t' + k ≤ j
  | [], _, _, _, r => (Nat.le_add_right ..).trans r
  | x :: L, t, n, h, r => by
    rw [List.length_cons, Nat.succ_mul] at r
    unfold fill; rw [List.foldlM_cons]
    refine Spent.bind (P := fun t' j => owed g e S l t' + k + L.length * c ≤ j) ?_
      fun t' j => spent_fill k c L t' j fun y u => h y (List.mem_cons_of_mem _ u)
    split_ifs with q
    swap; · show _ ≤ n; omega
    have all (v : Key) : owed g e S l { t with gate := t.gate.enter x v } + e ≤ owed g e S l t + c := by
      have val := t.gate.enter_value v q.2
      rcases h x List.mem_cons_self with mem | le
      · have : unread S { t with gate := t.gate.enter x v } + 1 ≤ unread S t := by
          refine card_lt_card ⟨fun y u => mem_filter.2 ⟨(mem_filter.1 u).1, t.gate.kept_update x v val y (mem_filter.1 u).2⟩, fun u => ?_⟩
          have := (mem_filter.1 (u (mem_filter.2 ⟨mem, q.2⟩))).2
          simp [val] at this
        have := Nat.mul_le_mul_left e this
        rw [Nat.mul_succ] at this
        show _ * waiting' l t + _ + e ≤ owed g e S l t + c
        unfold owed; omega
      · exact Nat.add_le_add (owed_le rfl (t.gate.kept_update x v val)) le
    have := all 0
    exact ⟨show e ≤ n by omega, fun v => (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_sub_of_add_le (all v)) k) _).trans
      (show _ ≤ n - e by omega)⟩
/-- The points that are read at the end of a corruption. -/
def awaited (l : List (Digest × Party)) : List Gate.Edge := l.flatMap fun y => (List.finRange 128).map (Gate.edgeOf y.1 y.2)
/-- The weight of a request. -/
def rate (d s g e : ℕ) (x : Call E) : ℕ := if x.isOra then max (max d s) (2 * e) else 37 * d + 256 * s + 3 * g + 17409 * e
theorem costs_reading (z : Query) : Whole.Costs (sided (Sums.Call.rate d s g) e) ((reading P m t).oracle P m z) (max (max d s) (2 * e)) := by
  have up {α : Type} {p : Below α} {c : ℕ} (h : Paying d s g e 0 c p) (l : c ≤ max (max d s) (2 * e)) :
      (countJudge (sided (Sums.Call.rate d s g) e)).Still (· ≤ ·) (max (max d s) (2 * e))
        (right (V₀ := fun _ : Gate.Edge => Key) p) (right p) := fun k n r =>
    spent_right (Spent.mono (h.mono pay_less l k n (by omega)) fun a _ u => ⟨a, rfl, by simpa using u.choose_spec.2⟩)
  refine Spent.costs (Agree.oracle (j := countJudge (sided (Sums.Call.rate d s g) e)) (T := (· ≤ ·)) (r := reading P m t)
    (r' := reading P m t) P m ⟨fun _ => up (by_top _) (by omega), fun _ _ => up (by_read _ _ _) (by omega),
      fun _ => up (.elim (by_cell (.coin _)) fun _ => .pure pay_less _) (by omega), fun _ _ _ _ => up (by_ask _ _ _ _ _) (by omega),
      fun k x _ => up (by_cell (.prf k x)) (by omega), fun k x _ => ?_⟩ (fun _ _ _ => le_trans) z 0 _ (by omega))
  rcases x with _ | _ | _
  · exact up ((by_pad t _).map _) (by omega)
  · exact .elim (fun k (n : ℕ) (r : k + _ ≤ n) => ⟨show e ≤ n by omega, fun v => ⟨v, rfl, show k ≤ n - e by omega⟩⟩)
      fun _ k (n : ℕ) (r : k + _ ≤ n) => ⟨_, rfl, show k ≤ n by omega⟩
  · exact up (by_looked _) (by omega)
theorem spent_before (x : Call E) (u : List (Digest × Party)) (k j : ℕ) (r : owed g e (awaited u).toFinset l t + k + 384 * e ≤ j) :
    Spent (sided (Sums.Call.rate d s g) e) (before P m x (t, u)) j fun y j => owed g e (awaited y.2).toFinset l y.1 + k ≤ j := by
  cases x <;> try exact (Nat.le_add_right ..).trans r
  rename_i i W
  have few : ((W.t.signers.erase i).sort.flatMap fun k => [Gate.edgeOf (W.view P) i k, Gate.edgeOf (W.view P) k i]).length ≤ 256 := by
    have : (W.t.signers.erase i).sort.length ≤ 128 := by rw [length_sort]; simpa using card_le_univ (W.t.signers.erase i)
    rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]; omega
  have more : unread (awaited ((W.view P, i) :: u)).toFinset t ≤ 128 + unread (awaited u).toFinset t := by
    unfold unread awaited
    rw [List.flatMap_cons, List.toFinset_append, filter_union]
    exact (card_union_le ..).trans (Nat.add_le_add_right ((card_filter_le ..).trans ((List.toFinset_card_le _).trans (by simp))) _)
  have a := Nat.mul_le_mul_left e more; have b := Nat.mul_le_mul_right e few
  rw [Nat.mul_add] at a
  exact Spent.map (spent_fill (S := (awaited ((W.view P, i) :: u)).toFinset) (l := l) m k e _ t j (fun _ _ => .inr le_rfl)
    (by unfold owed at r ⊢; omega))
theorem spent_after (x : Call E) (u : List (Digest × Party)) (k j : ℕ) (r : owed g e (awaited u).toFinset m.listed t + k ≤ j) :
    Spent (sided (Sums.Call.rate d s g) e) (after P m u x t) j fun y j => owed g e (awaited u).toFinset m.listed y + k ≤ j := by
  cases x
  case reveal => exact spent_right (spent_tosses P m k _ t j r)
  case bare => exact spent_right (spent_tosses P m k _ t j r)
  case finish => exact spent_fill (S := (awaited u).toFinset) m k 0 (awaited u) t j (fun _ u => .inl (List.mem_toFinset.2 u)) r
  all_goals exact r
theorem answering_eq {x : Call E} (hx : ¬ x.isOra) (u) : answering P x (m, t, u) = before P m x (t, u) >>= fun s =>
    right ((imitating P).serve P x (m, s.1)) >>= fun r => (r.1, r.2.1, ·, s.2) <$> after P r.2.1 s.2 x r.2.2 := by
  cases x <;> first | rfl | exact absurd rfl hx
theorem spent_answering (x : Call E) (u : List (Digest × Party)) (k j : ℕ)
    (r : owed g e (awaited u).toFinset m.listed t + k + rate d s g e x ≤ j) : Spent (sided (Sums.Call.rate d s g) e)
      (answering P x (m, t, u)) j fun y j => owed g e (awaited y.2.2.2).toFinset y.2.1.listed y.2.2.1 + k ≤ j := by
  unfold rate at r
  split_ifs at r with hx
  · cases x <;> try cases hx
    exact Spent.map (spent_of (costs_reading P m _) (leaves_true _) (by omega) fun _ _ _ _ => show owed g e (awaited u).toFinset m.listed t + k ≤ _ by omega)
  rw [answering_eq P m hx]
  refine (spent_before (l := m.listed) P m x u (k + (37 * d + 256 * s + 3 * g + 17025 * e)) j (by omega)).bind ?_
  rintro ⟨t, u⟩ j r
  refine (spent_right ((steady_follows P (awaited u).toFinset).serve x m k t t j (by
    rw [Rates.of, if_neg hx]; dsimp only [Memory.view] at r ⊢; omega))).bind ?_
  rintro ⟨y, m, t⟩ j ⟨_, -, -, r⟩
  exact Spent.map (spent_after P m x u k j r)
omit P m
variable (F : Primitives E) (n N : ℕ)
theorem funded_imitate : Funded (imitate F n N) (rate d s g e) (sided (Sums.Call.rate d s g) e) (fun _ => True)
    (fun y => owed g e (awaited y.2.2.2).toFinset y.2.1.listed y.2.2.1) (3 * d) 0 := by
  refine ⟨fun i k => Spent.map (spent_right ?_), fun x ⟨T, m, t, l⟩ k j _ r =>
    Spent.map ((spent_answering ⟨F, n, N, T⟩ m x l k j r).mono fun _ _ u => ⟨trivial, u⟩), fun _ _ _ => trivial⟩
  refine ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ => ⟨trivial, ?_⟩⟩⟩⟩
  show _ * 0 + e * 0 + k ≤ 3 * d + k - d - d - d
  omega
theorem profile_imitate : (imitate F n N).Profile Call.isOra Sums.Steady.looks (max · 2) := by
  rintro x ⟨T, m, t, l⟩ hx
  cases x <;> try cases hx
  refine ⟨_, Functor.map_map .., fun k => ?_⟩
  have up {α : Type} {p : Below α} (h : Weigh Sums.Steady.looks k p (max k 2)) :
      Weigh Sums.Steady.looks k (right (V₀ := fun _ : Gate.Edge => Key) p) (max k 2) := by
    generalize max k 2 = c at h
    induction p generalizing c with
    | ret a => trivial
    | draw q f ih => exact h.elim
    | ask y f ih => rcases y with x | z; exacts [⟨h.1, h.2.1, fun r => ih r _ (h.2.2 r)⟩, ⟨h.1, fun r => ih r _ (h.2 r)⟩]
  have one : 1 ≤ max k 2 := by omega
  have held {Z : Type} {V : Z → Type} {z : Z} (x : Option (V z)) : Weigh Sums.Steady.looks k
      (x.elim (call (Sum.inr z)) pure : Prog _ (Two Sums.Call.Reply V) (V z)) (max k 2) := weigh_elim (weigh_cell one) fun _ => trivial
  refine weigh_oracle _ m (fun _ => up (weigh_below rfl (le_max_left ..))) (fun st o => up ?_)
    (fun p => up (held (V := Cell.Ans) (z := .coin p) _))
    (fun a i κ x => up ?_) (fun _ _ => up (weigh_cell one)) ?_ _
  · unfold Commit.State.read; cases t.seals.place st o
    exacts [trivial, ⟨one, fun _ => ⟨by omega, fun _ => trivial⟩⟩]
  · show Weigh _ k (t.gate.ask (fun z => cell (.gate z)) a i κ x) _
    unfold Gate.State.ask; split_ifs
    · cases (t.gate.star a i).bind (·.2 x); exacts [weigh_cell one, trivial]
    · exact weigh_cell one
  · rintro _ (⟨i, j, a, x⟩ | ⟨i, j, a, x⟩ | _)
    exacts [up (weigh_map _ (held (V := Cell.Ans) (z := .pad ((a, x), i, j)) _)),
      held (V := Two (fun _ : Gate.Edge => Key) Cell.Ans) (z := .inl ((i, j), a, x)) _,
      up (weigh_map _ (weigh_below rfl (le_max_left ..)))]
end Wide.Steady
end Graupel.Falls
