import Refine.Freshet.Proof.Carry.Model.Last
/-! # The calls of the reduction -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
namespace Count
open Prog.Calls

/-- The mark o weighs at most wH on a call of a table, wM on another move and wS on a signature of an identity key. -/
structure Weighs (o : Dealing.Move Y.G ⊕ Party Y × Bytes → Bool) (wH wM wS : ℕ) : Prop where
  (move : ∀ y, (o (.inl y)).toNat ≤ if Dealing.Move.isHash y then wH else wM) (sign : ∀ x, (o (.inr x)).toNat ≤ wS)
/-- The point is no draw of coins. -/
def Hash (z : Point Y.G) : Prop := Dealing.Move.isHash (.call z) = true
/-- The most calls and moves for one request. -/
def each (Y : Setting) (wH wM : ℕ) : ℕ := (Y.K * (Y.s.f + 1) + Y.s.n + 6) * wH + (Y.s.n + 2 * Y.K + 2) * wM
variable {o : Dealing.Move Y.G ⊕ Party Y × Bytes → Bool} {wH wM wS : ℕ} (W : Weighs o wH wM wS)
  {g : Group} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {t : Kept Y}
omit [Lock] in
theorem grid_length {α : Type} (K d : ℕ) (f : Fin K → Fin d → α) :
    ((List.finRange K).flatMap fun k => (List.finRange d).map (f k)).length = K * d := by simp
include W
namespace Weighs
theorem call {z : Point Y.G} (h : Hash z) : (Whole.move (.call z)).Calls o wH :=
  (Prog.Calls.call _).mono ((W.move _).trans (if_pos h).le)
theorem other {y : Dealing.Move Y.G} (h : Dealing.Move.isHash y = false := by rfl) : (Whole.move y).Calls o wM :=
  (Prog.Calls.call _).mono ((W.move _).trans (if_neg (by simp [h])).le)
theorem ask (κ l x) : (ask κ l x).Calls o wM := W.other
theorem askSign (i b) : (askSign i b).Calls o wS := (Prog.Calls.call _).mono (W.sign _)
theorem fetch (T : Y.Table) {zs : List (Point Y.G)} {n : ℕ} (hn : zs.length = n) (h : ∀ z ∈ zs, Hash z) :
    (fetch T zs).Calls o (n * wH) := by
  unfold Whole.fetch
  induction zs generalizing T n with
  | nil => trivial
  | cons z zs ih =>
    rw [List.foldlM_cons]
    exact (W.call (h z List.mem_cons_self)).map.bind_le (fun _ => ih _ rfl fun y hy => h y (List.mem_cons_of_mem _ hy))
      (by rw [← hn, List.length_cons, Nat.succ_mul]; omega)
theorem one (T : Y.Table) {z : Point Y.G} (h : Hash z := by rfl) : (Whole.fetch T [z]).Calls o (1 * wH) :=
  W.fetch T rfl fun _ e => List.mem_singleton.1 e ▸ h
theorem two (T : Y.Table) {z z' : Point Y.G} (h : Hash z := by rfl) (h' : Hash z' := by rfl) : (Whole.fetch T [z, z']).Calls o (2 * wH) :=
  W.fetch T rfl fun _ e => by rcases List.mem_pair.1 e with rfl | rfl; exacts [h, h']

theorem deals (x req) : (deals g κ l R t x req).Calls o (2 * wM) := by
  unfold Whole.deals
  dsimp only
  split
  · trivial
  · refine (W.ask ..).bind_le (b := wM + 0) (fun r => ?_) (by omega)
    split
    · refine (W.ask ..).bind fun _ => ?_
      split <;> trivial
    · trivial
theorem takes (x c i front pc) : (takes g κ l R t x c i front pc).Calls o (4 * wH + 2 * wM) := by
  unfold Whole.takes
  dsimp only
  split
  · trivial
  · refine .ite ?_ (.ite ((W.ask ..).bind_le (b := 0) (fun _ => trivial) (by omega)) trivial)
    refine (W.two _).bind_le (b := 2 * wH + (wM + (wM + 0))) (fun _ => (W.two _).bind fun _ => .ite ?_ trivial) (by omega)
    exact W.other.bind fun _ => (W.ask ..).bind fun _ => trivial
theorem shows (x c tags) : (shows g κ l R t x c tags).Calls o ((Y.s.n + 1) * wM) := by
  unfold Whole.shows
  split
  · trivial
  · refine (W.ask ..).bind_le (b := Y.s.n * (wM + 0) + 0) (fun _ => ?_) (by ring_nf; omega)
    refine .bind (Prog.Calls.each fun j => .ite trivial ?_) fun _ => trivial
    exact (W.ask ..).bind fun _ => trivial
theorem vouches (x c req columns) :
    (vouches g κ l R t x c req columns).Calls o ((Y.K * (Y.s.f + 1) + 2) * wH + (2 * Y.K + 2) * wM) := by
  unfold Whole.vouches
  dsimp only
  split
  · refine (W.fetch _ (n := Y.K * (Y.s.f + 1)) (grid_length ..) fun z hz => ?_).bind_le
      (b := 1 * wH + (1 * wH + (Y.K * wM + (wM + (wM + (Y.K * wM + 0)))))) (fun _ => (W.one _).bind fun _ => (W.one _).bind fun _ => ?_)
      (by ring_nf; omega)
    · obtain ⟨_, -, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
      rfl
    · split
      · refine .ite trivial ((Prog.Calls.each fun _ => (W.ask ..).map).bind fun _ => (W.ask ..).bind fun _ => .ite ?_ ?_)
        · exact (W.ask ..).map.bind fun _ => (Prog.Calls.each fun _ => (W.ask ..).map).bind fun _ => trivial
        · refine .mono (a := Y.K * wM + 0) ?_ (Nat.le_add_left _ _)
          exact (Prog.Calls.each fun _ => (W.ask ..).map).bind fun _ => trivial
      · trivial
  · trivial
omit W in
theorem cast {τ h final p M v first n} (hf : first.Calls o n) : (cast g κ l t τ h final p M v first).Calls o n := by
  unfold Whole.cast
  split
  · trivial
  · dsimp only
    split
    · trivial
    · exact hf.map
omit W in
theorem viewAt {p n} {f : Fin Y.G.V → Below Y (Option Bytes)} (hf : ∀ v, (f v).Calls o n) : (viewAt p f).Calls o n := by
  unfold Whole.viewAt
  split
  · exact hf _
  · trivial
theorem notarizes (τ h M) : (notarizes g κ l t τ h M).Calls o (2 * wH + wM) := by
  unfold Whole.notarizes
  split
  · trivial
  · exact (W.one _).bind_le (fun _ => (W.one _).bind fun _ => cast (viewAt fun _ => (W.ask ..).map)) (by omega)
theorem finalizes (τ h M b) : (finalizes g κ l t τ h M b).Calls o ((Y.s.n + 6) * wH + wM) := by
  unfold Whole.finalizes
  dsimp only
  refine (W.one _).bind_le (b := (Y.s.n + 1) * wH + (1 * wH + (1 * wH + (1 * wH + (1 * wH + wM))))) (fun _ =>
    (W.fetch _ (by simp) fun z hz => ?_).bind fun _ => ?_) (by ring_nf; omega)
  · rcases List.mem_cons.1 hz with rfl | hz
    · rfl
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hz; rfl
  · split
    · trivial
    · split
      · trivial
      · refine (W.one _).bind fun _ => (W.one _).bind fun _ => (W.one _).bind fun _ => (W.one _).bind fun _ => ?_
        split
        · trivial
        · exact cast (viewAt fun _ => (W.ask ..).map)
theorem serves (x c) : (serves g κ l R t x c).Calls o (Count.each Y wH wM) := by
  unfold Whole.serves Count.each
  dsimp only
  split
  · cases forgedJoin ..; exacts [(W.deals ..).mono (by ring_nf; omega), trivial]
  · exact (W.takes ..).mono (by ring_nf; omega)
  · refine .map (.mono (a := wM) ?_ (by ring_nf; omega))
    cases chosen _; exacts [trivial, W.ask ..]
  · exact (W.shows ..).mono (by ring_nf; omega)
  · trivial
  · refine .map (.mono (a := wM) ?_ (by ring_nf; omega))
    cases Option.bind _ _; exacts [trivial, W.ask ..]
  · exact (W.ask ..).bind_le (b := wM + 0) (fun _ => (W.ask ..).bind fun _ => trivial) (by ring_nf; omega)
  · exact (W.vouches ..).mono (by ring_nf; omega)
  · exact (W.notarizes ..).mono (by ring_nf; omega)
  · exact (W.finalizes ..).mono (by ring_nf; omega)
  · trivial
  · trivial
theorem signed (r : Told) : (signed (Whole.askSign l) r).Calls o wS := by
  unfold Whole.signed
  split
  · exact (W.askSign ..).map
  · trivial
theorem relay (a pub) (y : Move Y) (t : Kept Y) :
    (relay a pub y t).Calls o (2 * wH * y.isPoint.toNat + (Count.each Y wH wM + wS) * y.isSent.toNat) := by
  cases y with
  | point z =>
    rw [Whole.relay]; split
    · rename_i h
      exact (W.call (by cases z <;> first | rfl | exact h.elim)).map.mono (by simp [Move.isPoint]; omega)
    · trivial
  | parcel κ i l pc =>
    rw [Whole.relay]; split
    · exact .ite ((W.one _).bind_le (fun _ => (W.one _).bind (b := 0) fun _ => trivial) (by simp [Move.isPoint]; omega)) trivial
    · trivial
  | enrol keys => trivial
  | sign i b => exact .ite ((W.askSign ..).map.mono (by simp [Move.isSent]; omega)) trivial
  | guess x => trivial
  | ask κ l c =>
    rw [Whole.relay]; split
    · refine .ite trivial (.sample_bind fun R => (W.serves ..).bind_le (b := wS) (fun r => .ite trivial (W.signed _).map) ?_)
      simp [Move.isSent]
    · trivial
theorem finish (a pub E) {A : Adversary Y} {q n u : ℕ} (hA : Counted A q n u) :
    (finish a pub E A).Calls o (2 * wH * q + (Count.each Y wH wM + wS) * n + wM) := by
  obtain ⟨tail, e, ht⟩ := Last.finish_eq a pub E A
  rw [e]
  refine .bind ?_ fun r => ?_
  · have := Prog.Calls.serve_sum (o' := o) (Finset.univ : Finset (Fin 2)) ![Move.isPoint, Move.isSent] ![2 * wH, Count.each Y wH wM + wS]
      (h := Whole.relay a pub) (fun x u => by simpa [Fin.sum_univ_succ] using W.relay a pub x u) (p := A (a, pub)) (m := ![q, n])
      (fun i _ => by fin_cases i; exacts [(hA _).1, (hA _).2.1]) .start
    simpa [Fin.sum_univ_succ] using this
  · rcases ht r with ⟨F, t', e, -⟩ | ⟨j, pk, τ, who, M, s, σ, t', -, -, e⟩ <;> rw [e]
    · trivial
    · exact W.other.bind (b := 0) fun _ => trivial
end Weighs
omit W
/-- The mark that counts signatures alone. By quiet, a call on a state with zeros has nobody sign. -/
theorem signs : Weighs (Y := Y) Sum.isRight 0 0 1 := ⟨fun _ => Nat.zero_le _, fun _ => le_rfl⟩
theorem quiet (x c) : (serves g κ l R t x c).Calls Sum.isRight 0 := (signs.serves x c).mono (by simp [each])

end Count

theorem counts (E) {A : Adversary Y} {q n u : ℕ} (h : Counted A q n u) :
    (∀ i, (toModel E A i).Calls Dealing.Move.isHash (hashes Y q n) ∧ (toModel E A i).Calls (fun x => !Dealing.Move.isHash x) (moves Y n)) ∧
    ∀ i pk, (toForger E A i pk).Calls (·.isLeft) 0 ∧ (toForger E A i pk).Calls (·.isRight) n := by
  have model (o : Dealing.Move Y.G → Bool) (wH wM : ℕ) (hw : ∀ y, (o y).toNat ≤ if Dealing.Move.isHash y then wH else wM) (i) :
      (toModel E A i).Calls o (Y.s.n * 0 + 1 * (2 * wH * q + (Count.each Y wH wM + 0) * n + wM)) := by
    refine (Prog.Calls.each fun _ => .sample _ _).bind fun k => .map (.via (o := Sum.elim o fun _ => false) (fun x => ?_)
      (Count.Weighs.finish ⟨hw, fun _ => le_rfl⟩ _ _ E h))
    rcases x with y | ⟨j, b⟩
    · exact (Prog.Calls.call y).mono (by simp)
    · exact .sample _ _
  have forger (o : Bytes ⊕ Bytes → Bool) (w : Bool) (hS : ∀ b, o (.inr b) = w) (i pk) : (toForger E A i pk).Calls o
      (1 * (Y.s.n * 0 + (w.toNat * (2 * 0 * q + (Count.each Y 0 0 + 1) * n + 0) + 0))) := by
    let o' : (Bytes ⊕ Bytes) ⊕ Point Y.G → Bool := Sum.elim o fun _ => false
    refine Prog.Calls.map (Prog.Calls.serve (o := o') (fun c T => ?_) ?_ _)
    · rcases c with c | z
      · exact ((Prog.Calls.call c).mono (by simp [o'])).map
      · simp only [keeps]; split
        · trivial
        · exact (Prog.Calls.sample _ _).map
    refine .sample_bind fun a => (Prog.Calls.each fun _ => .sample _ _).bind fun k => Prog.Calls.bind
      (.serve (fun x m => ?_) (Count.signs.finish _ _ E h) _) fun _ => trivial
    rcases x with y | ⟨j, b⟩
    · refine (Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun z => ?_) (.none _ _)).mono (Nat.zero_le _)
      cases z; exacts [.call_zero rfl _, trivial]
    · exact (Prog.Calls.ite ((Prog.Calls.call _).mono (by simp [o', hS])).map (.sample _ _)).map
  refine ⟨fun i => ⟨(model _ 1 0 (fun y => ?_) i).mono ?_, (model _ 0 1 (fun y => ?_) i).mono ?_⟩,
    fun i pk => ⟨(forger _ false (fun _ => rfl) i pk).mono (by simp), (forger _ true (fun _ => rfl) i pk).mono (by simp [Count.each])⟩⟩
  · cases Dealing.Move.isHash y <;> simp
  · simp [hashes, Count.each]
  · cases Dealing.Move.isHash y <;> simp
  · simp [moves, Count.each]

end Refine.Freshet.Whole
