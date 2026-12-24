import LargeFew.Proof.Wire.Rules.Steps
import LargeFew.Proof.Wire.Rules.Cells

/-! # The caller keeps the rules of the board for coins and MACs -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {gate : Prop} {e : Word}
  {B B' : Book p} {V V' : Vault p} {D : Toss.Rec p}

theorem Fine.bounded (h : Fine R C Cs C') : Bounded C Cs := ⟨h.ok, h.card ▸ card_le_card h.sub, h.few⟩
def Noting : Call p → Prop | .number .. | .ask _ => True | _ => False
theorem Ran.noted {x : Call p} {r} (h : Ran g C Cs Q key gate x e B V r B' V') (hx : Noting x) :
    B' = B ∨ ∃ n r r', B.records n = some r ∧ r'.list = r.list ∧ r'.seeds = r.seeds ∧ B' = B.note r' := by
  refine h.leaves (P := fun o => o.2 = B ∨ ∃ n r r', B.records n = some r ∧ r'.list = r.list ∧ r'.seeds = r.seeds ∧ o.2 = B.note r') ?_
  unfold Book.step
  cases x <;> try exact hx.elim
  all_goals split; swap; exact .inl rfl
  · next n i π _ _ _ =>
    simp only [act]
    rcases hr : B.records n with _ | r
    · exact .inl rfl
    simp only [Option.elim]; split_ifs; exacts [fun _ => .inr ⟨_, r, _, hr, by rfl, by rfl, rfl⟩, .inl rfl]
  · next v _ _ _ =>
    simp only [act]
    rcases hr : B.records v.list.coin with _ | r
    · exact .inl rfl
    simp only [Option.elim]
    rcases r.numbers r.asked with _ | y
    · exact .inl rfl
    dsimp only; split_ifs; exacts [fun _ => .inr ⟨_, r, _, hr, by rfl, by rfl, rfl⟩, .inl rfl]
theorem Ran.committed {x a split r} (h : Ran g C Cs Q key gate (.commit x a split) e B V r B' V') (k : B.key ≠ none) :
    (B' = B ∨ B' = { B with committed := insert (x, a) B.committed }) ∧ ((∃ h, (h, x) ∈ B.handed) → a ∈ x.allAttempts → (x, a) ∈ B'.committed) := by
  rcases h.commit k with ⟨-, _, -, -, rfl, -⟩ | ⟨c, -, rfl, -⟩
  exacts [⟨.inr rfl, fun _ _ => .inl rfl⟩, ⟨.inl rfl, fun u v => by_contra fun w => c ⟨u, v, w⟩⟩]
/-- Each attempt of a request stands at a group and a slot of the rings. -/
theorem attempt_at (ok : R.Ok) {x : p.Req} (s : Sized x) {n} (h : n ∈ x.allAttempts) : ∃ z : Fin p.most × Slot R, n = nameOf x.attempts z.1 z.2 := by
  obtain ⟨⟨o, i⟩, m, rfl⟩ := mem_image.1 h
  exact ⟨(o, ⟨i, (mem_range.1 (mem_product.1 m).2).trans_le (ok.slots _ _ s.2).2⟩), rfl⟩

namespace Toss
/-- A move that leaves all that the record follows. -/
structure Mild (B B' : Book p) : Prop where
  (salts : B'.salts = B.salts) (newest : ∀ j y, B'.newest j = some y → B.newest j = some y) (coins : ∀ j, B'.coins j ⊆ B.coins j)
  (called : ∀ j l, base l ∈ B'.called j ↔ base l ∈ B.called j) (shown : B'.shown = B.shown) (barred : B'.barred = B.barred) (handed : B'.handed = B.handed)
  records : ∀ n r', B'.records n = some r' → ∃ r, B.records n = some r ∧ r'.list = r.list ∧ r'.seeds = r.seeds
theorem Mild.rfl : Mild B B := ⟨.refl _, fun _ _ => id, fun _ _ => id, fun _ _ => .rfl, .refl _, .refl _, .refl _, fun _ r e => ⟨r, e, .refl _, .refl _⟩⟩
theorem mild_leave {j n keep} : Mild B (B.leave j n keep) := { Mild.rfl (B := B) with coins := fun _ _ e => (mem_less.1 e).1 }
theorem mild_soft {x} (h : Soft x B B') : Mild B B' := by
  have none {i j} {y : ℕ × ℕ} (e : update B.newest i none j = some y) : B.newest j = some y := by rw [update_apply] at e; split_ifs at e; exact e
  cases h with
  | leave => exact mild_leave
  | forget => exact { Mild.rfl (B := B) with newest := fun _ _ => none }
  | restart => exact { Mild.rfl (B := B) with
      newest := fun _ _ => none
      coins := fun k n e => by simp only [restarted, setMarks, update_apply] at e; split_ifs at e; exacts [e.elim, e] }
  | _ => exact { Mild.rfl (B := B) with }
theorem mild_stepped {j n v count s} : Mild B (B.stepped j n v count s) := { Mild.rfl (B := B) with
  called := fun _ _ => stepped_called.trans (or_iff_right fun z => by simpa using congrArg View.steps z.2) }
theorem mild_note (h : B.Logged Cs) {n r r'} (a : B.records n = some r) (b : r'.list = r.list) (c : r'.seeds = r.seeds) : Mild B (B.note r') := { Mild.rfl (B := B) with
  records := fun m s z => by
    rw [note_records, b, (h.records n r a).coin] at z; split_ifs at z with u
    exacts [by cases z; exact ⟨r, u ▸ a, b, c⟩, ⟨s, z, rfl, rfl⟩] }

variable (C Cs Q) in
/-- The record of the board follows the book. -/
structure Link (B : Book p) (D : Toss.Rec p) : Prop where
  (stocked : B.Stocked C Q) (logged : B.Logged Cs) (keyed : Keyed B)
  drawn : ∀ j n, D.drawn j n ≠ none → n ≤ B.salts j
  newest : ∀ j y, B.newest j = some y → D.drawn j y.1 = some y.2
  coins : ∀ j, ∀ n ∈ B.coins j, ∃ c, D.drawn j (n.1.salt j) = some c ∧ n.2 < c
  tried : ∀ j x, (j, x) ∈ D.tried → x.salt j ≤ B.salts j ∧ ∀ y, B.newest j = some y → y.1 ≠ x.salt j
  sent : D.sent ⊆ B.handed
  left : ∀ j s i y, D.left (j, s, i) = some y → base y.1 ∈ B.called j ∧ y.1.coin.1.salt j = s ∧ y.1.coin.2 = i
  seeds : ∀ j l, if base l ∈ B.called j then D.seedOn l j = some (B.shown l j) else B.shown l j = 0
  barred : D.barred = B.barred
  settled : ∀ n r, B.records n = some r → D.settled r.list = some r.seeds
/-- All attempts of a name with a hand-off are committed. -/
def Done (B : Book p) : Prop := ∀ a x, (a, x) ∈ B.handed → ∀ n ∈ x.allAttempts, (x, n) ∈ B.committed
namespace Link
variable (h : Link C Cs Q B D)
include h
theorem mild {x r} (a : Ran g C Cs Q key gate x e B V r B' V') (m : Mild B B') : Link C Cs Q B' D :=
  ⟨h.stocked.next a.next, h.logged.next a.next, (a.keyed h.keyed).1, m.salts ▸ h.drawn, fun j y e => h.newest j y (m.newest j y e),
    fun j n e => h.coins j n (m.coins j e), fun j x e => m.salts ▸ (h.tried j x e).imp id fun u y z => u y (m.newest j y z), m.handed ▸ h.sent,
    fun j s i y e => (h.left j s i y e).imp (m.called ..).2 id, fun j l => by simpa only [m.called, m.shown] using h.seeds j l, m.barred ▸ h.barred,
    fun n r' e => let ⟨r, u, v, w⟩ := m.records n r' e; v ▸ w ▸ h.settled n r u⟩
theorem seedOn {j l} : D.seedOn l j ≠ none ↔ base l ∈ B.called j := by
  refine ⟨fun e => ?_, fun e => by simpa [e] using congrArg (· ≠ none) (if_pos e ▸ h.seeds j l :)⟩
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨z, u, w⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at w with c; exact c ▸ (h.left _ _ _ z u).1
theorem getD {j l} : (D.seedOn l j).getD 0 = B.shown l j := by
  have := h.seeds j l
  split_ifs at this with c
  · rw [this]; rfl
  · rw [not_not.1 (mt h.seedOn.1 c), this]; rfl
theorem unleft {j l} (t : B.Joins j l) : D.left (j, l.coin.1.salt j, l.coin.2) = none := by_contra fun z => by
  obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 z
  obtain ⟨a, b, c⟩ := h.left _ _ _ y z
  exact h.logged.toLocal.fresh t.coin a (Prod.ext (h.logged.salted j _ _ (.inr ⟨_, a, rfl⟩) (.inl t.coin) b) c)
/-- The call void, with the signer b. -/
theorem void {l b r} (a : Ran g C Cs Q key True (.void l b) e B V r B' V') (k : B.key ≠ none) (c : ¬ B.Agreed Cs (base l)) (d : b ∈ l.signers \ Cs) :
    Link C Cs Q B' { D with barred := update D.barred l ((D.barred l).or (some b)) } ∧ ∃ T, B' = { B with barred := T } := by
  have e := a.void k
  have u : B'.barred = update D.barred l ((D.barred l).or (some b)) := by
    rw [e, h.barred]; split_ifs with z
    · rw [z.2.1]; rfl
    · obtain ⟨y, w⟩ := Option.ne_none_iff_exists'.1 fun w => z ⟨c, w, d⟩
      rw [w, Option.some_or, ← w, update_eq_self]
  have f : B' = { B with barred := B'.barred } := by rw [e]; split_ifs <;> rfl
  refine ⟨?_, _, f⟩
  have s := h.stocked.next a.next; have t := h.logged.next a.next; have w := (a.keyed h.keyed).1
  rw [f] at s t w ⊢
  exact { h with stocked := s, logged := t, keyed := w, barred := u.symm }
omit h in
theorem frame {j l named} : let B' := afterList Cs B j l named e
    Marked B' B j l ∧ B'.coins = (B.marked j l).coins ∧ B'.shown = update B.shown l (update (B.shown l) j e) ∧ B'.salts = B.salts ∧ B'.newest = B.newest ∧
      B'.barred = B.barred ∧ B'.handed = B.handed ∧ B'.committed = B.committed := by
  intro B'; unfold B' afterList
  split_ifs
  · refine ⟨marked_completed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
  · refine ⟨marked_voided, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
  · refine ⟨marked_listed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
/-- The call list, with the seed e. -/
theorem list {x r j l named last} (a : Ran g C Cs Q key True x e B V r B' V') (e₀ : B' = afterList Cs B j l named e) (t' : B.Joins j l)
    (hl : last ↔ ∀ i ∈ (l.signers \ Cs).erase j, base l ∈ B.called i) :
    Link C Cs Q B' { D with
      left := update D.left (j, l.coin.1.salt j, l.coin.2) (some (l, e))
      settled := if last ∧ D.barred l = none then update D.settled l (some (update (fun i => if i ∈ l.signers ∩ Cs then named i else (D.seedOn l i).getD 0) j e))
        else D.settled } ∧ B'.handed = B.handed ∧ B'.committed = B.committed := by
  have ag : (B.marked j l).Agreed Cs (base l) ↔ last := by
    rw [hl]; simp only [Agreed, marked_called, mem_erase]
    exact forall_congr' fun i => by by_cases z : i = j <;> simp [z]
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := e₀ ▸ frame (Cs := Cs) (B := B) (e := e) (j := j) (l := l) (named := named)
  have ca {i l'} : base l' ∈ B'.called i ↔ (i = j ∧ l' = l) ∨ base l' ∈ B.called i := by rw [m₁.called, marked_called]; simp [base]
  have un := h.unleft t'
  refine ⟨⟨h.stocked.next a.next, h.logged.next a.next, (a.keyed h.keyed).1, m₄ ▸ h.drawn, m₅ ▸ h.newest, fun i c z => h.coins i c (mem_less.1 (m₂ ▸ z :)).1,
    m₄ ▸ m₅ ▸ h.tried, m₇ ▸ h.sent, fun i s c y z => ?_, fun i l' => ?_, m₆ ▸ h.barred, fun c r z => ?_⟩, m₇, m₈⟩
  · dsimp only at z; rw [update_apply] at z; split_ifs at z with u
    · cases z; cases u; exact ⟨ca.2 (.inl ⟨rfl, rfl⟩), rfl, rfl⟩
    · exact (h.left i s c y z).imp (fun w => ca.2 (.inr w)) id
  · have old := h.seeds i l'
    by_cases u : i = j ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := u; rw [if_pos (ca.2 (.inl ⟨rfl, rfl⟩)), m₃]; simp [Rec.seedOn]
    · have sh : B'.shown l' i = B.shown l' i := by
        rw [m₃]; by_cases z : l' = l
        · subst z; rw [update_self, update_of_ne fun w => u ⟨w, rfl⟩]
        · rw [update_of_ne z]
      simp only [ca, u, false_or, sh]
      by_cases z : base l' ∈ B.called i
      · rw [if_pos z] at old ⊢; rw [← old]; unfold Rec.seedOn; dsimp only; rw [update_of_ne]
        intro w; have := h.seedOn.2 z; rw [Rec.seedOn, w, un] at this; exact this rfl
      · rwa [if_neg z] at old ⊢
  · have old {r} (z : B.records c = some r) : (if last ∧ D.barred l = none then update D.settled l (some (update (fun i => if i ∈ l.signers ∩ Cs then named i else
        (D.seedOn l i).getD 0) j e)) else D.settled) r.list = some r.seeds := by
      have F := h.logged.records c r z
      split_ifs
      exacts [(update_of_ne (fun w => h.logged.incomplete t'.coin F.complete (congrArg _ w)) ..).trans (h.settled c r z), h.settled c r z]
    rw [e₀, afterList] at z; split_ifs at z with u w
    · rw [completed_records] at z; split_ifs at z with y
      · cases z; dsimp only; rw [if_pos ⟨ag.1 u, h.barred ▸ w⟩, update_self]; simp only [h.getD]; rfl
      · exact old z
    exacts [old z, old z]
end Link

variable (C Cs) in
/-- The rules of this board, for the caller of both boards. -/
def rules : Rules (Toss.Post R ⊕ Sum.Post R) (Two Toss.Post.Reply Sum.Post.Reply) (Toss.Rec p) where
  allows := fun | D, .inl x => D.Allows C Cs x | _, .inr x => Sum.Clean x
  ok := fun | .inl x, r => Toss.Strict Cs x r | .inr _, _ => True
  after := fun | D, .inl x, r => D.after Cs x r | D, .inr _, _ => D
variable (C Cs Q) in
def Fit (s : State R) (D : Toss.Rec p) : Prop := Link C Cs Q s.book D ∧ Done s.book
theorem Fit.mild {s : State R} (h : Fit C Cs Q s D) {x r} (a : Ran g C Cs Q key gate x e s.book s.vault r B' V') (m : Mild s.book B') :
    Fit C Cs Q { s with book := B', vault := V' } D := ⟨h.1.mild a m, fun b x u n w => a.next.handed.2.1 (h.2 b x (m.handed ▸ u) n w)⟩
theorem Fit.step {s : State R} (h : Fit C Cs Q s D) {x} (m : ∀ r B' V', Ran g C Cs Q key gate x e s.book s.vault r B' V' → Mild s.book B') :
    Wp (rules C Cs) (fun r D' => Fit C Cs Q r.2 D' ∧ D' = D) (s.step g C Cs Q key gate x e) D := Wp.step fun r B' V' a => ⟨h.mild a (m r B' V' a), rfl⟩
theorem Fit.noted {s : State R} (h : Fit C Cs Q s D) {x} (hx : Noting x) :
    Wp (rules C Cs) (fun r D' => Fit C Cs Q r.2 D') (s.step g C Cs Q key gate x e) D :=
  (h.step fun _ _ _ a => (a.noted hx).elim (· ▸ .rfl) fun ⟨_, _, _, u, v, w, z⟩ => z ▸ mild_note h.1.logged u v w).mono fun _ _ => And.left
theorem Fit.asking {s : State R} (h : Fit C Cs Q s D) (v) : Wp (rules C Cs) (fun r D' => Fit C Cs Q r.2 D') (s.asking g C Cs Q key v) D := by
  refine Wp.bind ((Wp.foldlM _ (fun _ (u : Shown × State R) D => Fit C Cs Q u.2 D) (fun i _ u D h => ?_) _ _ _ h).mono fun u D h =>
    Wp.foldlM _ (fun _ (u : Shown × State R) D => Fit C Cs Q u.2 D) (fun i _ u D h => ?_) _ _ _ h)
  · cases (v.picks[i.val]?.filter fun _ => decide (Masks v i)); exacts [h, Wp.map (h.noted (by trivial))]
  · split_ifs; exacts [Wp.map (h.noted (by trivial)), h]
theorem wp_toss {x : Toss.Post R} {Φ} (c : D.Allows C Cs x) (h : ∀ r, Strict Cs x r → Φ r (D.after Cs x r)) : Wp (rules C Cs) Φ (toss x) D := ⟨c, h⟩
theorem wp_sum {x : Sum.Post R} (c : Sum.Clean x) {Φ} (h : ∀ r, Φ r D) : Wp (rules C Cs) Φ (sum x) D := ⟨c, fun r _ => h r⟩

theorem Fit.move (fine : Fine R C Cs C') {s : State R} (h : Fit C Cs Q s D) (x : Move R) :
    Wp (rules C Cs) (fun r D => Fit C Cs Q r.2 D) (s.move g C Cs Q key x) D := by
  have soft {s : State R} {D} (h : Fit C Cs Q s D) {gate x} (hx : Softly x) : Wp (rules C Cs) (fun r D' => Fit C Cs Q r.2 D') (s.step g C Cs Q key gate x) D :=
    (h.step fun _ _ _ a => mild_soft (a.soft hx)).mono fun _ _ => And.left
  have loc := h.1.logged.toLocal
  cases x with
  | hash z => cases z <;> first | exact Wp.map ⟨trivial, fun _ _ => h⟩ | exact Wp.map (wp_sum id fun _ => h)
  | call x => simp only [State.move]; split_ifs with c; exacts [soft h (by cases x <;> first | exact c | trivial), h]
  | respond j n i =>
    refine Wp.bind ((soft h (x := .respond j n i) trivial).mono fun (r, s) D h => ?_)
    dsimp only; cases ((s.book.lists j n).filter fun _ => decide r); exacts [h, Wp.map (wp_sum (by trivial) fun _ => h)]
  | «show» j n i k =>
    simp only [State.move]; cases s.book.lists j n; · exact h
    simp only [Option.elim]; split_ifs
    exacts [Wp.bind (wp_sum (by trivial) fun _ => soft h (by trivial)), soft h (by trivial)]
  | step j n y count =>
    simp only [State.move]; cases s.book.lists j n; · exact h
    refine Wp.bind ((h.step fun _ _ _ a => a.step.elim (fun ⟨_, _, _, _, _, _, z⟩ => z ▸ mild_stepped) fun z => z.2.elim (· ▸ .rfl) (· ▸ mild_leave)).mono
      fun (r, s) D ⟨h, _⟩ => ?_)
    dsimp only; cases ((s.book.lists j n).filter fun _ => decide r); · exact h
    simp only [Option.elim]; split_ifs
    exacts [Wp.bind (Wp.map ((h.asking _).mono fun _ _ h => Wp.map (wp_sum (by trivial) fun _ => h))), Wp.map (wp_sum (by trivial) fun _ => h)]
  | draw j c =>
    refine Wp.bind (Wp.step fun r B' V' a => ?_)
    rcases a.draw with ⟨rfl, u, w, rfl⟩ | ⟨rfl, rfl⟩
    swap; · exact h
    have un : D.drawn j (s.book.salts j + 1) = none := by_contra fun z => (h.1.drawn _ _ z).not_gt (Nat.lt_succ_self _)
    have old {i n c'} (z : D.drawn i n = some c') : update D.drawn j (update (D.drawn j) (s.book.salts j + 1) (some c)) i n = some c' := by
      by_cases v : i = j
      · subst v; rw [update_self, update_of_ne, z]; rintro rfl; rw [un] at z; cases z
      · rw [update_of_ne v, z]
    refine Wp.map (wp_toss ⟨u, un, w⟩ fun _ _ => ⟨{ h.1 with
      stocked := h.1.stocked.next a.next, logged := h.1.logged.next a.next, keyed := (a.keyed h.1.keyed).1, drawn := fun i n z => ?_, newest := fun i y z => ?_
      coins := fun i n z => (h.1.coins i n z).imp fun _ v => ⟨old v.1, v.2⟩, tried := fun i x z => ?_ }, h.2⟩)
    · have := h.1.drawn i n
      simp only [Rec.after, drawn, update_apply] at z ⊢; split_ifs at z ⊢ with v
      · subst v; rw [update_apply] at z; split_ifs at z with v; exacts [v.le, (this z).trans (Nat.le_succ _)]
      · exact this z
    · simp only [drawn, update_apply] at z; split_ifs at z with v
      · cases z; subst v; simp [Rec.after]
      · exact old (h.1.newest i y z)
    · have := h.1.tried i x z
      simp only [drawn, update_apply]; split_ifs with v
      · subst v; exact ⟨this.1.trans (Nat.le_succ _), fun y z => by cases z; have := this.1; dsimp only; omega⟩
      · exact this
  | take j x w mac =>
    simp only [State.move]; split_ifs with t
    swap; · exact h
    obtain ⟨t₁, t₂, ⟨y, t₃, t₄⟩, t₅⟩ := id t
    have k : s.book.key ≠ none := fun z => by rw [((h.1.keyed z).1 j).1] at t₃; cases t₃
    refine Wp.bind (wp_toss ⟨fun z => (h.1.tried j x z).2 y t₃ t₄, fun z => ?_⟩ fun r _ => Wp.step fun _ B' V' a => ?_)
    · by_contra all
      have full (b) (m : b ∈ x.helpers \ C) : (b, x) ∈ s.book.handed := by_contra fun u =>
        all ⟨b, m, fun v => u (t₅ b v (mem_sdiff.1 m).1), fun v => u (h.1.sent v)⟩
      obtain ⟨b, m⟩ := exists_honest fine.ok fine.bounded.2.1 t₂
      exact z ⟨full, h.2 b x (full b m)⟩
    have none {i} {z : ℕ × ℕ} (e : update s.book.newest j none i = some z) : i ≠ j ∧ s.book.newest i = some z := by
      rw [update_apply] at e; split_ifs at e with v; exact ⟨v, e⟩
    have tr (i x') (z : (i, x') ∈ insert (j, x) D.tried) : x'.salt i ≤ s.book.salts i ∧ ∀ y, update s.book.newest j Option.none i = some y → y.1 ≠ x'.salt i :=
      z.elim (fun v => by cases v; exact ⟨t₄ ▸ (loc.newest j y t₃).1, fun _ e => ((none e).1 rfl).elim⟩)
        fun v => (h.1.tried i x' v).imp id fun u y e => u y (none e).2
    have st := h.1.stocked.next a.next; have lg := h.1.logged.next a.next; have kd := (a.keyed h.1.keyed).1
    rcases a.take k t with ⟨-, rfl⟩ | rfl
    · refine ⟨{ h.1 with stocked := st, logged := lg, keyed := kd, newest := fun i y e => h.1.newest i y (none e).2, coins := fun i n z => ?_, tried := tr }, h.2⟩
      simp only [taken, update_apply] at z; split_ifs at z with v
      · subst v
        exact z.elim (h.1.coins _ n) fun ⟨u, y', e, lt⟩ => by cases t₃.symm.trans e; exact ⟨_, by rw [u, ← t₄]; exact h.1.newest _ _ t₃, lt⟩
      · exact h.1.coins i n z
    · exact ⟨{ h.1 with stocked := st, logged := lg, keyed := kd, newest := fun i y e => h.1.newest i y (none e).2, tried := tr }, h.2⟩
  | hand a x ν =>
    refine Wp.bind (Wp.step fun r B' V' q => ?_)
    obtain ⟨rfl, ⟨r', k, t, rfl⟩ | ⟨r', rfl⟩⟩ := q.hand
    swap; · dsimp only; rw [if_neg r']; exact h
    dsimp only; rw [if_pos r']
    have first : Link C Cs Q (s.book.handing a x) D := { h.1 with
      stocked := h.1.stocked.next q.next, logged := h.1.logged.next q.next, keyed := (q.keyed h.1.keyed).1, sent := fun _ z => .inr (h.1.sent z) }
    refine Wp.bind (Wp.mono (Wp.foldlM _ (fun l (u : State R) D' => D' = D ∧ Link C Cs Q u.book D ∧ u.book.key ≠ none ∧ u.book.handed = insert (a, x) s.book.handed ∧
      s.book.committed ⊆ u.book.committed ∧ ∀ z : Fin p.most × Slot R, z ∉ l → nameOf x.attempts z.1 z.2 ∈ x.allAttempts → (x, nameOf x.attempts z.1 z.2) ∈ u.book.committed)
      ?_ _ _ _ ?_) ?_)
    · rintro z l u _ ⟨rfl, b, c, d, f, m⟩
      refine Wp.map (Wp.step fun _ B' V' q => ?_)
      obtain ⟨v, w⟩ := q.committed c
      have mild : Mild u.book B' := v.elim (· ▸ .rfl) (· ▸ { Mild.rfl (B := u.book) with })
      refine ⟨rfl, b.mild q mild, (q.keyed b.keyed).2 c, mild.handed.trans d, f.trans q.next.handed.2.1, fun z' y v => ?_⟩
      by_cases o : z' = z
      exacts [o ▸ w ⟨a, d ▸ .inl rfl⟩ (o ▸ v), q.next.handed.2.1 (m z' (by simp [o, y]) v)]
    · exact ⟨rfl, first, k, rfl, fun _ => id, fun z u => (u (by simp)).elim⟩
    rintro u _ ⟨rfl, b, c, d, f, m⟩
    refine Wp.bind (wp_sum (by trivial) fun _ => Wp.map (wp_toss trivial fun _ _ => ⟨{ b with sent := Set.insert_subset (d ▸ .inl rfl) b.sent }, fun a' x' z n w => ?_⟩))
    rcases d ▸ z with v | v
    · cases v; obtain ⟨z, rfl⟩ := attempt_at fine.rings t.1.1 w; exact m z (by simp) w
    · exact f (h.2 a' x' v n w)
  | list j n msg root pairs =>
    simp only [State.move]; split_ifs with t
    swap; · exact h
    have t' := lists_of t.2
    have past := loc.owns j _ (.inl t'.coin)
    have no : ¬ s.book.Agreed Cs (base (s.book.listing j n msg root pairs)) := fun z => loc.fresh t'.coin (z j past.member) rfl
    refine Wp.bind (wp_toss ⟨past.member, past.sized.1, h.1.coins j _ t'.coin, h.1.unleft t', by simp only [h.1.seedOn]⟩ fun (b, named, e) strict => ?_)
    generalize el : s.book.listing j n msg root pairs = l at *
    rcases b with _ | b
    · refine Wp.step fun _ B' V' a => ?_
      obtain ⟨u, v, w⟩ := h.1.list a (el ▸ a.list t.1 (el ▸ t.2)) t' .rfl
      exact ⟨by simpa only [Rec.after, Option.or_none, update_eq_self] using u, by unfold Done; rw [v, w]; exact h.2⟩
    · refine Wp.bind (Wp.map (Wp.step fun _ B₁ V₁ a₁ => ?_))
      obtain ⟨h₁, T, rfl⟩ := h.1.void a₁ t.1 no (strict b rfl).2
      refine Wp.step fun _ B' V' a => ?_
      obtain ⟨u, v, w⟩ := h₁.list (l := l) (last := ∀ i ∈ (l.signers \ Cs).erase j, base l ∈ s.book.called i) a (el ▸ a.list t.1 (el ▸ t.2)) { t' with } .rfl
      exact ⟨by simp only [update_self, Rec.seedOn] at u; simp only [Rec.after, Rec.seedOn]; convert u using 3, by unfold Done; rw [v, w]; exact h.2⟩
  | seeds j n e =>
    simp only [State.move]
    rcases hv : s.book.lists j n with _ | v; · exact h
    have op := loc.opened j n v hv
    have k : s.book.key ≠ none := fun z => by rw [((h.1.keyed z).1 j).2] at hv; cases hv
    simp only [Option.elim]; split_ifs with no
    swap; · exact Wp.bind (Wp.pure (by rw [if_neg id]; exact soft h (by trivial)))
    refine Wp.bind (wp_toss ⟨(if_pos op.listed ▸ h.1.seeds j v.list :), fun z => ?_⟩ fun r _ => ?_)
    · rw [not_or, h.1.barred] at *
      rcases c : s.book.barred v.list with _ | b
      · have ag : s.book.Agreed Cs (base v.list) := fun i m => by_contra fun u => z.1 ⟨fun w => by
          simpa using (min_eq_top.1 w ▸ mem_filter.2 ⟨m, u⟩ : i ∈ (∅ : Finset _)), c⟩
        obtain ⟨r, u, w⟩ := h.1.logged.recorded _ ⟨⟨j, op.listed⟩, ag⟩ c
        refine .inr ⟨r.seeds, w ▸ h.1.settled _ r u, fun y => z.2 fun v' e => ?_⟩
        cases hv.symm.trans e; rw [c]; exact ⟨r, op.coin ▸ u, w, y.symm⟩
      · refine .inl (congrArg some (by_contra fun u => z.2 fun v' e => ?_))
        cases hv.symm.trans e; rw [c]; exact Ne.symm u
    have ab : s.absent Cs v.list = {i ∈ v.list.signers \ Cs | D.seedOn v.list i = none}.min := by
      unfold State.absent; congr 1; exact filter_congr fun i _ => by rw [← h.1.seedOn, not_not]
    show Wp _ _ _ (if r then _ else D)
    split_ifs with c
    swap; · exact soft h (by trivial)
    rw [← ab]
    rcases z : s.absent Cs v.list with _ | b
    · exact Wp.bind (Wp.pure (soft (s := s) (by simpa only [Option.or_none, update_eq_self] using h) (by trivial)))
    · have m := mem_filter.1 (mem_of_min (show _ = (b : WithTop p.Signer) from z))
      refine Wp.bind (Wp.map (Wp.step fun _ B₁ V₁ a₁ => ?_))
      obtain ⟨h₁, T, rfl⟩ := h.1.void a₁ k (fun u => m.2 (u b m.1)) m.1
      refine soft (D := { D with barred := update D.barred v.list ((D.barred v.list).or (some b)) }) ⟨h₁, ?_⟩ (by trivial)
      exact h.2
theorem Fit.first : Fit C Cs Q ({} : State R) {} :=
  ⟨⟨.first, .first, fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, rfl⟩, by simp, by simp, by simp, by simp, by simp, by simp, by simp, rfl, by simp⟩, by simp [Done]⟩
theorem wp_outer (fine : Fine R C Cs C') (A : Player R (Bytes × Sig)) {n} (calls : Law.Calls (fun _ => false) A n) :
    Wp (rules C Cs) (fun _ _ => True) (outer g C Cs Q A) {} := by
  unfold outer
  refine Wp.bind (Wp.sample fun key _ => ?_)
  refine Wp.bind (Wp.mono (Wp.serve (fun _ => false) _ (fun s D _ => Fit C Cs Q s D) (fun x s D _ h _ => ?_) calls .first) fun _ _ _ => Wp.any _)
  rcases x with x | x
  exacts [h, h.move fine x]
theorem just (fine : Fine R C Cs C') (A : Player R (Bytes × Sig)) : Just C Cs (toToss (Sum.real C C' Cs) {} (outer g C Cs Q A)) {} := by
  have calls {α : Type} (A : Player R α) : Law.Calls (fun _ => false) A 0 := by
    induction A with
    | ret => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  refine Wp.fair (L := ⟨Rec.Allows C Cs, Strict Cs, Rec.after Cs⟩) (Φ := fun _ _ => True) (Wp.map (Wp.behind _ (fun x M D a => ?_) (wp_outer fine A (calls A)) _))
  rcases x with x | x
  · exact Wp.map ⟨a, fun _ r => ⟨r, rfl⟩⟩
  · refine Wp.mono (Only.wp (P := fun y => ∃ z, y = .other z ∧ ¬ Mine z) (Only.via (real_cells a M) fun z c => ?_) ?_) fun _ _ e => ⟨trivial, e.2⟩
    · exact ⟨⟨z, rfl, c⟩, fun _ => trivial⟩
    · rintro _ ⟨z, rfl, c⟩; exact ⟨c, fun _ => rfl⟩
end Toss

end LargeFew.Wire
