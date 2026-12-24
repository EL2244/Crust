import Graupel.Adaptive.Whole.Proof.WaitHosts
/-! # The relation of the hop Waits -/
noncomputable section
namespace Graupel.Falls.Wide.Wait
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} (g : (z : Table') → z.Ans) (P : Setting E) (κ : Dealt)

/-- A new or kept coin is due at the point p. -/
def Due (m : Memory E) (s : Seals') (p : Toss) : Prop := ∃ y ∈ m.listed, p.1 = P.tid y.1 ∧ p.2.1 = y.2 ∧ Complete P (gs g) s y p.2.2
/-- The coin handles that are opened. -/
def shown (m : Memory E) : Finset (Fin caps.blocks) := {n | m.opened (none, n)}
/-- The record of the game on coins. -/
structure Tossed (m : Memory E) (s : Seals') (kept : Coins) (r : Rec) : Prop where
  bad : r.bad → r.hit
  value : ∀ {y v}, kept y = some v → v.2 = g (.coin (P.tid y.1, y.2, v.1))
  due : ∀ p ∈ r.due, ∃ y v, kept y = some v ∧ p = (P.tid y.1, y.2, v.1)
  plain : ∀ p ∈ r.plain, r.hit ∨ ¬ Due g P m s p
  draws : r.draws ≤ #(shown m)
structure Rel (m : Memory E) (a : Gate.State) (t : Late) (b : Right E) (r : Rec) : Prop where
  (seals : b.seals = t.1) (gate : b.gate = a) (pads : b.pads = m.book) (good : Good P m)
  (sealing : Sealing P (gs g) m t.1 b.stream b.kept) (tossed : Tossed g P m t.1 b.kept r)
  hidden : ∀ {j B a u}, m.at' j B a = some u → t.2 u.2.1 = some (b.body u.2.1 - wOf g P κ u.1) ∧
    ∀ x ∈ b.stream u.2.1, x = b.body u.2.1 - wOf g P κ u.1
  coin : ∀ h : Handle, h.1 = none → t.2 h = none
/-- The left game is lost. -/
def Dead (m : Memory E) (t : Late) : Prop := m.bad ∨ m.book.bad ∨ t.1.clash
variable {g P κ} {m m' : Memory E} {s s' : Seals'} {kept : Coins} {r : Rec}
theorem Tossed.of (k : Tossed g P m s kept r) (d : ∀ p, Due g P m' s' p → Due g P m s p) (o : ∀ h, m.opened h → m'.opened h) :
    Tossed g P m' s' kept r :=
  { k with
    plain := fun p l => (k.plain p l).imp id fun n c => n (d p c)
    draws := k.draws.trans (card_le_card fun n l => by simp only [shown, mem_filter, mem_univ, true_and] at l ⊢; exact o _ l) }
theorem Due.back {p} (d : Due g P m' s' p) (l : m'.listed = m.listed) (k : ∀ y ∈ m.listed, ∀ j ∈ y.1.signers, ∀ v,
    Stays (gs g) s' (.coin (P.tid y.1) j) ((y.2 j).getD 0) v → Stays (gs g) s (.coin (P.tid y.1) j) ((y.2 j).getD 0) v) : Due g P m s p :=
  let ⟨y, a, b, c, e⟩ := d; ⟨y, l ▸ a, b, c, e.of (k y (l ▸ a))⟩
theorem stays_sealAt {h : Handle} {st st' c c' v} (a : Commit.Apart s) (e : s.stage h = .new) (n : ¬ (s.sealAt h st' c').clash)
    (k : Stays (gs g) (s.sealAt h st' c') st c v) : Stays (gs g) s st c v :=
  k.change (h := h) a (fun _ q => (sealAt_off q).symm) (fun _ q => nomatch sealAt_on.symm.trans q) ⟨e ▸ nofun, fun _ => e ▸ nofun⟩
    (a.sealAt _ _ (fresh_of n).2.2)
theorem stays_openAt {h : Handle} {st st' c c' v x n} (a : Commit.Apart s) (e : s.stage h = .sealed st' c') (ne : ¬ (st' = st ∧ c' = c))
    (k : Stays (gs g) (s.openAt h st' (c', x) n) st c v) : Stays (gs g) s st c v :=
  k.change (h := h) a (fun _ q => (openAt_off q).symm) (fun _ q => by cases openAt_on.symm.trans q; exact ne ⟨rfl, rfl⟩)
    ⟨fun q => by cases e.symm.trans q; exact ne ⟨rfl, rfl⟩, fun _ => e ▸ nofun⟩ (a.openAt e x n)
/-- A piece is drawn and its commitment is opened. A point that becomes due holds this piece. -/
theorem Tossed.draw (k : Tossed g P m s kept r) (a : Commit.Apart s) {h : Handle} {st c u x n} (e : s.stage h = .sealed st c)
    (kind : h.1 = none) (no : ¬ m.opened h) (o : m'.opened = update m.opened h true)
    (new : ∀ y ∈ m'.listed, y ∈ m.listed ∨ ∃ j ∈ y.1.signers, st = .coin (P.tid y.1) j ∧ c = (y.2 j).getD 0) :
    Tossed g P m' (s.openAt h st (c, (u, x)) n) kept (r.draw u) := by
  obtain ⟨_, i⟩ := h; cases kind
  have out : i ∉ shown m := by simpa [shown] using no
  have grow : shown m' = insert i (shown m) := by
    ext n; simp only [shown, o, mem_filter, mem_univ, true_and, mem_insert, update_apply, Prod.mk.injEq]; split_ifs <;> simp_all
  refine ⟨fun b => by simp [Toss.Record.draw, k.bad b], k.value, k.due, fun p l => ?_, by
    rw [grow, card_insert_of_notMem out]; exact Nat.succ_le_succ k.draws⟩
  refine (k.plain p l).elim (fun b => .inl (by simp [Toss.Record.draw, b])) fun nd => or_iff_not_imp_right.2 fun d => ?_
  obtain ⟨y, ly, p1, p2, c'⟩ := not_not.1 d
  by_cases hit : ∃ j ∈ y.1.signers, st = .coin (P.tid y.1) j ∧ c = (y.2 j).getD 0
  · obtain ⟨j, lj, rfl, rfl⟩ := hit
    have cap : r.draws < 2 ^ 64 := k.draws.trans_lt ((card_lt_card (ssubset_univ_iff.2 fun q => out (by rw [q]; exact mem_univ _))).trans_eq (card_fin _))
    have len : p.2.2.length ≤ 128 := by rw [c'.2, List.length_map, length_sort]; simpa using card_le_univ y.1.signers
    simp only [Toss.Record.draw, Bool.or_eq_true, decide_eq_true_eq]
    refine .inr ⟨cap, p, l, ?_⟩
    rw [List.take_of_length_le len, c'.2]
    exact List.mem_map.2 ⟨j, (mem_sort _).2 lj, by rw [back_opened (a.openAt e _ n) openAt_on]⟩
  · exact absurd ⟨y, (new y ly).resolve_right hit, p1, p2, c'.of fun j lj _ => stays_openAt a e fun q => hit ⟨j, lj, q⟩⟩ nd
/-- A call of the coin's oracle. -/
theorem Tossed.ask {f} (k : Tossed g P m s kept r) (S : Sealing P (gs g) m s f kept) (G : Good P m) (b : ¬ m.bad) (tid L pieces) :
    match dueOf P (gs g) s m kept tid L pieces with
    | none => Tossed g P m s kept (r.ask (tid, L, pieces) false)
    | some (.inl c) => c = g (.coin (tid, L, pieces))
    | some (.inr y) => let kept' := update kept y (some (pieces, g (.coin (tid, L, pieces))))
        Tossed g P m s kept' (r.ask (tid, L, pieces) true) ∧ Sealing P (gs g) m s f kept' := by
  have plain (n : ¬ Due g P m s (tid, L, pieces)) : Tossed g P m s kept (r.ask (tid, L, pieces) false) := by
    refine ⟨fun q => ?_, k.value, k.due, List.forall_mem_cons.2 ⟨.inr n, k.plain⟩, k.draws⟩
    simp only [Toss.Record.ask, Bool.or_eq_true, decide_eq_true_eq] at q
    refine q.elim k.bad fun q => absurd ?_ n
    obtain ⟨y, v, e, q⟩ := k.due _ q
    cases q; exact ⟨y, (S.kept e).1, rfl, rfl, (S.kept e).2⟩
  have one {y} (e : m.listed.find? (fun y => P.tid y.1 = tid ∧ y.2 = L) = some y) {z} (l : z ∈ m.listed) (a : tid = P.tid z.1) (c : L = z.2) :
      z = y := by subst a c; exact Option.some.inj ((G.find b l).symm.trans e)
  unfold dueOf
  cases e : m.listed.find? fun y => P.tid y.1 = tid ∧ y.2 = L with
  | none => exact plain fun ⟨y, l, a, c, _⟩ => by cases a; cases c; cases (G.find b l).symm.trans e
  | some y =>
    have q := List.find?_some e
    rw [decide_eq_true_eq] at q
    have ly := List.mem_of_find?_eq_some e
    simp only [Option.bind_some]
    cases d : kept y with
    | some v =>
      dsimp only; split_ifs with c
      · rw [k.value d, q.1, q.2, c]
      · exact plain fun ⟨z, l, a, a', w⟩ => c (by cases one e l a a'; exact w.2.trans (S.kept d).2.2.symm)
    | none =>
      dsimp only; split_ifs with c
      · refine ⟨⟨fun w => ?_, fun {z v} w => ?_, fun p l => ?_, k.plain, k.draws⟩, S.keep ly c⟩
        · simp only [Toss.Record.ask, Bool.or_eq_true, decide_eq_true_eq] at w
          rcases w with w | w | ⟨p, l, w⟩
          · exact k.bad w
          · exact (k.plain _ w).resolve_right fun n => n ⟨y, ly, q.1.symm, q.2.symm, c⟩
          · obtain ⟨z, v, e', rfl⟩ := k.due p l
            cases one e (S.kept e').1 (Prod.mk.inj w).1.symm (Prod.mk.inj w).2.symm; cases d.symm.trans e'
        · by_cases a : z = y
          · subst a; rw [update_self] at w; cases w; rw [q.1, q.2]
          · rw [update_of_ne a] at w; exact k.value w
        · rcases List.mem_cons.1 l with rfl | l
          · exact ⟨y, _, update_self .., by rw [q.1, q.2]⟩
          · obtain ⟨z, v, e', w⟩ := k.due p l
            exact ⟨z, v, (update_of_ne (by rintro rfl; cases d.symm.trans e') ..).trans e', w⟩
      · exact plain fun ⟨z, l, a, a', w⟩ => c (by cases one e l a a'; exact w)
variable {a a' : Gate.State} {t : Late} {b : Right E}
/-- A step that leaves the commitments alone. -/
theorem Rel.calm (k : Rel g P κ m a t b r) (st : Step P m m') (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y)
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u) (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener)
    (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) : Rel g P κ m' a' t { b with gate := a', pads := m'.book } r :=
  ⟨k.seals, rfl, rfl, k.good.step st, k.sealing.calm (k.good.grows st) slot at' e1 e2 e3 e4,
    k.tossed.of (fun _ d => d.back e4 fun _ _ _ _ _ => id) (e1 ▸ fun _ => id), fun e => k.hidden (at' _ _ _ _ e), k.coin⟩
theorem Rel.more (k : Rel g P κ m a t b r) (w : More t.1 s') : Rel g P κ m a (s', t.2) { b with seals := s' } r :=
  ⟨rfl, k.gate, k.pads, k.good, k.sealing.more w, k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => w.stays.1) fun _ => id, k.hidden, k.coin⟩
end Graupel.Falls.Wide.Wait
