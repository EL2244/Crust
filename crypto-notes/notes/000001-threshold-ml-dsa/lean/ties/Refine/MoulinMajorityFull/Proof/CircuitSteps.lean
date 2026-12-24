import Refine.MoulinMajorityFull.Proof.CircuitPath
open Refine.MoulinMajorityFull Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof
variable {S α β : Type}

namespace Program
theorem map_done (g : α → β) (a : α) : (g <$> (done a : Program S α)) = done (g a) := rfl
theorem map_step (g : α → β) (c) (k : List (Fp × S) → Program S α) : g <$> step c k = step c fun r => g <$> k r := rfl
theorem bind_step'' (c) (k : List (Fp × S) → Program S α) (f : α → Program S β) : step c k >>= f = step c fun r => k r >>= f := rfl
theorem bind_done'' (a : α) (f : α → Program S β) : (done a : Program S α) >>= f = f a := rfl
@[simp] theorem first_map (g : α → β) (p : Program S α) : (g <$> p).first = p.first := by cases p <;> rfl
@[simp] theorem next_map (g : α → β) (p : Program S α) (r) : (g <$> p).next r = g <$> p.next r := by cases p <;> rfl
@[simp] theorem live_map (g : α → β) (p : Program S α) : (g <$> p).Live ↔ p.Live := by cases p <;> rfl
@[simp] theorem flies_map (g : α → β) (p : Program S α) : (g <$> p).Flies ↔ p.Flies := by cases p <;> rfl
theorem Flies.live {p : Program S α} (h : p.Flies) : p.Live := by cases p <;> trivial
theorem Flies.eq {p : Program S α} (h : p.Flies) : p = step p.first p.next := by cases p <;> first | rfl | cases h
theorem Flies.bind {p : Program S α} (h : p.Flies) (f : α → Program S β) :
    (p >>= f).Flies ∧ (p >>= f).first = p.first ∧ ∀ r, (p >>= f).next r = p.next r >>= f := by
  cases p <;> first | exact ⟨trivial, rfl, fun _ => rfl⟩ | cases h
theorem par_done (p : Program S α) (b : β) : p.par (done b) = (·, b) <$> p := by cases p <;> rfl
theorem live_par {p : Program S α} {q : Program S β} (hp : p.Live) (hq : q.Live) : (p.par q).Live := by
  cases p <;> cases q <;> trivial
theorem flies_par {p : Program S α} {q : Program S β} (hp : p.Live) (hq : q.Live) (h : p.Flies ∨ q.Flies) : (p.par q).Flies := by
  cases p <;> cases q <;> first | trivial | exact h.elim id id
theorem first_par {p : Program S α} {q : Program S β} (hp : p.Live) (hq : q.Live) : (p.par q).first = p.first ++ q.first := by
  cases p <;> cases q <;> first | rfl | contradiction | exact (List.append_nil _).symm
theorem next_par {p : Program S α} {q : Program S β} (hp : p.Live) (hq : q.Live) {r : List (Fp × S)}
    (hr : r.length = p.first.length + q.first.length) :
    (p.par q).next r = (p.next (r.take p.first.length)).par (q.next (r.drop p.first.length)) := by
  cases p <;> cases q <;> first | rfl | contradiction | skip
  simp only [first, next, List.length_nil, add_zero] at hr ⊢
  rw [par_done, par_done, List.take_of_length_le hr.le]; rfl
end Program
open MoulinMajority.Program
theorem beside_cons (p : Program S α) (l) : beside (p :: l) = (fun z => z.1 :: z.2) <$> p.par (beside l) := rfl
theorem all_eq [Zero α] (n : ℕ) (p : ℕ → Program S α) : all n p = (fun l i => l.getD i 0) <$> beside ((List.range n).map p) := rfl
theorem live_beside {l : List (Program S α)} (h : ∀ p ∈ l, p.Live) : (beside l).Live ∧ (beside l).first = l.flatMap Program.first ∧
    ((∃ p ∈ l, p.Flies) → (beside l).Flies) ∧ ∀ r, r.length = (l.flatMap Program.first).length → (beside l).next r = beside (nexts l r) := by
  induction l with
  | nil => exact ⟨trivial, rfl, by simp, fun _ _ => rfl⟩
  | cons p l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun q hq => h q (.tail _ hq)
    have hp := h p (.head _)
    rw [beside_cons]
    refine ⟨by simpa using live_par hp h1, by simp [first_par hp h1, h2], fun ⟨q, hq, e⟩ => ?_, fun r hr => ?_⟩
    · rw [flies_map]
      exact flies_par hp h1 ((List.mem_cons.1 hq).imp (fun e' : q = p => e' ▸ e) fun hq => h3 ⟨q, hq, e⟩)
    · rw [List.flatMap_cons, List.length_append] at hr
      rw [next_map, next_par hp h1 (h2 ▸ hr), h4 _ (by simp only [List.length_drop]; omega), nexts, beside_cons]
theorem beside_done (l : List α) : beside (l.map done : List (Program S α)) = done l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, beside_cons, ih]; rfl
theorem nexts_append (l l' : List (Program S α)) (r) :
    nexts (l ++ l') r = nexts l (r.take (l.flatMap Program.first).length) ++ nexts l' (r.drop (l.flatMap Program.first).length) := by
  induction l generalizing r with
  | nil => simp [nexts]
  | cons p l ih =>
    simp only [List.cons_append, nexts, ih, List.flatMap_cons, List.length_append, List.take_take, List.drop_drop, List.drop_take]
    simp
theorem nexts_map (g : α → β) (l : List (Program S α)) (r) : nexts (l.map (g <$> ·)) r = (nexts l r).map (g <$> ·) := by
  induction l generalizing r with
  | nil => rfl
  | cons p l ih => simp [nexts, ih]

namespace Tie
variable {pts : Bool → ℕ → Fp} {ys : Ys}
theorem _root_.Refine.MoulinMajorityFull.masks_length (c : List (Relation Fp)) (n) : (masksAt pts c n).1.length = c.length := by
  induction c generalizing n with
  | nil => rfl
  | cons x c ih => simp [masksAt, ih]
theorem _root_.Refine.MoulinMajorityFull.masks_append (c c' : List (Relation Fp)) (n) : masksAt pts (c ++ c') n =
    ((masksAt pts c n).1 ++ (masksAt pts c' (masksAt pts c n).2).1, (masksAt pts c' (masksAt pts c n).2).2) := by
  induction c generalizing n with
  | nil => rfl
  | cons x c ih => simp [masksAt, ih]
theorem _root_.Refine.MoulinMajorityFull.masks_same {c : List (Relation Fp)} {o : Option Bool} (h : ∀ x ∈ c, x.mask = o) (n : Bool → ℕ) : masksAt pts c n =
    ((List.range c.length).map fun i => o.elim 0 fun b => pts b (n b + i), fun b => if o = some b then n b + c.length else n b) := by
  induction c generalizing n with
  | nil => simp [masksAt]
  | cons x c ih =>
    rw [masksAt, ih fun y hy => h y (.tail _ hy), h x (.head _), List.length_cons, List.range_succ_eq_map]
    refine Prod.ext ?_ (funext fun b => ?_)
    · cases o <;> simp [add_assoc, add_comm 1, Function.comp_def]
    · dsimp only; split <;> omega
namespace Prog
variable {m m' m'' : Prog} {n : ℕ} {c c' : List (Relation Fp)}
theorem _root_.Refine.MoulinMajorityFull.Prog.reply_length : (Prog.reply pts ys m c).length = c.length := by simp [Prog.reply, masks_length]
theorem _root_.Refine.MoulinMajorityFull.Prog.Boards.count (h : Prog.Boards pts ys m m' c) : m'.count = m.count + c.length := by
  simpa [Prog.board, Prog.count, masks_length] using congrArg List.length h.1
theorem _root_.Refine.MoulinMajorityFull.Prog.Boards.reply_append (h : Prog.Boards pts ys m m' c) : Prog.reply pts ys m (c ++ c') = Prog.reply pts ys m c ++ Prog.reply pts ys m' c' := by
  rw [Prog.reply, Prog.reply, Prog.reply, masks_append, List.zipIdx_append, List.map_append, h.count, h.2, masks_length,
    List.zipIdx_eq_map_add (i := 0 + c.length), List.map_map]
  simp [Function.comp_def, add_assoc]
theorem _root_.Refine.MoulinMajorityFull.Prog.Boards.trans (h : Prog.Boards pts ys m m' c) (h' : Prog.Boards pts ys m' m'' c') : Prog.Boards pts ys m m'' (c ++ c') := by
  refine ⟨?_, by rw [h'.2, h.2, masks_append]⟩
  rw [h'.1, h.1, h.2, masks_append, List.append_assoc, List.zipWith_append (masks_length ..).symm]
theorem _root_.Refine.MoulinMajorityFull.Prog.board_grows (f : m.Fine pts) (g : m.Grows m' n) {x : CW} (hx : x ∈ m.claims) :
    (x.pairs.map fun p => (m'.val ys p.1, m'.val ys p.2), m'.added ys x) = (x.pairs.map fun p => (m.val ys p.1, m.val ys p.2), m.added ys x) := by
  obtain ⟨h1, h2⟩ := f.claims x hx
  refine Prod.ext (List.map_congr_left fun p hp => by rw [(g.old _ (h1 p hp).1).2, (g.old _ (h1 p hp).2).2]) ?_
  unfold Prog.added
  split
  · rfl
  · next w e => rw [(g.old w (h2 w e)).2]
theorem _root_.Refine.MoulinMajorityFull.Prog.Quiet.boards (q : m.Quiet m') (f : m.Fine pts) (g : m.Grows m' n) : Prog.Boards pts ys m m' [] :=
  ⟨by simp only [Prog.board, q.1, List.zipWith_nil_left, List.append_nil]; exact List.map_congr_left fun x hx => Prog.board_grows f g hx, q.2⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Quiet.refl (m : Prog) : m.Quiet m := ⟨rfl, rfl⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Quiet.trans (q : m.Quiet m') (q' : m'.Quiet m'') : m.Quiet m'' := ⟨q'.1.trans q.1, q'.2.trans q.2⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Quiet.count (q : m.Quiet m') : m'.count = m.count := by rw [Prog.count, q.1, Prog.count]
variable {l l' k k' : List (Program Fp α)}
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.append (h : Prog.Steps pts ys m m' l l') (h' : Prog.Steps pts ys m' m'' k k') : Prog.Steps pts ys m m'' (l ++ k) (l' ++ k') := by
  refine ⟨fun p hp => (List.mem_append.1 hp).elim (h.1 p) (h'.1 p), List.flatMap_append ▸ h.2.1.trans h'.2.1, ?_⟩
  rw [nexts_append, List.flatMap_append, h.2.1.reply_append, List.take_left' Prog.reply_length, List.drop_left' Prog.reply_length, ← h.2.2, ← h'.2.2]
theorem _root_.Refine.MoulinMajorityFull.Prog.Boards.steps_nil (h : Prog.Boards pts ys m m' []) : Prog.Steps pts ys m m' ([] : List (Program Fp α)) [] := ⟨by simp, h, rfl⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.before (h : Prog.Steps pts ys m' m'' l l') (b : Prog.Boards pts ys m m' []) : Prog.Steps pts ys m m'' l l' := b.steps_nil.append h
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.map (h : Prog.Steps pts ys m m' l l') (g : α → β) : Prog.Steps pts ys m m' (l.map (g <$> ·)) (l'.map (g <$> ·)) := by
  have e : (l.map (g <$> ·)).flatMap Program.first = l.flatMap Program.first := by simp [List.flatMap_map]
  exact ⟨by simpa using h.1, e ▸ h.2.1, by rw [e, nexts_map, ← h.2.2]⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.steps_one {p q : Program Fp α} : Prog.Steps pts ys m m' [p] [q] ↔
    p.Live ∧ Prog.Boards pts ys m m' p.first ∧ q = p.next (Prog.reply pts ys m p.first) := by
  simp [Prog.Steps, nexts, List.take_of_length_le (Prog.reply_length (c := p.first)).le]
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.beside (h : Prog.Steps pts ys m m' l l') : Prog.Steps pts ys m m' [beside l] [beside l'] := by
  obtain ⟨h1, h2, -, h4⟩ := live_beside h.1
  exact Prog.steps_one.2 ⟨h1, h2 ▸ h.2.1, by rw [h2, h4 _ Prog.reply_length, ← h.2.2]⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.par {p q : Program Fp α} {p' q' : Program Fp β} (h : Prog.Steps pts ys m m' [p] [q]) (h' : Prog.Steps pts ys m' m'' [p'] [q']) :
    Prog.Steps pts ys m m'' [p.par p'] [q.par q'] := by
  obtain ⟨a1, a2, a3⟩ := Prog.steps_one.1 h
  obtain ⟨b1, b2, b3⟩ := Prog.steps_one.1 h'
  refine Prog.steps_one.2 ⟨live_par a1 b1, first_par a1 b1 ▸ a2.trans b2, ?_⟩
  rw [next_par a1 b1 (by rw [Prog.reply_length, first_par a1 b1, List.length_append]), first_par a1 b1, a2.reply_append,
    List.take_left' Prog.reply_length, List.drop_left' Prog.reply_length, ← a3, ← b3]
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.bind {p q : Program Fp α} (h : Prog.Steps pts ys m m' [p] [q]) (e : p.Flies) (f : α → Program Fp β) :
    Prog.Steps pts ys m m' [p >>= f] [q >>= f] := by
  obtain ⟨-, a2, a3⟩ := Prog.steps_one.1 h
  obtain ⟨b1, b2, b3⟩ := e.bind f
  exact Prog.steps_one.2 ⟨b1.live, b2 ▸ a2, by rw [b3, b2, ← a3]⟩
theorem _root_.Refine.MoulinMajorityFull.Prog.Steps.map_one {p q : Program Fp α} (h : Prog.Steps pts ys m m' [p] [q]) (g : α → β) : Prog.Steps pts ys m m' [g <$> p] [g <$> q] := h.map g
theorem _root_.Refine.MoulinMajorityFull.Prog.Boards.steps_done (h : Prog.Boards pts ys m m' []) (a : α) : Prog.Steps pts ys m m' [done a] [done a] := Prog.steps_one.2 ⟨trivial, h, rfl⟩
end Prog
end Tie
end MoulinMajority
