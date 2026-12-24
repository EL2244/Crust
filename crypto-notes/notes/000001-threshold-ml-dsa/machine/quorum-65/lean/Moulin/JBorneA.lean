import Moulin.JRelDef
/-! What the start of a process fixes: its run in the game, from its task in the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical

/-- The input of a start, from the task that it gives. -/
def inpOf (hd : E2E.Head) (name : Option Y) : Bytes :=
  if hd.kind = .keygen then [] else (name.map bytesOf).getD [] ++ [hd.K, hd.kap, if hd.kind = .batch then hd.w else 0, hd.S.length] ++ hd.S.map (·.val) ++
    (if hd.kind = .reshare then (hd.kh.map fun k => k.pk ++ encQ k.t).getD [] else [])
/-- The party at a place of the run r. -/
def idOf (r : Run) (j : Place) : Id := if j.val < 128 then (r.2.1, j.val) else (r.2.2.1, j.val - 128)
theorem idOf_old (r : Run) (i : Fin 128) : idOf r (oldId i) = (r.2.1, i.val) := by simp [idOf, oldId]
theorem idOf_new (r : Run) (i : Fin 128) : idOf r (newId i) = (r.2.2.1, i.val) := by
  have e : (newId i).val = 128 + i.val := rfl
  rw [idOf, if_neg (by omega), e, Nat.add_sub_cancel_left]

theorem take_drop_len (l : Bytes) (m : Nat) : l.take m ++ l.drop (l.take m).length = l := by
  rw [List.length_take]
  rcases Nat.le_total m l.length with h | h
  · rw [Nat.min_eq_left h]; exact List.take_append_drop ..
  · rw [Nat.min_eq_right h, List.drop_length, List.take_of_length_le h, List.append_nil]
theorem split_inp {inp : Bytes} (h : 68 ≤ inp.length) : inp = inp.take 64 ++ [inp.getD 64 0, inp.getD 65 0, inp.getD 66 0, inp.getD 67 0] ++
    setOf inp ++ inp.drop (68 + (setOf inp).length) := by
  have g : ∀ k, inp.getD (64 + k) 0 = (inp.drop 64).getD k 0 := fun k => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have d : ∀ k, inp.drop (68 + k) = ((inp.drop 64).drop 4).drop k := fun k => by
    rw [List.drop_drop, List.drop_drop, ← Nat.add_assoc]
  have l : 4 ≤ (inp.drop 64).length := by rw [List.length_drop]; omega
  have d0 := d 0
  rw [setOf, d, show inp.drop 68 = (inp.drop 64).drop 4 from d0, show inp.getD 64 0 = _ from g 0, show inp.getD 65 0 = _ from g 1,
    show inp.getD 66 0 = _ from g 2, show inp.getD 67 0 = _ from g 3]
  conv => lhs; rw [← List.take_append_drop 64 inp]
  generalize inp.drop 64 = z at l
  match z, l with
  | a :: b :: c :: e :: z, _ =>
    simp only [List.append_assoc, List.drop_succ_cons, List.drop_zero, take_drop_len]
    rfl
theorem toFin_val {l : List Nat} (h : ∀ i ∈ l, i < 128) : (toFin l).map (·.val) = l := by
  rw [toFin, List.map_map]
  exact (List.map_congr_left fun i hi => Nat.mod_eq_of_lt (h i hi)).trans (List.map_id _)
theorem getD_byte {b : Bytes} (hb : IsBytes b) (k : Nat) : b.getD k 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : b[k]? with
  | none => decide
  | some x => exact hb x (List.mem_of_getElem? e)
theorem yAt_val {b : Bytes} (hb : IsBytes b) (o : Nat) (k : Fin 64) : (yAt b o k).val = b.getD (o + k) 0 :=
  Nat.mod_eq_of_lt (getD_byte hb _)
theorem bytes_yAt {b : Bytes} (hb : IsBytes b) (h : 64 ≤ b.length) : bytesOf (yAt b 0) = b.take 64 := by
  apply List.ext_getElem
  · simp [bytesOf]; omega
  · intro i h1 h2
    simp only [bytesOf, List.getElem_map, List.getElem_finRange, List.getElem_take, yAt_val hb, Fin.val_cast, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h2; omega), Option.getD_some]
theorem parties_val : ∀ N : Fin 129, ((List.finRange 128).filter (·.val < N.val)).map (·.val) = List.range N.val := by decide +kernel
theorem comAt_val (W : Num → Com) (d : Num) : comAt W d.val = W d := congrArg W (Fin.ext (Nat.mod_eq_of_lt d.isLt))
theorem Spec.SetOk.long {c : Com} {inp : Bytes} (h : SetOk c inp) (hc : c.Fit) : 68 ≤ inp.length := by
  have a := h.2.2.1
  unfold Com.least at a
  rw [setOf, List.length_take, List.length_drop] at a; omega

structure Facts (W : Num → Com) {σ : Type} (Q : Proc σ) (P : SP) : Prop where
  run : Q.run.1 = decide (P.hd.kind = .batch) ∧ Q.run.2.1.val = P.hd.desc ∧ Q.run.2.2.1.val = P.hd.newDesc ∧
    Q.run.2.2.2 = inpOf P.hd P.name ∧ Q.run.2.2.2 = Q.task.inp
  set : P.hd.kind ≠ .keygen → setOf Q.task.inp = P.hd.S.map (·.val)
  all : P.hd.kind = .keygen → P.hd.S.map (·.val) = List.range (W Q.run.2.1).N
  sign : P.hd.kind = .batch → holders Q.task.inp = P.hd.W.map (·.val) ∧ ((holders Q.task.inp).Nodup ∧
    (∀ i ∈ holders Q.task.inp, i < (W Q.run.2.1).N) ∧ (W Q.run.2.1).least ≤ (holders Q.task.inp).length) ∧
    ∀ k, P.hd.kh = some k → (Q.task.msg.drop 1248).take 1952 = k.pk
  who : Q.who = idOf Q.run P.i

variable {W : Num → Com} {U : Setup} {Ω : Pt → Big} {b : BK} {σ : Type} {Q : Proc σ} {P : SP}
theorem getD_map_some {α β : Type} (f : α → β) (a : α) (d : β) : ((some a).map f).getD d = f a := (rfl)
theorem facts (hW : ∀ d, (W d).Fit) (hh : Honest W Q.who) (h : Started U W Ω b Q P) : Facts W Q P := by
  obtain ⟨file, _, ht, -, hf⟩ := h.task
  have n1 := (hW Q.who.1).2.2.2.1; have n2 := (hW Q.task.other).2.2.2.1
  have wv : P.p.2.val = Q.who.2 := by rw [h.who.1]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hh.1 n1)
  have hi := h.who.2
  have sv : ∀ {c : Com}, c.N ≤ 128 → SetOk c Q.task.inp → (toFin (setOf Q.task.inp)).map (·.val) = setOf Q.task.inp :=
    fun hc s => toFin_val fun i x => Nat.lt_of_lt_of_le (s.2.1 i x) hc
  have sl : (toFin (setOf Q.task.inp)).length = (setOf Q.task.inp).length := List.length_map ..
  cases he : Q.task.e <;> simp only [taskOf, he, reduceCtorEq, if_false, if_true] at ht hi
  case keygen =>
    split at ht
    · next e =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, e, hi, idOf_old, wv]
      · simp
      · simp
      · exact fun _ => toFin_val fun i x => Nat.lt_of_lt_of_le (List.mem_range.1 x) n1
      · simp
    · cases ht
  case batch =>
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨e, ht⟩ := Option.ite_none_right_eq_some.1 ht
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      obtain ⟨s, -, r, -, k1, -, k2, k3⟩ := e
      have sp := split_inp (s.long (hW _))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, hi, idOf_old, wv]
      · refine ⟨by simp, trivial, trivial, ?_, trivial⟩
        simp only [reduceCtorEq, if_false, if_true, getD_map_some, (hf x hx).1, sl, sv n1 s, s.2.2.2]
        rw [r] at sp; exact sp
      · exact fun _ => (sv n1 s).symm
      · simp
      · refine fun _ => ⟨?_, ⟨(s.1.sublist (List.take_sublist ..)).imp fun a => Nat.ne_of_lt a, fun i x => s.2.1 i (List.mem_of_mem_take x),
          by rw [holders, List.length_take]; omega⟩, fun k e => by cases e; exact (hf x hx).2.2⟩
        simp only [holders, E2E.Head.W, true_and]
        rw [if_pos (by omega), List.map_take, sv n1 s]
  case leave =>
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · next e =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      obtain ⟨s, -, a1, a2, a3, -, r⟩ := e
      have sp := split_inp (s.long (hW _))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, hi, idOf_old, wv]
      · refine ⟨by simp, trivial, trivial, ?_, trivial⟩
        simp only [reduceCtorEq, if_false, if_true, getD_map_some, (hf x hx).1, sl, sv n1 s, s.2.2.2]
        rw [r, a1, a2, a3] at sp; exact sp
      · exact fun _ => (sv n1 s).symm
      · simp
      · simp
    · cases ht
  case join =>
    obtain ⟨k, hk, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · next e =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj ht)
      obtain ⟨s, a1, a2, a3, -⟩ := e
      have lg := s.long (hW _)
      have sp := split_inp lg
      have r : Q.task.inp.drop (68 + (setOf Q.task.inp).length) = k.pk ++ encQ k.t := by
        unfold keyIn at hk
        split at hk
        · next c => cases hk; exact (choose_spec c).2.symm
        · cases hk
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Proc.run, he, ← e1, ← e2, inpOf, hi, idOf_new, wv]
      · refine ⟨by simp, trivial, trivial, ?_, trivial⟩
        simp only [reduceCtorEq, if_false, if_true, getD_map_some, bytes_yAt h.bytes.1 (by omega), sl, sv n2 s, s.2.2.2]
        rw [r, a1, a2, a3] at sp; exact sp
      · exact fun _ => (sv n2 s).symm
      · simp
      · simp
    · cases ht
  all_goals cases ht

theorem Facts.same {Q' : Proc σ} {P' : SP} (h : Facts W Q P) (h' : Facts W Q' P') (e : P.hd = P'.hd) :
    Q.run.2.1 = Q'.run.2.1 ∧ Q.run.2.2.1 = Q'.run.2.2.1 ∧ (P.name = P'.name → Q.run = Q'.run) := by
  have a : Q.run.2.1 = Q'.run.2.1 := Fin.ext (by rw [h.run.2.1, h'.run.2.1, e])
  have c : Q.run.2.2.1 = Q'.run.2.2.1 := Fin.ext (by rw [h.run.2.2.1, h'.run.2.2.1, e])
  refine ⟨a, c, fun n => Prod.ext (by rw [h.run.1, h'.run.1, e]) (Prod.ext a (Prod.ext c ?_))⟩
  rw [h.run.2.2.2.1, h'.run.2.2.2.1, e, n]

variable {hW : ∀ d, (W d).Fit}
theorem setup_com (d : Nat) : (setup W hW).com d = cmtOf (comAt W d) d := rfl
theorem map_old (r : Run) (l : List (Fin 128)) : (l.map oldId).map (idOf r) = (l.map (·.val)).map (r.2.1, ·) := by
  simp only [List.map_map]; exact List.map_congr_left fun i _ => idOf_old r i
theorem Facts.com_eq (h : Facts W Q P) : (setup W hW).com P.hd.desc = cmtOf (W Q.run.2.1) P.hd.desc := by
  rw [setup_com, ← h.run.2.1, comAt_val]
theorem need_eq (c : Com) (d w : Nat) : c.least ≤ (cmtOf c d).need w ∧ (cmtOf c d).gap w = c.gap w := ⟨Nat.le_max_left .., rfl⟩
theorem idOf_low (r : Run) {j : Place} (h : j.val < 128) : idOf r j = (r.2.1, j.val) := if_pos h
theorem mem_asked {ms : Bytes} {j : Place} (h : j ∈ inMask ms 16) : j.val ∈ asked ms :=
  have a := of_decide_eq_true (List.mem_filter.1 h).2
  List.mem_filter.2 ⟨List.mem_range.2 a.1, a.2⟩
theorem Facts.holders_eq (h : Facts W Q P) (hb : P.hd.kind = .batch) :
    (holders Q.run.2.2.2).map (Q.run.2.1, ·) = ((setup W hW).par P.hd).S.map (idOf Q.run) := by
  rw [h.run.2.2.2.2, (h.sign hb).1]; exact (map_old ..).symm
theorem Facts.places_eq (h : Facts W Q P) (hI : SInv (setup W hW) P) :
    places W Q.run = ((setup W hW).par P.hd).places.map (idOf Q.run) := by
  have pre : P.hd.W ++ P.hd.S.drop P.hd.W.length = P.hd.S := by
    unfold E2E.Head.W
    split
    · rw [List.length_take]
      rcases Nat.le_total P.hd.w P.hd.S.length with c | c
      · rw [Nat.min_eq_left c]; exact List.take_append_drop ..
      · rw [Nat.min_eq_right c, List.drop_length, List.take_of_length_le c, List.append_nil]
    · simp
  have r := h.run
  simp only [places, Par.places, Setup.par, r.1, r.2.2.2.2]
  cases hk : P.hd.kind
  · have e : Q.run.2.1 = Q.run.2.2.1 := Fin.ext (by rw [r.2.1, r.2.2.1, hI.task.2.2.1 (by rw [hk]; decide)])
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, if_false, if_pos e]
    rw [← List.map_append, pre, map_old, h.all hk]; rfl
  · simp only [reduceCtorEq, decide_true, if_true, if_false]
    rw [← List.map_append, pre, map_old, h.set (by rw [hk]; decide)]
  · have e : Q.run.2.1 ≠ Q.run.2.2.1 := fun c => by
      have := hI.task.2.1 hk; rw [← r.2.1, ← r.2.2.1, c] at this; exact Nat.lt_irrefl _ this
    have w : P.hd.W = P.hd.S := if_neg fun c => by rw [hk] at c; cases c.1
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, if_false, if_neg e, if_true, List.map_append]
    rw [w, map_old, h.set (by rw [hk]; decide)]
    congr 1
    have m := parties_val ⟨(W Q.run.2.2.1).N, Nat.lt_succ_of_le (hW _).2.2.2.1⟩
    simp only [parties, setup_com, ← r.2.2.1, comAt_val, Cmt.parties, cmtOf, ← m, List.map_map]
    exact List.map_congr_left fun i _ => (idOf_new _ i).symm
theorem Facts.honest (h : Facts W Q P) {j : Place} (hj : Honest W (idOf Q.run j)) : ((setup W hW).par P.hd).C j = false := by
  have r := h.run
  simp only [Setup.par, setup_com, ← r.2.1, ← r.2.2.1, comAt_val, Cmt.bad, cmtOf]
  unfold idOf at hj
  split
  · next c => rw [if_pos c] at hj; simp [hj.2]
  · next c => rw [if_neg c] at hj; simp [hj.2]
end Threshold.Moulin
