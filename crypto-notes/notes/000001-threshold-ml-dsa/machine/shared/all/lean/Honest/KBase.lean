import Honest.Eng
import Model.PE.Main
import Model.PR.Main
/-! Facts on honest plays of the plain engines: histories, views, pads and deals. -/
namespace E2E.Hon
open Lean.Grind MM Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

theorem tab_succ {α : Type} (m : Nat) (g : Nat → α) : tab (m + 1) g = tab m g ++ [g m] := by
  simp only [tab, List.range_succ, List.map_append, List.map_cons, List.map_nil]
theorem tab_take {α : Type} {r m : Nat} (h : r ≤ m) (g : Nat → α) : (tab m g).take r = tab r g := by
  simp only [tab, ← List.map_take, List.take_range, Nat.min_eq_left h]
/-- The true streams. -/
def stP (ω : Om) : Lab → Id → Id → Nat → FP := rdS ω.1 (.inl ())
def stQ (ω : Om) : Lab → Id → Id → Nat → Fq := rdS ω.2.1 (.inl ())
/-- st' is what place i reads of the streams st. -/
def Reads {F : Type} [Field F] (i : Id) (st st' : Lab → Id → Id → Nat → F) : Prop :=
  ∀ l a b n, st' l a b n = if a ≠ i ∧ b ≠ i then 0 else st l a b n
theorem reads_p (ω : Om) (i : Id) : Reads i (stP ω) (vw ω i).s.p := fun l a b n => by
  simp only [vw, view, mix, stP, Bool.false_eq_true, if_false, if_true]
theorem reads_q (ω : Om) (i : Id) : Reads i (stQ ω) (vw ω i).s.q := fun l a b n => by
  simp only [vw, view, mix, stQ, Bool.false_eq_true, if_false, if_true]
theorem Reads.padAt {F : Type} [Field F] {i : Id} {st st' : Lab → Id → Id → Nat → F} (h : Reads i st st') (l : Lab) (G : List Id) (n : Nat) :
    padAt st' l G i n = pad Fin.val G (fun a b => st l a b n) i := by
  unfold E2E.padAt pad
  refine lsum_congr fun j _ => ?_
  simp only [h l i j n, h l j i n, ne_eq, not_true_eq_false, false_and, and_false, if_false]

section
variable (R : Par) (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side)
/-- The messages on r replies. -/
def msg (r : Nat) : Msgs := fun i => if Sends R r i then R.send (vw ω i) (key i) i ((play R A ω key sd r).tr i) else {}
/-- The common part of the reply to them. -/
def comAt (r : Nat) : Common := com R A (play R A ω key sd r).cs (play R A ω key sd (r + 1)).h sd
def repAt (r : Nat) (j : Id) : Reply := ⟨comAt R A ω key sd r, prv R (play R A ω key sd r).cs (play R A ω key sd (r + 1)).h sd j⟩
theorem cs_eq (m : Nat) : (play R A ω key sd m).cs = tab m (comAt R A ω key sd) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (play R A ω key sd m).cs ++ [comAt R A ω key sd m] = _
    rw [tab_succ, ← ih]
theorem h_eq (m : Nat) : (play R A ω key sd m).h = tab m (msg R A ω key sd) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (play R A ω key sd m).h ++ [msg R A ω key sd m] = _
    rw [tab_succ, ← ih]
theorem h_len (m : Nat) : (play R A ω key sd m).h.length = m := by
  rw [h_eq, PE.Snd.tab_len]
theorem cs_len (m : Nat) : (play R A ω key sd m).cs.length = m := by
  rw [cs_eq, PE.Snd.tab_len]
theorem h_last (r : Nat) : (play R A ω key sd (r + 1)).h.getLastD .nil = msg R A ω key sd r := by
  rw [h_eq, tab_succ, List.getLastD_concat]
theorem tr_eq (m : Nat) (j : Id) : (play R A ω key sd m).tr j = tab m fun r => repAt R A ω key sd r j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (play R A ω key sd m).tr j ++ [repAt R A ω key sd m j] = _
    rw [tab_succ, ← ih]
theorem tr_len (m : Nat) (j : Id) : ((play R A ω key sd m).tr j).length = m := by
  rw [tr_eq, PE.Snd.tab_len]
theorem tr_com (m : Nat) (j : Id) : ((play R A ω key sd m).tr j).map (·.com) = (play R A ω key sd m).cs := by
  rw [tr_eq, cs_eq]; simp only [tab, List.map_map]; rfl
theorem cs_take {r m : Nat} (h : r ≤ m) : (play R A ω key sd m).cs.take r = (play R A ω key sd r).cs := by
  rw [cs_eq, cs_eq, tab_take h]
theorem tr_take {r m : Nat} (h : r ≤ m) (j : Id) : ((play R A ω key sd m).tr j).take r = (play R A ω key sd r).tr j := by
  rw [tr_eq, tr_eq, tab_take h]
theorem cs_get {r m : Nat} (h : r < m) : (play R A ω key sd m).cs.getD r .nil = comAt R A ω key sd r := by
  rw [cs_eq, PE.Snd.tab_getD _ _ h]
theorem tr_get {r m : Nat} (h : r < m) (j : Id) : ((play R A ω key sd m).tr j).getD r .nil = repAt R A ω key sd r j := by
  rw [tr_eq, PE.Snd.tab_getD _ _ h]
theorem com_sum (r : Nat) : (comAt R A ω key sd r).sum = sumV R.places (R.sumLen r) fun i => (msg R A ω key sd r i).sum := by
  simp only [comAt, com, h_last, h_len, Nat.add_sub_cancel]
theorem com_ents (r : Nat) (i : Id) : (comAt R A ω key sd r).ents i =
    match R.lst r with | some L => if i ∈ L.snd then (msg R A ω key sd r i).ent else .nil | none => .nil := by
  simp only [comAt, com, h_last, h_len, Nat.add_sub_cancel]
  cases R.lst r <;> rfl
theorem com_word (h : ¬ R.pk) (r : Nat) : (comAt R A ω key sd r).word = .none := by
  simp only [comAt, com, h, not_false_eq_true, if_true]
theorem rep_pieces (r : Nat) (j i : Id) : (repAt R A ω key sd r j).prv.plain i = (msg R A ω key sd r i).plain j ∧
    (repAt R A ω key sd r j).prv.kept i = (msg R A ω key sd r i).kept j := by
  simp only [repAt, prv, h_last, and_self]
/-- The state of the model after m replies. -/
def stAt (m : Nat) : RunSt :=
  ⟨fun i => some ⟨fun _ => true, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, key i⟩, (play R A ω key sd m).tr, fun _ => false, []⟩
variable {R}
theorem viewAt_eq (h : AllHonest R) (m : Nat) (j : Id) : R.viewAt ω (stAt R A ω key sd m) j = vw ω j := by
  have e : R.C = fun _ => false := funext h.2
  simp only [Par.viewAt, stAt, Option.getD_some, e, vw, view]
theorem hon_eq (h : AllHonest R) (l : List Id) : R.hon l = l := List.filter_eq_self.2 fun i _ => by rw [h.2 i]; rfl
end

section
variable {p : Nat} [FermatPrime p] (R : Par) (st : Lab → Id → Id → Nat → Zp p)
/-- The polynomial of value n of a deal. -/
def dealt (kept : Bool) (n : Nat) (x : Zp p) : Zp p :=
  lsum R.D fun i => (placePt i : Zp p) ^ (n % R.wd) * R.dpoly placePt st kept (n / R.wd) i x
variable {R}
theorem dpoly_reads {i : Id} {sv : Lab → Id → Id → Nat → Zp p} (hv : Reads i st sv) (kept : Bool) (ι : Nat) (x : Zp p) :
    R.dpoly placePt sv kept ι i x = R.dpoly placePt st kept ι i x := by
  unfold Par.dpoly
  exact interp_congr (fun j _ => by rw [hv]; simp) x
theorem dealt_poly (h : R.Ok) (kept : Bool) (n : Nat) : IsPoly (R.deg kept + 1) (dealt R st kept n) := IsPoly.lsum fun i hi => by
  have s := PE.seeded_facts h kept hi
  exact IsPoly.smul _ (s.2.2.1 ▸ interp_isPoly s.2.1 _)
/-- True pieces give the points of the polynomials, and the parts sum to the value. -/
theorem share_true (h : R.Ok) (hp : 256 < p) (sv : Id → Lab → Id → Id → Nat → Zp p) (hv : ∀ i, Reads i st (sv i)) (kept : Bool) {cnt n : Nat}
    (hn : n < cnt) {j : Id} (hj : j ∈ R.recv kept) {del : Id → List (Zp p)}
    (hd : ∀ i ∈ R.D, del i = R.piece placePt (sv i) kept cnt i j) :
    R.share placePt (sv j) kept del j n = dealt R st kept n (placePt j) := by
  have hw : 0 < R.wd := by have := PE.D_len h; have := h.f_pos; unfold Par.wd; omega
  unfold Par.share dealt
  refine lsum_congr fun i hi => congrArg _ ?_
  by_cases c : j = i
  · subst c; rw [if_pos rfl, dpoly_reads st (hv j)]
  · rw [if_neg c]
    have s := PE.seeded_facts h kept hi
    by_cases c2 : j ∈ R.seeded kept i
    · have r := PE.recv_facts h kept
      have d : Distinct (placePt : Id → Zp p) (R.seeded kept i) := (placePt_distinct hp r.1 r.2.2).subset s.2.1 s.1
      rw [if_pos c2, hv j]; unfold Par.dpoly; rw [interp_pt d _ c2]; simp
    · have z : R.Sends kept i j := ⟨hi, hj, c, c2⟩
      rw [if_neg c2, hd i hi]; unfold Par.piece
      rw [if_pos z, PE.Snd.tab_getD _ _ (div_lt_ndeal hw hn), dpoly_reads st (hv i), hv i, hv j]
      simp only [ne_eq, not_true_eq_false, false_and, and_false, if_false]; grind
theorem parts_true (h : R.Ok) (sv : Id → Lab → Id → Id → Nat → Zp p) (hv : ∀ i, Reads i st (sv i)) (n : Nat) :
    lsum R.D (fun i => R.part placePt (sv i) i n) = dealt R st true n 0 := by
  unfold dealt Par.part
  exact lsum_congr fun i _ => by rw [dpoly_reads st (hv i)]
end

section
variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hb : R.kind ≠ .batch)
include h hb
theorem first_msg {i : Id} (hi : i ∈ R.D) : msg R A ω key sd 0 i = R.dealMsg (vw ω i) i := by
  haveI := PE.Plain.of_ne hb
  have s := PE.D_sub h.1 hi
  have z : Sends R 0 i := ⟨List.mem_append_left _ s, .inl (by rw [PE.stop_plain]; split <;> (try split) <;> omega)⟩
  unfold msg; rw [if_pos z, PE.send_plain]
  show (if R.kind = .reshare then R.sendR (vw ω i) (key i) i [] else R.sendKB (vw ω i) i []) = _
  split
  · simp [Par.sendR, s]
  · simp [Par.sendKB]
theorem first_pieces (m : Nat) (j : Id) {i : Id} (hi : i ∈ R.D) :
    (((play R A ω key sd (m + 1)).tr j).headD .nil).prv.plain i = (R.dealMsg (vw ω i) i).plain j ∧
    (((play R A ω key sd (m + 1)).tr j).headD .nil).prv.kept i = (R.dealMsg (vw ω i) i).kept j := by
  have e : ((play R A ω key sd (m + 1)).tr j).headD .nil = repAt R A ω key sd 0 j := by
    rw [← tr_get R A ω key sd (Nat.zero_lt_succ m) j]; cases (play R A ω key sd (m + 1)).tr j <;> rfl
  rw [e, ← first_msg A ω key sd h hb hi]; exact rep_pieces R A ω key sd 0 j i
/-- After the first reply, the shares are the points of the dealt polynomials. -/
theorem shP_true {m : Nat} (hm : 0 < m) (kept : Bool) {n : Nat} (hn : n < R.cntP kept) {j : Id} (hj : j ∈ R.recv kept) :
    R.shP (vw ω j) j ((play R A ω key sd m).tr j) (PE.valOf kept n) = dealt R (stP ω) kept n (ptP j) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e := fun i hi => first_pieces A ω key sd h hb m j (i := i) hi
  cases kept
  · exact share_true (stP ω) h.1 PE.Snd.hpP (fun i => (vw ω i).s.p) (reads_p ω) false hn hj fun i hi => congrArg Vec.p (e i hi).1
  · exact share_true (stP ω) h.1 PE.Snd.hpP (fun i => (vw ω i).s.p) (reads_p ω) true hn hj fun i hi => congrArg Vec.p (e i hi).2
theorem shQ_true {m : Nat} (hm : 0 < m) (kept : Bool) {n : Nat} (hn : n < R.cntQ kept) {j : Id} (hj : j ∈ R.recv kept) :
    R.shQ (vw ω j) j ((play R A ω key sd m).tr j) (PE.valOf kept n) = dealt R (stQ ω) kept n (ptQ j) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e := fun i hi => first_pieces A ω key sd h hb m j (i := i) hi
  cases kept
  · exact share_true (stQ ω) h.1 PE.Snd.hpQ (fun i => (vw ω i).s.q) (reads_q ω) false hn hj fun i hi => congrArg Vec.q (e i hi).1
  · exact share_true (stQ ω) h.1 PE.Snd.hpQ (fun i => (vw ω i).s.q) (reads_q ω) true hn hj fun i hi => congrArg Vec.q (e i hi).2
end
end
end E2E.Hon
