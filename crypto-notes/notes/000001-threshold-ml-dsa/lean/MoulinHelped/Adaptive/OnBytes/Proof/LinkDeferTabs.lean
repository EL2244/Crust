-- Counterpart under static corruption: `MoulinHelped.Proof.LinkDeferTabs`.
import Common.Hops.Proof.BoxFill
import MoulinMajority.Proof.LinkDeferSplit
import MoulinHelped.Adaptive.OnBytes.Proof.ByteApart
import MoulinHelped.Proof.ByteSwap
import MoulinHelped.Adaptive.OnBytes.Proof.ByteFacts
import MoulinHelped.Proof.LinkDeferBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
open Common.Hop MoulinHelped.Linking.Defer MoulinMajority.Linking.Defer MoulinMajority.Linking.Guess
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking.Guess
open Moulin.Engine (nth)
open scoped ENNReal
variable {α β : Type}
export MoulinHelped.Linking.Defer (joint mark avg_event)
export MoulinMajority.Linking.Defer (Both two old chance_two read_two)

def dp (c : ℕ) (b : Bytes) (j : ℕ) : Place := (2, c, label "dither", b ++ encode [le 2 j])
def Point (x : Place) (h : Bool) : Prop := (x.1 = 1 ∧ x.2.2.1 = label "pad" ∧ ∃ y, x.2.2.2 = encode (y ++ [le 8 (modulus h)])) ∨
  x.1 = 2 ∧ ∃ (sp : StreamId) (y : String × List Bytes), sp.input = some y ∧ sp.2.1 = h ∧ x.2.2 = (label y.1, encode y.2)
def wp (c j : ℕ) : Place := (2, c, label "draw", encode [text "wide"] ++ encode [le 2 j])
def Samp (x : Place) : Prop := x.1 = 2 ∧ (x.2.2.1 = label "dither" ∨ x.2.2.1 = label "draw")
def Late (S : Place → Prop) (x : Place) : Prop := ¬ S x ∧ ((x.1 = 1 ∧ x.2.2.1 = label "pad") ∨
  x.1 = 2 ∧ x.2.2.1 ≠ label "key" ∧ x.2.2.1 ≠ label "seed")
def Top (x : Place) : Prop := x.1 = 0 ∨ x.1 = 3 ∨ x.1 = 1 ∧ x.2.2.1 = label "run"
theorem encode_append (y z : List Bytes) : encode (y ++ z) = encode y ++ encode z := List.flatMap_append
theorem encode_le (n x : ℕ) : encode [le n x] = (.ofNat 256 ((8 * n).log2 / 8 + 1) :: (le ((8 * n).log2 / 8 + 1) (8 * n)).reverse) ++ le n x := by
  simp [encode_form, Byte.le_length]
theorem tail_inj {n x x' : ℕ} {b b' : Bytes} (e : b ++ encode [le n x] = b' ++ encode [le n x']) : b = b' ∧ le n x = le n x' := by
  have := List.append_inj' e (by simp [encode_le, Byte.le_length])
  rw [encode_le, encode_le] at this; exact ⟨this.1, List.append_cancel_left this.2⟩
theorem dp_inj {c c' b b' j j'} (l : j < 8) (l' : j' < 8) (e : dp c b j = dp c' b' j') : c = c' ∧ b = b' ∧ j = j' := by
  simp only [dp, Prod.mk.injEq, true_and] at e
  exact ⟨e.1, (tail_inj e.2).1, Byte.le_inj (by omega) (by omega) (tail_inj e.2).2⟩
theorem wp_inj {c c' j j'} (l : j < 4) (l' : j' < 4) (e : wp c j = wp c' j') : c = c' ∧ j = j' := by
  simp only [wp, Prod.mk.injEq, true_and] at e
  exact ⟨e.1, Byte.le_inj (by omega) (by omega) (tail_inj e.2).2⟩
theorem dp_wp {c b j c' j'} : dp c b j ≠ wp c' j' := fun e => by
  have : label "dither" = label "draw" := congrArg (·.2.2.1) e
  revert this; decide +kernel
theorem dp_samp {c b j} : Samp (dp c b j) := ⟨rfl, .inl rfl⟩
theorem wp_samp {c j} : Samp (wp c j) := ⟨rfl, .inr rfl⟩
theorem wp_eq (c j : ℕ) : ((2, c, label "draw", encode [text "wide", le 2 j]) : Place) = wp c j := by
  rw [wp, ← encode_append]; rfl
theorem Top.late {x S} (a : Top x) : ¬ Late S x := fun ⟨_, l⟩ => by
  rcases a with a | a | ⟨a, b⟩ <;> rcases l with ⟨c, d⟩ | ⟨c, -⟩
  all_goals first | exact absurd (a.symm.trans c) (by decide) | skip
  have : label "run" = label "pad" := b.symm.trans d
  revert this; decide +kernel
theorem Samp.top {x} (a : Samp x) : ¬ Top x := fun t => by
  rcases t with b | b | ⟨b, -⟩ <;> exact absurd (b.symm.trans a.1) (by decide)
theorem input_label {sp : StreamId} {y} (e : sp.input = some y) :
    (label y.1 ≠ label "dither" ∧ label y.1 ≠ label "draw") ∧ label y.1 ≠ label "key" ∧ label y.1 ≠ label "seed" := by
  obtain ⟨u, h, i, j⟩ := sp
  cases u <;> cases h <;> cases e <;> dsimp only <;> decide +kernel
theorem Point.one {x h h'} (a : Point x h) (b : Point x h') : h = h' := by
  rcases a with ⟨a1, -, y, a⟩ | ⟨a1, sp, y, a, rfl, a'⟩ <;> rcases b with ⟨b1, -, y', b⟩ | ⟨b1, sp', y', b, rfl, b'⟩
  · rw [a, encode_append, encode_append] at b
    have := (tail_inj b).2
    cases h <;> cases h'
    exacts [rfl, (Byte.le8_ne this.symm).elim, (Byte.le8_ne this).elim, rfl]
  · exact absurd (a1.symm.trans b1) (by decide)
  · exact absurd (a1.symm.trans b1) (by decide)
  · rw [a', Prod.mk.injEq] at b'; rw [Byte.inputs_apart _ _ _ _ a b b'.1 b'.2]
theorem Point.ne {x h} (a : Point x h) : ¬ Samp x := fun e => by
  rcases a with ⟨a1, -⟩ | ⟨-, sp, y, a, -, a'⟩
  · exact absurd (a1.symm.trans e.1) (by decide)
  · exact e.2.elim (fun b => (input_label a).1.1 (by rw [← b, a'])) fun b => (input_label a).1.2 (by rw [← b, a'])
theorem Point.top {x h} (a : Point x h) : ¬ Top x := fun t => by
  rcases a with ⟨a1, a2, -⟩ | ⟨a1, -⟩ <;> rcases t with b | b | ⟨b, c⟩
  all_goals first | exact absurd (b.symm.trans a1) (by decide) | skip
  have : label "run" = label "pad" := c.symm.trans a2
  revert this; decide +kernel

def modAt (x : Place) : Option Bool := if h : ∃ h, Point x h then some h.choose else none
theorem Point.modAt {x h} (p : Point x h) : Defer.modAt x = some h := by
  have e : ∃ h, Point x h := ⟨h, p⟩
  rw [Defer.modAt, dif_pos e, e.choose_spec.one p]
def spare : Cell → PMF Drawn | .own x => (modAt x).elim (.pure 0) HiddenStore.flat | _ => .pure 0
def mix : (c : Cell) → c.Ans → Drawn → c.Ans | .own x, a, b => (modAt x).elim a (Byte.swap · a b) | _, a, _ => a
def spareL : Cell ⊕ Names → PMF Drawn | .inl c => spare c | .inr _ => .pure 0
def mixL : (z : Cell ⊕ Names) → Two Cell.Ans Names.Ans z → Drawn → Two Cell.Ans Names.Ans z | .inl c, a, b => mix c a b | .inr _, a, _ => a
theorem keep_law (p : PMF α) : p.bind (fun a => (PMF.pure (0 : Drawn)).map fun _ => a) = p := by
  simp only [PMF.pure_map]; exact PMF.bind_pure p
theorem mix_law (c : Cell) : (Cell.law c).bind (fun a => (spare c).map (mix c a)) = Cell.law c := by
  rcases c with f | x | _ | _
  · exact keep_law _
  · show (unif Stream).bind (fun a => ((modAt x).elim (.pure 0) HiddenStore.flat).map fun b => (modAt x).elim a (Byte.swap · a b)) = unif Stream
    cases modAt x
    exacts [keep_law _, Byte.swap_law _]
  · exact keep_law _
  · exact keep_law _
theorem mixL_law : ∀ z, (laws Cell.law Names.law z).bind (fun a => (spareL z).map (mixL z a)) = laws Cell.law Names.law z
  | .inl c => mix_law c | .inr _ => keep_law _
theorem Point.mix {x h} (p : Point x h) (a b) : Defer.mix (.own x) a b = Byte.swap h a b := by
  show (Defer.modAt x).elim _ _ = _; rw [p.modAt]; rfl
theorem Point.spare {x h} (p : Point x h) : Defer.spare (.own x) = HiddenStore.flat h := by show (Defer.modAt x).elim _ _ = _; rw [p.modAt]; rfl
theorem mix_off {x} (n : ¬ ∃ h, Point x h) (a b) : mix (.own x) a b = a := by
  show (modAt x).elim _ _ = _; rw [modAt, dif_neg n]; rfl
abbrev LZ := (Cell ⊕ Names) ⊕ (Cell ⊕ Names)
abbrev LP := Prog LZ (MoulinMajority.Linking.Defer.Both (Two Cell.Ans Names.Ans) Drawn)
abbrev RP := Prog (Cell ⊕ Cell) (MoulinMajority.Linking.Defer.Both Cell.Ans Drawn)
abbrev LT := Tab (MoulinMajority.Linking.Defer.Both (Two Cell.Ans Names.Ans) Drawn)
abbrev RT := Tab (MoulinMajority.Linking.Defer.Both Cell.Ans Drawn)
abbrev lv := laws (laws Cell.law Names.law) spareL
abbrev rv := laws Cell.law spare
abbrev la (x : Place) : LZ := .inl (.inl (.own x))
abbrev lb (x : Place) : LZ := .inr (.inl (.own x))

def puts : (n : ℕ) → (Fin n → Place) → (Fin n → Stream) → LT → LT
  | 0, _, _, T => T
  | n + 1, x, w, T => puts n (fun i => x i.succ) (fun i => w i.succ) (put T (la (x 0)) (w 0))
theorem puts_off {n : ℕ} {x : Fin n → Place} (w : Fin n → Stream) (T : LT) {z : LZ} (h : ∀ j, z ≠ la (x j)) : puts n x w T z = T z := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => rw [puts, ih _ _ fun j => h j.succ, put_ne _ _ (h 0)]
theorem puts_at {n : ℕ} {x : Fin n → Place} (inj : Injective x) (w : Fin n → Stream) (T : LT) (j : Fin n) :
    puts n x w T (la (x j)) = some (w j) := by
  induction n generalizing T with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [puts, puts_off _ _ fun j e => (Fin.succ_ne_zero j (inj (by simpa using e.symm))).elim, put_self]
    | succ j => exact ih (x := fun i => x i.succ) (fun a b e => Fin.succ_injective _ (inj e)) _ _ j
theorem fills (p : LP Bool) {n : ℕ} {x : Fin n → Place} (inj : Injective x) {T : LT} (h : ∀ j, T (la (x j)) = none) :
    lazy lv p T true = avg (unif (Fin n → Stream)) fun w => lazy lv p (puts n x w T) true := by
  induction n generalizing T with
  | zero => exact (avg_const _ _).symm
  | succ n ih =>
    have e := congrArg (· true) (Rule.unif_cons n fun (u : Stream) w => lazy lv p (puts n (fun i => x i.succ) w (put T (la (x 0)) u)))
    simp only [bind_true] at e
    refine Eq.trans ?_ e.symm
    rw [← fill_true p (h 0)]
    refine congrArg _ (funext fun u => ih (fun a b e => Fin.succ_injective _ (inj e)) fun j => ?_)
    rw [put_ne _ _ fun e => Fin.succ_ne_zero j (inj (by simpa using e)), h]
theorem reads {n : ℕ} (x : Fin n → Place) (off : ∀ j, ¬ ∃ h, Point (x j) h) (w : Fin n → Stream) {T : LT} (h : ∀ j, T (la (x j)) = some (w j))
    (W : (Fin n → Stream) → LP Bool) : lazy lv ((each n fun j => own (x j)).via (two mixL) >>= W) T true = lazy lv (W w) T true := by
  induction n with
  | zero => exact congrArg (fun v => lazy lv (W v) T true) (Subsingleton.elim _ _)
  | succ n ih =>
    let f (u : Stream) : LP Bool := (each n fun i => own (x i.succ)).via (two mixL) >>= fun v => W (Fin.cons u v)
    have e : (each (n + 1) fun j => own (x j)).via (two mixL) >>= W = two mixL (.inl (.own (x 0))) >>= f := by
      show (Prog.ask _ fun a => Prog.ask _ fun b => _) = Prog.ask _ fun a => Prog.ask _ fun b => _
      refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
      exact (congrArg (· >>= W) (Hop.via_bind _ (each n fun i => own (x i.succ)) _)).trans (then_assoc ..)
    rw [e, read_two (h 0) f (f (w 0)) fun b _ => congrArg f (mix_off (off 0) _ b)]
    refine (ih (fun i => x i.succ) (fun j => off j.succ) (fun i => w i.succ) (fun j => h j.succ) _).trans ?_
    exact congrArg (fun v => lazy lv (W v) T true) (Fin.cons_self_tail w)
theorem lookup_one (x y : Place) (e : Stated × ℕ) : [(x, e)].lookup y = if y = x then some e else none := by
  by_cases c : y = x
  · simp [c]
  · simp [List.lookup_cons, c, beq_false_of_ne c]
theorem lookup_points (c : ℕ) (y : List Bytes) (r : Row) (d : Pair) (x : Place) : ((Disclosure.dither y r d).points c).lookup x =
    if h : ∃ j < 8, x = dp c (encode y) j then some (.dither (c, encode y) r d, h.choose) else none := by
  have e : (Disclosure.dither y r d).points c = (List.range 8).map fun j => (dp c (encode y) j, Stated.dither (c, encode y) r d, j) := by
    simp only [Disclosure.points, encode_append]; rfl
  rw [e]; split_ifs with h
  · obtain ⟨l, a⟩ := h.choose_spec; generalize h.choose = j at l a; subst a
    refine List.lookup_eq_some_iff.2 ⟨(List.range j).map fun j => (dp c (encode y) j, Stated.dither (c, encode y) r d, j),
      (List.range' (j + 1) (7 - j)).map fun j => (dp c (encode y) j, Stated.dither (c, encode y) r d, j), ?_, fun p m => ?_⟩
    · interval_cases j <;> rfl
    · obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m; rw [List.mem_range] at mi
      simpa using fun e => by have := (dp_inj l (by omega) e).2.2; omega
  · refine List.lookup_eq_none_iff.2 fun p m => ?_
    obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m
    simpa using fun e => h ⟨i, List.mem_range.1 mi, e⟩
theorem lookup_wide (c : ℕ) (v : Vals) (x : Place) : ((Disclosure.wide v).points c).lookup x =
    if h : ∃ j < 4, x = wp c j then some (.wide c v, h.choose) else none := by
  have e : (Disclosure.wide v).points c = (List.range 4).map fun j => (wp c j, Stated.wide c v, j) := by
    simp only [Disclosure.points, wp_eq]
  rw [e]; split_ifs with h
  · obtain ⟨l, a⟩ := h.choose_spec; generalize h.choose = j at l a; subst a
    refine List.lookup_eq_some_iff.2 ⟨(List.range j).map fun j => (wp c j, Stated.wide c v, j),
      (List.range' (j + 1) (3 - j)).map fun j => (wp c j, Stated.wide c v, j), ?_, fun p m => ?_⟩
    · interval_cases j <;> rfl
    · obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m; rw [List.mem_range] at mi
      simpa using fun e => by have := (wp_inj l (by omega) e).2; omega
  · refine List.lookup_eq_none_iff.2 fun p m => ?_
    obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m
    simpa using fun e => h ⟨i, List.mem_range.1 mi, e⟩
theorem lookup_filter (p : Place → Prop) (F : List (Place × Stated × ℕ)) (x : Place) :
    (F.filter fun y => decide (p y.1)).lookup x = if p x then F.lookup x else none := by
  induction F with
  | nil => simp
  | cons y F ih =>
    obtain ⟨a, e⟩ := y
    by_cases c : x = a
    · subst c
      by_cases q : p x
      · simp [List.filter_cons, q]
      · simp only [List.filter_cons, q, decide_false, Bool.false_eq_true, if_false, ih]
    · have n : (x == a) = false := by simpa using c
      by_cases q : p a <;> simp only [List.filter_cons, q, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, List.lookup_cons, n, ih]
end MoulinHelped.Adaptive.OnBytes.Linking.Defer
