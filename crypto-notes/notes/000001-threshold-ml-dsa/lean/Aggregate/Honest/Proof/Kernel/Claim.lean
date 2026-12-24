import Aggregate.Circuit.Proof.Fidelity.TieTabSteps
import Aggregate.Honest.Proof.Kernel.Rows
import Aggregate.Honest.Proof.TableValue
import Aggregate.Kernel.Proof.Bytes
import Aggregate.Outer.Statement.MessageClaim
open Aggregate.Honest.Value Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

/-! # The tests on the accumulated claim are sound -/

open Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields

namespace Aggregate.Honest.Kernel
variable {A : Aux} {P MU M : ℕ} {L : Terms}

attribute [local irreducible] mulK

/-- The point that the number P holds. -/
noncomputable def point (P k : ℕ) : E4 := el (ptK P k)

theorem eq_is (o i : ℕ) : ∀ n, Is (eqK P o n i) (eqv n (drop o (point P)) i)
  | 0 => Is.one.cast (by simp [eqv])
  | n + 1 => by
    have p : Is (ptK P (o + n)) (point P (o + n)) := ⟨Nat.mod_lt _ (by norm_num), rfl⟩
    have : Is (@Bool.rec (fun _ => ℕ) (Nat.xor 1 (ptK P (o + n))) (ptK P (o + n)) (i.testBit n))
        (if i.testBit n then point P (o + n) else 1 + point P (o + n)) := by
      cases i.testBit n
      exacts [Is.one.xor p, p]
    exact ((eq_is o i n).mul this).cast (by rw [eqv, eqv, prod_range_succ]; rfl)

theorem wide_is (o i : ℕ) {n : ℕ} (hn : 7 ≤ n) : Is (wideK P o n i) (eqv n (drop o (point P)) i) := by
  refine ((eq_is o (i % 128) 7).mul (eq_is (o + 7) (i >>> 7) (n - 7))).cast ?_
  have := eqv_split 7 (n - 7) (drop o (point P)) (i / 128) (l := i % 128) (by omega)
  rw [Nat.add_sub_cancel' hn, show 2 ^ 7 * (i / 128) + i % 128 = i by omega] at this
  rw [this, Nat.shiftRight_eq_div_pow]
  exact congrArg (_ * eqv _ · _) (funext fun k => congrArg (point P) (add_assoc ..))

attribute [local irreducible] eqK wideK

theorem val_is (g : Gives A L) {i : ℕ} (hi : i < A.V) : Is (A.val i) (L.value val4 i) :=
  g.val i hi ▸ (Is.of _).cast (emb_valQ _)

theorem drop_zero (p : ℕ → E4) : drop 0 p = p := funext fun k => congrArg _ (Nat.zero_add k)
theorem key_is (rb q : ℕ) : Is (keyK P MU M rb q) (eqv 2 (drop (MU + M) (point P)) (q / 64) * eqv rb (drop MU (point P)) (q % 64)) :=
  (eq_is (P := P) (MU + M) (q / 64) 2).mul (eq_is (P := P) MU (q % 64) rb)
theorem type_is (ty : ℕ) : Is (typeK P MU M ty) (eqv 4 (drop (MU + M + 2) (point P)) ty) := eq_is (P := P) (MU + M + 2) ty 4
theorem bit_is (h : 7 ≤ M) (i b : ℕ) : Is (bitK P MU M i b) (eqv 4 (drop (MU + M + 2) (point P)) 14 *
    (eqv 2 (drop (MU + M) (point P)) (b / 16) * eqv M (drop MU (point P)) (b % 16 + 16 * crOf i + 32 * idxOf i))) :=
  (type_is 14).mul ((eq_is (P := P) (MU + M) (b / 16) 2).mul (wide_is (P := P) MU _ h))

attribute [local irreducible] keyK typeK bitK Aux.val Aux.rb Aux.ents

theorem template_is (g : Gives A L) (hs : L.stack = (MU, M, 4)) {tp : ℕ} (h : tp < A.T) :
    Is (templateK A P MU M tp) (tv L (point P) (A.rb tp, A.ents tp)) := by
  have hv := fun e he => ((g.tpl tp h).2 e he).2.2
  simp only [templateK, tv, hs]
  generalize A.ents tp = es at hv
  induction es with
  | nil => exact Is.zero
  | cons e es ih =>
    obtain ⟨p, v⟩ := e
    have one := ((val_is g (hv _ (.head _))).mul (key_is (P := P) (MU := MU) (M := M) (A.rb tp) (p / 64))).mul
      (eq_is (P := P) 0 (p % 64) 6)
    refine (one.xor (ih fun x hx => hv x (.tail _ hx))).cast ?_
    rw [List.map_cons, List.sum_cons, Nat.div_div_eq_div_mul, ← mul_assoc, drop_zero]

/-- The value that the step adds for a term. -/
noncomputable def added (A : Aux) (P MU M : ℕ) (t : Term) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun _ _ => mulK (mulK (mulK (typeK P MU M t.ty) (A.val t.coef)) (templateK A P MU M t.tpl))
    (pairsK P MU M (A.rb t.tpl) t.r0 t.sr t.c0 t.sc t.len)) (typeK P MU M t.ty)

theorem step_sound : Sound (termStep A P MU M) encM fun a t b => b.1 = Nat.xor a.1 (added A P MU M t) := by
  intro a z l st l' h
  rcases l with _ | ⟨ty, _ | ⟨tp, _ | ⟨r0, _ | ⟨sr, _ | ⟨c0, _ | ⟨sc, _ | ⟨len, _ | ⟨coef, l⟩⟩⟩⟩⟩⟩⟩⟩ <;> cases h
  exact ⟨⟨ty, tp, r0, sr, c0, sc, len, coef⟩, rfl, rfl⟩

theorem added_is (g : Gives A L) (hs : L.stack = (MU, M, 4)) (h6 : 13 ≤ MU) {t : Term} (ok : TermOk A t.ty t)
    (hr : A.rb t.tpl + 7 ≤ M) : Is (added A P MU M t) (eqv 4 (drop (MU + M + 2) (point P)) t.ty * L.value val4 t.coef *
      tv L (point P) (L.template t) * ((List.range t.len).map fun i =>
        eqv (M - (L.template t).1) (drop (MU + (L.template t).1) (point P)) (t.r0 + t.sr * i) *
          eqv (MU - 6) (drop 6 (point P)) (t.c0 + t.sc * i)).sum) := by
  have w := type_is (P := P) (MU := MU) (M := M) t.ty
  rw [g.template ok.2.1, sum_range_list, added]
  have all := ((w.mul (val_is g ok.2.2.2.1)).mul (template_is (P := P) g hs ok.2.1)).mul (Is.sum (k := t.len) fun i _ =>
    (wide_is (P := P) (MU + A.rb t.tpl) (t.r0 + t.sr * i) (show 7 ≤ M - A.rb t.tpl by omega)).mul
      (wide_is (P := P) 6 (t.c0 + t.sc * i) (show 7 ≤ MU - 6 by omega)))
  generalize typeK P MU M t.ty = n at w all ⊢
  cases n with
  | zero => exact Is.zero.cast (by rw [← w.2, el_zero]; simp)
  | succ n => exact all

/-- Runs over the chunks of all types of terms, one after another. -/
inductive Sums (f : Step) : List (List Chunk) → ℕ → ℕ → Prop
  | nil {a} : Sums f [] a a
  | cons {s r a b c} : Run f s (a, 0) (b, 0) → Sums f r b c → Sums f (s :: r) a c

theorem Sums.run {f ss a b} (h : Sums f ss a b) : Run f ss.flatten (a, 0) (b, 0) := by
  induction h with
  | nil => exact .one (by simp [runK])
  | cons h _ ih => exact h.append ih

theorem encM_inj : ∀ {a b : List Term}, a.flatMap encM = b.flatMap encM → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [encM] at h
  | ⟨_, _, _, _, _, _, _, _⟩ :: _, ⟨_, _, _, _, _, _, _, _⟩ :: _, h => by
    simp only [List.flatMap_cons, encM, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩ := h
    rw [encM_inj h]

/-- The sum over the chunks is the value of the list's terms at the point. -/
theorem listing_is (g : Gives A L) (hs : L.stack = (MU, M, 4)) (h6 : 13 ≤ MU) (ok : ∀ t ∈ L.terms, TermOk A t.ty t)
    (hd : ∀ k, (A.dims.getD k (0, 0, 0)).2.2 + 7 ≤ M) {ss v} (hr : Reads (bytesOf ss.flatten) (L.terms.flatMap encM))
    (h : Sums (termStep A P MU M) ss 0 v) : Is v (listing L (point P)) := by
  obtain ⟨ts, r, ch⟩ := h.run.sound step_sound
  obtain rfl : ts = L.terms := encM_inj (Option.some.inj (r.varints.symm.trans hr.varints))
  have : ∀ {a b xs x} {f : Term → E4}, Chain (fun a t b => b.1 = Nat.xor a.1 (added A P MU M t)) a xs b →
      (∀ t ∈ xs, Is (added A P MU M t) (f t)) → Is a.1 x → Is b.1 (x + (xs.map f).sum) := by
    intro a b xs x f c
    induction c generalizing x with
    | nil => exact fun _ h => h.cast (by simp)
    | cons p _ ih => exact fun h a => (ih (fun t ht => h t (.tail _ ht)) (p ▸ a.xor (h _ (.head _)))).cast (by simp [add_assoc])
  refine (this ch (fun t ht => added_is g hs h6 (ok t ht) ((ok t ht).2.2.1 ▸ hd _)) Is.zero).cast ?_
  simp only [listing, hs, zero_add]

theorem messages_is (h1 : 7 ≤ MU) (h2 : 7 ≤ M) {n ln : ℕ} (hn : n ≤ 2 ^ ln) (ws : List ℕ) {tab : ℕ → ℕ → ℕ → BitVec 64}
    (ht : ∀ j i b, i < 27 → b < 64 → (tab 0 j i).getLsbD b = (decide (j < n) && (nth ws i).testBit b)) :
    Is (messagesK P MU M n ws) (entrySum MU M (mtEntries ln 1 tab) fun k => point P k) := by
  let f (j i b : ℕ) : E4 := if (nth ws i).testBit b then eqv 4 (drop (MU + M + 2) (point P)) 14 *
    wt MU M (point P) (b / 16) (b % 16 + 16 * crOf i + 32 * idxOf i) (4 * j) else 0
  refine (Is.sum (g := fun j => ∑ i ∈ range 27, ∑ b ∈ range 64, f j i b) fun j _ => Is.sum fun i _ => ?_).cast ?_
  · have all : Is _ (∑ b ∈ range 64, f j i b) := Is.sum (f := fun b => @Bool.rec (fun _ => ℕ) 0
        (mulK (bitK P MU M i b) (wideK P 0 MU (4 * j))) ((nth ws i).testBit b)) fun b _ => by
      simp only [f]
      cases (nth ws i).testBit b
      · exact Is.zero
      · exact ((bit_is h2 i b).mul (wide_is (P := P) 0 (4 * j) h1)).cast (by rw [if_pos rfl, wt, drop_zero, mul_assoc])
    show Is (@Nat.rec (fun _ => ℕ) 0 (fun _ _ => sumK (fun b => @Bool.rec (fun _ => ℕ) 0
      (mulK (bitK P MU M i b) (wideK P 0 MU (4 * j))) ((nth ws i).testBit b)) 64) (nth ws i)) _
    simp only [f] at all ⊢
    generalize nth ws i = w at all ⊢
    cases w with
    | zero => exact Is.zero.cast (by simp)
    | succ w => exact all
  · have pl : ∀ a, eqOn univ (fun k : Fin (MU + M + 6) => point P k)
        (fun k => ClaimFold.bit (ClaimFold.place MU M a k)) = _ := eqOn_place MU M (point P)
    simp only [entrySum, mtEntries, Value.sum_flat, List.map_map, pl, List.range_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Tie.sum_filter, sum_range_list, Function.comp_def, mul_one, zero_add]
    rw [← sum_subset (range_subset_range.2 hn) fun j _ hj => sum_eq_zero fun i hi => sum_eq_zero fun b hb => by
      rw [ht j i b (mem_range.1 hi) (mem_range.1 hb), decide_eq_false (by simpa using hj)]; rfl]
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => sum_congr rfl fun b hb => ?_
    rw [ht j i b (mem_range.1 hi) (mem_range.1 hb), decide_eq_true (mem_range.1 hj), Bool.true_and]

end Aggregate.Honest.Kernel
