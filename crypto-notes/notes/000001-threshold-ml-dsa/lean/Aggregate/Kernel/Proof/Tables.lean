import Aggregate.Kernel.Proof.Product
import Aggregate.Kernel.Proof.Rows
import Aggregate.Kernel.Proof.TablesDefs
import Aggregate.Kernel.Proof.TablesFast

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Stack Aggregate.Iop.Inner

theorem sum_swap {α β : Type} (a : List α) (b : List β) (f : α → β → E4) :
    (a.map fun x => (b.map (f x)).sum).sum = (b.map fun y => (a.map fun x => f x y).sum).sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, List.sum_map_add]

theorem el_one : el 1 = 1 := (el_pack 1).trans emb_one

theorem single_at (es : List (Entry Q)) (j x y : ℕ) :
    ent emb es j x y = ((es.map single).map fun f => f.at j x y).sum := by
  rw [ent, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp, single, Full.at, List.range_one, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, el_one, one_mul, el_pack]
  exact if_congr (by omega) rfl rfl

theorem halves_at (L : Terms) (t : Term) (h : fitsIn L t = true) (j x y : ℕ) :
    ent emb ((List.range t.len).flatMap fun i => (L.block valQ t).map (L.moved t i)) j x y =
      ((halves L t).map fun f => f.at j x y).sum := by
  simp only [fitsIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h5, _⟩, hb⟩ := h
  have hc : ∀ e ∈ L.block valQ t, e.col < 64 := fun e he => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 he
    exact Nat.mod_lt _ (by norm_num)
  have hp : 2 ^ (L.template t).1 = 32 * 2 ^ ((L.template t).1 - 5) := by
    rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← pow_add]; congr 1; omega
  simp only [ent, sum_flat, halves, List.map_map, Function.comp_def, Full.at, sum_filter, Terms.moved,
    el_one, one_mul, el_pack, decide_eq_true_eq]
  generalize 2 ^ ((L.template t).1 - 5) = m at hp ⊢
  rw [sum_swap (List.range m)]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  rw [sum_swap (List.range m)]
  refine congrArg _ (List.map_congr_left fun e he => ?_)
  have h1 := (hb e he).2
  have h2 := hc e he
  rw [hp] at h1
  rw [sum_range_one m (e.row / 32) _ fun _ _ hne => if_neg (Ne.symm hne), if_pos (by omega), if_pos rfl]
  have a : 2 ^ (L.template t).1 * (t.r0 + t.sr * i) = 32 * (m * t.r0 + m * t.sr * i) := by rw [hp]; ring
  refine if_congr ?_ rfl rfl
  rw [a]
  generalize m * t.r0 = u
  generalize m * t.sr * i = v
  omega

theorem blocks_sum (l : List ℕ) (y : ℕ) :
    sumB (blocksK l) y = tot emb (l.map fun c => (c, (1 : Q))) y := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have o : pack 1 = 1 := by decide +kernel
    have e : blocksK (c :: l) = putB (c / 64) (pack 1 <<< (256 * (c % 64))) (blocksK l) := by
      rw [o, ← putK_eq, ← Nat.and_two_pow_sub_one_eq_mod c 6, ← Nat.shiftRight_eq_div_pow c 6]; rfl
    rw [e, sumB_put, one_shift, ih]; simp [tot]

variable {D : Dat} {P : Plan}

theorem rowW_sum {R g sh : ℕ} {l : List ℕ} (h : rowW D R g sh l = true) (y : ℕ) :
    ((hitsIn D R g).map (gives D nmul sh y)).sum = tot emb (l.map fun c => (c, (1 : Q))) y := by
  have s : ∀ r, sweepK D nmul sh (partK D R g) r = true →
      ((hitsIn D R g).map (gives D nmul sh y)).sum = sumB r y := fun r hr => by
    rw [sweepK_eq, partK_eq] at hr
    have := sweep_sum D nmul hr y
    rwa [CharTwo.add_eq_zero] at this
  cases l with
  | cons c l => rw [← blocks_sum]; exact s _ h
  | nil =>
    have h' : cond (Nat.beq (f16 (unionK D R g) sh) 0) true (sweepK D nmul sh (partK D R g) []) = true := h
    rw [unionK_eq] at h'
    cases z : Nat.beq (f16 (unionAt D R g) sh) 0 with
    | true => exact union_zero D nmul (Nat.eq_of_beq_eq_true z) y
    | false => rw [z] at h'; exact s _ h'

theorem below_lt {t : ℕ → Bool} : ∀ {n}, below t n = true → ∀ i < n, t i = true
  | 0, _, _, h => nomatch h
  | n + 1, h, i, hi => by
    have h' : cond (t n) (below t n) false = true := h
    cases e : t n with
    | false => rw [e] at h'; exact nomatch h'
    | true =>
      rw [e] at h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with a | a
      · exact below_lt h' i a
      · exact a ▸ e

def Upto (D : Dat) (P : Plan) (n : ℕ) : Prop := ∀ R < n, blockW D P R = true

theorem Upto.zero : Upto D P 0 := fun _ h => nomatch h

theorem Upto.more {a n m : ℕ} (h : Upto D P a) (s : spanW D P a n = true) (e : m = a + n) : Upto D P m :=
  fun R hR => if c : R < a then h R c else by
    have := below_lt s (R - a) (by omega)
    rwa [lit_at, Nat.add_eq, show a + (R - a) = R by omega] at this

def Plan.Gives (P : Plan) (f : ℕ → List ℕ) : Prop :=
  ∀ R < 8192, ∀ j < 4, ∀ h < 2, ∀ r < 16,
    f (4 * (32 * R + 16 * h + r) + j) = cond (P.dead R j h) [] (P.cols R j h r)

def codeOkD (D : Dat) : Bool := D.terms.ranged 13 0 && D.deep = 10 && valAt D 0 = 1

theorem rows_of {es : List (Entry Q)} {fs : List Full} {f : ℕ → List ℕ} (hd : codeOkD D = true)
    (hP : P.Gives f) (hu : Upto D P 8192) (hs : sorted fs = sorted D.full)
    (he : ∀ j x y, ent emb es j x y = (fs.map fun f => f.at j x y).sum)
    (hb : ∀ e ∈ es, e.sel < 4 ∧ e.row < 2 ^ 18) : rowsAre es (cache f) = true := by
  simp only [codeOkD, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hk, h10⟩, h0⟩ := hd
  simp only [rowsAre, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  refine ⟨hb, fun p hp => same_of_tot _ fun y => ?_⟩
  obtain ⟨R, j, h, r, hR, hj, hh, hr, rfl⟩ : ∃ R j h r, R < 8192 ∧ j < 4 ∧ h < 2 ∧ r < 16 ∧
      p = 4 * (32 * R + 16 * h + r) + j :=
    ⟨p / 128, p % 4, p / 64 % 2, p / 4 % 16, by omega, by omega, by omega, by omega, by omega⟩
  have c : (cache f).getD (4 * (32 * R + 16 * h + r) + j) [] = f (4 * (32 * R + 16 * h + r) + j) := by
    simp only [cache, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hp,
      Option.map_some, Option.getD_some]
  have pm : fs.Perm D.full := (sorted_perm _).symm.trans (hs ▸ sorted_perm _)
  have z : tot emb ((Array.replicate (4 * 2 ^ 18) ([] : List (ℕ × Q))).getD
      (4 * (32 * R + 16 * h + r) + j) []) y = 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, if_pos hp]; rfl
  rw [c, tot_foldl emb _ _ hj (by rw [Array.size_replicate]; exact hp), z, zero_add, he, (pm.map _).sum_eq,
    Dat.full, List.map_map, add_assoc (32 * R)]
  have hk' : D.terms.ranged (D.deep + 3) 0 = true := by rw [h10]; exact hk
  refine (congrArg _ (List.map_congr_left fun t _ =>
    full_reach nmul_pack h0 t hj (show 16 * h + r < 32 by omega) R y)).trans ?_
  rw [← hits_sum hk' (by rw [h10]; exact hR), show 16 * (64 * j + (16 * h + r)) = 256 * (4 * j + h) + 16 * r by omega,
    ← subGo_sum D nmul _ (show 16 * r ≤ 240 by omega), ← add_assoc (32 * R)]
  have g : cond (P.dead R j h) (Nat.beq (unionK D R (4 * j + h)) 0)
      (below (fun r => lit (Nat.mul 16 r) fun sh => rowW D R (4 * j + h) sh (P.cols R j h r)) 16) = true :=
    below_lt (below_lt (hu R hR) j hj) h hh
  rw [hP R hR j hj h hh r hr]
  cases e : P.dead R j h with
  | true =>
    rw [e, cond_true, unionK_eq] at g
    exact union_zero D nmul (l := hitsIn D R (4 * j + h))
      (by rw [show unionGo (hitsIn D R (4 * j + h)) = 0 from Nat.eq_of_beq_eq_true g]; simp [f16]) y
  | false =>
    rw [e, cond_false] at g
    exact rowW_sum (below_lt g r hr) y

theorem code_of {L : Terms} {T : Tables.Tabs} {ty : ℕ} (t1 : 8 ≤ ty) (t2 : ty ≤ 13) (hd : codeOkD D = true)
    (hP : P.Gives (want T ty)) (hu : Upto D P 8192) (ha : codeAgrees D L ty = true) :
    codeOk L (wants T) ty = true := by
  have w : (wants T).getD (ty - 8) #[] = cache (want T ty) := by
    have : ∀ (g : ℕ → Want) d, ([8, 9, 10, 11, 12, 13].map g).getD (ty - 8) d = g ty := fun g d => by
      interval_cases ty <;> rfl
    exact this _ _
  rw [codeOk, w]
  unfold codeAgrees at ha
  split_ifs at ha ⊢ with h
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
    refine rows_of hd hP hu ha.2 (single_at _) fun e he => ⟨?_, ha.1 e he⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 he
    exact Nat.zero_lt_succ 3
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
    refine rows_of hd hP hu ha.2 (fun j x y => ?_) fun e he => ?_
    · rw [sum_flat, ent, Terms.entries, sum_flat]
      exact congrArg _ (List.map_congr_left fun t ht => halves_at L t (ha.1 t ht) j x y)
    · obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
      obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
      have f := ha.1 t ht
      simp only [fitsIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at f
      refine ⟨(f.2 b hb).1, ?_⟩
      have a : t.sr * i ≤ t.sr * (t.len - 1) :=
        Nat.mul_le_mul_left _ (by have := List.mem_range.1 hi; omega)
      have c := Nat.mul_le_mul_left (2 ^ (L.template t).1) (Nat.add_le_add_left a t.r0)
      have d := (f.2 b hb).2
      have := f.1.2
      rw [Nat.mul_add_one] at this
      show 2 ^ (L.template t).1 * (t.r0 + t.sr * i) + b.row < 2 ^ 18
      omega

end Aggregate.Iop.Fidelity.Kernel
