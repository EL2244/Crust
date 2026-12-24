import Refine.Yedoma.Proof.Lines.Upper
import ExactSeeds.Proof.LinesRound
/-! # The rounding -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
open Common (Fq q)
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n : ℕ} {t : List W}

theorem ite_bind_does (c : Prop) [Decidable c] (x y : Does σ α) (k : α → Does σ β) : (if c then x >>= k else y >>= k) = (if c then x else y) >>= k := by
  split <;> rfl
/-- The second operand and the carry of step 2. -/
def lowerOther (plus : Bool) (T i : ℕ) : Bit := if plus then 0 else 1 + bit T (23 + i)
def lowerStart (plus : Bool) (T : ℕ) (t0 : Bit) : Bit := 1 + if plus then bit T 23 else t0
theorem mid_lower {k : Code} {T : ℕ} (hT : T ≤ k.top 23) : let p := decide (k = .leaders 1)
    (mid k T).l = add (bit T) (lowerOther p T) (lowerStart p T (mid k T).t0) ∧
      (mid k T).β = carry (bit T) (lowerOther p T) (lowerStart p T (mid k T).t0) 13 + if p then lowerStart p T (mid k T).t0 else 1 := by
  unfold mid
  by_cases c : k = .leaders 1
  · simp only [c, if_true, decide_true, firstStepsOne, lowerStart, show lowerOther true T = 0 from rfl]
    exact ⟨trivial, add_comm _ _⟩
  · have e : (fun i => if i < max 2 ((k.top 23).size - 23) then 1 + bit T (23 + i) else 1) = lowerOther false T := funext fun i => by
      unfold lowerOther
      split
      · rfl
      · rw [bit_of_lt' (lt_of_le_of_lt hT (Nat.lt_size_self _)) (by omega)]; rfl
    simp only [c, if_false, decide_false, firstSteps, lowerStart, e, Bool.false_eq_true]
    exact ⟨trivial, add_comm _ _⟩

namespace Units
variable (C : Units G V n)
include C
theorem lower' {x f plus t0 g} (h : V.IsWord u n x f) (low : 2 ^ 23 ≤ x.top) (ht : V.Val u n t0 g) :
    V.Gives 2040 u (G.lower x plus t0) fun r u' => r.1.length = 14 ∧ V.Fits u' n r.1 ∧
      (V.Each u' n fun l => ∀ i < 13, V.digitsAt r.1 l i = add (bit (f l)) (lowerOther plus (f l)) (lowerStart plus (f l) (g l)) i) ∧
      V.Val u' n r.2 fun l => carry (bit (f l)) (lowerOther plus (f l)) (lowerStart plus (f l) (g l)) 13 + if plus then lowerStart plus (f l) (g l) else 1 := by
  have hl : 23 < x.digits.length := h.2.1 ▸ size_ge low
  unfold Gates.lower
  refine C.bind (C.mapM (k := 2) (fun i c u => V.Fits u n c ∧ c.length = 2 ∧
    V.Each u n fun l => V.weight c l = (bit (f l) i).val + (lowerOther plus (f l) i).val)
    (fun _ _ _ _ _ l h => ⟨l.fits h.1, h.2.1, l.each h.2.2⟩) fun i hi u' l => ?_) (by simp) fun all u₁ l₁ ha => ?_
  · simp only [List.getElem_range]
    rw [ite_bind_does]
    refine C.bind (k₁ := 2) (p := fun o u => V.Val u n o fun l => lowerOther plus (f l) i) ?_ le_rfl fun o u'' l' ho => ?_
    · cases plus
      · exact C.complement' (l.num h.1) 23 i
      · exact C.pure Reading.val_zero
    · have d := (l'.num (l.num h.1)).get i
      exact C.pure ⟨Reading.fits_cons.2 ⟨d.1, ho.1⟩, rfl, (d.2.and ho.2).mono fun _ _ e => by
        simp only [Reading.weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e.1, e.2, add_zero]⟩
  simp only [List.length_range] at ha l₁ ⊢
  rw [ite_bind_does]
  refine C.bind (k₁ := 0) (p := fun o u => V.Val u n o fun l => if plus then bit (f l) 23 else g l) ?_ (by omega) fun o u₂ l₂ ho => ?_
  · cases plus
    · exact C.pure (l₁.val ht)
    · refine (C.entry (by simp; omega)).imp ?_
      rintro _ _ - ⟨rfl, rfl⟩
      have := (l₁.num h.1).drop 23 0
      rwa [List.getD_eq_getElem _ _ (by simp; omega)] at this
  refine C.bind (C.no' ho) (by omega) fun c u₃ l₃ hc => ?_
  have col (j) (hj : j < 13) : (all.modify 0 (· ++ [c])).getD j [] = all[j]'(ha.1 ▸ hj) ++ if j = 0 then [c] else [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem (ha.1 ▸ hj)]
    by_cases e : j = 0
    · simp [e]
    · simp [e, Ne.symm e]
  refine C.bind (C.joined' (c := 3) (fun y m => ?_) (by omega)) (by omega) fun r u₄ l₄ hr => ?_
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    have hj' : j < 13 := by simpa [ha.1] using hj
    have := ha.2 j (ha.1 ▸ hj')
    rw [← List.getD_eq_getElem _ [] hj, col j hj']
    refine ⟨Reading.fits_append.2 ⟨l₃.fits (l₂.fits this.1), ?_⟩, ?_⟩
    · split; exacts [hc.1, Reading.fits_nil]
    · split <;> simp [this.2.1]
  have sum : V.Each u₄ n fun l => V.digitsAt r.1 l =
      bit ((num 13 (bit (f l)) + num 13 (lowerOther plus (f l)) + (lowerStart plus (f l) (g l)).val) % 2 ^ (13 + 1)) := fun a l hl => by
    dsimp only
    rw [hr.2.2 a l hl]
    dsimp only
    rw [total_eq (g := fun j => (if j < 13 then (bit (f l) j).val + (lowerOther plus (f l) j).val else 0) +
      if j = 0 then (lowerStart plus (f l) (g l)).val else 0) fun j hj => ?_]
    · refine congrArg (fun x => bit (x % 2 ^ 14)) ?_
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
      rw [Finset.sum_range_succ, if_neg (lt_irrefl 13), if_pos (by omega), Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj),
        Finset.sum_add_distrib, pow_zero, mul_one]; rfl
    · by_cases e : j < 13
      · rw [col j e, if_pos e, ← (ha.2 j (ha.1 ▸ e)).2.2 (l₂.agrees (l₃.agrees (l₄.agrees a))) l hl]
        have := hc.2 (l₄.agrees a) l hl
        split <;> simp [Reading.weight, this, lowerStart]
      · rw [List.getD_eq_default _ _ (by simp [ha.1]; omega), if_neg e, if_neg (by omega)]; rfl
  have top := (Reading.Num.get ⟨hr.2.1, sum⟩ 13).congr fun _ l _ => (ripple_bits 13 _ _ _).2
  rw [getElem!_pos r.1 13 (by rw [hr.1]; omega)] at top
  have last : V.Val u₄ n (if plus then c else .One) fun l => if plus then lowerStart plus (f l) (g l) else 1 := by
    cases plus; exacts [Reading.val_one, l₄.val hc]
  exact C.entries (by rw [hr.1]; omega) (C.bind (C.two top last) (by omega) fun b u₅ l₅ hb => C.pure ⟨hr.1, l₅.fits hr.2.1,
    (l₅.each sum).mono fun l _ e i hi => by rw [e, (ripple_bits 13 _ _ _).1 i hi], hb⟩)

theorem borrowFold (m : ℕ → Mid) (z : ℕ → Bit) (ls : List W) : ∀ (i : ℕ) (u : V.World) (p q : W) (w1 : List W), V.Tops u n →
    (∀ j (h : j < ls.length), V.Is u ls[j] n fun l => (m l).l (i + j)) → V.Has u p n → V.Has u q n →
    (V.Each u n fun l => V.val p l * V.val q l = (m l).borrow (z l) i) →
    V.Gives (131 * ls.length) u (ls.foldlM (init := ((p, q), w1)) fun (factors, w1) l => do
      let digit ← G.keepTop [factors] (some l)
      let borrow ← G.xor digit l
      Pure.pure ((borrow, ← G.not l), w1 ++ [digit])) (fun r u' => V.Has u' r.1.1 n ∧ V.Has u' r.1.2 n ∧
        (V.Each u' n fun l => V.val r.1.1 l * V.val r.1.2 l = (m l).borrow (z l) (i + ls.length)) ∧
        ∃ ds, r.2 = w1 ++ ds ∧ ds.length = ls.length ∧ ∀ j (h : j < ds.length), V.Is u' ds[j] n fun l => (m l).w1 (z l) (i + j))
      fun r => r.2.drop w1.length := by
  induction ls with
  | nil => exact fun i u p q w1 _ _ hp hq hb => (C.pure ⟨hp, hq, hb, [], by simp, rfl, nofun⟩).mono le_rfl fun _ _ _ h => ⟨h, by
      obtain ⟨-, -, -, ds, e, l, -⟩ := h; simp [e, List.length_eq_zero_iff.1 l]⟩
  | cons a ls ih =>
    intro i u p q w1 ht hl hp hq hb
    have ha := hl 0 (by simp)
    simp only [List.foldlM_cons, bind_assoc, pure_bind]
    refine C.bindTops (k₂ := 2 + 131 * ls.length) (tf := fun _ r => r.2.drop (w1.length + 1))
      (C.keepTop u _ _ n le_rfl ⟨by simp, by simp, by simpa using ⟨hp, hq⟩, by simpa using ha.1⟩ rfl ht) (by simp; omega) fun d u₁ l₁ hd => ?_
    refine C.bind (C.xor _ _ _ _ hd.1 (l₁.has ha.1)) (by omega) fun b u₂ l₂ hb' => C.bind (C.not _ _ _ (l₂.has (l₁.has ha.1))) (by omega)
      fun c u₃ l₃ hc => ?_
    have L := C.next (C.next l₁ l₂) l₃
    have hd' : V.Is u₁ d n fun l => (m l).w1 (z l) (i + 0) := ⟨hd.1, fun a l hl => by
      have e1 := hb (l₁.agrees a) l hl
      have e2 := ha.2 (l₁.agrees a) l hl
      simp only [List.getElem_cons_zero, add_zero] at e1 e2
      rw [hd.2 a l hl]; simp [formAt, add_comm, Mid.w1, e1, e2]⟩
    refine (ih (i + 1) u₃ b c (w1 ++ [d]) (L.top ht) (fun j h => by
      rw [add_assoc, add_comm 1 j]; exact L.is (hl (j + 1) (by simpa using h))) (l₃.has hb'.1) hc.1 fun a l hl => ?_).mono (by omega) ?_
    · have e := ha.2 (L.agrees a) l hl
      dsimp only
      rw [hb'.2 (l₃.agrees a) l hl, hc.2 a l hl, Pi.add_apply, Pi.add_apply, hd'.2 (l₂.agrees (l₃.agrees a)) l hl]
      simp only [List.getElem_cons_zero, add_zero] at e ⊢
      rw [e, Mid.w1, Mid.borrow, add_comm ((m l).l i), add_assoc, bit_add_self, add_zero]; rfl
    · rintro r u₄ l₄ ⟨h1, h2, h3, ds, e, len, h4⟩
      refine ⟨⟨⟨h1, h2, by simpa [add_assoc, add_comm 1] using h3, d :: ds, by simp [e], by simp [len], fun j h => ?_⟩, by simp [e]⟩, by simp⟩
      cases j with
      | zero => exact l₄.is (l₃.is (l₂.is hd'))
      | succ j => simpa [add_assoc, add_comm 1 j] using h4 j (by simpa using h)

theorem borrows' (m : ℕ → Mid) {low near j side} (ht : V.Tops u n) (h : V.All u n 13 low)
    (hl : V.Each u n fun l => ∀ i < 13, V.row low l i = (m l).l i) (h1 : V.Is u near n fun l => (m l).flag) (h2 : V.Is u j n fun l => (m l).j)
    (h3 : V.Is u side n fun l => (m l).σ + (m l).j) :
    V.Gives 560 u (G.borrows low near j side) (fun r u' => V.All u' n 4 r.1 ∧ V.Has u' r.2.1 n ∧ V.All u' n 11 r.2.2 ∧ V.Each u' n fun l =>
      (∀ i < 4, V.row r.1 l i = (m l).w1 (m l).z i) ∧ V.val r.2.1 l = (m l).flag ∧ ∀ i < 11, V.row r.2.2 l i = (m l).pay (m l).z i) (·.1) := by
  have len := h.1
  unfold Gates.borrows
  refine C.bindTops (k₂ := 33) (tf := fun _ _ => []) (C.borrowFold m (fun l => (m l).z) (low.take 4) 0 u near j [] ht (fun i hi => ?_) h1.1 h2.1
    ((h1.each.and h2.each).mono fun _ _ e => by rw [e.1, e.2]; rfl)) (by simp; omega) ?_
  · have hi' : i < 4 := by simp at hi; omega
    refine ⟨h.2 _ (List.mem_of_mem_take (List.getElem_mem hi)), fun a l hl' => ?_⟩
    dsimp only
    rw [zero_add, ← hl a l hl' i (by omega)]; simp [Reading.row, show i < low.length by omega]
  rintro ⟨⟨p, q⟩, w1⟩ u₁ l₁ ⟨hp, hq, hb, ds, e, dl, hd⟩
  obtain rfl : ds = w1 := by simpa using e.symm
  dsimp only at hp hq hb ⊢
  have dl : ds.length = 4 := by simp [dl, len]
  refine C.bind (C.keep u₁ [(p, q)] none n le_rfl ⟨by simp, by simp, by simpa using ⟨hp, hq⟩, by simp⟩) le_rfl fun b u₂ l₂ hb' =>
    C.pure ⟨⟨⟨dl, fun w m => ?_⟩, l₂.has (l₁.has h1.1), ⟨by simp [len], fun w m => ?_⟩, fun a l hl' => ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩⟩, by simp⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact l₂.has (hd i hi).1
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | rfl | rfl
    exacts [l₂.has (l₁.has (h.2 _ (List.mem_of_mem_drop m))), hb'.1, l₂.has (l₁.has h3.1)]
  · simpa [Reading.row, show i < ds.length by omega] using (hd i (by omega)).2 (l₂.agrees a) l hl'
  · exact h1.2 (l₁.agrees (l₂.agrees a)) l hl'
  · have a₀ := l₁.agrees (l₂.agrees a)
    unfold Mid.pay
    split_ifs with c c' c''
    · rw [← hl a₀ l hl' _ (by omega)]; simp [Reading.row, List.getElem?_append_left (show i < (low.drop 4).length by simp; omega)]
    · subst c'
      have := hb (l₂.agrees a) l hl'
      simp only [List.length_take, len] at this
      simpa [Reading.row, List.getElem?_append_right (show (low.drop 4).length ≤ 9 by simp; omega), len, hb'.2 a l hl', formAt] using this
    · subst c''
      simpa [Reading.row, List.getElem?_append_right (show (low.drop 4).length ≤ 10 by simp; omega), len] using h3.2 a₀ l hl'
    · omega

theorem rounding' {k words} (h : V.Words u k n 23 words) (ht : V.Tops u n) : let T := V.line k n 23 words
    V.Gives 17800 u (G.rounding k words) (fun r u' => V.All u' n 4 r.1 ∧ V.Has u' r.2.1 n ∧ V.All u' n 11 r.2.2 ∧
      V.Each u' n fun l => let x := mid k (T l)
        (∀ i < 4, V.row r.1 l i = x.w1 x.z i) ∧ V.val r.2.1 l = x.flag ∧ (∀ i < 11, V.row r.2.2 l i = x.pay x.z i) ∧ T l ≤ k.top 23) (·.1) := by
  intro T
  have := top_facts h.1
  unfold Gates.rounding
  refine C.lined h (by omega) fun hn => C.bind (C.line' hn (further := []) 0 (.inr rfl) h .nil (by simp) (by simp)) (by omega) fun y u₁ l₁ hy => ?_
  simp only [List.map_nil, List.sum_nil, add_zero] at hy
  have hl : 23 < y.digits.length := hy.1.2.1 ▸ size_ge (by omega)
  refine C.needs hl.le ?_
  rw [show ∀ (c : Bool) (x : Does σ _) (f : _ → Member W × Member W × Member W × Member W) (z : Does σ _) (k : _ → Does σ (List W × W × List W)),
    (if c then x >>= fun a => Pure.pure (f a) >>= k else z >>= k) = (if c then x >>= fun a => Pure.pure (f a) else z) >>= k from
      fun c x f z k => by split <;> simp]
  refine C.bind (k₁ := 1300) (p := fun r u => V.Val u n r.1 (fun l => (mid k (T l)).eq) ∧ V.Val u n r.2.1 (fun l => (mid k (T l)).σ) ∧
    V.Val u n r.2.2.1 (fun l => (mid k (T l)).H0) ∧ V.Val u n r.2.2.2 fun l => (mid k (T l)).t0) ?_ (by omega) ?_
  · by_cases c : k = .leaders 1
    · simp only [c, decide_true, if_true, mid, firstStepsOne]
      refine C.bind ((C.equal' (hy.1.1.1.sub fun a m => List.mem_of_mem_take (List.mem_of_mem_drop m))).more (k' := 324) (by simp; omega))
        (by omega) fun e u₂ l₂ he => C.pure ⟨he.congr fun a l hl' => ?_, (l₂.num hy.1.1).get 22, (l₂.num hy.1.1).get 13, Reading.val_zero⟩
      dsimp only
      rw [show 22 = 14 + 8 from rfl, agree_shift, show ((y.digits.take 23).drop 14).length - 1 = 8 by simp; omega]
      refine agree_congr fun i _ hi => Eq.trans ?_ (congrFun (hy.1.1.2 (l₂.agrees a) l hl') (14 + i))
      simp [Reading.digitsAt, List.getD_eq_getElem?_getD, show 14 + i < 23 by omega]
    · simp only [c, decide_false, Bool.false_eq_true, if_false, mid, ← hy.2]
      exact C.upper' hy.1 (by omega) (by omega)
  rintro ⟨eq, sigma, h0, t0⟩ u₂ l₂ ⟨he, hs, hh, ht0⟩
  dsimp only at he hs hh ht0 ⊢
  refine C.bind (C.lower' (l₂.word hy.1) (by omega) ht0) (by omega) ?_
  rintro ⟨low, beta⟩ u₃ l₃ ⟨ll, lf, lv, hb⟩
  dsimp only at ll lf lv hb ⊢
  have hT : V.Each u₃ n fun l => T l ≤ k.top 23 := hy.2 ▸ l₃.each (l₂.each hy.1.2.2)
  replace hb := hb.congr (hT.mono fun l _ e => (mid_lower e).2.symm)
  refine C.bind (C.two (l₃.val hh) hb) (by omega) fun differ u₄ l₄ hd => C.bind (C.no' hd) (by omega) fun agree u₅ l₅ hagree => ?_
  have L := C.next l₄ l₅
  have M := C.next l₃ L
  refine C.bind ((C.place' (p := [(h0, beta), (sigma, differ), (t0, agree)]) (by simpa using ⟨Reading.fits_cons.2 ⟨(M.val hh).1, (L.val hb).1⟩,
    Reading.fits_cons.2 ⟨(M.val hs).1, (l₅.val hd).1⟩, Reading.fits_cons.2 ⟨(M.val ht0).1, hagree.1⟩⟩)
      (Reading.fits_cons.2 ⟨Reading.fits_one, (M.val hh).1⟩) (by simp)).more (k' := 68) (by simp)) (by omega) fun g u₆ l₆ hg => ?_
  replace hg : V.Val u₆ n g fun l => (mid k (T l)).g := hg.congr fun a l hl' => by
    have a₅ := l₆.agrees a
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hh.2 (M.agrees a₅) l hl', hb.2 (L.agrees a₅) l hl', hs.2 (M.agrees a₅) l hl',
      hd.2 (l₅.agrees a₅) l hl', ht0.2 (M.agrees a₅) l hl', hagree.2 a₅ l hl', Mid.g, Pi.add_apply, Pi.one_apply, Reading.value_one]
    ring
  have M := C.next M l₆
  refine C.bind (C.mul' (M.val hs) (l₆.val (l₅.val hd))) (by omega) fun j u₇ l₇ hj =>
    C.bind (C.mul' (l₇.val (M.val he)) (l₇.val hg)) (by omega) fun near u₈ l₈ hnear =>
    C.bind (C.two (l₈.val (l₇.val (M.val hs))) (l₈.val hj)) (by omega) fun side u₉ l₉ hside => ?_
  have L := C.next (C.next (C.next (C.next L l₆) l₇) l₈) l₉
  refine C.bind ((C.wires' hn ((L.fits lf).sub fun a => List.mem_of_mem_take)).more (k' := 26) (by simp; omega)) (by omega) fun w v₁ m₁ hw =>
    C.bind (C.wire' hn (m₁.val (l₉.val hnear))) (by omega) fun near' v₂ m₂ hnear' =>
    C.bind (C.wire' hn (m₂.val (m₁.val (l₉.val (l₈.val hj))))) (by omega) fun j' v₃ m₃ hj' =>
    C.bind (C.wire' hn (m₃.val (m₂.val (m₁.val hside)))) (by omega) fun side' v₄ m₄ hside' => ?_
  have N := C.next (C.next m₂ m₃) m₄
  have A := C.next (C.next L m₁) N
  refine (C.borrows' (fun l => mid k (T l)) (A.top (l₃.top (l₂.top (l₁.top ht)))) (by simpa [ll] using N.all hw.1) (fun a l hl' i hi => ?_)
    (m₄.is (m₃.is hnear')) (m₄.is hj') hside').mono (by omega) fun r v₅ m₅ hr =>
      ⟨⟨hr.1, hr.2.1, hr.2.2.1, (hr.2.2.2.and (m₅.each (A.each hT))).mono fun l _ e => ⟨e.1.1, e.1.2.1, e.1.2.2, e.2⟩⟩, rfl⟩
  rw [hw.2 (N.agrees a) l hl', (mid_lower (hT (A.agrees a) l hl')).1, ← lv (A.agrees a) l hl' i hi]
  simp [Reading.digitsAt, List.getD_eq_getElem?_getD, hi]
end Units

theorem mid_fits {k : Code} (h : k.Known) {T : ℕ} (hT : T ≤ k.top 23) {w : Fq} (c : k ≠ .leaders 1) (e : (T : Fq) = 4190208 - 16 * w) :
    (mid k T).Fits (mid k T).z w := by
  have := top_facts h
  have hs : (k.top 23).size ≤ 28 := Nat.size_le.2 (by omega)
  have h1 := Nat.lt_size_self (k.top 23)
  have h2 : 2 ^ (k.top 23).size ≤ 2 ^ (23 + max 2 ((k.top 23).size - 23)) := Nat.pow_le_pow_right two_pos (by omega)
  rw [mid, if_neg c]
  exact rounding.1 _ T w (by omega) (by omega) (Nat.div_lt_of_lt_mul (by rw [← pow_add]; omega)) e
end Refine.Yedoma
