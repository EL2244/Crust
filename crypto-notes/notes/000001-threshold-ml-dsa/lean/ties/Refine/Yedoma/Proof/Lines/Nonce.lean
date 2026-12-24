import Refine.Yedoma.Proof.Lines.Ripple
/-! # The nonce circuit -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n : ℕ} {t : List W}

theorem nonceFits_congr {k s h} {x y : ℕ → Bit} (e : ∀ i < 20, x i = y i) (hy : NonceFits k s h y) : NonceFits k s h x := by
  have e1 : num 20 x = num 20 y := num_congr e
  have e2 : agree x 9 19 = agree y 9 19 := agree_congr fun i _ hi => e i (by omega)
  have e3 : noncePay x = noncePay y := funext fun i => by
    unfold noncePay; split_ifs
    exacts [e i (by omega), e 19 (by omega), rfl]
  unfold NonceFits at *
  rwa [e1, e2, e3]

namespace Units
variable (C : Units G V n)
include C
theorem folded' (hn : n < lanes) {k words} (h : V.Words u k n 23 words) : V.Gives 15900 u (G.folded k words) fun r u' =>
    r.1.length = 21 ∧ V.Fits u' n r.1 ∧ r.2.length = 3 ∧ V.Fits u' n r.2 ∧ V.Each u' n fun l => ∃ x y : ℕ → Bit,
      (∀ i < 3, V.digitsAt r.2 l i = x (20 + i)) ∧ (∀ i < 21, V.digitsAt r.1 l i = y i) ∧
        NonceFits k.gap (V.line k n 23 words l) (topDigits x (y 20)) y := by
  cases k with
  | leaders f =>
    simp only [Gates.folded, Gates.operands, bind_assoc, pure_bind]
    refine C.needs h.2.2.1 ?_
    rw [h.first]
    refine (C.ripple' h).mono (by omega) fun r u' _ hr => ⟨⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.mono fun l _ e => ?_⟩, rfl⟩
    have : V.line (.leaders f) n 23 words l = ∑ w ∈ Finset.range (f + 1), V.entered 23 words w l := by
      simp only [Reading.line, Code.row, Code.offset, Finset.sum_apply, Nat.cast_zero, add_zero]
      rw [← Nat.cast_sum, Int.toNat_natCast]; rfl
    rwa [this]
  | circulant c =>
    have := top_facts h.1
    simp only [Gates.folded]
    refine C.bind (C.line' hn (further := []) 0 (.inr rfl) h .nil (by simp) (by simp)) (by omega) fun y u₁ l₁ hy => ?_
    simp only [List.map_nil, List.sum_nil, add_zero] at hy
    have hl : 23 < y.digits.length := hy.1.2.1 ▸ size_ge (by omega)
    refine C.bind (C.foldLong' hy.1 (by omega) (by omega) (by omega)) (by omega) fun r u₂ l₂ hr => C.pure ⟨hr.1, hr.2.1, by simp; omega,
      (l₂.fits hy.1.1.1).sub fun a m => List.mem_of_mem_drop (List.mem_of_mem_take m), fun a l hl' => ?_⟩
    have a₁ := l₂.agrees a
    have hT : V.line (.circulant c) n 23 words l / 2 ^ 23 ≤ 126 := (Nat.div_le_div_right (hy.1.2.2 a₁ l hl')).trans (by omega)
    refine ⟨bit (V.line (.circulant c) n 23 words l), _, fun i hi => ?_, hr.2.2 a l hl', ?_⟩
    · rw [← hy.1.1.2 a₁ l hl']; simp [Reading.digitsAt, List.getD_eq_getElem?_getD, hi]
    · have := (openTop _ hT).2.2
      generalize V.line _ n 23 words l = T at *
      rwa [show foldQ (bit T) 20 = bit T 20 + carry (below 23 (bit T)) (summandQ (bit T)) 0 20 by
        rw [foldQ, add, show summandQ (bit T) 20 = 0 from bit_of_lt (by omega), add_zero]; rfl]
theorem above' {a b p f g h} (x : V.Is u a n f) (y : V.Opens u p n g) (z : V.Is u b n h) :
    V.Gives 36 u (G.above a p b) fun r u' => V.Opens u' r n fun l => h l + f l * (1 + g l) := by
  unfold Gates.above
  refine C.bind (C.and _ _ _ _ x.1 y.1) (by omega) fun c u₁ l₁ hc => C.bind (C.xor _ _ _ _ (l₁.has x.1) hc.1) (by omega) fun d u₂ l₂ hd =>
    C.bind (C.xor _ _ _ _ (l₂.has (l₁.has z.1)) hd.1) (by omega) fun e u₃ l₃ he => (C.open _ _ _ le_rfl he.1).imp fun r u₄ l₄ hr =>
      ⟨hr.1, fun a₄ l hl => ?_⟩
  have a₃ := l₄.agrees a₄
  have a₂ := l₃.agrees a₃
  have a₁ := l₂.agrees a₂
  have a₀ := l₁.agrees a₁
  rw [hr.2 a₄ l hl, he.2 a₃ l hl, Pi.add_apply, hd.2 a₂ l hl, Pi.add_apply, hc.2 a₁ l hl, Pi.mul_apply, x.2 a₀ l hl, y.2 a₀ l hl, z.2 a₀ l hl]
  ring
omit C in
theorem row_is {c x i} (h : V.All u n c x) (hi : i < x.length) : V.Is u x[i] n fun l => V.row x l i :=
  ⟨h.2 _ (List.getElem_mem hi), fun _ _ _ => by simp [Reading.row, hi]⟩
theorem nonce' {k words} (h : V.Words u k n 23 words) : V.Gives 16100 u (G.nonce k words) fun r u' =>
    V.All u' n 20 r.1 ∧ V.AllShown u' n 3 r.2 ∧
      V.Each u' n fun l => NonceFits k.gap (V.line k n 23 words l) (num 3 (V.shownRow r.2 l)) (V.row r.1 l) := by
  unfold Gates.nonce
  refine C.lined h (by omega) fun hn => C.bind (C.folded' hn h) (by omega) ?_
  rintro ⟨sum, upper⟩ u₁ l₁ ⟨sl, sf, ul, uf, v⟩
  dsimp only at *
  refine C.bind (C.wires' hn sf) (by omega) fun d u₂ l₂ hd => C.bind (C.wires' hn (l₂.fits uf)) (by omega) fun w u₃ l₃ hw => ?_
  have dl : d.length = 21 := hd.1.1.trans sl
  have wl : w.length = 3 := hw.1.1.trans ul
  have i20 := row_is (l₃.all hd.1) (show 20 < d.length by omega)
  refine C.entries (by omega) (C.bind (C.open _ _ _ le_rfl i20.1) (by omega) fun p u₄ l₄ hp => ?_)
  have hp : V.Opens u₄ p n fun l => V.row d l 20 := ⟨hp.1, fun a l hl => (hp.2 a l hl).trans (i20.2 (l₄.agrees a) l hl)⟩
  refine C.entries (by omega) (C.entries (by omega) (C.bind (C.above' (row_is (l₄.all hw.1) _) hp (row_is (l₄.all hw.1) _)) (by omega)
    fun q u₅ l₅ hq => C.entries (by omega) (C.entries (by omega) (C.bind (C.above' (row_is (l₅.all (l₄.all hw.1)) _) hq
      (row_is (l₅.all (l₄.all hw.1)) _)) (by omega) fun r u₆ l₆ hr => C.pure ⟨⟨by simp [dl], fun x m => ?_⟩, ⟨rfl, ?_⟩, fun a₆ l hl => ?_⟩))))
  · exact (l₆.all (l₅.all (l₄.all (l₃.all hd.1)))).2 x (List.mem_of_mem_take m)
  · simpa using ⟨l₆.shows (l₅.shows hp.1), l₆.shows hq.1, hr.1⟩
  have a₅ := l₆.agrees a₆
  have a₄ := l₅.agrees a₅
  have a₃ := l₄.agrees a₄
  have a₂ := l₃.agrees a₃
  obtain ⟨x, y, hx, hy, fits⟩ := v (l₂.agrees a₂) l hl
  have e : num 3 (V.shownRow [p, q, r] l) = topDigits x (y 20) := by
    have e1 := hp.2 a₄ l hl
    have e2 := hq.2 a₅ l hl
    have e3 := hr.2 a₆ l hl
    simp only [hw.2 a₃ l hl, hd.2 a₂ l hl, hx 0 (by omega), hx 1 (by omega), hx 2 (by omega), hy 20 (by omega)] at e1 e2 e3
    simp only [num_succ, num_zero, Reading.shownRow, topDigits, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim, e1, e2, e3]
    ring
  dsimp only
  rw [e]
  exact nonceFits_congr (fun i hi => by rw [← hy i (by omega), ← hd.2 a₂ l hl]; simp [Reading.row, hi]) fits
end Units
end Refine.Yedoma
