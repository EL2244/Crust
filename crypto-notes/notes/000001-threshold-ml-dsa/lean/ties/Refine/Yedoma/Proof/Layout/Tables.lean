import Refine.Yedoma.Proof.Layout.Sorted
/-! # Masks and tables return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal Classical
open _root_.seed_engine.program (Wire Public Picks Ring Family)
open _root_.ExactSeeds.Lines (Bit bit num agree fold payNumber tableA tableB)
open profile (Kind)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {n n' : Net} {p : Profile}

theorem joined_at {v : Wire → ℕ → Bit} {l : List (Run Wire)} {g i : ℕ} (hg : g < l.length) (hi : i < l[g].2.2) :
    joined v l (((l.take g).map (·.2.2)).sum + i) = v l[g].1 (l[g].2.1 + i) := by
  induction l generalizing g with
  | nil => simp at hg
  | cons x l ih =>
    cases g with
    | zero => simp at hi; simp [joined, hi]
    | succ g =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, joined, List.getElem_cons_succ]
      rw [if_neg (by omega), show x.2.2 + _ + i - x.2.2 = ((l.take g).map (·.2.2)).sum + i by omega]
      exact ih (by simpa using hg) hi
theorem sum_take_lt {l : List ℕ} {g i} (hg : g < l.length) (hi : i < l[g]) : (l.take g).sum + i < l.sum := by
  have := List.sum_take_succ l g hg
  have := List.sum_take_add_sum_drop l (g + 1)
  omega
theorem tables_congr {x y : ℕ → Bit} (h : ∀ i < 11, x i = y i) (ν : Bit) (k : ℕ) : tableA ν x k = tableA ν y k ∧ tableB x k = tableB y k := by
  have hot : ∀ (a b : ℕ → Bit), (∀ i < 5, a i = b i) → ExactSeeds.Lines.hot 5 a = ExactSeeds.Lines.hot 5 b := fun a b e =>
    funext fun k => Finset.prod_congr rfl fun i m => by rw [e i (Finset.mem_range.1 m)]
  simp only [tableA, tableB, h 10 (by omega), h 5 (by omega), hot _ _ fun i hi => h (5 + i) (by omega), hot _ _ fun i hi => h i (by omega), and_self]
omit X in
/-- mapM, where each item has its own price. -/
theorem Chain.mapSum {σ W S β γ : Type} {G : Gates σ W S} {R : Reading σ W S} (C : Chain G R) {u : R.World} {g : γ → Does σ β}
    (Q : ℕ → β → R.World → Prop) (c : γ → ℕ) {l : List γ} (keep : ∀ i b u u' k, R.Later k [] u u' → Q i b u → Q i b u')
    (hs : ∀ i (h : i < l.length) u' k, R.Later k [] u u' → R.Gives (c l[i]) u' (g l[i]) (Q i)) :
    R.Gives (l.map c).sum u (l.mapM g) fun m u' => m.length = l.length ∧ ∀ i (h : i < m.length), Q i m[i] u' := by
  rw [mapM_as_fold, show (l.map c).sum = ∑ j ∈ Finset.range l.length, (l.map c)[j]! by
    rw [sum_list_range]; congr 1; exact List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]]
  refine C.foldlM' (fun i (m : List β) u' => m.length = i ∧ ∀ j (h : j < m.length), Q j m[j] u') _ ⟨rfl, by simp⟩ ?_
  rintro i h m u' hl ⟨rfl, hm⟩
  refine C.map (((hs _ h u' _ hl).more (by simp [h])).imp fun b u'' hl' hb => ⟨by simp, fun j hj => ?_⟩)
  by_cases c : j < m.length
  · rw [List.getElem_append_left c]; exact keep _ _ _ _ _ hl' (hm j c)
  · have : j = m.length := by simp at hj; omega
    subst this; simpa using hb

variable (H : Below E)
include H
theorem masked_gives {D} {l : Slot} {payloads : List (List Wire)} {sizes : List ℕ} (hD : Dealt D u.net) (hc : D.code = p.codeOf)
    (c : Covers D l.masks) (hl : l.masks.long = false) (o : ∀ late, ∃ k, Opened D u.net late k) (h1 : payloads.length = sizes.length)
    (h3 : sizes.length ≤ 3) (h2 : ∀ g (h : g < payloads.length), payloads[g].length = 11 ∧ ∀ w ∈ payloads[g], u.net.Bits w sizes[g]!)
    (m1 : l.maskOf.length = sizes.sum) (m0 : sizes.sum < lanes) (m2 : ∀ k ∈ l.maskOf, k < l.masks.count) (m3 : l.maskOf.Nodup) :
    (loose E V).Gives (1600 * l.masks.count + 1650000) u (masked p D l payloads) fun y u' => y.length = 11 ∧ (∀ w ∈ y, u'.net.Bits w sizes.sum) ∧
      (Ok V u' → ∀ g < sizes.length, ∀ i < sizes[g]!, let k := (sizes.take g).sum + i
        let x := V.row payloads[g]! i
        ∀ b < 11, V.row y k b = bit (fold 10 3 (V.line D l.masks l.maskOf[k]! + payNumber x + (1 + x 9).val)) b) := by
  have C := H.C (V := V)
  have big := c.2.2.1
  have two : lanes < 2 ^ 32 := by decide
  refine need_bind ⟨big, by omega, m2, fun x m => by obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m; exact (h2 g hg).1.ge⟩ ?_
  refine C.bind (loosen (gives_fixed H.B ⟨served_length ▸ big, served_lt (by omega)⟩)) (by omega) fun there u₁ a₁ g₁ => ?_
  have hq : u₁.net.Asked .Residue l.masks.count 0 there := ⟨by simpa [served_length] using g₁.1.shown, big⟩
  refine C.bind (C.mapM (k := 64) (fun b w u => u.net.Bits w l.masks.count ∧ (V.Agree u.net → ∀ k < l.masks.count, ∀ g < sizes.length,
      ∀ i < sizes[g]!, V.list there k = (sizes.take g).sum + i → V.bit w k = V.row payloads[g]! i b))
    (fun _ _ _ _ _ a h => ⟨a.has h.1, fun g => h.2 (a.agrees g)⟩) fun b hb u₂ a₂ => ?_) (by simp only [List.length_range]; omega) fun pay u₂ a₂ g₂ => ?_
  · simp only [List.length_range] at hb
    simp only [List.getElem_range]
    have w := (a₁.grows.trans a₂.grows).within
    have bits : ∀ g (h : g < payloads.length), u₂.net.Bits payloads[g][b]! sizes[g]! := fun g h =>
      w.bits ((h2 g h).2 _ (by simp [show b < payloads[g].length by rw [(h2 g h).1]; exact hb]))
    have all : ∀ v ∈ payloads.map (·[b]!), ∃ c, u₂.net.Bits v c := fun v m => by
      obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m'
      exact ⟨_, bits g hg⟩
    refine (loosen (gives_pick H.B (by simp; omega) (fun v m => (all v m).choose_spec.has) (hq.grow a₂.grows.within).1 rfl rfl)).imp
      fun y u₃ a₃ h => ⟨⟨_, h.1.node, rfl, rfl, big, max_le ((Net.ready_last all).trans a₃.grows.within.last) (Nat.zero_le _)⟩,
        fun ok k hk g hg i hi e => ?_⟩
    rw [Values.Agree.bit ok h.1.node rfl hk]
    simp only [Rule.at, e]
    have cnt : ∀ g (h : g < payloads.length), u₃.net.count payloads[g][b]! = sizes[g]! := fun g h => (a₃.grows.within.bits (bits g h)).count
    have : (sizes.take g).sum = ((((payloads.map (·[b]!)).map fun w => ((w, 0, u₃.net.count w) : Run Wire)).take g).map (·.2.2)).sum := by
      congr 1
      refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      simp at h1 h2
      simp only [List.getElem_take, List.getElem_map, cnt j (by omega), getElem!_pos sizes j (by omega)]
    rw [this, joined_at (by simp; omega) (by simpa only [List.getElem_map, cnt g (by omega)] using hi)]
    simp [Values.row, show g < payloads.length by omega, show b < payloads[g].length by rw [(h2 g (by omega)).1]; exact hb]
  have w₂ := a₁.grows.trans a₂.grows
  have last := Proof.dealLasts.1 D _ _ w₂.within w₂.calls
  refine C.bind (H.words (last.1 hD) c fun _ _ _ _ => (o _).imp fun _ h => last.2 _ _ h)
    (by simp only [List.length_range]; omega) fun words u₃ a₃ g₃ => ?_
  simp only [hl, width, hc, Bool.false_eq_true, if_false] at g₃
  have len : pay.length = 11 := by simpa using g₂.1
  refine C.bind (((Proof.linesHold _ _ _ _ _ C u₃ _).2.2 _ _ g₃.1).2 pay ⟨len, fun w m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact a₃.has (g₂.2 i hi).1⟩) (by simp only [List.length_range]; omega)
      fun folded u₄ a₄ g₄ => ?_
  refine C.bind (loosen (gives_fixed H.B ⟨by omega, fun a m => by have := m2 a m; omega⟩))
    (by simp only [List.length_range]; omega) fun here u₅ a₅ g₅ => ?_
  refine ((pickEach_gives H.B C (m := sizes.sum) (fun w m => a₅.has (g₄.1.2 w m)) ⟨m1 ▸ g₅.1.shown, m0⟩ (Nat.zero_le _)).more
    (by simp only [List.length_range, g₄.1.1]; omega)).imp fun y u₆ a₆ g₆ => ⟨g₆.1.trans g₄.1.1, g₆.2.1, fun ok g hg i hi b hb => ?_⟩
  have hk : (sizes.take g).sum + i < l.maskOf.length := m1 ▸ sum_take_lt hg (by simpa [hg] using hi)
  generalize e : (sizes.take g).sum + i = k at hk ⊢
  have lt : l.maskOf[k]! < l.masks.count := m2 _ (by simp [hk])
  have o₅ := ok.back a₆.grows
  have o₃ := (o₅.back a₅.grows).back a₄.grows
  rw [g₆.2.2 ok.1 k (m1 ▸ hk), Values.picked, o₅.2 _ g₅.2.1 k hk, if_pos lt]
  have := (g₄.2 (a₅.agrees o₅.1) _ lt).2 b hb
  rw [g₃.2 o₃.1 _ lt] at this
  have row : ∀ j < 11, (loose E V).row pay l.maskOf[k]! j = V.row payloads[g]! i j := fun j hj => by
    have := (g₂.2 j (by omega)).2 (a₃.agrees o₃.1) _ lt g hg i hi (by
      rw [((o₃.back a₃.grows).back a₂.grows).2 _ g₁.2.1 _ (served_length ▸ lt), served_at m3 m2 hk, e])
    simpa [Reading.row, loose, reading, show j < pay.length by omega] using this
  have pn : payNumber ((loose E V).row pay l.maskOf[k]!) = payNumber (V.row payloads[g]! i) := by
    unfold payNumber num
    exact Finset.sum_congr rfl fun j m => by dsimp only; rw [row 10 (by omega), row j (by have := Finset.mem_range.1 m; omega)]
  rw [pn, row 9 (by omega)] at this
  exact this
omit H in
/-- A lot after step 6, in the slot l with c lanes in its tables. -/
def Lot.Tabled (x : Lot) (V : Values) (n : Net) (ok : Prop) (D : Dealing) (l : Slot) (tops : ℕ) (near : ℕ → ℕ → Bit × (ℕ → Bit)) : Prop :=
  ∃ y, x.Sorted V n ok tops l.digits.count (fun k => bit (fold 10 3 (V.line D l.digits k))) near y ∧
    (ok → ∀ lane < x.lanes, let z := V.row y.1 lane
      let sum := V.line D l.masks l.maskOf[x.start + lane]! + payNumber z + (1 + z 9).val
      (∀ h < 34, V.row l.high (x.start + lane) h = tableA (V.bit y.2 lane) (bit (fold 10 3 sum)) h) ∧
        ∀ k < 32, V.row l.low (x.start + lane) k = tableB (bit (fold 10 3 sum)) k)
theorem tabled_gives {D} {l : Slot} {near v tops} {φ : ℕ → ℕ → ℕ → Bit × (ℕ → Bit)} (hD : Dealt D u.net) (hc : D.code = p.codeOf)
    (c : Covers D l.masks) (hl : l.masks.long = false) (o : ∀ late, ∃ k, Opened D u.net late k) (h3 : l.lots.length ≤ 3)
    (h : ∀ g (h : g < l.lots.length), 0 < l.lots[g].count ∧ l.lots[g].count ≤ 64 ∧ l.lots[g].start = ((l.lots.take g).map (·.lanes)).sum ∧
      (∃ y ∈ near[g]?, Flags V u.net (Ok V u) l.lots[g] (φ g) y) ∧
      ∃ y ∈ v[g]?, l.lots[g].Dealt V u.net tops (tops + 1) l.digits.count (fun k => bit (fold 10 3 (V.line D l.digits k))) y)
    (m1 : l.maskOf.length = (l.lots.map (·.lanes)).sum) (m2 : ∀ k ∈ l.maskOf, k < l.masks.count) (m3 : l.maskOf.Nodup) {j}
    (f1 : (l.lots.map (·.lanes)).sum ≤ 58 * j) (f2 : (l.lots.map fun x => x.size * x.count).sum ≤ 2816 * j) (f3 : l.masks.count ≤ 58 * j + 216) :
    (loose E V).Gives (2949400 * j + 9128000) u (tabled p D l near v) fun y u' => y = { l with lots := y.lots, high := y.high, low := y.low } ∧
      y.high.length = 34 ∧ y.low.length = 32 ∧ (∀ w ∈ y.high ++ y.low, u'.net.Out l.maskOf.length w) ∧ y.lots.length = l.lots.length ∧
      ∀ g (h : g < y.lots.length), y.lots[g] = { l.lots[g]! with digits := y.lots[g].digits, lambda := y.lots[g].lambda } ∧
        y.lots[g].Tabled V u'.net (Ok V u') D y tops (φ g) := by
  have C := H.C (V := V)
  refine C.bind ((C.mapSum (fun g (y : Lot × List Wire × Wire) u =>
      y.1 = { l.lots[g]! with digits := y.1.digits, lambda := y.1.lambda } ∧
      y.1.Sorted V u.net (Ok V u) tops l.digits.count (fun k => bit (fold 10 3 (V.line D l.digits k))) (φ g) y.2)
    (fun y => 1000 * (y.1.size * y.1.count) + 2137000) (fun _ _ _ _ _ a h => ⟨h.1, h.2.grow a.grows.within (·.back a.grows)⟩)
      fun g hg u₁ _ a₁ => ?_).more (k' := 2816000 * j + 6411000) ?_) (by omega) fun all u₁ a₁ g₁ => ?_
  · simp only [List.length_zipIdx] at hg
    obtain ⟨h0, h1, -, ⟨y, e1, h4⟩, z, e2, h5⟩ := h g hg
    simp only [List.getElem_zipIdx, zero_add, getElem!_pos l.lots g hg]
    exact entry_bind e1 (entry_bind e2 (sorted_gives H h0 h1 (h4.grow a₁.grows.within (·.back a₁.grows)) (h5.grow a₁.grows le_rfl)))
  · rw [← List.zipIdx_map_fst 0 l.lots, List.map_map] at f2
    simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, List.length_zipIdx, smul_eq_mul,
      Function.comp_def] at f2 ⊢
    omega
  have len : all.length = l.lots.length := by simpa using g₁.1
  have lanes' : ∀ g (h : g < all.length), all[g].1.lanes = l.lots[g].lanes ∧ all[g].1.start = l.lots[g].start := fun g hg => by
    rw [(g₁.2 g hg).1]; simp [Lot.lanes, show g < l.lots.length by omega]
  have small : (l.lots.map (·.lanes)).sum < lanes := by
    have := List.sum_le_card_nsmul (l.lots.map (·.lanes)) (26 * 64) fun x m => by
      obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m'
      exact Nat.mul_le_mul (shape_bits _).2.2.2.2.1 (h g hg).2.1
    simp at this; simp only [lanes]; omega
  have last := Proof.dealLasts.1 D _ _ a₁.grows.within a₁.grows.calls
  refine C.bind (masked_gives H (sizes := l.lots.map (·.lanes)) (last.1 hD) hc c hl (fun _ => (o _).imp fun _ h => last.2 _ _ h) (by simpa)
    (by simpa) (fun g hg => ?_) m1 small m2 m3) (by omega) fun digits u₂ a₂ g₂ => ?_
  · simp only [List.length_map] at hg
    obtain ⟨-, -, -, -, e1, e2, -⟩ := g₁.2 g hg
    exact ⟨by simpa using e1, fun w m => by simpa [show g < l.lots.length by omega, ← (lanes' g hg).1] using e2 w (by simp at m; simp [m])⟩
  have sum : (all.map fun y => ((y.2.2, 0, y.1.lanes) : Run Wire)).map (·.2.2) = l.lots.map (·.lanes) :=
    List.ext_getElem (by simpa) fun g h1 h2 => by simp [(lanes' g (by simpa using h1)).1]
  refine C.bind (C.concat u₂ _ (by simp [lanes]; omega) (sum ▸ small) fun x m => ?_) (by omega) fun live u₃ a₃ g₃ => ?_
  · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m'
    exact ⟨_, a₂.has ((g₁.2 g hg).2.2.2.2.2.1 _ (by simp)), by simp⟩
  rw [sum] at g₃
  refine need_bind g₂.1 (C.bind ((Proof.sortHolds _ _ _ _ _ C).2 u₃ digits live _ g₂.1 fun w m => by
    rcases List.mem_cons.1 m with rfl | m; exacts [g₃.1, a₃.has (g₂.2.1 w m)]) (by omega) ?_)
  rintro ⟨high, low⟩ u₄ a₄ ⟨t1, t2, t3, t4⟩
  refine C.bind (outputs_gives H.B C t3) (by simp at t1 t2; simp [t1, t2]; omega) fun _ u₅ a₅ g₅ => C.pure
    ⟨rfl, t1, t2, m1 ▸ g₅, by simpa, fun g hg => ?_⟩
  simp only [List.length_map] at hg
  have w := ((a₂.grows.trans a₃.grows).trans a₄.grows).trans a₅.grows
  simp only [List.getElem_map]
  refine ⟨(g₁.2 g hg).1, _, (g₁.2 g hg).2.grow w.within (·.back w), fun ok lane hl => ?_⟩
  have hg' : g < l.lots.length := by omega
  rw [(lanes' g hg).2, (h g hg').2.2.1, List.map_take]
  have lt := sum_take_lt (l := l.lots.map (·.lanes)) (g := g) (i := lane) (by simpa) (by simpa [← (lanes' g hg).1])
  have o₄ := ok.back a₅.grows
  have n := g₂.2.2 ((o₄.back a₄.grows).back a₃.grows) g (by simpa) lane (by simpa [hg', ← (lanes' g hg).1])
  have lv : V.bit live _ = _ := g₃.2 (a₄.agrees o₄.1) _ lt
  rw [← sum, ← List.map_take, joined_at (by simpa) (by simpa), List.map_take, sum] at lv
  obtain ⟨t5, t6⟩ := t4 o₄.1 _ lt
  simp only [List.getElem_map, zero_add] at lv
  simp only [getElem!_pos (all.map (·.2.1)) g (by simpa), List.getElem_map] at n
  exact ⟨fun k hk => (t5 k hk).trans ((congrArg (tableA · _ k) lv).trans (tables_congr n _ k).1), fun k hk => (t6 k hk).trans (tables_congr n 0 k).2⟩

end Refine.Yedoma
