import Refine.Yedoma.Proof.Sorting.Offsets
import Refine.Yedoma.Proof.Sorting.Folds
import Refine.Yedoma.Proof.Sorting.Model
/-! # Steps 1 to 4 together -/
namespace Refine.Yedoma.Proof.Sorting
open Finset yedoma
open _root_.ExactSeeds.Sorter _root_.ExactSeeds.Proof.Sorter
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k L : ℕ} {kind : profile.Kind}

theorem row_out {l : List (Member W)} {x i : ℕ} (h : l.length ≤ i) : row V l x i = 0 := by simp [row, h, default]
theorem ok_eq (T : Layout) (φ : Row) : T.total φ 0 + T.nu φ 0 = T.ok φ := by
  rw [Layout.nu, Layout.ok, upto, above, range_eq_Ico, sum_Ico_eq_sum_range, Nat.sub_zero, sum_range_succ', add_comm,
    ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Steps 1 to 4: the counts of blocks, the offsets, ok, ν and the selected blocks. -/
structure Front (V : Reading σ W S) (u : V.World) (kind : profile.Kind) (n : ℕ) (φ : ℕ → Row) (counts : List (Member W)) (before : W)
    (ok : Member W) (ν chosen : W) : Prop where
  counts : counts.length = (shape kind).caps[0]! + 1 ∧ V.Fits u ((shape kind).blocks * n) counts ∧ (V.Agrees u → ∀ a < n,
    ∀ b < (shape kind).blocks, row V counts ((shape kind).position b * n + a) = (layoutOf kind).leaf (φ a) b)
  before : V.Has u before ((shape kind).slots * ((shape kind).blocks * n)) ∧ (V.Agrees u → ∀ a < n, Fine (layoutOf kind) (φ a) →
    ∀ b < (shape kind).blocks, ∀ e < (shape kind).slots,
      V.val before (e * ((shape kind).blocks * n) + ((shape kind).position b * n + a)) = (layoutOf kind).before (φ a) b e)
  ok : V.Fits u n [ok] ∧ V.Each u n fun a => V.value ok a = (layoutOf kind).ok (φ a)
  nu : V.Has u ν ((shape kind).slots * n) ∧ (V.Agrees u → ∀ a < n, ∀ j < (shape kind).slots, V.val ν (j * n + a) = (layoutOf kind).nu (φ a) j)
  chosen : Point V u chosen (shape kind).slots (shape kind).blocks n (fun a => Fine (layoutOf kind) (φ a))
    (fun j a => (layoutOf kind).nu (φ a) j) fun j a => (shape kind).position (spot (layoutOf kind) (φ a) j / 8)

theorem front_holds (hC : Units G V L) {flags : W} {β : Type} {f : List (Member W) → W → Member W → W → W → Does σ β} {q : β → V.World → Prop} (h1 : 1 ≤ n) (hn : n ≤ 64)
    (hL : 4 * ((shape kind).blocks * n) ≤ L) (h : V.Has u flags ((shape kind).places * n))
    (next : ∀ counts before ok ν chosen u', V.Later 12000 [] u u' →
      Front V u' kind n (fun a p => V.val flags ((shape kind).lane n p a)) counts before ok ν chosen → V.Gives k u' (f counts before ok ν chosen) q) :
    let s := shape kind
    V.Gives (12000 + k) u (do
      let counts ← G.blocks flags (s.blocks * n) s.caps[0]!
      let (total, before, steps) ← G.offsets s (.whole (← G.join counts (s.blocks * n)) (s.blocks * n) (s.caps[0]! + 1))
      let totals ← G.cuts total.wire (s.slots + 1) n
      let steps ← G.cuts steps s.slots (s.blocks * n)
      let filled ← G.more totals
      let chosen ← G.sums steps
      let ok ← G.sum [totals[0]!, filled[0]!]
      let ν ← G.join filled n
      let chosen ← G.join chosen (s.blocks * n)
      f counts before ok ν chosen) q := by
  obtain ⟨-, s2, -, -, s5, s6, s7, -, s9, s10, -⟩ := shape_numbers kind
  obtain ⟨-, l2, l3, -, l5, -⟩ := layout_facts kind
  have := Nat.mul_le_mul s10 hn
  have := Nat.mul_le_mul s6 hn
  have := Nat.mul_le_mul s6 (show (shape kind).blocks * n ≤ 192 * 64 by omega)
  have := Nat.mul_le_mul (show (shape kind).caps[0]! + 1 ≤ 9 by omega) (show (shape kind).blocks * n ≤ 192 * 64 by omega)
  have lt {a b} (ha : a < n) (hb : b < (shape kind).blocks) := lane_lt (position_below kind hb) ha
  generalize hφ : (fun a p => V.val flags ((shape kind).lane n p a)) = φ at next
  intro s
  simp only [s]
  refine hC.bind (blocks_holds (hC.mono (by omega)) (by rwa [s2, Nat.mul_assoc] at h) (by omega)) (by omega) ?_
  rintro counts u₁ a₁ ⟨c1, c2, c3⟩
  have leaf (ag : V.Agrees u₁) (a) (ha : a < n) (b) (hb : b < (shape kind).blocks) :
      row V counts ((shape kind).position b * n + a) = (layoutOf kind).leaf (φ a) b := by
    rw [c3 ag _ (lt ha hb), Layout.leaf, count_eq, count_eq, l2, ones_congr (ψ := fun t => φ a (8 * b + t)) fun t ht => ?_]
    rw [← hφ]; simp only [lane_eq kind n b a ht]; congr 1; ring
  refine hC.bind (join_holds hC c2 (by simp only [lanes]; omega) (by simp only [lanes]; omega) (by simp only [lanes, c1]; omega)) (by omega) ?_
  rintro w u₂ a₂ ⟨w1, w2⟩
  rw [c1] at w1 w2
  refine hC.bind (offsets_holds hC (φ := φ) h1 hn hL w1 fun ag a ha b hb => ?_) (by omega) ?_
  · rw [← leaf (a₂.agrees ag) a ha b hb]
    funext e
    rw [rowAt_whole]
    split_ifs with he
    exacts [w2 ag e he _ (lt ha hb), (row_out (by omega)).symm]
  rintro ⟨total, before, steps⟩ u₃ a₃ ⟨o1, o2, o3, o4⟩
  refine hC.bind (cuts_holds hC o1 le_rfl) (by omega) ?_
  rintro totals u₄ a₄ ⟨t1, t2, t3⟩
  refine hC.bind (cuts_holds hC (a₄.has o3) le_rfl) (by omega) ?_
  rintro cut u₅ a₅ ⟨e1, e2, e3⟩
  refine hC.bind (more_holds hC (a₅.fits t2)) (by omega) ?_
  rintro filled u₆ a₆ ⟨f1, f2, f3⟩
  refine hC.bind (sums_holds hC (a₆.fits e2)) (by omega) ?_
  rintro sums u₇ a₇ ⟨g1, g2, g3⟩
  refine hC.bind (sum_holds hC (Reading.fits_cons.2 ⟨(a₇.fits (a₆.fits (a₅.fits t2))).get 0, (a₇.fits f2).get 0⟩)) (by simp; omega) ?_
  rintro ok u₈ a₈ ⟨k1, k2, -⟩
  rw [t1, Nat.add_sub_cancel] at f1 f3
  refine hC.bind (join_holds hC (a₈.fits (a₇.fits f2)) (by simp only [lanes]; omega) (by simp only [lanes]; omega)
    (by simp only [lanes, f1]; omega)) (by simp; omega) ?_
  rintro ν u₉ a₉ ⟨n1, n2⟩
  refine hC.bind (join_holds hC (a₉.fits (a₈.fits g2)) (by simp only [lanes]; omega) (by simp only [lanes]; omega)
    (by simp only [lanes, g1, e1]; omega)) (by simp; omega) ?_
  rintro chosen v a₀ ⟨p1, p2⟩
  rw [f1] at n1 n2
  rw [g1, e1] at p1 p2
  have b₈ := hC.next a₉ a₀
  have b₇ := hC.next a₈ b₈
  have b₆ := hC.next a₇ b₇
  have b₅ := hC.next a₆ b₆
  have b₄ := hC.next a₅ b₅
  have b₃ := hC.next a₄ b₄
  have b₁ := hC.next a₂ (hC.next a₃ b₃)
  have tot (ag : V.Agrees v) (a) (ha : a < n) (e) (he : e ≤ (shape kind).slots) : row V totals a e = (layoutOf kind).total (φ a) e := by
    rw [t3 (b₄.agrees ag) a ha e (by omega), (o4 (b₃.agrees ag) a ha).1 e he]
  have nu (ag : V.Agrees v) (a) (ha : a < n) (j) (hj : j < (shape kind).slots) : row V filled a j = (layoutOf kind).nu (φ a) j := by
    rw [f3 (b₆.agrees ag) a ha j hj, Layout.nu, l3]
    exact sum_congr rfl fun e he => tot ag a ha e (mem_Ioc.1 he).2
  refine (next counts before ok ν chosen v ((hC.next a₁ b₁).mono (by simp; omega)) ⟨⟨c1, b₁.fits c2, fun ag => leaf (b₁.agrees ag)⟩,
    ⟨b₃.has o2, fun ag a ha fine b hb e he => ((o4 (b₃.agrees ag) a ha).2 fine b hb e he).1⟩, ⟨b₈.fits k1, fun ag a ha => ?_⟩,
    ⟨a₀.has n1, fun ag a ha j hj => by rw [n2 (a₀.agrees ag) j hj a ha, nu ag a ha j hj]⟩, p1, fun ag a ha fine j hj i hi => ?_⟩).more
    (by simp; omega)
  · show V.value ok a = _
    rw [k2 (b₈.agrees ag) a ha, ← ok_eq, ← tot ag a ha 0 (by omega), ← nu ag a ha 0 (by omega)]
    simp [row]
  · obtain ⟨b, hb, rfl⟩ := position_onto kind hi
    have : upto (row V cut ((shape kind).position b * n + a)) j = (layoutOf kind).sel (φ a) j b := by
      rw [Layout.sel, upto, upto, upto, ← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      have he : e < (shape kind).slots := by have := mem_range.1 he; omega
      rw [e3 (b₅.agrees ag) _ (lt ha hb) e he, ((o4 (b₃.agrees ag) a ha).2 fine b hb e he).2]
    rw [p2 ag j hj _ (lt ha hb), g3 (b₇.agrees ag) _ (lt ha hb) j (by omega), this, sel_eq fine (by omega) (by omega)]
    refine if_congr ⟨congrArg _, position_inj kind hb (l5 ▸ spot_block (by omega))⟩ rfl rfl

end Refine.Yedoma.Proof.Sorting
