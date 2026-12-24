import Refine.Yedoma.Proof.Sorting.Up
/-! # Step 3: the offsets of nodes, from the root down -/
namespace Refine.Yedoma.Proof.Sorting
open Finset yedoma
open _root_.ExactSeeds.Sorter (Row conv prefixes node ones blocks)
open _root_.ExactSeeds.Proof.Sorter
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k r d L : ℕ} {φ : ℕ → Row}

theorem conv_upto {cap N M e : ℕ} {a : Row} (h : ∀ e ≤ cap, a e = just N e) (he : e ≤ cap) : conv cap a (just M) e = just (N + M) e := by
  rw [conv, if_pos he, sum_congr rfl fun i hi => by rw [h i (by have := mem_range.1 hi; omega)], sum_only_mul _ _ fun i => just M (e - i)]
  simp only [«only», mem_range]
  split_ifs <;> first | rfl | omega

theorem entries_holds (hC : Units G V L) {all : List (Counts W)} {zeros : W} {O Z len : ℕ} (h : ∀ x ∈ all, Ok V u x ∧ x.outer = O)
    (hz : V.Is u zeros Z 0) (hZ : O ≤ Z) (h1 : len ≤ 32) (h2 : all.length ≤ 6) (h3 : all.length * O ≤ 2 ^ 14) :
    V.Gives 1 u (G.concat (Counts.entries all len zeros)) fun w u' => V.Has u' w (len * (all.length * O)) ∧
      (V.Agrees u' → ∀ e < len, ∀ k (h : k < all.length), ∀ o < O, V.val w (e * (all.length * O) + (k * O + o)) = rowAt V all[k] o e) := by
  have en (x) (hx : x ∈ all) (e) := (h x hx).1.entry hz (by rw [(h x hx).2]; exact hZ) (Nat.zero_le _) e
  have size (e) (x) (hx : x ∈ all) : (x.entry e 0 zeros).2.2 = O := by rw [(en x hx e).1, (h x hx).2, Nat.sub_zero]
  have tot : total (Counts.entries all len zeros) = len * (all.length * O) := by
    rw [Counts.entries, total_flatMap fun e _ => total_map (size e), List.length_range]
  have := Nat.mul_le_mul h1 h3
  have := Nat.mul_le_mul h1 h2
  refine (hC.concat u _ ?_ (by rw [← total, tot, lanes]; omega) ?_).imp fun w u' l hw => ⟨tot ▸ hw.1, fun ag e he k hk o ho => ?_⟩
  · simp [Counts.entries, List.length_flatMap, lanes]; omega
  · intro x hx
    simp only [Counts.entries, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨e, -, c, hc, rfl⟩ := hx
    exact (en c hc e).2.1
  · rw [hw.2 ag _ (by rw [← total, tot]; exact lane_lt he (lane_lt hk ho)), Counts.entries,
      joined_flatMap _ (fun e _ => total_map (size e)) (by simpa using he) (lane_lt hk ho), joined_map _ (size _) hk ho]
    simpa using (en _ (List.getElem_mem hk) e).2.2 (l.agrees ag) o (by rw [(h _ (List.getElem_mem hk)).2]; omega)

theorem spread_holds (hC : Units G V L) {nodes : Counts W} {l : List (Counts W)} {cap O Z : ℕ} {first : Bool} {zeros : W} (hn : Ok V u nodes)
    (ho : nodes.outer = O) (hl : ∀ x ∈ l, Ok V u x ∧ x.outer = O) (h2 : 2 ≤ l.length) (h6 : l.length ≤ 6) (hc : cap ≤ 31)
    (hz : V.Is u zeros Z 0) (hZ : O ≤ Z) (hO : l.length * O ≤ 2 ^ 14) (hk : 1152 * O ≤ k * unit L) :
    V.Gives ((l.length - 1) * (k + 1) + 1) u (G.spread nodes l cap first zeros) fun c u' => Ok V u' c ∧ c.outer = l.length * O ∧ c.len ≤ cap + 1 ∧
      (V.Agrees u' → ∀ o < O, ∀ N (M : ℕ → ℕ), (∀ e ≤ cap, rowAt V nodes o e = just N e) → (first → N = 0) → M 0 = 0 → Monotone M →
        (∀ k (h : k < l.length), rowAt V l[k] o = just (M (k + 1))) →
        ∀ k < l.length, ∀ e ≤ cap, rowAt V c (k * O + o) e = just (N + M k) e) := by
  unfold Gates.spread
  refine hC.bind (hC.mapM (k := k + 1) (fun i x u' => Ok V u' x ∧ x.outer = O ∧ ∀ h : i < l.length, if first then x = l[i] else
      x.len = min cap (nodes.len + l[i].len - 2) + 1 ∧ V.Each u' O fun o => rowAt V x o = conv cap (rowAt V nodes o) (rowAt V l[i] o))
      ?_ ?_) (by simp) ?_
  · rintro i x u u' k hl ⟨a, b, c⟩
    refine ⟨a.later hl, b, fun h => ?_⟩
    have := c h
    split_ifs at this ⊢
    exacts [this, ⟨this.1, hl.each this.2⟩]
  · intro i hi u' hl'
    rw [List.getElem_dropLast]
    obtain ⟨a, b⟩ := hl (l[i]'(by simp at hi; omega)) (by simp)
    split_ifs
    · exact hC.pure ⟨a.later hl', b, fun _ => rfl⟩
    · exact (convolve_holds hC (hn.later hl') (a.later hl') (by rw [b, ho]) hc (ho ▸ hk)).imp fun x _ _ h =>
        ⟨h.1, h.2.1.trans ho, fun _ => ⟨h.2.2.2.1, ho ▸ h.2.2.2.2⟩⟩
  rintro rest u' hl' ⟨len, each⟩
  simp only [List.length_dropLast] at len
  refine hC.bind (k₁ := 0) (hC.entry (by simp)) (by omega) ?_
  rintro last _ _ ⟨hlast, rfl⟩
  have e : last = rest[l.length - 2] := by
    rw [hlast]; simp only [List.length_cons, len, show l.length - 1 + 1 - 1 = l.length - 2 + 1 by omega, List.getElem_cons_succ]
  have lenAll : (nodes :: rest).length = l.length := by simp [len]; omega
  have okLast := (each (l.length - 2) (by omega)).1.len
  have := hn.outer
  refine hC.bind (entries_holds hC (O := O) (len := min (cap + 1) last.len) ?_ (hl'.is hz) hZ (by omega) (by omega) (by rw [lenAll]; exact hO))
    (by simp) ?_
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hn.later hl', ho⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨(each i hi).1, (each i hi).2.1⟩
  rintro w u'' hl'' ⟨has, val⟩
  rw [lenAll] at has
  have hO' : nodes.outer * l.length = l.length * O := by rw [ho, Nat.mul_comm]
  have : 0 < l.length * O := Nat.mul_pos (by omega) (by omega)
  refine hC.pure ⟨ok_whole (hO' ▸ has) (by rw [e]; omega) (by omega), hO', by simp [Counts.whole], ?_⟩
  intro ag o hoo N M hN hf h0 mono hM k hk x hx
  have rows (i) (hi : i < rest.length) (y) (hy : y ≤ cap) : rowAt V rest[i] o y = just (N + M (i + 1)) y := by
    have := (each i hi).2.2 (by omega)
    split_ifs at this with c
    · rw [this, hM, hf c, Nat.zero_add]
    · rw [this.2 (hl''.agrees ag) o hoo, hM, conv_upto hN hy]
  rw [rowAt_whole, hO']
  split_ifs with hlen
  · have := val ag x hlen k (by omega) o hoo
    rw [← lenAll, this]
    cases k with
    | zero => simpa [h0] using hN x hx
    | succ k => exact rows k (by omega) x hx
  · have hk' : M k ≤ M (l.length - 2 + 1) := mono (by omega)
    have top := rowAt_lt (V := V) (c := l[l.length - 2]) (o := o) (e := M (l.length - 2 + 1)) (by rw [hM]; simp [«only»])
    have := (each (l.length - 2) (by omega)).2.2 (by omega)
    rw [← e] at this
    refine (if_neg ?_).symm
    split_ifs at this with c
    · rw [hf c]; rw [← this] at top; omega
    · by_cases hN' : N ≤ cap
      · have := rowAt_lt (V := V) (c := nodes) (o := o) (e := N) (by rw [hN N hN']; simp [«only»])
        omega
      · omega

/-- c holds the offsets of the nodes of level i under child r of the root, in its entries under top. -/
def Offsets (V : Reading σ W S) (u : V.World) (kind : profile.Kind) (n r : ℕ) (φ : ℕ → Row) (top i : ℕ) (c : Counts W) : Prop :=
  let s := shape kind
  Ok V u c ∧ c.outer = width s i * n ∧ (V.Agrees u → ∀ a < n, Fine (layoutOf kind) (φ a) → ∀ v < width s i, ∀ e < top,
    rowAt V c (pos (fansFrom s i) v * n + a) e = just (ones (φ a) (8 * blocks (lowerLevels s i) * (r * width s i + v))) e)
theorem Offsets.later {kind top i c t} (h : Offsets V u kind n r φ top i c) (l : V.Later k t u u') : Offsets V u' kind n r φ top i c :=
  ⟨h.1.later l, h.2.1, fun a => h.2.2 (l.agrees a)⟩

theorem good_down {kind : profile.Kind} {φ : Row} (h : Fine (layoutOf kind) φ) (hr : r < (shape kind).wide) :
    ∀ t i, i + t = (shape kind).levels → ∀ v < width (shape kind) i,
      Good (layoutOf kind).block φ (lowerLevels (shape kind) i) (r * width (shape kind) i + v)
  | 0, i, e, v, hv => by
    obtain rfl : i = (shape kind).levels := by omega
    rw [width_top] at hv ⊢
    obtain ⟨l1, -, -, l4, -⟩ := layout_facts kind
    have := (h r (by omega)).1
    rwa [l1, ← Nat.mul_one r, ← Nat.add_zero (r * 1), ← show v = 0 by omega] at this
  | t + 1, i, e, v, hv => by
    have hw := width_cons kind (show i < _ by omega)
    have f := (level_facts kind i (by omega)).1
    have := (good_down h hr t (i + 1) (by omega) (v / (shape kind).fans[i]!) (Nat.div_lt_of_lt_mul (hw ▸ hv))).1
      (v % (shape kind).fans[i]!) (Nat.mod_lt _ (by omega))
    rwa [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod, ← Nat.mul_assoc, Nat.mul_comm _ r, Nat.mul_assoc, ← hw] at this

/-- Entries above the cap are zero, since the offset is at most the cap. -/
theorem Offsets.all {kind : profile.Kind} {i : ℕ} {c : Counts W} (hr : r < (shape kind).wide) (hi : i ≤ (shape kind).levels)
    (h : Offsets V u kind n r φ (min ((shape kind).slots - 1) (shape kind).prefixes[r]! + 1) i c)
    (hl : c.len ≤ min ((shape kind).slots - 1) (shape kind).prefixes[r]! + 1) : Offsets V u kind n r φ (shape kind).slots i c := by
  refine ⟨h.1, h.2.1, fun ag a ha fine v hv e he => ?_⟩
  by_cases c' : e < min ((shape kind).slots - 1) (shape kind).prefixes[r]! + 1
  · exact h.2.2 ag a ha fine v hv e c'
  · obtain ⟨l1, -, -, l4, -, l6⟩ := layout_facts kind
    have := (fine r (by omega)).2
    rw [l6 r hr, l1] at this
    have top := (width_facts kind _ le_rfl).2.2.1
    rw [width_top, Nat.mul_one] at top
    have le : ones (φ a) (8 * blocks (lowerLevels (shape kind) i) * (r * width (shape kind) i + v)) ≤
        ones (φ a) (8 * blocks (lowerLevels (shape kind) (shape kind).levels) * (r + 1)) := by
      refine ones_mono _ ?_
      rw [top, ← (width_facts kind i hi).2.2.1, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      rw [Nat.mul_add, Nat.mul_comm _ r]; omega
    rw [rowAt, if_neg (by omega), just, «only», if_neg (by omega)]

theorem downward_holds (hC : Units G V L) {kind : profile.Kind} {start stop : Counts W} {ls : List (List (Counts W))} {zeros : W}
    (hn : n ≤ 64) (hr : r < (shape kind).wide) (hs : Offsets V u kind n r φ 64 (shape kind).levels start)
    (hl : ls.length = (shape kind).levels ∧ ∀ j (h : j < ls.length), Level V u (shape kind) n r (fun a => (layoutOf kind).leaf (φ a)) j ls[j])
    (hz : V.Is u zeros ((shape kind).blocks * n) 0) (hd : 1152 * n ≤ d * unit L) :
    V.Gives (d * width (shape kind) 0 + 10) u (G.downward (shape kind) r start stop ls zeros) fun out u' => out.length = (shape kind).levels + 1 ∧ out[0]? = some stop ∧
      ∀ i < (shape kind).levels, ∃ c, out[(shape kind).levels - i]? = some c ∧ Offsets V u' kind n r φ (shape kind).slots i c := by
  unfold Gates.downward
  obtain ⟨s1, -, s3, -, -, s6, -, s8, -⟩ := shape_numbers kind
  generalize hcap : min ((shape kind).slots - 1) (shape kind).prefixes[r]! = cap
  have hc : cap ≤ 25 := by omega
  have price : ∑ t ∈ range (List.range (shape kind).levels).length, (((shape kind).fans[(shape kind).levels - 1 - t]! - 1) *
      (d * width (shape kind) ((shape kind).levels - 1 - t + 1) + 1) + 1) ≤ d * width (shape kind) 0 + 10 := by
    have := levels_price kind d
    rw [List.length_range, sum_add_distrib, sum_range_reflect fun i => ((shape kind).fans[i]! - 1) * (d * width (shape kind) (i + 1) + 1),
      sum_const, card_range, smul_eq_mul]
    omega
  refine hC.map (((hC.foldlM' (fun t (x : Counts W × List (Counts W)) u' => Offsets V u' kind n r φ (cap + 1) ((shape kind).levels - t) x.1 ∧
      x.2.length = t + 1 ∧ x.2[0]? = some stop ∧ ∀ i < (shape kind).levels, (shape kind).levels - t ≤ i →
        ∃ c, x.2[(shape kind).levels - i]? = some c ∧ Offsets V u' kind n r φ (shape kind).slots i c)
      (fun t => ((shape kind).fans[(shape kind).levels - 1 - t]! - 1) * (d * width (shape kind) ((shape kind).levels - 1 - t + 1) + 1) + 1)
      ⟨⟨hs.1, hs.2.1, fun ag a ha f v hv e he => hs.2.2 ag a ha f v hv e (by omega)⟩, rfl, rfl, by omega⟩ ?_).more price).imp
      fun x u' _ h => ⟨by simpa using h.2.1, h.2.2.1, fun i hi => h.2.2.2 i hi (by simp)⟩)
  rintro t ht ⟨c, out⟩ u' hl' ⟨⟨c1, c2, c3⟩, len, head, old⟩
  simp only [List.length_range] at ht
  simp only [List.getElem_range] at *
  obtain ⟨j, hj⟩ : ∃ j, (shape kind).levels - 1 - t = j := ⟨_, rfl⟩
  rw [show (shape kind).levels - t = j + 1 by omega] at c2 c3 old
  rw [show (shape kind).levels - (t + 1) = j by omega, hj, getElem!_pos ls j (by omega)]
  have hjl : j < (shape kind).levels := by omega
  obtain ⟨l1, l2⟩ := (hl.2 j (by omega)).later hl'
  obtain ⟨f1, f2, -⟩ := level_facts kind j hjl
  have hw := width_cons kind hjl
  obtain ⟨w1, w2, w3, -⟩ := width_facts kind j hjl.le
  have hO : ls[j].length * (width (shape kind) (j + 1) * n) = width (shape kind) j * n := by rw [l1, hw, Nat.mul_assoc]
  have := Nat.mul_le_mul w2 hn
  refine hC.bind (spread_holds hC c1 c2 (fun x hx => ?_) (by omega) (by omega) (by omega) (hl'.is hz) ?_ (by omega) (priced hd _)) (by rw [l1]) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨(l2 i hi).1, (l2 i hi).2.1⟩
  · refine Nat.mul_le_mul_right _ ?_
    obtain ⟨-, -, w, -⟩ := width_facts kind (j + 1) hjl
    have := Nat.le_mul_of_pos_left (width (shape kind) 0) (show 0 < (shape kind).wide by omega)
    have := Nat.le_mul_of_pos_left (width (shape kind) (j + 1)) (show 0 < blocks (lowerLevels (shape kind) (j + 1)) from
      Nat.pos_of_mul_pos_right (w ▸ (width_facts kind 0 (by omega)).1))
    omega
  rintro x u'' hl'' ⟨x1, x2, x3, x4⟩
  have new : Offsets V u'' kind n r φ (cap + 1) j x := by
    refine ⟨x1, x2.trans hO, fun ag a ha fine v hv e he => ?_⟩
    generalize hm : (shape kind).fans[j]! = m at *
    have hv' : v / m < width (shape kind) (j + 1) := Nat.div_lt_of_lt_mul (hw ▸ hv)
    have hk : v % m < (shape kind).fans[j]! := hm ▸ Nat.mod_lt _ (by omega)
    have good := good_down fine hr _ (j + 1) (Nat.add_sub_cancel' hjl) _ hv'
    rw [lowerLevels, hm] at good
    have := x4 ag _ (pos_lane hjl ha (v := v / m)) _
      (fun k => span (φ a) (8 * blocks (lowerLevels (shape kind) j) * (m * (r * width (shape kind) (j + 1) + v / m))) (8 * blocks (lowerLevels (shape kind) j) * k))
      (fun e he => c3 (hl''.agrees ag) a ha fine _ hv' e (by omega)) (fun h => ?_) (span_zero _ _)
      (fun _ _ h => span_mono _ _ (Nat.mul_le_mul_left _ h)) (fun k hk => ?_) (v % m) (by omega) e (by omega)
    · rw [← pos_child hjl hk, hm, Nat.div_add_mod] at this
      rw [this, lowerLevels, hm, blocks_cons, show 8 * (m * blocks (lowerLevels (shape kind) j)) * (r * width (shape kind) (j + 1) + v / m) =
        8 * blocks (lowerLevels (shape kind) j) * (m * (r * width (shape kind) (j + 1) + v / m)) by ring, ← ones_span, ← Nat.mul_add, hw]
      congr 3
      rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod]; ring
    · have h : r + t = 0 := by simpa using h
      rw [show j + 1 = (shape kind).levels by omega, width_top] at hv'
      rw [show r = 0 by omega, Nat.lt_one_iff.1 hv']
      simp [ones_zero]
    · rw [(l2 k hk).2.2 (hl''.agrees ag) a ha _ hv']
      exact prefix_good good (by omega)
  refine hC.pure ⟨new, by simp [len], by rw [List.getElem?_append_left (by omega)]; exact head, fun i hi hji => ?_⟩
  by_cases e : i = j
  · subst e
    exact ⟨x, by rw [List.getElem?_append_right (by omega)]; simp [show (shape kind).levels - i - out.length = 0 by omega],
      Offsets.all hr hi.le (hcap ▸ new) (hcap ▸ x3)⟩
  · obtain ⟨y, y1, y2⟩ := old i hi (by omega)
    exact ⟨y, by rw [List.getElem?_append_left (by omega)]; exact y1, y2.later hl''⟩
end Refine.Yedoma.Proof.Sorting
