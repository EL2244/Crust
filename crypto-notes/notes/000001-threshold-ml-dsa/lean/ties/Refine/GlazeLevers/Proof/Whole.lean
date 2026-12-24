import Refine.GlazeLevers.Statement.Whole
import Refine.GlazeLevers.Proof.Program
import Refine.GlazeLevers.Proof.Layout
import Refine.GlazeLevers.Proof.Coin.Honest
import Refine.GlazeLevers.Proof.Lanes.Weighed
/-! # The rounds of honest parties reach the record -/
noncomputable section
namespace Refine.GlazeLevers.Whole
open Finset Classical
open Glaze (F)
open _root_.Glaze.Lasting (root)
open Program (together)

theorem square_true {L : Layout} {x y} (h : L.Multiplied x y) {s} (hs : s < 256 * L.samples) : y s = x s ^ 2 := by
  have b : s / 256 < L.samples := by omega
  have e : L.products[s / 256]! = (s / 256, s / 256) := by
    rw [Layout.products, List.getElem!_append_left _ _ _ (by simpa using b), getElem!_pos _ _ (by simpa using b)]; simp
  have := h (s / 256) (b.trans_le L.samples_le) (s % 256) (by omega)
  rw [e, Nat.div_add_mod] at this
  rw [this, sq]
theorem cross_true {L : Layout} (hL : L.Good) {x y} (h : L.Multiplied x y) {k s t} (hk : k < L.coins) (j : L.Joined s t) :
    y (L.cross k s t) = x (L.source k s) * x (L.source k t) := by
  obtain ⟨e, m⟩ := (Lay.apart L hL.1).2.2.2.2 k hk s t j
  have b := List.idxOf_lt_length_of_mem m
  have := h _ b (L.source k s % 256) (by omega)
  rw [getElem!_pos L.products _ b, List.getElem_idxOf] at this
  rw [Layout.cross, this, Nat.div_add_mod, e, Nat.div_add_mod]
theorem flat_at (n e : ℕ) (f : ℕ → List F) (hf : ∀ w, (f w).length = e) {w i} (hw : w < n) (hi : i < e) : ((List.range n).flatMap f)[w * e + i]! = (f w)[i]! := by
  have len (n) : ((List.range n).flatMap f).length = n * e := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, hf, Nat.succ_mul]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with u | rfl
    · have : w * e + i < n * e := GlazeLasting.Coin.cell_lt u hi
      rw [List.getElem!_append_left _ _ _ (by rw [len]; exact this), ih u]
    · rw [List.getElem!_append_right _ _ _ (by rw [len]; omega), len, Nat.add_sub_cancel_left]
theorem steps {n} (o : Fin n) (p : Fin n → Program) {L : Layout} {far} {ρ₀ : Record} (hL : L.Good) (hf : ρ₀.Fits L)
    (h0 : ∀ i, (p i).L = L ∧ (p i).far = far ∧ (p i).round = 0 ∧ (p i).record = ρ₀) {w} (hw : w < L.per) : ∀ r ≤ L.rounds + 1, ∃ ρ : Record,
    ρ.squares = ρ₀.squares ∧ ρ.Fits L ∧ (∀ i, let s := together^[r] p i; s.L = L ∧ s.far = far ∧ s.atom = (p i).atom ∧ s.round = r ∧ s.record = ρ) ∧
    ∀ k < r, ∀ j < L.each k, ρ.t L w (L.served k + j) = (L.opens far (∑ i, (p i).atom w) (ρ₀.q L w) (ρ.t L w) k)[j]! := by
  intro r hr
  induction r with
  | zero => exact ⟨ρ₀, rfl, hf, fun i => ⟨(h0 i).1, (h0 i).2.1, rfl, (h0 i).2.2.1, (h0 i).2.2.2⟩, nofun⟩
  | succ r ih =>
    obtain ⟨ρ, e5, e6, hs, ht⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize together^[r] p = s at *
    have q (w) : ρ.q L w = ρ₀.q L w := by funext i; simp only [Record.q, e5]
    have nx (i) : (s i).next.getD [] = (List.range L.per).flatMap fun w => L.opens far ((p i).atom w) (ρ₀.q L w) (ρ.t L w) r := by
      obtain ⟨e1, e2, e3, e4, e7⟩ := hs i
      rw [Program.next, if_neg (by rw [e1, e4]; omega)]; simp only [Option.getD_some, e1, e2, e3, e4, e7, q]
    obtain ⟨e1, -, -, e4, e7⟩ := hs o
    have tk (j) (hj : j ≤ L.masks) := Coin.take_t (s := s o) ((List.range (L.openings r)).map (summed fun j => (s j).next.getD [])) (by rw [e1, e7]; exact e6)
      (k := w) (j := j) (e1 ▸ hw) (e1 ▸ hj)
    simp only [e1, e4, e7] at tk
    generalize hρ : ((s o).take ((List.range (L.openings r)).map (summed fun j => (s j).next.getD []))).record = ρ' at tk
    have mono : ∀ k ≤ r, ∀ m, m ≤ k → L.served m ≤ L.served k := fun k hk m hm => by
      induction hm with
      | refl => rfl
      | step _ ih => exact (ih (by omega)).trans (by rw [Layout.served_succ (by omega)]; omega)
    have sq : ρ'.squares = ρ.squares ∧ ρ'.opened.length = ρ.opened.length := by rw [← hρ]; simp [Program.take, e7]
    refine ⟨ρ', sq.1.trans e5, ⟨sq.1 ▸ e6.1, sq.2 ▸ e6.2⟩, fun i => ?_, fun k hk j hj => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hs i
      refine ⟨a1, a2, a3, by simp [together, Program.take, a4], ?_⟩
      rw [← hρ]; simp only [together, Program.take, a1, a4, a5, e1, e4, e7]
    have same : L.opens far (∑ i, (p i).atom w) (ρ₀.q L w) (ρ'.t L w) k = L.opens far (∑ i, (p i).atom w) (ρ₀.q L w) (ρ.t L w) k := by
      unfold Layout.opens
      rw [L.cells_congr far _ _ _ hL (by omega) fun i hi => ?_]
      have := mono r le_rfl k (by omega); have := Layout.served_le (L := L) r
      exact (tk i (by omega)).trans (if_neg (by omega))
    rw [same]
    have se := Layout.served_each (L := L) (r := k) (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with u | rfl
    · have := mono r le_rfl (k + 1) u
      rw [Layout.served_succ (by omega)] at this
      have hj' := hj
      rw [Layout.each, if_pos (by omega)] at hj'
      exact ((tk _ (by omega)).trans (if_neg (by omega))).trans (ht k u j hj)
    · refine (tk _ (by omega)).trans ((if_pos (by omega)).trans ?_)
      have lt : w * L.each k + j < L.openings k := GlazeLasting.Coin.cell_lt hw hj
      rw [Nat.add_sub_cancel_left, getElem!_pos _ _ (by simpa using lt), List.getElem_map, List.getElem_range, summed,
        sum_congr rfl fun i _ => by rw [nx, flat_at _ _ _ (fun w => L.opens_length _ _ _ _ hL k) hw hj]]
      have := (Program.linear L far (ρ₀.q L w) (ρ.t L w) hL.1 hL.2).1 n (fun i => (p i).atom w) k j
      simp only [List.getD_eq_getElem?_getD] at this
      simp only [List.getElem!_eq_getElem?_getD]; exact this

theorem joined : Program.Joined := by
  intro L far b n x y o p h1 h2 hb h hs i w hw k a
  have hL : L.Good := ⟨h1, h2⟩
  have hk : k < L.coins := Layout.coin_lt hb hw
  set Q := (L.squarePlaces b).map (summed y) with hQ
  have st (i) : Q.length = L.per * L.sources ∧ (∀ z ∈ Q, z ≠ 0 ∧ IsSquare z) ∧ p i = ⟨L, far, b, x i, y i, i = o, 0, Q, .replicate (L.per * (L.masks + 1)) 0⟩ := by
    have := hs i
    unfold Program.start GlazeLasting.need at this
    split at this
    swap; · cases this
    split at this
    swap; · cases this
    rename_i len ok
    exact ⟨len, ok, (Except.ok.inj this).symm⟩
  obtain ⟨len, ok, -⟩ := st o
  obtain ⟨ρ, -, -, hr, ht⟩ := steps o p (L := L) (far := far) (ρ₀ := ⟨Q, .replicate (L.per * (L.masks + 1)) 0⟩) hL ⟨len, by simp⟩
    (fun i => by rw [(st i).2.2]; exact ⟨rfl, rfl, rfl, rfl⟩) hw _ le_rfl
  rw [(hr i).2.2.2.2]
  set A : ℕ → F := ∑ i, (p i).atom w with hA
  set q := Record.q ⟨Q, .replicate (L.per * (L.masks + 1)) 0⟩ L w with hq0
  have at' (z) : A z = ∑ i, Program.atom ⟨L, far, b, x i, y i, i = o, 0, Q, .replicate (L.per * (L.masks + 1)) 0⟩ w z := by
    rw [hA, Finset.sum_apply]; exact sum_congr rfl fun i _ => by rw [(st i).2.2]
  have low (z) (hz : z ≤ L.squares) : A z = a z := by
    rw [at']; exact sum_congr rfl fun i _ => if_pos (by unfold Layout.one; exact Nat.lt_succ_of_le hz)
  have so : L.squares = L.sources + L.masks := rfl
  have c : L.crossed = L.one + 1 + L.masks := rfl
  have on : L.one = L.squares + 1 := rfl
  have qq (z) (hz : z < L.sources) : w * L.sources + z < Q.length ∧ q z = summed y (L.source k z) := by
    have lt : w * L.sources + z < L.per * L.sources := GlazeLasting.Coin.cell_lt hw hz
    refine ⟨by omega, ?_⟩
    simp only [hq0, Record.q, hQ, Nat.mod_eq_of_lt hw, Layout.squarePlaces, List.map_map]
    rw [getElem!_pos _ _ (by simpa using lt)]
    have d : (w * L.sources + z) / L.sources = w := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hz, Nat.zero_add]
    have m : (w * L.sources + z) % L.sources = z := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
    simp [d, m, k]
  have hq (z) (hz : z < L.sources) : q z = A z ^ 2 := by
    rw [(qq z hz).2, low z (by omega), square_true h (hL.source_lt hk (by omega))]
  have H := Program.honest L far A q (ρ.t L w) h1 h2
    (by rw [at']; simp [Program.atom])
    (fun m hm => by
      rw [low (L.sources + m) (by omega), ← square_true h (hL.source_lt hk (by omega)), at']
      refine sum_congr rfl fun i _ => ?_
      simp only [Program.atom]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show L.one + 1 + m - L.one - 1 = m by omega])
    (fun z hz => by
      have mem : L.crosses[z]! ∈ L.crosses := by rw [getElem!_pos L.crosses z hz]; exact List.getElem_mem _
      obtain ⟨b1, b2, -⟩ := hL.crosses.2.2 _ mem
      rw [low L.crosses[z]!.1 (by omega), low L.crosses[z]!.2.1 (by omega), ← cross_true hL h hk (Layout.cross_joined mem), at']
      refine sum_congr rfl fun i _ => ?_
      simp only [Program.atom]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left])
    (fun z hz => ⟨fun e => by
      have := (ok (q z) (by simp only [hq0, Record.q, Nat.mod_eq_of_lt hw]; rw [getElem!_pos Q _ (qq z hz).1]; exact List.getElem_mem _)).1
      rw [hq z hz, e] at this; simp at this, hq z hz⟩)
    (fun j hj => by
      have find : ∀ r ≤ L.rounds, j < L.served r + L.each r → ∃ k ≤ r, ∃ i < L.each k, j = L.served k + i := fun r hr => by
        induction r with
        | zero => exact fun h => ⟨0, le_rfl, j, by simpa [Layout.served_zero] using h, by simp [Layout.served_zero]⟩
        | succ r ih =>
          intro h
          by_cases u : j < L.served (r + 1)
          · obtain ⟨k, h1, h2⟩ := ih (by omega) (by rwa [Layout.each, if_pos (by omega), ← Layout.served_succ (by omega)])
            exact ⟨k, by omega, h2⟩
          · exact ⟨r + 1, le_rfl, j - L.served (r + 1), by omega, by omega⟩
      obtain ⟨k, hk, i, hi, rfl⟩ := find _ le_rfl (by rw [Layout.served_of_le le_rfl, Layout.each, if_neg (lt_irrefl _)]; omega)
      rw [Program.run, Coin.opened_at hL hk hi]; exact ht k (by omega) i hi)
  have md : k % L.per = w % L.per := by rw [show k = w + b * L.per from Nat.add_comm _ _, Nat.add_mul_mod_self_right]
  have : ρ.last L k = ρ.t L w L.masks := by simp only [Record.last, Record.t, md]
  rw [this, H, low _ le_rfl]
  congr 1
  unfold Layout.score GlazeLasting.Layout.score
  have eb (z) (hz : z < L.sources) : decide (root (q z) = A z) = decide (root (a z ^ 2) = a z) := by rw [hq z hz, low z (by omega)]
  have gen (l : List ℕ) (hl : ∀ z ∈ l, z < L.sources) : l.takeWhile (fun z => decide (root (q z) = A z)) = l.takeWhile (fun z => decide (root (a z ^ 2) = a z)) := by
    induction l with
    | nil => rfl
    | cons u l ih => rw [List.takeWhile_cons, List.takeWhile_cons, eb u (hl u (by simp)), ih fun i hi => hl i (by simp [hi])]
  dsimp only
  rw [gen _ fun i hi => by have := List.mem_range.1 hi; unfold Layout.sources; omega,
    sum_congr rfl fun e he => by rw [eb (L.chain + e) (by have := mem_range.1 he; unfold Layout.sources; omega)]]

theorem spared : Program.Spared := by
  intro L n x y h1 h2 h g hg l hl
  have hL : L.Good := ⟨h1, h2⟩
  have lt : 5 * g + l < 5 * L.groups := by omega
  rw [summed, sum_congr rfl fun i _ => by
    rw [Layout.spareSums, getElem!_pos _ _ (by simpa using lt), List.getElem_map, List.getElem_range, show (5 * g + l) / 5 = g by omega, show (5 * g + l) % 5 = l by omega],
    sum_sub_distrib, sum_comm]
  congr 1
  exact sum_congr rfl fun i hi => by rw [← mul_sum, ← square_true h (hL.spare_lt hg hl (mem_range.1 hi).le)]; rfl

theorem errorless : Program.Errorless := by
  intro L far ρ k a h1 h2 hq ht
  have hL : L.Good := ⟨h1, h2⟩
  have low (i) (hi : i ≤ L.squares) : L.truth a i = a i := if_pos (by unfold Layout.one; omega)
  have so : L.squares = L.sources + L.masks := rfl
  have c : L.crossed = L.one + 1 + L.masks := rfl
  have len := L.formulas_length far (ρ.q L k) (ρ.t L k) hL
  rw [← low _ le_rfl]
  refine Program.honest L far _ _ _ hL.1 hL.2 (by simp [Layout.truth]) (fun m hm => ?_) (fun z hz => ?_) (fun i hi => ?_) fun j hj => ?_
  · rw [low (L.sources + m) (by omega), Layout.truth, if_neg (by omega), if_neg (by omega), if_pos (by omega), show L.one + 1 + m - L.one - 1 = m by omega]
  · obtain ⟨b1, b2, -⟩ := hL.crosses.2.2 L.crosses[z]! (by rw [getElem!_pos L.crosses z hz]; exact List.getElem_mem _)
    rw [low L.crosses[z]!.1 (by omega), low L.crosses[z]!.2.1 (by omega), Layout.truth, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [low i (by omega)]
    obtain ⟨n, e⟩ := hq i hi
    exact ⟨fun z => n (by rw [z] at e; simpa using e), sub_eq_zero.1 e⟩
  · rw [(Program.linear L far _ _ hL.1 hL.2).2, getElem!_pos _ j (by rw [List.length_map]; omega), List.getElem_map, sub_eq_zero.1 (ht j hj), getElem!_pos _ j (by omega)]

theorem complete : Lanes.Complete := by
  intro H L far ρ k group view y x spare lambda link h1 h2 hy hq ht hs
  have hL : L.Good := ⟨h1, h2⟩
  intro l hl
  obtain ⟨w, -, e⟩ := (Lanes.weighed H L far ρ k group view y x spare lambda link hL.1 hy).2.2.2 l hl
  rw [e, hs l hl, sub_self, sum_eq_zero (s := range L.sources) fun s h => by rw [hq s (mem_range.1 h), sub_self, mul_zero],
    sum_eq_zero fun j h => ?_]; · simp
  have hj := mem_range.1 h
  have len := L.formulas_length far (ρ.q L k) (ρ.t L k) hL
  rw [ht j (by omega), (Program.linear L far _ _ hL.1 hL.2).2, getElem!_pos _ j (by rw [List.length_map]; omega), List.getElem_map, getElem!_pos _ j (by omega), sub_self, mul_zero]

theorem factors_below (L : Layout) (g w ω ω' : ℕ → F) (s : ℕ) (h : ∀ r < s, ω r = ω' r) :
    ∀ r < s, ∀ t, L.factors g w ω (r, t) = L.factors g w ω' (r, t) := by
  unfold Layout.factors
  generalize L.crosses.zipIdx = l
  suffices H : ∀ (c c' : ℕ × ℕ → F), (∀ r < s, ∀ t, c (r, t) = c' (r, t)) → ∀ r < s, ∀ t,
      (l.foldl (fun (c : ℕ × ℕ → F) (y : (ℕ × ℕ × ℕ) × ℕ) => Function.update c (y.1.1, y.1.2.1) ((g y.2 - 2 * ∑ r ∈ range y.1.1, w r * c (r, y.1.1) * c (r, y.1.2.1)) / (2 * (w y.1.1 * ω y.1.1)))) c) (r, t) =
      (l.foldl (fun (c : ℕ × ℕ → F) (y : (ℕ × ℕ × ℕ) × ℕ) => Function.update c (y.1.1, y.1.2.1) ((g y.2 - 2 * ∑ r ∈ range y.1.1, w r * c (r, y.1.1) * c (r, y.1.2.1)) / (2 * (w y.1.1 * ω' y.1.1)))) c') (r, t) from
    H 0 0 (fun _ _ _ => rfl)
  induction l with
  | nil => intro c c' e; exact e
  | cons y l ih =>
    intro c c' e
    simp only [List.foldl_cons]
    refine ih _ _ fun r hr t => ?_
    by_cases q : (r, t) = (y.1.1, y.1.2.1)
    · obtain ⟨q1, q2⟩ := Prod.mk.inj q
      rw [q, Function.update_self, Function.update_self, ← q1, h r hr]
      congr 3
      exact sum_congr rfl fun u hu => by rw [e u (by have := mem_range.1 hu; omega), e u (by have := mem_range.1 hu; omega)]
    · rw [Function.update_of_ne q, Function.update_of_ne q, e r hr]
theorem fixed : Lanes.Fixed := by
  intro L g w ω ω' s h
  have f := factors_below L g w ω ω' s h
  refine ⟨?_, fun r hr => ?_⟩
  · simp only [Layout.reduced, add_sub_cancel_left]
    exact sum_congr rfl fun u hu => by rw [f u (mem_range.1 hu)]
  · simp only [Layout.reduced, h r hr]
    congr 1
    exact sum_congr rfl fun u hu => by rw [f u (by have := mem_range.1 hu; omega)]

theorem fresh : Lanes.Fresh := by
  refine ⟨fun L p s hs t ht e => Lanes.place_inj p hs ht e, fun y L x spare df lam lk i hi => ?_⟩
  rw [getElem!_pos _ i (by simp [Lanes.claims]; omega), getElem!_pos (y.shares L x) i (by simpa [Lanes.shares] using hi)]
  simp [Lanes.claims, Lanes.shares, List.getElem_append_left, hi, GlazeLasting.Check.Claim.gap]

end Refine.GlazeLevers.Whole
