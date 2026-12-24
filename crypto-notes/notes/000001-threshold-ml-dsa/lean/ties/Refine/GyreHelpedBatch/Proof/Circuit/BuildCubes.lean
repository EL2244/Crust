import Refine.GyreHelpedBatch.Proof.Circuit.BuildBase
import Refine.GyreHelpedBatch.Proof.Circuit.Tools
/-! # Round 1: cubes, the sums of the range test and the tests' factors -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}

/-- The high and the low bits of a candidate. -/
def hi23 : List (Fin 23) := (List.finRange 23).drop 13
def lo23 : List (Fin 23) := (List.finRange 23).take 13
omit [Wide] in
theorem split23 : List.finRange 23 = lo23 ++ hi23 ∧ (List.finRange 23).rotate 13 = hi23 ++ lo23 ∧
    (∀ b ∈ lo23, ¬ 13 ≤ b.val) ∧ ∀ b ∈ hi23, 13 ≤ b.val := by decide
omit [Wide] in
theorem at_nat (h : Fix κ t A kid x) (n : ℕ) [n.AtLeastTwo] : At κ t (OfNat.ofNat n) = (n : Fq) := by
  rw [← at_const h.range.1 h.range.2 t (n : Fq)]; rfl
omit [Wide] in
theorem low_list (f : Fin 23 → Lin κ Fq) :
    ((List.finRange 23).map fun b => if 13 ≤ b.val then f b else 0) = lo23.map (fun _ => 0) ++ hi23.map f := by
  rw [split23.1, List.map_append, List.map_congr_left fun b hb => if_neg (split23.2.2.1 b hb),
    List.map_congr_left fun b hb => if_pos (split23.2.2.2 b hb)]
omit [Wide] in
theorem high_list (f : Fin 23 → (Fin κ → Fq) → Lin κ Fq) :
    (((List.finRange 23).rotate 13).map fun b => f b (if 13 ≤ b.val then 1 else -1)) =
      (hi23.map fun b => f b fun _ => 1) ++ lo23.map fun b => f b fun _ => -1 := by
  rw [split23.2.1, List.map_append]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun b hb => by rw [if_pos (split23.2.2.2 b hb)]; rfl)
    (List.map_congr_left fun b hb => by rw [if_neg (split23.2.2.1 b hb)]; rfl)
omit [Wide] in
theorem IsLin.start {s n} {c : Fq} {C : Fin κ → Fq} {l l' : List (Lin κ Fq)} (e : At κ t C = c)
    (hs : IsLin t s (0 + Lin.ofHeld c + Lin.total l + Lin.total l') n) : IsLin t s (Lin.ofPub C + Lin.total (l ++ l')) n :=
  hs.to (by simp) (by simp [e, add_assoc]) le_rfl
omit [Wide] in
theorem IsLin.zeros {X : Type} {s n} {c : Fq} {C : Fin κ → Fq} {l : List (Lin κ Fq)} (z : List X) (e : At κ t C = c)
    (hs : IsLin t s (0 + Lin.ofHeld c + Lin.total l) n) : IsLin t s (Lin.ofPub C + Lin.total (z.map (fun _ => 0) ++ l)) n :=
  hs.to (by simp) (by simp [e]) le_rfl
omit [Wide] in
theorem sum_low (h : Fix κ t A kid x) (c : Cand) {s n} (hs : IsLin t s ((0 : Lin κ Fq) + Lin.ofHeld ((296 : ℕ) : Fq) +
    Lin.total (hi23.map fun b => bitL τ an (c.bit b) fun _ => 1)) n) : IsLin t s (lin t τ an (.sum c 0)) n := by
  rw [lin, sums, if_pos rfl, low_list fun b => bitL τ an (c.bit b) 1]
  exact hs.zeros _ (at_nat h 296)
omit [Wide] in
theorem sum_high (h : Fix κ t A kid x) (c : Cand) {s n} (hs : IsLin t s ((0 : Lin κ Fq) + Lin.ofHeld ((941794 : ℕ) : Fq) +
    Lin.total (hi23.map fun b => bitL τ an (c.bit b) fun _ => 1) +
    Lin.total (lo23.map fun b => bitL τ an (c.bit b) fun _ => -1)) n) : IsLin t s (lin t τ an (.sum c 1)) n := by
  rw [lin, sums, if_neg (by decide), high_list fun b => bitL τ an (c.bit b)]
  exact hs.start (by rw [map_add, at_nat h, at_nat h, ← Nat.cast_add])
theorem both_sums (h : Inv t A kid τ an 1 0 x) (c : Cand) (j : Usize) (hj : j.val = ci c) {a b : shows.Show} {L L' : Lin κ Fq}
    (ha : IsLin t a L 0) (hb : IsLin t b L' 0) :
    circuit.Attempts.cubes_loop1_loop0 ⟨13#usize, circuit.WIDTH⟩ x j a b ⦃ a' b' =>
      (IsLin t a' (L + Lin.total (hi23.map fun b => bitL τ an (c.bit b) fun _ => 1)) 23 ∧ a'.kind = a.kind) ∧
      IsLin t b' (L' + Lin.total (hi23.map fun b => bitL τ an (c.bit b) fun _ => 1)) 23 ∧ b'.kind = b.kind ⦄ := by
  have := ci_lt c
  unfold circuit.Attempts.cubes_loop1_loop0
  refine list_loop _ hi23 Fin.val _ _ (by simp) (by rw [width_val]; rfl) (fun p (s : shows.Show × shows.Show) =>
    (IsLin t s.1 (L + Lin.total (p.map fun b => bitL τ an (c.bit b) fun _ => 1)) p.length ∧ s.1.kind = a.kind) ∧
    IsLin t s.2 (L' + Lin.total (p.map fun b => bitL τ an (c.bit b) fun _ => 1)) p.length ∧ s.2.kind = b.kind) _ _
    ⟨⟨ha.to (by simp) (by simp) le_rfl, rfl⟩, hb.to (by simp) (by simp) le_rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨u, w⟩ p d hp hi e ⟨⟨h1, k1⟩, h2, k2⟩
    have hl : p.length < 10 := by simpa [hi23] using hp.length_le
    have := d.2
    simp only [circuit.Attempts.cubes_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with width_mul j (by omega) as ⟨i1, e1⟩
    rw [width_val] at e1
    step as ⟨i2, e2⟩
    refine spec_bind (add_bit_spec h (by omega) h1 (by omega) (c.bit d) i2 (by rw [bi_cand]; scalar_tac) one_is) fun u' hu => ?_
    step with width_mul j (by omega) as ⟨i3, e3⟩
    rw [width_val] at e3
    step as ⟨i4, e4⟩
    refine spec_bind (add_bit_spec h (by omega) h2 (by omega) (c.bit d) i4 (by rw [bi_cand]; scalar_tac) one_is) fun w' hw => ?_
    rw [weight_cand] at hu hw
    exact (spec_ok _).2 ⟨(u', w'), rfl, by simpa using hu.1.snoc, hu.2.trans k1, by simpa using hw.1.snoc, hw.2.trans k2⟩
  · rintro it it' ⟨u, w⟩ e ⟨⟨h1, k1⟩, h2, k2⟩
    simp only [circuit.Attempts.cubes_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ⟨h1.to rfl rfl (by decide), k1⟩, h2.to rfl rfl (by decide), k2⟩
theorem less_low (h : Inv t A kid τ an 1 0 x) (c : Cand) (j : Usize) (hj : j.val = ci c) {a : shows.Show} {L : Lin κ Fq}
    (ha : IsLin t a L 23) : circuit.Attempts.cubes_loop1_loop1 ⟨0#usize, 13#usize⟩ x j a ⦃ a' =>
      IsLin t a' (L + Lin.total (lo23.map fun b => bitL τ an (c.bit b) fun _ => -1)) (2 ^ 20) ∧ a'.kind = a.kind ⦄ := by
  have := ci_lt c
  unfold circuit.Attempts.cubes_loop1_loop1
  refine list_loop _ lo23 Fin.val _ _ (by simp) rfl (fun p (s : shows.Show) =>
    IsLin t s (L + Lin.total (p.map fun b => bitL τ an (c.bit b) fun _ => -1)) (23 + p.length) ∧ s.kind = a.kind) _ _
    ⟨ha.to (by simp) (by simp) le_rfl, rfl⟩ ?_ ?_
  · rintro i it it' u p d hp hi e ⟨h1, k1⟩
    have hl : p.length < 13 := by simpa [lo23] using hp.length_le
    have := d.2
    simp only [circuit.Attempts.cubes_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with width_mul j (by omega) as ⟨i1, e1⟩
    rw [width_val] at e1
    step as ⟨i2, e2⟩
    have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    step as ⟨m, em⟩
    have hm : Is m (-1) := by rw [Is, em, hq]; rfl
    refine spec_bind (add_bit_spec h (by omega) h1 (by omega) (c.bit d) i2 (by rw [bi_cand]; scalar_tac) hm) fun u' hu => ?_
    rw [weight_cand] at hu
    exact (spec_ok _).2 ⟨_, rfl, by simpa [add_assoc] using hu.1.snoc, hu.2.trans k1⟩
  · rintro it it' u e ⟨h1, k1⟩
    simp only [circuit.Attempts.cubes_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1.to rfl rfl (by decide), k1⟩

theorem cubes_spec (h : Inv t A kid τ an 1 0 x) (hd : x.dests.val = []) : x.cubes ⦃ Made t A kid τ an 1 ⦄ := by
  have := Wide.max
  unfold circuit.Attempts.cubes
  step as ⟨i, hi⟩
  refine room_spec h.fix i _ hi (by norm_num) _ _ fun o ho => ?_
  have h₀ := h.reopen o x.dests
  have hk : x.lanes.val = κ := h.fix.lanes
  replace hd : ({ x with opened := o } : circuit.Attempts).dests.val = [] := hd
  replace ho : ({ x with opened := o } : circuit.Attempts).opened.val.length = _ := ho
  generalize ({ x with opened := o } : circuit.Attempts) = x₀ at h₀ hd ho ⊢
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  step as ⟨n, hn1⟩
  let S (p : TritPlace) : Nm := .inr (.cube p)
  let g (c : Cand) : List Nm := [.inl (.sum c 0), .inl (.sum c 1)]
  let G (p : TestPlace) : Nm := .inl (.testA p)
  refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) => Acc t A τ an x₀ z.1 z.2.val (tritList.map S)) ?_ ?_
  · unfold circuit.Attempts.cubes_loop0
    refine list_loop _ tritList ti _ n (by simp) (range0 map_ti hn1)
      (fun p (s : circuit.Attempts × _) => Acc t A τ an x₀ s.1 s.2.val (p.map S)) _ _ (acc_nil hd) ?_ ?_
    · rintro j it it' ⟨y, v⟩ p c hp hj e ha
      have hl : p.map S ++ [S c] <+: names 1 := by rw [names]; exact pre1 hp S _ _
      have hy := ha.inv h₀ ((List.prefix_append ..).trans hl)
      simp only [circuit.Attempts.cubes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (at_spec _ j (by rw [hy.fix.len.2.2.2.2.1, hj]; exact ti_lt c)) fun u hu => ?_
      have hu : Is u (fresh τ (.trit c)) := by rw [hu, hj]; exact (hy.drawn (by omega)).trit c
      refine spec_bind (hy.read (.tritSq c) (by simp [rndK]) (by simp [slot]) _ rfl j hj) fun w hw => ?_
      refine spec_bind (show_product _ hu hw) fun s hs => ?_
      refine spec_bind (push_acc ha _ hl rfl hs.1 (small_one ..) (by simp [hs.2, S]) (.Cube j) (congrArg Sum.inr hj)) ?_
      rintro ⟨y', v'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.cubes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro ⟨y1, v1⟩ ha1
  simp only [Std.uncurry_apply_pair]
  step as ⟨n, hn2⟩
  refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) =>
    Acc t A τ an x₀ z.1 z.2.val (tritList.map S ++ cands.flatMap g)) ?_ ?_
  · unfold circuit.Attempts.cubes_loop1
    refine list_loop _ cands ci _ n (by simp) (range0 map_ci hn2)
      (fun p (s : circuit.Attempts × _) => Acc t A τ an x₀ s.1 s.2.val (tritList.map S ++ p.flatMap g)) _ _ (by simpa using ha1) ?_ ?_
    · rintro j it it' ⟨y, v⟩ p c hp hj e ha
      have hl : tritList.map S ++ p.flatMap g ++ [.inl (.sum c 0)] ++ [.inl (.sum c 1)] <+: names 1 := by
        have := pre_flat hp g (tritList.map S) (testList.map G)
        rw [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc] at this
        rw [names, List.append_assoc _ [_]]; exact this
      have hl' := (List.prefix_append ..).trans hl
      have hy := ha.inv h₀ ((List.prefix_append ..).trans hl')
      have := ci_lt c
      simp only [circuit.Attempts.cubes_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (lin_new (κ := κ) (t := t) _) fun a ha' => spec_bind (lin_new (κ := κ) (t := t) _) fun b hb => ?_
      refine spec_bind (lin_plus ha'.1 (is_lit (n := 296) (by simp [circuit.LOW_BASE]) (by norm_num [q]))) fun a1 ha1 => ?_
      have hb' : circuit.HIGH_BASE.val = 941781 := by simp [circuit.HIGH_BASE]
      step as ⟨m, hm⟩
      refine spec_bind (lin_plus hb.1 (is_lit (n := 941794) (by omega) (by norm_num [q]))) fun b1 hb1 => ?_
      refine spec_bind (both_sums hy c j hj ha1.1 hb1.1) ?_
      rintro ⟨a2, b2⟩ ⟨ha2, hb2⟩
      refine spec_bind (less_low hy c j hj hb2.1) fun b3 hb3 => ?_
      step as ⟨d, hd1⟩
      refine spec_bind (keep_sum_acc h₀.fix ha _ hl' rfl ((sum_low h₀.fix c ha2.1).to rfl rfl (by norm_num))
        (ha2.2.trans (ha1.2.trans ha'.2)) (.Sum d) (by simp [code, slot]; omega)) ?_
      rintro ⟨y', v'⟩ h'
      simp only [Std.uncurry_apply_pair]
      step as ⟨d1, hd2⟩
      step as ⟨d2, hd3⟩
      refine spec_bind (keep_sum_acc h₀.fix h' _ hl rfl (sum_high h₀.fix c hb3.1)
        (hb3.2.trans (hb2.2.trans (hb1.2.trans hb.2))) (.Sum d2) (by simp [code, slot]; omega)) ?_
      rintro ⟨y'', v''⟩ h''
      exact (spec_ok _).2 ⟨_, rfl, by simpa [g] using h''⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.cubes_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro ⟨y2, v2⟩ ha2
  simp only [Std.uncurry_apply_pair]
  step as ⟨n, hn3⟩
  unfold circuit.Attempts.cubes_loop2
  refine list_loop _ testList gi _ n (by simp) (range0 map_gi hn3) (fun p (s : circuit.Attempts × _) =>
    Acc t A τ an x₀ s.1 s.2.val (tritList.map S ++ cands.flatMap g ++ p.map G)) _ _ (by simpa using ha2) ?_ ?_
  · rintro j it it' ⟨y, v⟩ p c hp hj e ha
    have hl : tritList.map S ++ cands.flatMap g ++ p.map G ++ [G c] <+: names 1 := by rw [names]; exact pre3 hp G _
    have hy := ha.inv h₀ ((List.prefix_append ..).trans hl)
    have := gi_lt c
    have := hy.fix.range
    have b1 : (gi c + 1) * κ ≤ 4608 * κ := Nat.mul_le_mul_right _ (by omega)
    have b2 : gi c * κ ≤ (gi c + 1) * κ := Nat.mul_le_mul_right _ (by omega)
    simp only [circuit.Attempts.cubes_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (umul _ _ (by rw [hj, hk]; omega)) fun a ha' => ?_
    step as ⟨j1, hj1⟩
    refine spec_bind (umul _ _ (by rw [hj1, hj, hk]; omega)) fun b hb => ?_
    rw [hj, hk] at ha'; rw [hj1, hj, hk] at hb
    refine spec_bind (vrange _ a b (by omega) (by rw [hy.fix.len.2.2.2.1]; omega)) fun s hs => ?_
    refine spec_bind (view_at hy.fix.view s (beta an (.test c.1 c.2)) (by
      rw [hs, ha', hb]; exact holds_row (by rw [hy.fix.len.2.2.2.1]; exact b1) ((hy.rooted (by omega)).root c))) fun β hβ => ?_
    step as ⟨tb, htb⟩
    step as ⟨i4, hi4⟩
    refine spec_bind (at_spec _ i4 (by rw [hy.fix.len.1]; omega)) fun u hu => ?_
    have hu : Is u (fresh τ (.bit (.test c.1 c.2))) := by
      rw [hu, show i4.val = bi (.test c.1 c.2) by simp only [bi, gi] at *; omega]; exact (hy.drawn (by omega)).bit _
    refine spec_bind (mul_is (is_lit (n := 2) rfl (by norm_num [q])) hu) fun m2 hm2 => ?_
    refine spec_bind (mul_is (is_lit (n := 3) rfl (by norm_num [q])) hβ) fun m3 hm3 => spec_bind (add_is hm2 hm3) fun fa hfa => ?_
    refine spec_bind (hy.read (.testSq c) (by simp [rndK]) (by simp [slot]) _ rfl j hj) fun w hw => ?_
    refine spec_bind (show_product _ hw hfa) fun s hs => ?_
    refine spec_bind (push_acc ha _ hl rfl (by simpa [G, ush, Circuit.prodShow] using hs.1) (small_one ..) (by simp [hs.2, G]) (.TestA j)
      (by simp [code, place', slot, G, hj])) ?_
    rintro ⟨y', v'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
  · rintro it it' ⟨y, v⟩ e ha
    simp only [circuit.Attempts.cubes_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha.done h₀ (h₀.drawn (by omega)) fun _ => ho⟩
end Refine.GyreHelpedBatch.Attempt
