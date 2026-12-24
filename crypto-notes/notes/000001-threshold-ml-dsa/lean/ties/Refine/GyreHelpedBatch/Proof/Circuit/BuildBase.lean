import Refine.GyreHelpedBatch.Proof.Circuit.Sums
import Refine.GyreHelpedBatch.Proof.Circuit.Lin
/-! # Tools for the builds, and the rounds of products -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}

/-- What a build leaves. -/
def Made (t : Fq) (A : Mat) (kid : Bytes) (τ : ℕ → Fq) (an : Ans κ) (r : ℕ) (y : alloc.vec.Vec shows.Show × circuit.Attempts) : Prop :=
  Inv t A kid τ an r 1 y.2 ∧ Built t A τ an y.1.val y.2.dests.val (shown κ r)
omit [Wide] in
theorem Inv.read (h : Inv t A kid τ an r ph x) (k : Kept) (hk : rndK k < r) (hf : (slot k).1 = .form → r ≤ rndK k + 1)
    (v : alloc.vec.Vec U32) (hv : v.val = fld x (slot k).1) (i : Usize) (hi : i.val = (slot k).2) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i ⦃ a => Is a (held t τ an k) ⦄ := by
  refine spec_mono (at_spec v i (by rw [hv, hi, h.fix.sizes]; exact slot_lt k)) fun a e => ?_
  rw [e, hv, hi]; exact h.kept k ⟨.inl hk, hf⟩
theorem room_spec (h : Fix κ t A kid x) (i : Usize) (n : ℕ) (hi : i.val = n) (hn : n < 2 ^ 20) {β : Type}
    (k : alloc.vec.Vec U32 → Result β) (post : β → Prop) (hk : ∀ v : alloc.vec.Vec U32, v.val.length = n * κ → k v ⦃ post ⦄) :
    (do let j ← i * x.lanes; let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 j; k v) ⦃ post ⦄ := by
  have := Wide.max
  have : i.val * x.lanes.val ≤ 2 ^ 20 * 128 := Nat.mul_le_mul (by omega) (by rw [h.lanes]; exact h.range.2)
  step as ⟨j, hj⟩
  refine spec_bind (zeros_spec j) fun v hv => hk v (by rw [hv, List.length_replicate, hj, hi, h.lanes])
omit [Wide] in
theorem small_one (a b : Fq) : GyreHelped.Small (Circuit.prodShow a b).pairs := by simp [GyreHelped.Small, Circuit.prodShow]
omit [Wide] in
theorem cap_nil {T : Type} (n : Usize) : (alloc.vec.Vec.with_capacity T n).val = [] := rfl

omit [Wide] in
theorem pre2 {X Y : Type} {p L : List X} {c : X} (h : p ++ [c] <+: L) (g : X → Y) (a b : List Y) :
    a ++ p.map g ++ [g c] <+: a ++ L.map g ++ b := by simpa using pre_map h g a b
omit [Wide] in
theorem pre1 {X Y : Type} {p L : List X} {c : X} (h : p ++ [c] <+: L) (g : X → Y) (a b : List Y) :
    p.map g ++ [g c] <+: L.map g ++ a ++ b := by simpa using pre_map h g [] (a ++ b)
omit [Wide] in
theorem pre3 {X Y : Type} {p L : List X} {c : X} (h : p ++ [c] <+: L) (g : X → Y) (a : List Y) :
    a ++ p.map g ++ [g c] <+: a ++ L.map g := by simpa using pre_map h g a []

theorem range_spec (h : Inv t A kid τ an 3 0 x) (hd : x.dests.val = []) : x.range ⦃ Made t A kid τ an 3 ⦄ := by
  unfold circuit.Attempts.range
  step as ⟨i, hi⟩
  refine room_spec h.fix i _ hi (by norm_num) _ _ fun o ho => ?_
  step as ⟨i2, _⟩
  step as ⟨n, hn⟩
  have h₀ := h.reopen o x.dests
  replace hd : ({ x with opened := o } : circuit.Attempts).dests.val = [] := hd
  replace ho : ({ x with opened := o } : circuit.Attempts).opened.val.length = _ := ho
  generalize ({ x with opened := o } : circuit.Attempts) = x₀ at h₀ hd ho ⊢
  unfold circuit.Attempts.range_loop
  refine list_loop _ cands ci _ n (by simp) (range0 map_ci hn)
    (fun p (s : circuit.Attempts × _) => Acc t A τ an x₀ s.1 s.2.val (p.map (.inr <| .range ·))) _ _ (acc_nil hd) ?_ ?_
  · rintro j it it' ⟨y, v⟩ p c hp hj e ha
    have hl : p.map (.inr <| .range ·) ++ [.inr (.range c)] <+: names 3 := by simpa [names] using hp.map (Sum.inr <| Opn.range ·)
    have hy := ha.inv h₀ ((List.prefix_append ..).trans hl)
    have := ci_lt c
    simp only [circuit.Attempts.range_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha'⟩
    refine spec_bind (hy.read (.times c 0) (by simp [rndK]) (by simp [slot]) _ rfl a (by simp [slot]; omega)) fun u hu => ?_
    step as ⟨b, hb⟩
    step as ⟨b', hb'⟩
    refine spec_bind (hy.read (.times c 1) (by simp [rndK]) (by simp [slot]) _ rfl b' (by simp [slot]; omega)) fun w hw => ?_
    refine spec_bind (show_product _ hu hw) fun s hs => ?_
    refine spec_bind (push_acc ha _ hl rfl hs.1 (small_one ..) (by simp [hs.2]) (.Range j) (congrArg Sum.inr hj)) ?_
    rintro ⟨y', v'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
  · rintro it it' ⟨y, v⟩ e ha
    simp only [circuit.Attempts.range_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha.done h₀ (h₀.drawn (by omega)) fun _ => ho⟩

theorem times_spec' (h : Inv t A kid τ an 2 0 x) (hd : x.dests.val = []) : circuit.Attempts.impl.times x ⦃ Made t A kid τ an 2 ⦄ := by
  unfold circuit.Attempts.impl.times
  step as ⟨i, hi⟩
  step as ⟨i1, _⟩
  step as ⟨n, hn⟩
  unfold circuit.Attempts.impl.times_loop0
  let g (c : Cand) : List Nm := [.inl (.times c 0), .inl (.times c 1)]
  refine list_loop _ cands ci _ n (by simp) (range0 map_ci hn)
    (fun p (s : circuit.Attempts × _) => Acc t A τ an x s.1 s.2.val (p.flatMap g)) _ _ (acc_nil hd) ?_ ?_
  · rintro j it it' ⟨y, v⟩ p c hp hj e ha
    have hl : p.flatMap g ++ g c <+: names 2 := by simpa [names] using pre_flat hp g [] []
    have := ci_lt c
    simp only [circuit.Attempts.impl.times_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) => Acc t A τ an x z.1 z.2.val (p.flatMap g ++ g c)) ?_
      fun ⟨y', v'⟩ h' => (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
    unfold circuit.Attempts.impl.times_loop0_loop0
    refine list_loop _ (List.finRange 2) Fin.val _ _ (by simp) rfl
      (fun q (s : circuit.Attempts × _) => Acc t A τ an x s.1 s.2.val (p.flatMap g ++ q.map (.inl <| .times c ·))) _ _
      (by simpa using ha) ?_ ?_
    · rintro m it it' ⟨y, v⟩ q b hq hm e ha
      have hl' : p.flatMap g ++ q.map (.inl <| .times c ·) ++ [.inl (.times c b)] <+: names 2 := by
        refine List.IsPrefix.trans ?_ hl
        have := pre_map hq (fun b => (Sum.inl (Kept.times c b) : Nm)) (p.flatMap g) []
        rw [List.append_nil, List.map_append, ← List.append_assoc] at this
        exact this
      have hy := ha.inv h ((List.prefix_append ..).trans hl')
      have := b.2
      simp only [circuit.Attempts.impl.times_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (at_spec _ j (by rw [hy.fix.len.2.2.2.2.2.2.2.1]; omega)) fun u hu => ?_
      have hu : Is u (fresh τ (.cand c)) := by rw [hu, hj]; exact (hy.drawn (by omega)).coin c
      step as ⟨a, ha'⟩
      step as ⟨a', ha''⟩
      refine spec_bind (hy.read (.sum c b) (by simp [rndK]) (by simp [slot]) _ rfl a' (by simp [slot]; omega)) fun w hw => ?_
      refine spec_bind (show_product _ hu hw) fun s hs => ?_
      step as ⟨d, hd'⟩
      step as ⟨d', hd''⟩
      refine spec_bind (push_acc ha _ hl' rfl hs.1 (small_one ..) (by simp [hs.2]) (.Times d')
        (by simp [code, place', slot]; omega)) ?_
      rintro ⟨y', v'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.impl.times_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  · rintro it it' ⟨y, v⟩ e ha
    simp only [circuit.Attempts.impl.times_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha.done h (h.drawn (by omega)) fun c => absurd rfl c⟩

omit [Wide] in
theorem names_form (j : Fin 3) : names (6 + 2 * j) = lK.map (.inl <| .form j ·) := by rcases fin3 j with rfl | rfl | rfl <;> rfl
omit [Wide] in
theorem names_test (j : Fin 3) : names (7 + 2 * j) = lK.map (.inr <| .test j ·) := by rcases fin3 j with rfl | rfl | rfl <;> rfl
omit [Wide] in
theorem map_lK : lK.map Fin.val = List.range 1536 := val_fin _
theorem forms_spec (j : Fin 3) (h : Inv t A kid τ an (6 + 2 * j) 0 x) (hd : x.dests.val = []) (g : Usize) (hg : g.val = j) :
    x.forms g ⦃ Made t A kid τ an (6 + 2 * j) ⦄ := by
  unfold circuit.Attempts.forms circuit.Attempts.forms_loop
  refine list_loop _ lK Fin.val _ _ (by simp) (range0 map_lK n2_val)
    (fun p (s : circuit.Attempts × _) => Acc t A τ an x s.1 s.2.val (p.map (.inl <| .form j ·))) _ _ (acc_nil hd) ?_ ?_
  · rintro i it it' ⟨y, v⟩ p c hp hi e ha
    have hl : p.map (.inl <| .form j ·) ++ [.inl (.form j c)] <+: names (6 + 2 * j) := by
      simpa [names_form] using hp.map (Sum.inl <| Kept.form j ·)
    have hy := ha.inv h ((List.prefix_append ..).trans hl)
    simp only [circuit.Attempts.forms_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (form_of_spec j hy g i hg c hi) fun s hs => ?_
    refine spec_bind (keep_sum_acc h.fix ha _ hl rfl hs.1 hs.2 (.Form i) (by simp [code, slot, hi])) ?_
    rintro ⟨y', v'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
  · rintro it it' ⟨y, v⟩ e ha
    simp only [circuit.Attempts.forms_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, (names_form j ▸ ha).done h (h.drawn (by omega)) fun c =>
      absurd (by rcases fin3 j with rfl | rfl | rfl <;> rfl) c⟩
theorem tests_spec' (j : Fin 3) (h : Inv t A kid τ an (7 + 2 * j) 0 x) (hd : x.dests.val = []) (g : Usize) (hg : g.val = j) :
    x.tests g ⦃ Made t A kid τ an (7 + 2 * j) ⦄ := by
  unfold circuit.Attempts.tests
  refine room_spec h.fix _ _ n2_val (by norm_num) _ _ fun o ho => ?_
  have h₀ := h.reopen o x.dests
  replace hd : ({ x with opened := o } : circuit.Attempts).dests.val = [] := hd
  replace ho : ({ x with opened := o } : circuit.Attempts).opened.val.length = _ := ho
  generalize ({ x with opened := o } : circuit.Attempts) = x₀ at h₀ hd ho ⊢
  unfold circuit.Attempts.tests_loop
  refine list_loop _ lK Fin.val _ _ (by simp) (range0 map_lK n2_val)
    (fun p (s : circuit.Attempts × _) => Acc t A τ an x₀ s.1 s.2.val (p.map (.inr <| .test j ·))) _ _ (acc_nil hd) ?_ ?_
  · rintro i it it' ⟨y, v⟩ p c hp hi e ha
    have hl : p.map (.inr <| .test j ·) ++ [.inr (.test j c)] <+: names (7 + 2 * j) := by
      simpa [names_test] using hp.map (Sum.inr <| Opn.test j ·)
    have hy := ha.inv h₀ ((List.prefix_append ..).trans hl)
    have := c.2; have := j.2
    simp only [circuit.Attempts.tests_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha'⟩
    step as ⟨b, hb⟩
    refine spec_bind (hy.read (.testA (c, j)) (by simp [rndK]; omega) (by simp [slot]) _ rfl b (by simp [slot, gi]; omega)) fun u hu => ?_
    refine spec_bind (hy.read (.form j c) (by simp [rndK]) (by simp [rndK]; omega) _ rfl i hi) fun w hw => ?_
    refine spec_bind (show_product _ hu hw) fun s hs => ?_
    refine spec_bind (push_acc ha _ hl rfl hs.1 (small_one ..) (by simp [hs.2]) (.Test i) (congrArg Sum.inr hi)) ?_
    rintro ⟨y', v'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
  · rintro it it' ⟨y, v⟩ e ha
    simp only [circuit.Attempts.tests_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, (names_test j ▸ ha).done h₀ (h₀.drawn (by omega)) fun _ => by
      rcases fin3 j with rfl | rfl | rfl <;> exact ho⟩
end Refine.GyreHelpedBatch.Attempt
