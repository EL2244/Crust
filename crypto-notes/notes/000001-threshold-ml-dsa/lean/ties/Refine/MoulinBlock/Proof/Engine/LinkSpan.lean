import Refine.MoulinUnaided.Proof.Engine.LinkSpan
import Refine.MoulinBlock.Proof.Engine.LinkTables
/-! # src/engine/project.rs: on_rows, the table of a pass, and the weights on a span, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine.Link
export Refine.MoulinUnaided.Engine.Link (Row rho digit entries rho_le digit_le term_le sum_le entries_le mod_link zero_row zero_tab
  clone_row zeros rows_val codeAt sofar sofar_le Part)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.long.project
variable {η : ℕ → ℕ → ℤ} {i : ℕ}
variable [X : Ext]
theorem codes_val : CODES = 81#usize := by unfold CODES; rfl
theorem groups_val : GROUPS ⦃ r => r.val = 64 ⦄ := by unfold GROUPS; rw [rows_val]; step*
theorem on_rows_spec {k : Links} (hk : k.bw.val.length = 12 ∧ ∀ c < 12, Residues k.bw.val[c]! (modOf c) 256 (η c)) {i : Usize}
    (hi : i.val < 3) : Links.on_rows k i ⦃ v => Tab v.val 256 (rho η i) ⦄ := by
  have le := end_le (modOf (4 * i))
  simp only [Links.on_rows, link_modulus hi, bind_tc_ok, rows_val, each_four]
  refine spec_bind (zeros _) fun v hv => ?_
  let K (a b : alloc.vec.Vec Weights) := Saves (rho η i) a.val b.val
  have refl (a) : K a a := ⟨rfl, fun _ _ => id⟩
  refine spec_mono (grow_loop (fun a b : Links × _ => b.1 = a.1 ∧ K a.2 b.2) (fun _ => ⟨rfl, refl _⟩)
    (fun h h' => ⟨h'.1.trans h.1, h.2.trans h'.2⟩)
    (fun c a => ∀ g < count (modOf (4 * i)), ∀ r < 256, (a.2.val[r]!.val[4 * g + c]!).val = rho η i r (4 * g + c))
    (fun _ _ _ h k g hg r hr => k.2.2 _ _ (h g hg r hr)) _ Prod.snd (n := 4) rfl (k, v) ?_ fun _ _ _ e => ?_) ?_
  · rintro c it it' ⟨k', a⟩ hc e ⟨ek, ka⟩
    obtain rfl : k = k' := ek.symm
    simp only [Links.on_rows_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (count_spec _) fun m em => ?_
    refine spec_bind (grow_loop K refl Saves.trans (fun g a => ∀ r < 256, (a.val[r]!.val[4 * g + c]!).val = rho η i r (4 * g + c))
      (fun _ _ _ h k r hr => k.2 _ _ (h r hr)) _ (fun t => (k, t)) em a ?_ fun _ _ _ e => ?_) ?_
    · intro g it it' b hg e kb
      simp only [Links.on_rows_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four, rows_val]
      refine spec_bind (umul 4 _ rfl rfl (by omega)) fun i1 e1 => spec_bind (uadd _ _ e1 rfl (by omega)) fun i2 e2 => ?_
      refine spec_bind (At.vec k.bw (by omega)) fun r er => spec_bind (first_spec _) fun f ef => ?_
      refine spec_bind (uadd _ _ ef rfl (by omega)) fun i4 e4 => ?_
      have hr := hk.2 i2 (by omega)
      rw [← er, e2, mod_link hi hc] at hr
      refine spec_bind (row_spec (residues_iff.1 hr) i4 (by omega)) fun row hrow => ?_
      rw [e4, Nat.add_sub_cancel_left] at hrow
      refine spec_bind (grow_loop K refl Saves.trans (fun r a => (a.val[r]!.val[4 * g.val + c.val]!).val = rho η i r (4 * g + c))
        (fun _ _ _ h k => k.2 _ _ h) _ id (n := 256) rfl b ?_ fun _ _ _ e => ?_) ?_
      · intro r it it' u hr e ku
        have len : u.val.length = 256 := by rw [ku.1, kb.1, ka.1]; exact hv.1
        simp only [Links.on_rows_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four, Std.lift]
        refine spec_bind (At.slice row (by rw [hrow.1]; exact hr)) fun x ex => spec_bind (At.vec_cell u (by omega)) ?_
        rintro ⟨a, back⟩ ⟨ea, eb⟩
        refine spec_bind (umul 4 _ rfl rfl (by omega)) fun j1 f1 => spec_bind (uadd _ _ f1 rfl (by omega)) fun j2 f2 => ?_
        refine spec_bind (At.arr_set a (show _ < 16 by omega) _) fun a' ea' => ?_
        have hx := hrow.2 r hr
        rw [← ex] at hx
        have good : (UScalar.hcast .I64 x).val = rho η i r j2 := by
          have := word_lt hx
          have := @prime_range (first (modOf (4 * i)) + g)
          rw [At.signed64 (by omega), hx, rho, f2, show (4 * g.val + c.val) / 4 = g.val by omega, if_pos hg,
            show (4 * g.val + c.val) % 4 = c.val by omega]
        dsimp only at ea eb
        refine spec.ret ⟨_, rfl, ⟨by rw [eb]; simp, fun q l hq => ?_⟩, ?_⟩
        · rw [eb, At.get_set]
          split_ifs with s
          · rw [ea', At.get_set]
            split_ifs with s'
            exacts [s.1 ▸ s'.1 ▸ good, by rw [ea, s.1]; exact hq]
          · exact hq
        · rw [eb, At.get_set, if_pos ⟨rfl, by omega⟩, ea', ← f2, At.get_set, if_pos ⟨rfl, by simp; omega⟩, good]
      · simp only [Links.on_rows_loop0_loop0_loop0.body, e, bind_tc_ok]; rfl
      · rintro _ ⟨u, rfl, h⟩; exact spec.ret ⟨_, rfl, h⟩
    · simp only [Links.on_rows_loop0_loop0.body, e, bind_tc_ok]; rfl
    · rintro _ ⟨u, rfl, h⟩; exact spec.ret ⟨_, rfl, ⟨rfl, h.1⟩, h.2⟩
  · simp only [Links.on_rows_loop0.body, e, bind_tc_ok]; rfl
  · rintro _ ⟨u, rfl, ku, h⟩
    refine ⟨ku.2.1.trans hv.1, fun r hr l hl => ?_⟩
    by_cases z : l / 4 < count (modOf (4 * i))
    · have := h (l % 4) (by omega) _ z r hr
      rwa [Nat.div_add_mod] at this
    · exact ku.2.2 r l ((hv.2 r hr l hl).trans (by rw [rho, if_neg z]; rfl))
theorem table_spec {rows : alloc.vec.Vec Weights} (hr : Tab rows.val 256 (rho η i)) {n : Usize} (hn : n.val = 64 * 81)
    {v : alloc.vec.Vec Weights} (hv : v.val = []) : Links.pass_loop0 ⟨0#usize, n⟩ rows v ⦃ t => Tab t.val 5184 (entries η i 4) ⦄ := by
  refine index_loop _ (fun j (o : alloc.vec.Vec Weights) => Tab o.val j (entries η i 4)) _ _ n _ (by simp) ⟨by simp [hv], by simp⟩ ?_ ?_
  · intro a it it' o ha e w
    simp only [Links.pass_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun s => Row s (entries η i 4 a)) ?_ fun s hs => ?_
    · refine index_loop _ (fun j s => Row s (entries η i j a)) _ _ 4#usize _ (by simp) zero_row ?_ ?_
      · intro row it it' s hrow e w
        have hrow : row.val < 4 := hrow
        simp only [Links.pass_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, each_four]
        refine spec_bind (umul 4 4 rfl rfl (by norm_num)) fun m em => ?_
        refine spec_bind (fill_loop _ (fun l x => x.val = entries η i (row + 1) a l) _ m s (by simp) (by simp [em]) ?_ ?_) fun s' h =>
          spec.ret ⟨_, rfl, fun l hl => h.1 l (by simp) (by omega)⟩
        · intro l it it' x _ hl e _ old
          simp only [Links.pass_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, codes_val]
          step as ⟨code, ec⟩
          refine spec_bind (entry_spec code row ⟨by omega, hrow⟩) fun d ed => ?_
          step as ⟨q, eq⟩
          refine spec_bind (umul 4 _ rfl eq (by omega)) fun i3 e3 => spec_bind (uadd _ _ e3 rfl (by omega)) fun i4 e4 => ?_
          refine spec_bind (At.vec rows (by rw [hr.1]; omega)) fun b eb => spec_bind (At.arr b (show _ < 16 by omega)) fun y ey => ?_
          have ey : y.val = rho η i (4 * (a.val / 81) + row) l := by rw [ey, eb, e4]; exact hr.2 _ (by omega) _ (by omega)
          have ed : d.val = digit (a.val % 81) row := by rw [ed, ec]; rfl
          have t := term_le (η := η) (i := i) (a.val % 81) row (4 * (a.val / 81) + row) l
          rw [← ed, ← ey, abs_le] at t
          refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun z ez => ?_
          refine spec_bind (At.arr x (show _ < 16 by omega)) fun u eu => ?_
          have eu : u.val = entries η i row a l := by rw [eu, old l (.inr le_rfl)]; exact w l (by omega)
          have b := entries_le (η := η) (i := i) row a l
          rw [← eu, abs_le] at b
          refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun s' es => ?_
          refine spec_bind (Array.update_spec x l s' (by simp; omega)) fun x' ex => spec.ret ⟨s', ?_, by rw [ex]⟩
          rw [es, eu, ez, ed, ey, entries, entries, sum_range_succ]
        · intro it it' x e
          simp only [Links.pass_loop0_loop0_loop0.body, e, bind_tc_ok]; exact spec.ret rfl
      · intro it it' s e w
        simp only [Links.pass_loop0_loop0.body, e, bind_tc_ok]
        exact spec.ret ⟨_, rfl, w⟩
    have len := w.1
    refine spec_bind (alloc.vec.Vec.push_spec o s (by have := usize_big; omega)) fun o' eo =>
      spec.ret ⟨_, rfl, by simp [eo, len], fun j hj => ?_⟩
    by_cases z : j = a.val
    · rw [eo, z, show (o.val ++ [s])[a.val]! = s by rw [← len]; simp]; exact hs
    · rw [eo, getElem!_pos (_ ++ _) j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact w.2 j (by omega)
  · intro it it' o e w
    simp only [Links.pass_loop0.body, e, bind_tc_ok]
    rw [hn] at w; exact spec.ret ⟨_, rfl, w⟩
theorem add_entries_spec {s t : Slice Weights} {σ τ} (hs : Tab s.val 16 σ) (ht : Tab t.val 648 τ) (bs : ∀ c l, |σ c l| ≤ 2 ^ 60)
    (bt : ∀ x l, |τ x l| ≤ 2 ^ 52) {a} (ha : ∀ g < 64, ∀ c < 16, codeAt a g c < 81) {f : Usize} (hf : f.val ≤ 56) :
    add_entries s t a f ⦃ r => Tab r.val 16 fun c l => σ c l + ∑ k ∈ range 8, τ (81 * k + codeAt a (f + k) c) l ⦄ := by
  unfold add_entries BLOCK
  refine index_loop _ (fun j (o : Slice Weights) => Tab o.val 16 fun c l =>
    σ c l + if c < j then ∑ k ∈ range 8, τ (81 * k + codeAt a (f + k) c) l else 0) _ _ 16#usize _ (by simp) (by simpa using hs) ?_ ?_
  · intro c it it' o hc e w
    have hc : c.val < 16 := hc
    simp only [add_entries_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (At.slice o (by rw [w.1]; exact hc)) fun x ex => ?_
    refine spec_bind (Pₘ := fun y => Row y fun l => σ c l + ∑ k ∈ range 8, τ (81 * k + codeAt a (f + k) c) l) ?_ fun y hy => ?_
    · refine index_loop _ (fun j y => Row y fun l => σ c l + ∑ k ∈ range j, τ (81 * k + codeAt a (f + k) c) l) _ _ 8#usize _ (by simp)
        (fun l hl => by simpa [ex] using w.2 c hc l hl) ?_ ?_
      · intro k it it' y hk e hy
        have hk : k.val < 8 := hk
        simp only [add_entries_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, codes_val, each_four, Std.lift]
        refine spec_bind (umul 81 _ rfl rfl (by omega)) fun i0 e0 => spec_bind (uadd _ _ rfl rfl (by omega)) fun i1 e1 => ?_
        refine spec_bind (At.arr a (show _ < 64 by omega)) fun b eb => spec_bind (At.arr b (show _ < 16 from hc)) fun q eq => ?_
        have eq : (UScalar.cast .Usize q).val = codeAt a (f + k) c := by rw [← e1, codeAt, ← eb, ← eq]; simp
        have lt := ha (f + k) (by omega) c hc
        refine spec_bind (uadd _ _ e0 eq (by omega)) fun i4 e4 => spec_bind (At.slice t (by rw [ht.1]; omega)) fun u eu => ?_
        refine spec_bind (umul 4 4 rfl rfl (by norm_num)) fun m em => ?_
        refine spec_bind (fill_loop _ (fun l x => x.val = σ c l + ∑ k ∈ range (k + 1), τ (81 * k + codeAt a (f + k) c) l) _ m y
          (by simp) (by simp [em]) ?_ ?_) fun s' h => spec.ret ⟨_, rfl, fun l hl => h.1 l (by simp) (by omega)⟩
        · intro l it it' z _ hl e _ old
          simp only [add_entries_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
          refine spec_bind (At.arr z (show _ < 16 by omega)) fun p ep => spec_bind (At.arr u (show _ < 16 by omega)) fun p' ep' => ?_
          have ep := (congrArg (·.val) (ep.trans (old l (.inr le_rfl)))).trans (hy l (by omega))
          have ep' : p'.val = τ (81 * k + codeAt a (f + k) c) l := by rw [ep', eu, e4]; exact ht.2 _ (by omega) _ (by omega)
          refine spec_bind (Array.update_spec z l _ (by simp; omega)) fun x' ex =>
            spec.ret ⟨core.num.I64.wrapping_add p p', ?_, by rw [ex]⟩
          have b1 := sum_le (n := k) fun k => bt (81 * k + codeAt a (f + k) c) l
          have b2 := bs c l
          have b3 := bt (81 * k + codeAt a (f + k) c) l
          rw [abs_le] at b1 b2 b3
          dsimp only at ep
          rw [sum_range_succ, ← add_assoc, ← ep, ← ep', core.num.I64.wrapping_add_val_eq]
          exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
        · intro it it' x e
          simp only [add_entries_loop0_loop0_loop0.body, e, bind_tc_ok]; exact spec.ret rfl
      · intro it it' s e w
        simp only [add_entries_loop0_loop0.body, e, bind_tc_ok]
        exact spec.ret ⟨_, rfl, w⟩
    refine spec_bind (At.slice_set o (by rw [w.1]; exact hc) y) fun o' eo => spec.ret ⟨_, rfl, by simp [eo, w.1], fun r hr l hl => ?_⟩
    rw [eo, At.get_set]
    by_cases z : c.val = r
    · rw [if_pos ⟨z, by rw [w.1]; exact hc⟩, hy l hl, ← z]; simp
    · rw [if_neg fun y => z y.1, w.2 r hr l hl]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · intro it it' o e w
    simp only [add_entries_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, w.1, fun r hr l hl => (w.2 r hr l hl).trans (congrArg (σ r l + ·) (if_pos hr))⟩
theorem span_spec {B : ℕ} (hB : B ≤ 32) {v : alloc.vec.Vec _} (hv : v.val.length = 32 * B)
    (ha : ∀ b < 32 * B, ∀ g < 64, ∀ c < 16, codeAt v.val[b]! g c < 81) {t w : alloc.vec.Vec Weights}
    (ht : Tab t.val 5184 (entries η i 4)) (hw : Tab w.val (512 * B) 0) {n : Usize} (hn : n.val = B) :
    Pass.next_span_loop0 ⟨0#usize, n⟩ v t w ⦃ r => Tab r.val (512 * B) (sofar η i v.val 64) ⦄ := by
  have congr {κ κ' o} (h : Part η i v.val B κ o) (e : ∀ b < 32 * B, κ b = κ' b) : Part η i v.val B κ' o :=
    ⟨h.1, fun c hc l hl => (h.2 c hc l hl).trans (congrArg (fun x => sofar η i v.val (8 * x) c l) (e (c / 16) (by omega)))⟩
  refine index_loop _ (fun j o => Part η i v.val B (fun b => if b < 32 * j then 8 else 0) o) _ _ n _ (by simp) 
    ⟨hw.1, fun c hc l hl => (hw.2 c hc l hl).trans (by simp [sofar])⟩ ?_ ?_
  · intro a it it' o ha' e w
    simp only [Pass.next_span_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind groups_val fun g eg => ?_
    step as ⟨m, em⟩
    have em : m.val = 8 := by omega
    refine spec_bind (Pₘ := Part η i v.val B fun b => if b < 32 * (a + 1) then 8 else 0) ?_ fun o h => spec.ret ⟨_, rfl, h⟩
    refine index_loop _ (fun j o => Part η i v.val B (fun b => if b < 32 * a then 8 else if b < 32 * (a + 1) then j else 0) o) _ _ m _ (by simp)
      (by exact congr w fun b _ => by beta_reduce; split_ifs <;> rfl) ?_ ?_
    · intro j it it' o hj e w
      simp only [Pass.next_span_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, codes_val]
      refine spec_bind (umul 8 81 rfl rfl (by norm_num)) fun i0 e0 => spec_bind (umul 648 _ e0 rfl (by omega)) fun i1 e1 => ?_
      refine spec_bind (umul 8 81 rfl rfl (by norm_num)) fun i2 e2 => spec_bind (uadd _ 1 rfl rfl (by omega)) fun i3 e3 => ?_
      refine spec_bind (umul 648 _ e2 e3 (by omega)) fun i4 e4 => ?_
      refine spec_bind (At.part t.slice (by omega) (show _ ≤ t.val.length by rw [ht.1]; omega)) fun tb hb => ?_
      have hb : Tab tb.val 648 fun x => entries η i 4 (648 * j + x) :=
        ⟨by omega, fun x hx l hl => by rw [hb.2.1 x (by omega), e1]; exact ht.2 _ (by omega) l hl⟩
      refine spec_bind (umul 32 _ rfl rfl (by omega)) fun i5 e5 => spec_bind (uadd _ 1 rfl rfl (by omega)) fun i6 e6 => ?_
      refine spec_bind (umul 32 _ rfl e6 (by omega)) fun i7 e7 => ?_
      refine spec_bind (Pₘ := Part η i v.val B fun b => if b < 32 * a then 8 else if b < 32 * (a + 1) then j + 1 else 0) ?_
        fun o h => spec.ret ⟨_, rfl, h⟩
      refine index_loop _ (fun q o => 32 * a.val ≤ q ∧ Part η i v.val B (fun b => if b < 32 * a then 8 else if b < q then j + 1
        else if b < 32 * (a + 1) then j else 0) o) _ _ i7 _ (by omega)
        ⟨e5.ge, by exact congr w fun b _ => by beta_reduce; split_ifs <;> omega⟩ ?_ ?_
      · rintro b it it' o hb' e ⟨lo, w⟩
        simp only [Pass.next_span_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        unfold BLOCK
        have len := w.1
        refine spec_bind (umul 16 _ rfl rfl (by omega)) fun j0 f0 => spec_bind (uadd _ 1 rfl rfl (by omega)) fun j1 f1 => ?_
        refine spec_bind (umul 16 _ rfl f1 (by omega)) fun j2 f2 => ?_
        refine spec_bind (alloc.vec.Vec.index_mut_Range_spec o ⟨j0, j2⟩ (show j0.val ≤ j2.val by omega)
          (show j2.val ≤ o.val.length by omega)) ?_
        rintro ⟨s, back⟩ ⟨c1, c2, c3⟩
        dsimp only at c1 c2 c3
        have c2 : s.val.length = j2.val - j0.val := by simpa using c2
        refine spec_bind (At.vec v (by omega)) fun cd ec => spec_bind (umul 8 _ rfl rfl (by omega)) fun j3 f3 => ?_
        have hs : Tab s.val 16 fun c => sofar η i v.val (8 * j) (16 * b + c) := ⟨by omega, fun c hc l hl => by
          have := w.2 (16 * b + c) (by omega) l hl
          rw [c1, sliced_at (by omega), f0, this]
          beta_reduce
          rw [show (16 * b.val + c) / 16 = b.val by omega, if_neg (by omega), if_neg (by omega),
            if_pos (by omega)]⟩
        refine spec_bind (add_entries_spec hs hb (fun c l => (sofar_le _ _ _ _).trans (by push_cast; omega))
          (fun x l => (entries_le 4 _ _).trans (by norm_num)) (ec ▸ ha b (by omega)) (by omega)) fun s' hs' => ?_
        refine spec.ret ⟨_, rfl, by omega, by rw [c3, At.vec_setSlice]; simpa using len, fun c hc l hl => ?_⟩
        rw [c3, At.vec_setSlice, f0]
        by_cases z : c / 16 = b.val
        · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hs'.1]; omega, by omega⟩, hs'.2 _ (by omega) l hl]
          beta_reduce
          rw [show 16 * b.val + (c - 16 * b.val) = c by omega, z, if_neg (by omega), if_pos (by omega), mul_add, sofar, sofar,
            sum_range_add, z, ec, f3, show c - 16 * b.val = c % 16 by omega]
          exact congrArg _ (sum_congr rfl fun k _ => congrArg (entries η i 4 · l) (by ring))
        · have same : (List.setSlice! o.val (16 * b.val) s'.val)[c]! = o.val[c]! := by
            by_cases y : c < 16 * b.val
            exacts [List.getElem!_setSlice!_prefix _ _ _ _ y, List.getElem!_setSlice!_suffix _ _ _ _ (by rw [hs'.1]; omega)]
          rw [same, w.2 c hc l hl]
          beta_reduce
          congr 2
          split_ifs <;> omega
      · rintro it it' o e ⟨-, w⟩
        simp only [Pass.next_span_loop0_loop0_loop0.body, e, bind_tc_ok]
        exact spec.ret ⟨_, rfl, congr w fun b _ => by beta_reduce; split_ifs <;> omega⟩
    · intro it it' o e w
      simp only [Pass.next_span_loop0_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, congr w fun b _ => by beta_reduce; split_ifs <;> omega⟩
  · intro it it' o e w
    simp only [Pass.next_span_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, congr (κ' := fun _ => 8) w fun b hb => if_pos (hn ▸ hb)⟩
end Refine.MoulinBlock.Engine.Link
