import Refine.FrazilLarge.Proof.Batch.Kit
/-! # Nonces, turns, the number and the verdicts follow their scripts -/
noncomputable section
namespace Refine.FrazilLarge.Script
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made Items)
open frazil_large.batch (Builder Batch)
open large_engine.base (Ring Planes Data)
open large_engine.program (Program Plan Wire Shape To Lifted)
open large_engine.run (Run)
open seed_engine (Abort)
open Refine.Frazil.Tables (Ops Form slice vector close rows «alias» halves Runs calls form FitRows other)
open Refine.Frazil.Tables.Proof
open Refine.LargeEngine.Build (word_eq vec_eq word_of_val vec_of_val)
open frazil.tables (Table Constants Terms Value)
open ControlFlow
variable {k : Constants}
local instance : Inhabited Table := ⟨⟨0#usize, default⟩⟩

theorem shaped (hk : frazil.tables.constants .Three = ok k) : Frazil.Tables.Shaped k .three := by
  have := laws_holds .Three
  rw [hk, spec_ok] at this
  exact this.1
theorem ite_bind' {α β : Type} {c : Prop} [Decidable c] (x y : Calls α) (f : α → Calls β) :
    (if c then x >>= f else y >>= f) = (if c then x else y) >>= f := by split <;> rfl
theorem width_eq {T : Table} {w : ℕ} (h : Frazil.Tables.Fit T w) : width T = w := by rw [width, h.cells.1, Nat.log_pow one_lt_two]
theorem cell_facts (h : Frazil.Tables.Shaped k .three) {a : ℕ} (ha : a < 2) : Frazil.Tables.Fit k.cells.val[a]! (4 + a) ∧
    FitRows (k.rows.val[a]!).val (3 + a) ((k.cells.val[a]!).bits.val + 1) := by
  obtain ⟨x, y, e, f1, b1, f2, b2⟩ := h.cells
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · rw [e]; exact ⟨f1, by rw [show [x, y][0]! = x from rfl, b1]; exact h.rows.1⟩
  · rw [e]; exact ⟨f2, by rw [show [x, y][1]! = y from rfl, b2]; exact h.rows.2⟩
theorem array_at {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) : Array.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec v i (by simpa using h))
  rw [e, getElem!_pos]
/-- The digits of the value of an alias table. -/
theorem digit_forms_sim (b : Builder) (T : Table) (w : Usize) (index rest : Slice Wire) {x : List Wire} (hT : Frazil.Tables.Fit T w.val)
    (hb : x.length = w.val + T.bits.val) (hi : index.val = x.take w.val) (hr : rest.val = x.drop w.val) {f : alloc.vec.Vec U128}
    (hf : f.val.length = w.val ∧ ∀ i < w.val, ∀ x, ((f.val[i]!).val.testBit x = true) = (x < 2 ^ w.val ∧ x.testBit i)) :
    Sim (frazil.tables.alias builder b T f.deref index rest) (digitForms T x b) (Made w.val fun t => other T 0 = 0 → t.one = false) := by
  have li : index.val.length = w.val := by rw [hi, List.length_take]; omega
  have e : f.deref.val.map (·.val.testBit) = (List.range w.val).map fun i x => decide (x < 2 ^ w.val ∧ x.testBit i) := by
    rw [Rust.deref_val]
    refine List.ext_getElem (by simp [hf.1]) fun i h₁ h₂ => funext fun x => ?_
    have hi : i < w.val := by simpa using h₂
    have := hf.2 i hi x
    rw [getElem!_pos f.val i (by omega)] at this
    simp only [List.getElem_map, List.getElem_range]
    rw [Bool.eq_iff_iff, this, decide_eq_true_eq]
  have := alias_sim builder b T f.deref index rest (li ▸ hT) (by rw [hr, List.length_drop]; omega)
  rw [e, calls_eq, hi, hr, Rust.deref_val, hf.1] at this
  rw [digitForms, width_eq hT]
  refine this.mono fun a s h => ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun z => (h.2 t ht).2 z fun φ hφ => ?_⟩⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hφ
  have := hf.2 i (by omega) 0
  rw [getElem!_pos f.val i lt] at this
  simpa using this

variable [W : Fact Words64]
theorem nonce_eq (hk : frazil.tables.constants .Three = ok k) (c : Builder) (sets fold : Usize) (short : Bool) (hs : sets.val ≤ 2 ^ 10)
    (hf : 1 ≤ fold.val) : Builder.nonce c sets fold short = nonce k sets.val fold.val short c := by
  have big := Build.umax
  have len : (k.cells.val.zip k.rows.val).zipIdx.length = 2 := by simp
  refine Sim.to_eq ?_
  unfold Builder.nonce Builder.nonce_loop nonce
  rw [hk, bind_tc_ok, run_bind]
  refine .bind' (map_loop (fun (x : Wire × Usize) y => (x.1, x.2.val) = y ∧ y.2 < 2 ^ 30) _ _ _ 0#usize 2#usize c _ (by simp) (by simp; omega) ?_ ?_) ?_
  · intro a it it' c v _ ha nx l
    replace ha : a.val < 2 := ha
    obtain ⟨fit, fitRows⟩ := cell_facts (shaped hk) ha
    have pl := places_le a.val
    have bits := fit.bits
    rw [show (k.cells.val.zip k.rows.val).zipIdx[a.val - (0#usize).val]! = ((k.cells.val[a.val]!, k.rows.val[a.val]!), a.val) by simp [ha]]
    simp only [Builder.nonce_loop.body, nx, bind_tc_ok, uncurry_apply_pair, array_at k.cells a ha, array_at k.rows a ha, run_bind, width_eq fit]
    generalize k.cells.val[a.val]! = T at *
    generalize k.rows.val[a.val]! = R at *
    have : places a.val * sets.val ≤ 1536 * 2 ^ 10 := Nat.mul_le_mul pl.2 hs
    refine .step (Calls.PLACES_at a ha) fun n hn => .step (Usize.mul_spec (x := n) (y := sets) (by rw [hn]; omega)) fun m hm => ?_
    refine .step (Usize.div_spec m (y := fold) (by omega)) fun lanes hl => .step (index_spec T _ fit) fun w hw => ?_
    refine .step (Usize.add_spec (x := w) (y := T.bits) (by omega)) fun u hu => ?_
    have : lanes.val ≤ m.val := hl ▸ Nat.div_le_self ..
    rw [← hn, ← hm, ← hl, ← hw, ← hu]
    refine .bind' (bits_sim c u lanes ((Nat.mul_le_mul (show u.val ≤ 2 ^ 7 by omega) (show lanes.val ≤ 2 ^ 21 by rw [hn] at hm; omega)).trans_lt
      (by norm_num))) ?_
    rintro ⟨fair, c1⟩ ⟨_, _⟩ ⟨rfl, lf, rfl⟩
    dsimp only at lf
    refine .step (P := fun j => j.val = if short then w.val else w.val - 1) (by split <;> step*) fun j hj => ?_
    refine .step (core.slice.Slice.split_at.spec fair.deref j (by simp; split at hj <;> omega)) fun ⟨s1, s2⟩ ⟨_, _, h1, h2⟩ => ?_
    rw [Rust.deref_val] at h1 h2
    simp only [uncurry_apply_pair, ite_bind', run_bind]
    refine .bind' (R := fun (x : Builder × _) s => Made w.val (fun _ => True) (x.2, x.1) s) ?_ ?_
    · cases short <;> simp only [Bool.false_eq_true, if_false, if_true] at hj ⊢
      · have l1 : s1.val.length = 3 + a.val := by rw [h1, List.length_take]; omega
        have := rows_sim builder c1 R.deref s1 s2 (by rw [Rust.deref_val, l1, h2, List.length_drop]; convert fitRows using 1; omega)
        rw [calls_eq, Rust.deref_val, l1, h1, h2, hj, show 3 + a.val + 1 = w.val by omega] at this
        exact .left this fun ⟨_, _⟩ _ h => (spec_ok _).2 ⟨h.1, fun t ht => ⟨(h.2 t ht).1, trivial⟩⟩
      · refine .step (digits_spec w (by omega)) fun f hf => ?_
        exact .left (digit_forms_sim c1 T w s1 s2 (hw ▸ fit) (by omega) (hj ▸ h1) (hj ▸ h2) hf) fun ⟨_, _⟩ _ h =>
          (spec_ok _).2 ⟨h.1, fun t ht => ⟨(h.2 t ht).1, trivial⟩⟩
    rintro ⟨c2, sums⟩ ⟨_, _⟩ ⟨⟨rfl, ls, rfl⟩, short'⟩
    dsimp only at ls short'
    refine .step (Usize.sub_spec (x := 17#usize) (y := a) (by simp; omega)) fun i hi => ?_
    rw [lift, ← word_eq (show i.val = 17 - a.val by simpa using hi.1), word_of_val]
    refine .bind' (.refl _) ?_
    rintro ⟨sign, c3⟩ _ rfl
    refine .step (shl_spec w (by omega)) fun x hx => .step (U64.sub_spec (x := x) (y := 1#u64) (by simp [hx, Nat.one_le_two_pow])) fun y hy => ?_
    refine .step (P := fun z => z.val = (2 ^ w.val - 1) * 2 ^ a.val ∧ 0 < z.val) ?_ fun z hz => .step (core.num.U64.wrapping_neg_spec z) fun g hg => ?_
    · step as ⟨z, hz⟩
      replace hy : y.val = 2 ^ w.val - 1 := by simpa [hx] using hy.1
      rw [hz, hy, hw]
      obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
      all_goals simp [e, U64.size, U64.numBits]
    rw [weighed_eq, hg, Nat.mod_eq_of_lt (by omega), hz.1]
    refine .bind' (.refl _) ?_
    rintro ⟨first, c4⟩ _ rfl
    refine .step (push_ok _ first (by simp; omega)) fun ps hps => ?_
    refine .bind' (lift_sim c4 .Small a lanes sums (some sign.bit) ps (by simp [bitsOf]) (fun t ht => ⟨(short' t ht).1, fun _ => .inr nofun⟩)
      (by simp [bitsOf]; omega) (by simp [hps])) ?_
    rintro ⟨c5, ps'⟩ ⟨rest, _⟩ ⟨rfl, e, -⟩
    simp only [uncurry_apply_pair, keep_eq, run_map, show ps'.val = first :: rest from e.trans (by rw [hps]; rfl)]
    refine .bind' (.refl _) ?_
    rintro ⟨o, c6⟩ _ rfl
    refine .step (Calls.PLACES_at a ha) fun n' hn' => .step (Usize.div_spec n' (y := fold) (by omega)) fun d hd => .step (push_ok v _ l) fun v' hv => ?_
    exact .ret ⟨_, v', rfl, hv, by rw [hd, hn', hn], (Nat.div_le_self ..).trans_lt (by omega)⟩
  · intro it it' c w nx
    simp only [Builder.nonce_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
  · rintro ⟨c, v⟩ ⟨l, _⟩ ⟨rfl, m, h1, h2, h3⟩
    obtain rfl : v.val = m := h1
    obtain rfl : v.val.map (fun x => (x.1, x.2.val)) = l := by simpa using map_of (ψ := id) (h2.imp fun _ _ h => h.1)
    rw [uncurry_apply_pair, by_set_eq c v.deref sets (by omega) (by rw [Rust.deref_val, h3, len]; omega) fun x hx => ?_, Rust.deref_val]
    · exact .refl _
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Rust.deref_val v ▸ hx)
      simpa using (h2.get hi (by simpa using hi)).2

theorem turns_eq (c : Builder) (p : Profile) (picks key : Wire) (hp : Seated p) : Builder.turns c p picks key = turns p picks key c := by
  have big := Build.umax
  have tl := hp.turns_le
  have B := hp.bundles_cases
  have := hp.bundles_le.1
  obtain ⟨T, eT, hT⟩ := spec_imp_exists (Calls.Profile.turns_spec p hp)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Calls.Profile.bundles_spec p hp)
  refine Sim.to_eq ?_
  unfold Builder.turns Builder.turns_loop0 turns
  rw [eT, bind_tc_ok, run_bind]
  refine .bind' (map_loop Eq _ _ _ 0#usize T c _ (by simp [hT]) (by simp; omega) ?_ ?_) ?_
  · intro s it it' c v _ hs nx l
    rw [show (List.range (turnsOf p))[s.val - (0#usize).val]! = s.val by simp [← hT, hs]]
    simp only [Builder.turns_loop0.body, Builder.turns_loop0_loop0, nx, bind_tc_ok, uncurry_apply_pair, Calls.PLACES_zero, run_bind, pick, List.map_map]
    rw [build_loop (fun i => (word (if (turnsOf p * (i % bundles p) + s.val) % 256 < i / bundles p then turnsOf p * (i % bundles p) + s.val + 256 - i / bundles p
      else turnsOf p * (i % bundles p) + s.val - i / bundles p), decide ((turnsOf p * (i % bundles p) + s.val) % 256 < i / bundles p))) _ _ _ ?_
      (fun i it it' w hi nx l => ?_) fun it it' w nx => ?_, bind_tc_ok]
    · refine .step (alloc.vec.from_elem_spec _ (s, false) 1280#usize rfl) fun u hu => ?_
      rw [vec_eq hu.1, List.map_replicate, word_of_val]
      refine .bind' (.refl _) ?_
      rintro ⟨x, c1⟩ _ rfl
      refine .bind' (.refl _) ?_
      rintro ⟨y, c2⟩ _ rfl
      exact .step (push_ok v _ l) fun v' hv => .ret ⟨_, v', rfl, hv, rfl⟩
    · rfl
    · replace hi : i.val < 1280 := hi
      have far : turnsOf p * (i.val % bundles p) < 1280 ∧ i.val / bundles p < 16 := by rcases B with e | e | e | e | e <;> rw [e.1, e.2] <;> omega
      simp only [Builder.turns_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, eb, Std.lift]
      step as ⟨t, ht⟩
      step as ⟨r, hr⟩
      rw [hb] at ht hr
      rw [← ht, ← hr, ← hT] at far ⊢
      step as ⟨m, hm⟩
      step as ⟨a, ha⟩
      step as ⟨o, ho⟩
      rw [← hm, ← ha, ← ho]
      have wraps : (UScalar.cast_fromBool .Usize (decide (o < t))).val = if o.val < t.val then 1 else 0 := by
        by_cases c : o.val < t.val <;> simp [c]
      have : (UScalar.cast_fromBool .Usize (decide (o < t))).val ≤ 1 := by rw [wraps]; split <;> omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [wraps] at hx
      have : t.val ≤ y.val := by split at hx <;> omega
      step as ⟨z, hz⟩
      step as ⟨w', hw⟩
      refine ⟨w', rfl, hw.trans (congrArg (fun u => w.val ++ [u]) (Prod.ext (word_eq ?_) (by simp)))⟩
      dsimp only
      split at hx <;> split <;> omega
    · simp only [Builder.turns_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
  · intro it it' c w nx
    simp only [Builder.turns_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
  · rintro ⟨c, v⟩ ⟨l, _⟩ ⟨rfl, m, h1, h2, -⟩
    obtain rfl : v.val = m := h1
    obtain rfl : v.val = l := by simpa using h2
    rw [uncurry_apply_pair, keep_eq]
    exact .refl _

end Refine.FrazilLarge.Script
