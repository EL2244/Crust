import Refine.Flat203.Proof.Same.OpeningAbs
import Refine.Flat203.Proof.Model.Length
import Refine.Flat203.Proof.Same.Digits
import Rust.FlatVerify203.Funs.Object
/-! # The classes of the code are the systems of the models -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Rust Finset Refine.Flat aggregate_flat_verify_203
open Aggregate.Flat3 (Sys)

/-- The layout of a system's table. -/
def layoutOf (y : Sys) : pins.Form → Refine.Flat203.Layout
  | .Whole => ⟨y.n, 13, y.lo, 0, 1⟩
  | .Half => ⟨y.n, 10, y.lo, 3, 7⟩
/-- The class is the system y with byte b. -/
structure SysIs (pin : pins.Pin) (form : pins.Form) (b : ℕ) (y : Sys) : Prop where
  kind : pin.form = form
  byte : pin.byte.val = b
  n : pin.n.val = y.n
  r : pin.row_bits.val = y.r
  digest : pin.digest = if y.spare = 0 then .Unrounded else .Rounded
  first : pin.grind_first.val = 11
  roots : pin.grind_roots.val = 12
  lo : pin.opening.row_slot_bits.val = y.lo
  column : pin.opening.column_word_bits.val = (layoutOf y form).columnWordBits
  blocks : pin.opening.word_blocks.val = (layoutOf y form).blocks
  rate : pin.opening.log_inv_rate.val = y.rate
  queries : pin.opening.queries.val = y.queries
  schedule : ScheduleIs pin.opening y.levels y.pow
def systemsOf : pins.Form → List (ℕ × Sys)
  | .Whole => Aggregate.Flat3.systems
  | .Half => Aggregate.Half.systems
/-- The form and the system at place i of the code's list. -/
def formAt (i : ℕ) : pins.Form := if i < 4 then .Whole else .Half
@[inherit_doc formAt]
def sysAt (i : ℕ) : ℕ × Sys := (systemsOf (formAt i)).getD (i % 4) (0, ⟨0, 0, 0, 0, 0, 0, 0, [], []⟩)

theorem no_level : pins.NO_LEVEL = ok ⟨0#usize, 0#usize, 0#usize⟩ := by unfold pins.NO_LEVEL; rfl

theorem class_spec (form : pins.Form) (digest : pins.Rounding) (n : Usize) (hn : n.val ≤ 10) {s : pins.Schedule}
    (hs : pins.level3.schedule form n = ok s) (f d : ℕ) (hf : form = .Whole ∧ f = 0 ∨ form = .Half ∧ f = 1)
    (hd : digest = .Rounded ∧ d = 0 ∨ digest = .Unrounded ∧ d = 1) :
    pins.level3.class form digest n ⦃ p => p.byte.val = 128 + n.val + 16 * f + 32 * d ∧ p.form = form ∧ p.digest = digest ∧
      p.n = n ∧ p.row_bits.val = n.val / 2 + 2 ∧ p.grind_first = 11#u32 ∧ p.grind_roots = 12#u32 ∧ p.opening = s ⦄ := by
  unfold pins.level3.class
  have h1 : (UScalar.cast .U8 n).val = n.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 256; omega)
  have h2 : (IScalar.hcast .U8 (read_discriminant form : Isize)).val = f := by rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [IScalar.hcast_val_eq]; simp [read_discriminant, pins.Form.read_discriminant])
  have h3 : (IScalar.hcast .U8 (read_discriminant digest : Isize)).val = d := by rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [IScalar.hcast_val_eq]; simp [read_discriminant, pins.Rounding.read_discriminant])
  have hf' : f ≤ 1 := by omega
  have hd' : d ≤ 1 := by omega
  simp only [lift, bind_tc_ok, hs]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  step as ⟨g, hg⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine ⟨by omega, by omega⟩

def lv (a b c : Usize) : pins.Level := ⟨a, b, c⟩
def sched (lo cw wb rate q : Usize) (a b : pins.Level) (len : Usize) (g h i : U32) (glen : Usize) : pins.Schedule :=
  ⟨lo, cw, wb, rate, q, ⟨Array.make 3#usize [a, b, lv 0#usize 0#usize 0#usize], len⟩, ⟨Array.make 4#usize [g, h, i, 0#u32], glen⟩⟩
theorem schedule_eq :
    pins.level3.schedule .Whole 6#usize = ok (sched 0#usize 0#usize 1#usize 8#usize 46#usize (lv 4#usize 10#usize 37#usize)
      (lv 0#usize 0#usize 0#usize) 1#usize 20#u32 19#u32 0#u32 2#usize) ∧
    pins.level3.schedule .Whole 8#usize = ok (sched 2#usize 0#usize 1#usize 7#usize 52#usize (lv 4#usize 9#usize 41#usize)
      (lv 3#usize 12#usize 31#usize) 2#usize 22#u32 19#u32 18#u32 3#usize) ∧
    pins.level3.schedule .Whole 10#usize = ok (sched 3#usize 0#usize 1#usize 7#usize 52#usize (lv 4#usize 11#usize 33#usize)
      (lv 4#usize 14#usize 26#usize) 2#usize 22#u32 22#u32 22#u32 3#usize) ∧
    pins.level3.schedule .Half 6#usize = ok (sched 2#usize 3#usize 7#usize 12#usize 31#usize (lv 0#usize 0#usize 0#usize)
      (lv 0#usize 0#usize 0#usize) 0#usize 18#u32 0#u32 0#u32 1#usize) ∧
    pins.level3.schedule .Half 8#usize = ok (sched 5#usize 3#usize 7#usize 10#usize 37#usize (lv 4#usize 12#usize 31#usize)
      (lv 0#usize 0#usize 0#usize) 1#usize 19#u32 18#u32 0#u32 2#usize) ∧
    pins.level3.schedule .Half 10#usize = ok (sched 6#usize 3#usize 7#usize 9#usize 41#usize (lv 4#usize 13#usize 28#usize)
      (lv 0#usize 0#usize 0#usize) 1#usize 19#u32 22#u32 0#u32 2#usize) := by
  have v6 : (6#usize).val = 6 := rfl
  have v8 : (8#usize).val = 8 := rfl
  have v10 : (10#usize).val = 10 := rfl
  have r3 (x : pins.Level) : Array.repeat 3#usize x = Array.make 3#usize [x, x, x] := Std.Array.ext _ _ (by simp [List.replicate])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [pins.level3.schedule, pins.one, pins.two, pins.none, no_level, pins.level, bind_tc_ok, index_eq,
      Array.make_val, Array.repeat_val, v6, v8, v10, r3, uncurry_apply_pair] <;> rfl

theorem scheduleIs_of {x : pins.Schedule} {vs : List Aggregate.Iop.Inner.Open.Level} {gs : List ℕ}
    (h1 : x.levels.len.val = vs.length ∧ vs.length ≤ 3 ∧ gs.length = vs.length + 1)
    (h2 : (x.levels.items.val.take vs.length).map (fun v => (v.fold.val, v.log_inv_rate.val, v.queries.val)) =
      vs.map fun v => (v.fold, v.rate, v.queries))
    (h3 : (x.grinding.items.val.take gs.length).map (·.val) = gs ∧ ∀ g ∈ gs, g ≤ 56) : ScheduleIs x vs gs := by
  refine ⟨h1, fun l h => ?_, fun l h => ?_⟩
  · have e := congrArg (·[l]?) h2
    have hl : l < x.levels.items.val.length := by simp; omega
    simp only [List.getElem?_map, List.getElem?_take, if_pos h, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hl,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨_, List.getElem?_eq_getElem hl, e⟩
  · have e := congrArg (·[l]?) h3.1
    have hl : l < x.grinding.items.val.length := by simp; omega
    simp only [List.getElem?_map, List.getElem?_take, if_pos h, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hl,
      Option.map_some, Option.some.injEq] at e
    exact ⟨_, List.getElem?_eq_getElem hl, e, h3.2 _ (List.getElem_mem h)⟩

theorem class_sys (i : ℕ) (digest : pins.Rounding) (n : Usize) {s : pins.Schedule}
    (hs : pins.level3.schedule (formAt i) n = ok s) (hi : i < 8) (hn : n.val = (sysAt i).2.n)
    (hd : digest = if (sysAt i).2.spare = 0 then .Unrounded else .Rounded)
    (h1 : s.row_slot_bits.val = (sysAt i).2.lo ∧ s.column_word_bits.val = (layoutOf (sysAt i).2 (formAt i)).columnWordBits ∧
      s.word_blocks.val = (layoutOf (sysAt i).2 (formAt i)).blocks ∧ s.log_inv_rate.val = (sysAt i).2.rate ∧
      s.queries.val = (sysAt i).2.queries) (h2 : ScheduleIs s (sysAt i).2.levels (sysAt i).2.pow) :
    pins.level3.class (formAt i) digest n ⦃ p => SysIs p (formAt i) (sysAt i).1 (sysAt i).2 ⦄ := by
  have k : ∀ i < 8, (sysAt i).2.n ≤ 10 ∧
      (sysAt i).1 = 128 + (sysAt i).2.n + 16 * (i / 4) + 32 * (if (sysAt i).2.spare = 0 then 1 else 0) := by decide
  refine WP.spec_mono (class_spec _ digest n (hn ▸ (k i hi).1) hs (i / 4) (if (sysAt i).2.spare = 0 then 1 else 0) ?_ ?_) ?_
  · unfold formAt; split
    · exact .inl ⟨rfl, by omega⟩
    · exact .inr ⟨rfl, by omega⟩
  · rw [hd]; split <;> simp
  · rintro p ⟨a, b, c, d, e, f, g, rfl⟩
    exact ⟨b, by rw [a, hn, (k i hi).2], by rw [d, hn], by rw [e, hn]; rfl, c.trans hd, by rw [f]; rfl, by rw [g]; rfl,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2⟩

theorem PINS_spec : pins.level3.PINS ⦃ a => ∀ i (h : i < a.val.length), SysIs a.val[i] (formAt i) (sysAt i).1 (sysAt i).2 ⦄ := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := schedule_eq
  unfold pins.level3.PINS
  refine WP.spec_bind (class_sys 0 .Rounded 6#usize s0 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p0 h0 => ?_
  refine WP.spec_bind (class_sys 1 .Rounded 8#usize s1 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p1 h1 => ?_
  refine WP.spec_bind (class_sys 2 .Rounded 10#usize s2 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p2 h2 => ?_
  refine WP.spec_bind (class_sys 3 .Unrounded 10#usize s2 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p3 h3 => ?_
  refine WP.spec_bind (class_sys 4 .Rounded 6#usize s3 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p4 h4 => ?_
  refine WP.spec_bind (class_sys 5 .Rounded 8#usize s4 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p5 h5 => ?_
  refine WP.spec_bind (class_sys 6 .Rounded 10#usize s5 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p6 h6 => ?_
  refine WP.spec_bind (class_sys 7 .Unrounded 10#usize s5 (by decide) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    (scheduleIs_of ⟨rfl, by decide, rfl⟩ (by simp only [sched, Array.make_val]; rfl)
      ⟨by simp only [sched, Array.make_val]; rfl, by decide⟩)) fun p7 h7 => ?_
  simp only [WP.spec_ok, Array.make_val, List.length_cons, List.length_nil]
  intro i h
  interval_cases i <;> assumption

/-- The byte of the system for s signers. -/
def byteOf (form : pins.Form) (s : ℕ) : ℕ :=
  (if s + 10 ≤ 64 then 134 else if s + 10 ≤ 256 then 136 else if s + 10 ≤ 1024 then 138 else 170) +
    match form with | .Whole => 0 | .Half => 16
theorem form_eq (f g : pins.Form) : pins.Form.Insts.CoreCmpPartialEqForm.eq f g ⦃ b => b = true ↔ f = g ⦄ := by
  cases f <;> cases g <;> simp [pins.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, pins.Form.read_discriminant]
theorem SysIs.slots {p : pins.Pin} {form : pins.Form} {b : ℕ} {y : Sys} (h : SysIs p form b y) (hn : y.n ≤ 10)
    (hy : y.spare = 0 ∨ y.spare = 10) (s : Usize) (hs : s.val ≤ 1024) : p.slots s ⦃ r => r.val = s.val + y.spare ⦄ := by
  refine WP.spec_mono (slots_spec (dig := true) (rounded := decide (y.spare ≠ 0)) (by simpa [DigestIs] using h.digest) s (by omega)) ?_
  intro r hr
  rw [hr, h.n]
  rcases hy with e | e <;> simp [e, Aggregate.Registered.cutOf, hn]

/-- The class at place j serves s signers in the form. -/
def Picks (form : pins.Form) (s j : ℕ) : Prop := formAt j = form ∧ 1 ≤ s ∧ s + (sysAt j).2.spare ≤ 2 ^ (sysAt j).2.n
theorem first_pick (form : pins.Form) (s i : ℕ) (hi : i < 8) (hp : Picks form s i) (hj : ∀ j < i, ¬ Picks form s j) :
    (sysAt i).1 = byteOf form s := by
  have a0 := hj 0; have a1 := hj 1; have a2 := hj 2; have a4 := hj 4; have a5 := hj 5; have a6 := hj 6
  clear hj
  obtain ⟨rfl, h1, h2⟩ := hp
  interval_cases i <;> simp [Picks, byteOf, formAt, sysAt, systemsOf, Aggregate.Flat3.systems, Aggregate.Half.systems] at * <;>
    split_ifs <;> omega
theorem last_pick (form : pins.Form) (s : ℕ) (hs : s ≤ 1024) (hj : ∀ j < 8, ¬ Picks form s j) : s = 0 := by
  have a3 := hj 3; have a7 := hj 7
  cases form <;> simp [Picks, formAt, sysAt, systemsOf, Aggregate.Flat3.systems, Aggregate.Half.systems] at a3 a7 <;> omega
theorem pin_spec (form : pins.Form) (s : Usize) (hs : s.val ≤ 1024) : pins.pin form s ⦃ o => match o with
    | some p => 1 ≤ s.val ∧ ∃ y, (systemsOf form).lookup (byteOf form s.val) = some y ∧ (byteOf form s.val, y) ∈ systemsOf form ∧
      SysIs p form (byteOf form s.val) y ∧ s.val + y.spare ≤ 2 ^ y.n
    | none => s.val = 0 ⦄ := by
  have k : ∀ i < 8, (sysAt i).2.n ≤ 10 ∧ ((sysAt i).2.spare = 0 ∨ (sysAt i).2.spare = 10) ∧
      (systemsOf (formAt i)).lookup (sysAt i).1 = some (sysAt i).2 ∧ sysAt i ∈ systemsOf (formAt i) := by
    intro i hi; interval_cases i <;> refine ⟨by decide, by decide, rfl, by simp [sysAt, formAt, systemsOf, Aggregate.Flat3.systems, Aggregate.Half.systems]⟩
  let picks := Picks form s.val
  have first := first_pick form s.val
  have last := last_pick form s.val hs
  unfold pins.pin
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists PINS_spec
  simp only [ea, lift, bind_tc_ok]
  have h8 : (Slice.len (Array.to_slice a)).val = 8 := by simp
  unfold pins.pin_loop
  refine span_scan stepsSize _ (fun i => ∀ j < i, ¬ picks j) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    rw [h8] at hi
    have hl : i.val < a.val.length := by simpa using hi
    have hp := ha i.val hl
    obtain ⟨k1, k2, k3, k4⟩ := k i.val hi
    have next (h : ¬ picks i.val) : ∀ j < i.val + 1, ¬ picks j := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      exacts [hI j h', h]
    unfold pins.pin_loop.body
    simp only [e, ea, bind_tc_ok, pins.level3.Pin.kind, uncurry_apply_pair]
    step as ⟨p, ep⟩
    rw [← ep] at hp
    step with form_eq as ⟨b, hb⟩
    rw [hp.kind] at hb
    split
    · split
      · step with one_shl _ (by rw [hp.n]; omega) as ⟨w, hw⟩
        rw [hp.n] at hw
        split
        · step with hp.slots k1 k2 s hs as ⟨u, hu⟩
          step with one_shl _ (by rw [hp.n]; omega) as ⟨w', hw'⟩
          rw [hp.n] at hw'
          split
          · have pk : picks i.val := ⟨hb.1 ‹_›, by scalar_tac, by scalar_tac⟩
            have eb := first _ hi pk hI
            refine (WP.spec_ok _).2 (.inr ⟨_, rfl, pk.2.1, _, ?_, ?_, ?_, pk.2.2⟩)
            · rw [← eb, ← pk.1]; exact k3
            · rw [← eb, ← pk.1]; exact k4
            · rw [← eb, ← pk.1]; exact hp
          · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun pk => by have := pk.2.2; scalar_tac⟩)
        · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun pk => by have := pk.2.2; scalar_tac⟩)
      · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun pk => by have := pk.2.1; scalar_tac⟩)
    · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun pk => ‹¬ b = true› (hb.2 pk.1)⟩)
  · intro it it' e hI
    unfold pins.pin_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, last (by simpa [h8] using hI)⟩

end Refine.Flat203.Code
