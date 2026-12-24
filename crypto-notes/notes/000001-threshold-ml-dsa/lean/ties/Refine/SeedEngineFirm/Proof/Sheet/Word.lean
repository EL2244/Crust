import Refine.SeedEngineFirm.Proof.Sheet.Row
import Refine.SeedEngineFirm.Proof.Vectors.Narrow
import Refine.SeedEngine.Proof.ImageWeights
/-! # The row on a word -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Book IsRows IsBook overTwo)
open seed_engine.firm.account.sheet (Sheet)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Build (word)
variable {s : Sheet} {p : Page} {t : keys.Terms}

theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := usize_mk_val n (by have := usize_big; omega)
theorem word_of {n : ℕ} {a : Usize} (h : a.val = n) : a = word n := UScalar.eq_of_val_eq (h ▸ (usize_mk_val _ (by scalar_tac)).symm)
theorem below_pow (ht : Valid t) : t.n.val < 2 ^ degreeOf t := by have := (degree_of ht).2; have := ht.2.2.2.2.1; omega
theorem down_weight (ht : Valid t) {n h U j : ℕ} (h1 : 1 ≤ n) (le : n ≤ h) (hU : U < 2 ^ t.n.val) (hj : j < t.n.val) (a : ℕ) :
    readAt (genL n) (weightZ t h U j a) = weightZ t n U j a := by
  have hm := (degree_of ht).1
  have lt := below_pow ht
  have e (a : ℕ) : down le (digits (zetaL (degreeOf t) h) a) = digits (zetaL (degreeOf t) n) a := by
    rw [digits_along _ (Nat.lt_two_pow_self (n := a)), digits_along _ (Nat.lt_two_pow_self (n := a)), along_map, down_zeta hm h1]
  rw [← down_eq le, weightZ, map_weight (down le) (x := pointZ (degreeOf t) h) (y := pointZ (degreeOf t) n) (fun l => e _), weightZ]
  · congr 1
    unfold slotZ
    split_ifs
    exacts [map_zero _, e _]
  · intro l hl
    have : l < t.n.val := Vectors.listed_lt (k := (listed U).idxOf l) hU (List.idxOf_lt_length_of_mem (by
      rw [← List.mem_toFinset, listed_toFinset]; exact Finset.mem_of_mem_erase hl)) |>.trans_eq' (by simp)
    exact unit_digitsZ hm (h1.trans le) (by omega) (by omega) (by have := Finset.ne_of_mem_erase hl; omega)
/-- The rings that a commit can have. -/
def Commits (ring : Ring) : Prop := ring = .K ∨ ring = .F ∨ ring = .P26 ∨ ∃ n, ring = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 32
theorem weighed_spec (W : Words64) (ht : Valid t) {ring m pl c d v} (hr : Commits ring) (hv : IsVec m pl (widened ring) c d v) (tv : v.There)
    (U : U32) (j : Usize) (hU : U.val < 2 ^ t.n.val) (hj : j.val < t.n.val) : firm.account.forms.weighed t ring d U j ⦃ r =>
      IsVec m 1 ring c r (narrowed ring (v.scale (weightsAt t U.val j.val 0))) ∧ (narrowed ring (v.scale (weightsAt t U.val j.val 0))).There ⦄ := by
  have slot : (0#usize).val < t.slots.val := ht.2.2.2.2.1
  have hm := (degree_of ht).1
  rcases hr with rfl | rfl | rfl | ⟨n, rfl, h1, h2⟩
  · obtain ⟨x, rfl, rfl, rfl⟩ := IsVec.k hv tv
    simp only [firm.account.forms.weighed, class_eq, bind_tc_ok]
    refine spec_bind (Vectors.weight_spec ht _ U j _ hj hU slot (by decide)) fun a ha => ?_
    simp only [firm.account.forms.scaled, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (small_spec t ht) fun e he => spec_bind (embedK_spec e _ he (Vectors.bits_down hm.bounds.2.1 ha)) fun w hw => ?_
    refine spec_bind (Account.map_each (G := fun _ => True) (G' := fun _ => True) (φ := elK) (op := (k.K.times · w)) (f := (elK w * ·))
      (fun a _ => spec_mono (timesK_spec a w) fun _ h => ⟨trivial, h.trans (mul_comm ..)⟩) x.slice (by simp)) fun r hr => (spec_ok _).2 ⟨?_, nofun⟩
    exact ⟨rfl, hr.1, hw ▸ hr.2.2⟩
  · obtain ⟨x, rfl, rfl, rfl, g⟩ := IsVec.f hv tv
    simp only [firm.account.forms.weighed, class_eq, bind_tc_ok]
    refine spec_bind (Vectors.weight_spec ht _ U j _ hj hU slot (by decide)) fun a ha => ?_
    simp only [firm.account.forms.scaled, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Account.map_each (φ := elF) (op := (fq.F.scale · a)) (f := (inF (res a) * ·))
      (fun u hu => spec_mono (scaleF_spec u a hu ha.1) fun _ h => ⟨h.1, h.2.trans (mul_comm ..)⟩) x.slice g) fun r hr => (spec_ok _).2 ⟨?_, nofun⟩
    exact ⟨rfl, hr.1, hr.2.1, (show res a = _ from ha.2) ▸ hr.2.2⟩
  · obtain ⟨x, rfl, rfl, rfl, g⟩ := IsVec.p26 hv tv
    simp only [firm.account.forms.weighed, class_eq, bind_tc_ok]
    refine spec_bind (Vectors.weight_spec ht _ U j _ hj hU slot (by decide)) fun a ha => ?_
    simp only [firm.account.forms.scaled, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Account.map_each (φ := elP) (op := (fp.P.scale · a)) (f := (inP (resS a) * ·))
      (fun u hu => spec_mono (fp.P.scale_spec u a hu ha.1) fun _ h => ⟨h.1, h.2.trans (mul_comm ..)⟩) x.slice g) fun r hr => (spec_ok _).2 ⟨?_, nofun⟩
    exact ⟨rfl, hr.1, hr.2.1, (show resS a = _ from ha.2) ▸ hr.2.2⟩
  · obtain ⟨x, rfl, rfl, -, rfl, -⟩ := IsVec.lam hv tv
    simp only [firm.account.forms.weighed]
    refine spec_bind (small_spec t ht) fun e he => ?_
    simp only [vecClone_eq lam.Lam.Insts.CoreCloneClone Account.cloneL, bind_tc_ok]
    refine spec_bind (Polys.lam_powers W e he n h1 (by omega)) fun z hz => spec_bind (Words.Rings.slot_val t _ ht slot) fun a ha => ?_
    have ha : a.val = 0 := by simpa [Words.Rings.slotNum] using ha
    refine spec_bind (Gr.lagrange_spec (n := n.val) (by omega) he t.n.val U j a (below_pow ht) hU (by rw [ha]; positivity) hj
      (by have := ht.2.2.1; omega)) fun g hg => spec_bind (Polys.lam_embed hm z.deref g n h1 (by omega) (by rwa [deref_val])) fun w hw => ?_
    have ew : elL n.val w = weightZ t n.val U.val j.val 0 := by
      rw [hw.2, ← embedL_eq hm h1, Gr.elG_eq, hg.2, embedL_weight hm h1 (below_pow ht) hU hj, embedL_digits, ha]
      simp [weightZ, slotZ, digits]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Account.map_each (G := fun _ => True) (G' := fun a => Under n.val a.val) (φ := elL n.val) (op := (lam.Lam.times · w n))
      (f := (· * elL n.val w)) (fun a _ => Polys.lam_times a w n (by omega)) x.slice (by simp)) fun r hr => (spec_ok _).2 ⟨?_, nofun⟩
    refine ⟨⟨n, rfl, rfl, h1, by omega⟩, hr.1, hr.2.1, hr.2.2.trans ?_⟩
    simp only [Vec.ls, Vec.scale, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    have le : n.val ≤ (32#usize).val := h2
    simp only [Function.comp, ew, weightsAt, ← down_eq le, map_mul]
    rw [down_eq, down_eq, down_weight ht h1 le hU hj, Account.read_el le, mul_comm]
theorem rows_of {m k ring c d v} (hr : CheckRing ring) (h : IsVec m k ring c d v) (tv : v.There) : AreRows m ring c d v := by
  rcases hr with rfl | rfl | ⟨n, rfl, -⟩ | rfl | rfl | rfl
  case inr.inr.inl => obtain ⟨x, rfl, rfl, -, rfl, -⟩ := IsVec.lam h tv; exact ⟨x, rfl, rfl, rfl⟩
  all_goals exact ⟨IsVec.other h nofun _ _, tv⟩
theorem Commits.check {ring} (h : Commits ring) : CheckRing ring := by
  rcases h with rfl | rfl | rfl | ⟨n, rfl, h1, h2⟩ <;> simp [CheckRing]; omega
/-- Zero less a value. -/
theorem negated_spec (W : Words64) {ring m d v} (hr : Commits ring) (hv : AreRows m ring 1 d v) : (do
      let z ← firm.account.forms.x_zero d
      firm.account.forms.minus ring z d) ⦃ r => AreRows m ring 1 r v.neg ⦄ ∧ lenOf d = 1 := by
  have one {T R : Type} [CommRing R] {l : List T} (h : l.length = 1) (φ : T → R) : List.zipWith (· - ·) [0] (l.map φ) = (l.map φ).map (- ·) := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h; simp
  rcases hr with rfl | rfl | rfl | ⟨n, rfl, h1, h2⟩
  · obtain ⟨x, rfl, rfl, l⟩ := IsVec.k hv.1 hv.2
    simp only [firm.account.forms.x_zero, lift, bind_tc_ok]
    refine ⟨spec_mono ((Account.carriesK W).minus _ _ [0] _ ⟨_, rfl, by simp [fieldK], by simp [fieldK, Array.make, alloc.slice.Slice.into_vec]⟩ (.inl ⟨x, rfl, by simp [fieldK], rfl⟩)
      (by simp [l])) ?_, by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, l]⟩
    rintro _ ⟨r, rfl, -, e⟩
    rw [one l] at e
    exact ⟨⟨rfl, by simpa [l] using congrArg List.length e, e⟩, nofun⟩
  · obtain ⟨x, rfl, rfl, l, g⟩ := IsVec.f hv.1 hv.2
    simp only [firm.account.forms.x_zero, lift, bind_tc_ok]
    refine ⟨spec_mono ((Account.carriesF W).minus _ _ [0] _ ⟨_, rfl, by simpa [fieldF, Array.make, alloc.slice.Slice.into_vec] using isF_zero.1, by simpa [fieldF, Array.make, alloc.slice.Slice.into_vec] using isF_zero.2⟩
      (.inl ⟨x, rfl, g, rfl⟩) (by simp [l])) ?_, by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, l]⟩
    rintro _ ⟨r, rfl, g, e⟩
    rw [one l] at e
    exact ⟨⟨rfl, by simpa [l] using congrArg List.length e, g, e⟩, nofun⟩
  · obtain ⟨x, rfl, rfl, l, g⟩ := IsVec.p26 hv.1 hv.2
    simp only [firm.account.forms.x_zero, lift, bind_tc_ok]
    refine ⟨spec_mono ((Account.carriesP W).minus _ _ [0] _ ⟨_, rfl, by simpa [fieldP, Array.make, alloc.slice.Slice.into_vec] using isP26_zero.1, by simpa [fieldP, Array.make, alloc.slice.Slice.into_vec] using isP26_zero.2⟩
      (.inl ⟨x, rfl, g, rfl⟩) (by simp [l])) ?_, by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, l]⟩
    rintro _ ⟨r, rfl, g, e⟩
    rw [one l] at e
    exact ⟨⟨rfl, by simpa [l] using congrArg List.length e, g, e⟩, nofun⟩
  · obtain ⟨x, rfl, l, rfl⟩ := hv
    have C := (Account.carriesL W 2 n h1 h2).minus
    rw [Account.wholeL] at C
    simp only [firm.account.forms.x_zero, lift, bind_tc_ok]
    refine ⟨spec_mono (C _ _ [0] _ ⟨_, rfl, by simp [fieldL], by simpa [fieldL, Array.make, alloc.slice.Slice.into_vec] using (Polys.lam_zero n.val).2⟩
      (.inl ⟨x, rfl, by simp [fieldL], rfl⟩) (by simp [l])) ?_, by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, l]⟩
    rintro _ ⟨r, rfl, -, e⟩
    rw [one l] at e
    exact ⟨r, rfl, by simpa [l] using congrArg List.length e, congrArg (Vec.two n.val) e.symm⟩

abbrev five : List Ring := [.K, .F, .P26, .L 17#usize, .L 22#usize]
theorem ask_spec (ht : Valid t) (ring : Ring) :
    program.firm.ask t ring 1#usize ⦃ a => a = askFor ring (wordCount (degreeOf t) ring 1) (0, 1) ⦄ := by
  have := usize_big
  unfold program.firm.ask
  refine spec_bind (small_spec t ht) fun e he => ?_
  have := he.1.bounds
  refine spec_bind (Pₘ := fun c => c.val = wordCount (degreeOf t) ring 1) ?_ fun c hc => ?_
  · rw [← he.2.1] at this ⊢
    cases ring <;> simp only [wordCount, upto] <;> step*
  · simp only [class_eq, bind_tc_ok, spec_ok, askFor, word_of hc]
    rw [word_of (a := 0#usize) (n := 0) (by simp), word_of (a := 1#usize) (n := 1) (by simp)]; rfl
theorem fresh_spec (rings : Slice Ring) (i : Usize) (hi : i.val < rings.val.length) : firm.account.rows.fresh rings i ⦃ b =>
    (b = true ↔ rings.val[i.val] ∈ five ∧ rings.val[i.val] ∉ rings.val.take i.val) ⦄ := by
  unfold firm.account.rows.fresh check.prove.COUNT
  step as ⟨k, hk⟩
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  have e : a.val = five := by rw [ha, to_slice_val, rings_val, hk]; rfl
  simp only [among, bind_tc_ok, e, ← hr, decide_eq_true_eq]
  split
  · step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    subst hu hr
    simp only [hb, List.slice, List.drop_zero, Nat.sub_zero]
    simp [*]
  · exact (spec_ok _).2 (by tauto)
theorem listed_spec (ht : Valid t) (rings : Slice Ring) (ring : Ring) (good : Bool) : firm.account.rows.listed t rings ring good ⦃ asks wanted a g =>
    (g = true ↔ good = true ∧ rings.val.Nodup ∧ ∀ x ∈ rings.val, x ∈ five) ∧
      asks.val = rings.val.map (fun r => askFor r (wordCount (degreeOf t) r 1) (0, 1)) ∧ wanted.val = rings.val.map (fun r => decide (r = ring)) ∧
      (g = true → a.val = rings.val.idxOf ring) ⦄ := by
  unfold firm.account.rows.listed firm.account.rows.listed_loop
  refine Batch.Proof.list_loop rings.val _ (fun l (x : Bool × alloc.vec.Vec firm.words.Ask × alloc.vec.Vec Bool × Usize) =>
    (x.1 = true ↔ good = true ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ five) ∧
      x.2.1.val = l.map (fun r => askFor r (wordCount (degreeOf t) r 1) (0, 1)) ∧ x.2.2.1.val = l.map (fun r => decide (r = ring)) ∧
      (x.1 = true → x.2.2.2.val = if ring ∈ l then l.idxOf ring else rings.val.length)) _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨g, a, w, k⟩ hi e ⟨h1, h2, h3, h4⟩ -
    have := rings.property
    dsimp only at h1 h2 h3 h4
    simp only [firm.account.rows.listed_loop.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    refine spec_bind (fresh_spec rings i hi) fun b hb => spec_bind (ask_spec ht r) fun q hq => ?_
    refine spec_bind (alloc.vec.Vec.push_spec a q (by rw [h2]; simp; omega)) fun a' ha' => ?_
    simp only [ringEq_eq, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec w _ (by rw [h3]; simp; omega)) fun w' hw' => ?_
    have c1 : (g && b) = true ↔ good = true ∧ (rings.val.take i.val ++ [r]).Nodup ∧ ∀ x ∈ rings.val.take i.val ++ [r], x ∈ five := by
      simp only [Bool.and_eq_true, h1, hb, ← hr, List.nodup_append, List.nodup_singleton, List.mem_singleton, List.mem_append, true_and, or_imp,
        forall_and, forall_eq]
      exact ⟨fun ⟨⟨a, b, c⟩, d, e⟩ => ⟨a, ⟨b, fun x hx y => e (y ▸ hx)⟩, c, d⟩, fun ⟨a, ⟨b, e⟩, c, d⟩ => ⟨⟨a, b, c⟩, d, fun x => e _ x rfl⟩⟩
    rw [← hr]
    split <;> refine (spec_ok _).2 ⟨_, rfl, c1, by simp [ha', h2, hq], by simp [hw', h3], fun c => ?_⟩
    · obtain rfl : r = ring := of_decide_eq_true ‹_›
      have n := (hb.1 (Bool.and_eq_true_iff.1 c).2).2
      rw [← hr] at n
      simp [List.idxOf_append, n, hi.le]
    · have n : ¬ ring = r := fun e => by simp [e] at *
      rw [h4 (Bool.and_eq_true_iff.1 c).1]
      by_cases m : ring ∈ rings.val.take i.val <;> simp [List.idxOf_append, m, n]
  · rintro it it' ⟨g, a, w, k⟩ e ⟨h1, h2, h3, h4⟩
    simp only [firm.account.rows.listed_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3, fun c => (h4 c).trans ?_⟩
    split_ifs with m
    exacts [rfl, (List.idxOf_eq_length m).symm]
theorem put_marks_spec (W : Words64) (rings : Slice Ring) (out : alloc.vec.Vec U8) (h : out.val.length + rings.val.length < 2 ^ 60) :
    firm.account.rows.put_marks rings out ⦃ r => bytes r.val = bytes out.val ++ rings.val.flatMap fun a => le 1 (ringByte a) ⦄ := by
  have := umax W
  unfold firm.account.rows.put_marks firm.account.rows.put_marks_loop
  refine spec_mono (Account.join_loop (fun o : alloc.vec.Vec U8 => bytes o.val) rings.val _ (fun _ => True) _ _ out (by simp) trivial ?_ ?_)
    fun r h => h.1
  · intro i it it' o hi e _ hl
    rw [length_flatMap (n := 1) (by simp)] at hl
    simp only [firm.account.rows.put_marks_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    refine spec_bind (mark_spec a) fun b hb => spec_bind (alloc.vec.Vec.push_spec o b (by simp at hl; omega)) fun u hu => (spec_ok _).2 ⟨u, rfl, ?_⟩
    rw [hu, bytes_append, ← ha, ← hb]; rfl
  · intro it it' o e
    simp [firm.account.rows.put_marks_loop.body, e]
theorem five_commits {r : Ring} (h : r ∈ five) : Commits r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Commits]
theorem count_le (ht : Valid t) (r : Ring) : wordCount (degreeOf t) r 1 ≤ 256 ∧ 0 < wordCount (degreeOf t) r 1 := by
  rcases (degree_of ht).1 with e | e | e <;> cases r <;> simp [wordCount, upto, e]
/-- The words of a commit are those that whole takes. -/
theorem ask_whole (ht : Valid t) {r : Ring} (h : Commits r) : let a := askFor r (wordCount (degreeOf t) r 1) (0, 1)
    (askRing a, a.count.val) = wordsFor (degreeOf t) r 1 ∧ a.«class» ≠ .Large := by
  have := count_le ht r
  simp only [askFor, word_val (show wordCount (degreeOf t) r 1 < 2 ^ 32 by omega)]
  rcases h with rfl | rfl | rfl | ⟨n, rfl, -⟩ <;> simp [askRing, unitRing, classNo, classOf, wordsFor, wordCount]
theorem combine_two {ι : Type} {r c} {I : Finset ι} {w y} : (combine r c I w y).There ∧ ∀ h l, combine r c I w y = .two h l → ∃ n, (r = .Z n ∨ r = .L n) ∧ h = n.val := by
  cases r <;> refine ⟨nofun, fun h l e => ?_⟩ <;> first | cases e; exact ⟨_, by simp, rfl⟩ | cases e
/-- A word of a commit, joined to a whole element and weighed. -/
theorem whole_weighed (W : Words64) (H : Wholes) (ht : Valid t) {ring d v} (hr : Commits ring) (tv : v.There) (h32 : ∀ h l, v = .two h l → h = 32)
    (hv : IsVec (degreeOf t) (degreeOf t) (wordsFor (degreeOf t) ring 1).1 (wordsFor (degreeOf t) ring 1).2 d v) (U : U32) (j : Usize)
    (hU : U.val < 2 ^ t.n.val) (hj : j.val < t.n.val) {β} {f : store.Data → Result β} {post}
    (hf : ∀ r, IsVec (degreeOf t) 1 ring 1 r (weighedWord t ring 1 U.val j.val v) → (weighedWord t ring 1 U.val j.val v).There → f r ⦃ post ⦄) :
    (do let w ← firm.tally.whole t ring 1#usize d; let r ← firm.account.forms.weighed t ring w U j; f r) ⦃ post ⦄ := by
  refine spec_bind ((H W).1 t ring 1#usize d v ht (by simp [cap]) tv (by simpa using hv) h32) fun w hw => ?_
  rw [if_pos (by rcases hr with rfl | rfl | rfl | ⟨n, rfl, -⟩ <;> simp)] at hw
  exact spec_bind (weighed_spec W ht hr (by simpa using hw) (by rcases hr with rfl | rfl | rfl | ⟨n, rfl, -⟩ <;> exact nofun) U j hU hj) fun r h => hf r h.1 h.2

end Refine.SeedEngineFirm.Proof.Sheet
