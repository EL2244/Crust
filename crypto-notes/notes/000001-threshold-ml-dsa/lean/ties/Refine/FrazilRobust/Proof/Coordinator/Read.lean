import Refine.FrazilRobust.Proof.Coordinator.Hearing
/-! # The elements in the clear of all answers -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem last_spec (hr : IsCourse r c) : Run.last r ⦃ m b => m.val = c.masks ∧ b.val = c.bodies ⦄ := by
  unfold Run.last Course.masks Course.bodies
  rw [← hr.reads.tale, tale, List.getLast?_map]
  simp only [core.slice.Slice.last, deref_val, bind_tc_ok]
  cases r.story.steps.val.getLast? <;> simp
omit X in
theorem parts_le (hg : Robust g.profile) {n H} (hc : FitCourse g c n H) : c.keyBytes g ≤ 544 ∧ c.keepers g ≤ 9 ∧ c.masks ≤ 16 ∧ c.bodies ≤ 16 := by
  have := robust_sizes hg; have := hc.sizes
  unfold Course.keyBytes Course.keepers
  split_ifs <;> omega
theorem each_spec (G : Ground g t) : frazil.view.body_bytes g.profile ⦃ n => 32 + n.val = Course.each g ∧ n.val ≤ 4096 ⦄ :=
  spec_mono (Frazil.Proof.body_bytes_on _ G.words G.served) fun _ h => by
    rw [h]; exact ⟨rfl, (bodyBytes_le G.served G.robust).2.1⟩
omit X in
theorem two_tags : (2#usize * story.TAG : Result Usize) ⦃ n => n.val = 32 ⦄ := by
  have := kinds_val.2.2.2.2.2.2
  step as ⟨n, hn⟩
  omega
theorem run_parts_spec (G : Ground g t) (hr : IsCourse r c) {n H} (hc : FitCourse g c n H) : Run.parts r g.profile ⦃ IsParts g c ⦄ := by
  unfold Run.parts
  have M := G.max; have := G.sizes; have hb := Large.bytesSix_val; have ht := kinds_val.2.2.2.2.2.2
  obtain ⟨l1, l2, l3, l4⟩ := parts_le G.robust hc
  have ln : r.story.numbers.val.length = c.tale.numbers.length := by rw [← hr.reads.tale]; simp [tale]
  have es : r.story.steps.val.isEmpty = true ↔ c.tale.steps = [] := by rw [← hr.reads.tale]; simp [tale]
  step with last_spec hr as ⟨x, h1, h2⟩
  step as ⟨first, hf⟩
  obtain ⟨masks, bodies⟩ := x
  dsimp only at h1 h2 ⊢
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 0 < c.bodies ∧ c.bodies = c.tale.numbers.length) (by split <;> rw [spec_ok] <;> scalar_tac) fun b eb => ?_
  simp only [Std.lift, bind_tc_ok]
  have e1 : i.val * (UScalar.cast_fromBool .Usize b).val = c.keyBytes g := by
    unfold Course.keyBytes; cases b
    · rw [if_neg (by simpa using eb)]; rfl
    · rw [if_pos (eb.1 rfl), hi]; simp
  have fl : (UScalar.cast_fromBool .Usize (decide (bodies > 0#usize))).val = if 0 < c.bodies then 1 else 0 := by
    by_cases k : 0 < c.bodies
    · rw [decide_eq_true (by scalar_tac), if_pos k]; simp
    · rw [decide_eq_false (by scalar_tac), if_neg k]; rfl
  have : i.val * (UScalar.cast_fromBool .Usize b).val ≤ Usize.max := by omega
  step as ⟨keys, hk⟩
  step as ⟨i2, hi2⟩
  have e2 : i2.val * (UScalar.cast_fromBool .Usize (decide (bodies > 0#usize))).val = c.keepers g := by
    rw [fl, hi2, Course.keepers]; split <;> simp
  have : i2.val * (UScalar.cast_fromBool .Usize (decide (bodies > 0#usize))).val ≤ Usize.max := by omega
  step as ⟨keepers, hp⟩
  step with two_tags as ⟨i4, hi4⟩
  step with each_spec G as ⟨i5, hi5, _⟩
  step as ⟨each, he⟩
  have : seed_engine.large.Six.BYTES.val * keepers.val ≤ Usize.max := by rw [hb]; omega
  step as ⟨i6, hi6⟩
  rw [hb] at hi6
  step as ⟨at', ha⟩
  have e3 : story.TAG.val * (UScalar.cast_fromBool .Usize (decide (bodies > 0#usize))).val = if 0 < c.bodies then 16 else 0 := by
    rw [fl, ht]; split <;> rfl
  have : story.TAG.val * (UScalar.cast_fromBool .Usize (decide (bodies > 0#usize))).val ≤ Usize.max := by rw [e3]; split <;> omega
  step as ⟨i8, hi8⟩
  have : at'.val + i8.val ≤ Usize.max := by rw [hi8, e3]; split <;> omega
  step as ⟨i9, hi9⟩
  have : each.val * bodies.val ≤ 4128 * 16 := Nat.mul_le_mul (by omega) (by omega)
  have : each.val * bodies.val ≤ Usize.max := by omega
  step as ⟨i10, hi10⟩
  have l8 : i8.val ≤ 16 := by rw [hi8, e3]; split <;> omega
  have : i9.val + i10.val ≤ Usize.max := by omega
  step as ⟨stop, hs⟩
  have e4 : at'.val = c.tagAt g := by unfold Course.tagAt; omega
  have e5 : stop.val = stopAt g c := by rw [hs, hi9, hi8, e3, e4, hi10, stopAt, ← hi5, he, hi4, h2]
  rw [← hf] at es
  split
  · exact (spec_ok _).2 ⟨by simpa [‹first = true›] using es, hk.trans e1, hp.trans e2, h1, e4, e5, by rw [if_pos (es.1 ‹_›)]; rfl⟩
  · step with Desk.Proof.wide_bytes_spec masks 49#usize (by simp; omega) as ⟨i11, hi11⟩
    have : stop.val + i11.val ≤ Usize.max := by omega
    step as ⟨len, hl⟩
    exact ⟨by simpa using mt es.2 ‹_›, hk.trans e1, hp.trans e2, h1, e4, e5, by rw [if_neg (mt es.2 ‹_›), hl, e5, hi11, h1]⟩
omit X in
/-- The answer of a signer, and those of all. -/
def hearing (g : Group) (c : Course) (got : Got) (x : ℕ × Voice) : Option Voice := got[x.1]?.join.bind (c.heard g · x.2)
omit X in
theorem sent_small (hg : Robust g.profile) {n H} (hc : FitCourse g c n H) {m} (hm : m ≤ c.tale.steps.length) (k) (hk : k < 5) :
    sentBy g.profile c.tale m k < 2 ^ 10 := by
  have := robust_sizes hg; have := hc.sizes
  obtain ⟨h0, h1, h2, h3, h4⟩ := sentBy_forms (p := g.profile) hm
  have : c.tale.maskedIn m ≤ c.tale.masked := ((List.take_sublist_take_left hm).map _).sum_le_sum (by simp)
  have : m * (g.profile.f.val + 1) ≤ 32 * 9 := Nat.mul_le_mul (by omega) (by omega)
  interval_cases k <;> split_ifs at h1 <;> omega
theorem read_spec (G : Ground g t) (hr : IsCourse r c) (hc : Waits g c) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Run.read r g.profile got ⦃ x r' => match (c.all.zip c.voices).mapM (hearing g c (gotIn got.val)) with
      | none => ∃ b, x = .Err b ∧ Ends r' c ∧
          blamed b = (gotIn got.val).blame c.all fun j => hearing g c (gotIn got.val) (j, c.voices[rankIn c.tale.signers j]!) = none
      | some l => ∃ i, x = .Ok i ∧ i.val = c.tagAt g ∧ IsCourse r' { c with voices := l } ⦄ := by
  unfold Run.read Run.read_loop
  have sz := hc.1.sizes; have lv := hr.2.1.length_eq; have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  obtain ⟨l1, l2, l3, -⟩ := parts_le G.robust hc.1
  step with members_spec as ⟨all, ha⟩
  rw [hr.reads.signers] at ha
  have la : all.val.length = c.all.length := by simpa [Course.all] using congrArg List.length ha
  step with run_parts_spec G hr hc.1 as ⟨x, hx⟩
  step with default_spec as ⟨b0, h0⟩
  set bad := fun j => hearing g c (gotIn got.val) (j, c.voices[rankIn c.tale.signers j]!) = none with hbad
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec Signer × Blame) => y.1.val.length = r.signers.val.length ∧
      blamed y.2 = (gotIn got.val).blame (c.all.take k) bad ∧ ∀ i (hi : i < y.1.val.length),
        if i < k then ∀ w, hearing g c (gotIn got.val) (c.all[i]!, c.voices[i]!) = some w → Says y.1.val[i] w else Says y.1.val[i] c.voices[i]!)
    (fun y : alloc.vec.Vec Signer × Blame => y.1.val.length = r.signers.val.length ∧ blamed y.2 = (gotIn got.val).blame c.all bad ∧
      ∀ i (hi : i < y.1.val.length) w, hearing g c (gotIn got.val) (c.all[i]!, c.voices[i]!) = some w → Says y.1.val[i] w) _ _ _ (by simp)
    ⟨rfl, h0, fun i hi => (rel_at hr.2.1 i hi).says⟩ ?_ ?_) ?_
  · rintro i it it' ⟨v, b⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < all.val.length := by simpa using hi
    obtain ⟨hi', e1, e2, e3, e4⟩ := member_at ha hc.1.signers_lt _ hi
    simp only [Run.read_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3
    have iv : i.val < v.val.length := by omega
    step as ⟨s, back, hs, hb⟩
    step as ⟨j, hj⟩
    have jg : j.val < got.val.length := by rw [hj]; omega
    step as ⟨o, ho⟩
    have ej : j.val = c.all[i.val]! := by rw [hj, e1, getElem!_pos c.all _ hi']; rfl
    have sv := h3 i.val iv
    rw [if_neg (by omega), ← hs] at sv
    obtain ⟨-, -, k⟩ := hc.1.voice (get_mem (show i.val < _ by omega))
    have eb : bad j.val ↔ hearing g c (gotIn got.val) (j.val, c.voices[i.val]!) = none := by rw [hbad, hj, e1]; dsimp only; rw [rankIn_get]
    have hear : Signer.hear s o x ⦃ u s' => match hearing g c (gotIn got.val) (j.val, c.voices[i.val]!) with
        | some w => u = true ∧ Says s' w
        | none => u = false ⦄ := by
      unfold Signer.hear hearing
      rw [gotIn_at _ _ jg, ← ho]
      cases o with
      | none => simp
      | some y =>
        have := take_answer_spec G.words sv hx k
          (fun k hk => by split; exacts [(sent_small G.robust hc.1 (by omega) k hk).trans (by norm_num), by norm_num]) (fun c => if_neg (by simpa using c))
          (by omega) y.deref
        rwa [deref_val] at this
    step with hear as ⟨u, s', hu⟩
    have next (b' : Blame) (eb' : blamed b' = if bad j.val then faulted (blamed b) j.val (gotIn got.val)[j.val]?.join.isSome else blamed b) :
        (back s').val.length = r.signers.val.length ∧ blamed b' = (gotIn got.val).blame (c.all.take (i.val + 1)) bad ∧ ∀ n (hn : n < (back s').val.length),
          if n < i.val + 1 then ∀ w, hearing g c (gotIn got.val) (c.all[n]!, c.voices[n]!) = some w → Says (back s').val[n] w
          else Says (back s').val[n] c.voices[n]! := by
      refine ⟨by simp [hb, h1], by rw [take_step c.all hi', blame_concat', ← h2, eb', ej, getElem!_pos c.all _ hi']; congr, fun n hn => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      by_cases c' : i.val = n
      · subst c'
        rw [if_pos (by omega), if_pos rfl, ← ej]
        intro w hw; rw [hw] at hu; exact hu.2
      · have := h3 n (by simpa [hb] using hn)
        rw [if_neg c']; split_ifs at this ⊢ <;> first | exact this | omega
    split
    · refine (spec_ok _).2 ⟨_, rfl, next b (if_neg fun c' => ?_).symm⟩
      rw [eb.1 c'] at hu; simp_all
    · step as ⟨j2, hj2⟩
      step as ⟨j3, hj3⟩
      obtain ⟨rfl, rfl⟩ : j2 = j ∧ j3 = j := ⟨by rw [hj2, hj], by rw [hj3, hj]⟩
      step as ⟨o2, ho2⟩
      step with fault_spec b j3 _ (hj ▸ e3) as ⟨b1, hb1⟩
      refine ⟨_, rfl, next b1 ?_⟩
      rw [hb1, ho2, ← is_some_got jg, if_pos (eb.2 ?_)]; · rfl
      rcases e' : hearing g c (gotIn got.val) (j3.val, c.voices[i.val]!) with _ | w
      · rfl
      · rw [e'] at hu; exact absurd hu.1 ‹_›
  · rintro it it' ⟨v, b⟩ e ⟨h1, h2, h3⟩
    simp only [Run.read_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp [la])] at h2, fun i hi => ?_⟩
    have := h3 i hi
    rwa [if_pos (by rw [h1] at hi; simp; omega)] at this
  rintro ⟨v, b⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  step with any_spec as ⟨u, hu⟩
  rw [h2, blame_any] at hu
  have all' : (∀ j ∈ c.all, ¬ bad j) ↔ ((c.all.zip c.voices).mapM (hearing g c (gotIn got.val))).isSome := by
    rw [Desk.Proof.mapM_isSome, List.forall_mem_iff_forall_getElem, List.forall_mem_iff_forall_getElem]
    refine ⟨fun k i hi => ?_, fun k i hi => ?_⟩
    · have := k i (by simp at hi; omega)
      simp only [hbad] at this
      rw [show rankIn c.tale.signers (c.all[i]'(by simp at hi; omega)) = i from rankIn_get .., getElem!_pos c.voices _ (by simp at hi; omega)] at this
      simpa [Option.isSome_iff_ne_none] using this
    · have := k i (by simp; omega)
      simp only [hbad]
      rw [show rankIn c.tale.signers c.all[i] = i from rankIn_get .., getElem!_pos c.voices _ (by omega)]
      simpa [Option.isSome_iff_ne_none] using this
  rw [← those_zero, ← hu] at all'
  rcases e : (c.all.zip c.voices).mapM (hearing g c (gotIn got.val)) with _ | l <;> rw [e] at all'
  · rw [if_neg fun c' => by simp [c'] at all', spec_ok]
    exact ⟨_, rfl, { hr.ends with }, h2⟩
  · rw [if_pos (UScalar.eq_of_val_eq (all'.2 rfl)), spec_ok]
    have el := Desk.Proof.mapM_eq e
    have ll : l.length = c.voices.length := by have := congrArg List.length el; simp at this; omega
    refine ⟨_, rfl, hx.tag, Reads.course { hr.reads with voices := rel_of (by dsimp only; omega) fun i hi => (h3 i hi _ ?_).voice }⟩
    have := congrArg (·[i]?) el
    have hi : i < v.val.length := hi
    simpa [List.getElem?_eq_getElem (show i < (c.all.zip c.voices).length by simp; omega), show i < c.all.length by omega, show i < c.voices.length by omega, show i < l.length by omega] using this
omit X in
/-- What well-formed answers leave of a list. -/
theorem heard_fit (hg : Robust g.profile) (hc : Waits g c) {got l} (e : (c.all.zip c.voices).mapM (hearing g c got) = some l) :
    FitCourse g { c with voices := l } c.tale.steps.length True ∧ Course.opened { c with voices := l } = c.opened ∧
    (0 < c.opened → ∀ v ∈ l, v.chain.isSome) ∧ (c.tale.steps ≠ [] → ∀ j ∈ c.all, stopAt g c ≤ (got.at j).length) := by
  have sz := hc.1.sizes; have := robust_sizes hg
  have el := Desk.Proof.mapM_eq e
  have ll : l.length = c.voices.length := by have := congrArg List.length el; simp at this; omega
  have each (w) (m : w ∈ l) : ∃ v ∈ c.voices, (w.terms, w.chain) = (v.terms, v.chain) ∧ Counts w (sentBy g.profile c.tale c.tale.steps.length) := by
    obtain ⟨x, hx, k⟩ := SeedEngineFirm.Proof.mapM_mem e w m
    obtain ⟨y, -, k⟩ := Option.bind_eq_some_iff.1 k
    have := heard_counts hc (List.of_mem_zip hx).2 k
    exact ⟨_, (List.of_mem_zip hx).2, this.1, this.2.1⟩
  obtain ⟨a, b⟩ := hc.1.voiced (n' := c.tale.steps.length) (H' := True) (l := l) (k := c.opened) (by omega) (by omega) (or_lt_iff.1 hc.1.picks.2.1).1
    hc.1.picks.2.2 fun w m => by
      obtain ⟨v, mv, e1, e2⟩ := each w m
      obtain ⟨v1, v2, -⟩ := hc.1.voice mv
      rw [(Prod.mk.inj e1).1]; exact ⟨v1, v2, by simpa using e2⟩
  refine ⟨a, b, fun o w m => ?_, fun s j m => ?_⟩
  · obtain ⟨v, mv, e1, -⟩ := each w m
    rw [(Prod.mk.inj e1).2]; exact hc.2.2.2.2 o v mv
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := (Desk.Proof.mapM_isSome ..).1 (Option.isSome_iff_exists.2 ⟨_, e⟩) (c.all[i], c.voices[i]'(by omega))
      (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨y, e1, k⟩ := Option.bind_eq_some_iff.1 hw
    rw [Got.at, e1]; exact (heard_counts hc (List.getElem_mem _) k).2.2 s

end Refine.FrazilRobust.Proof.Bureau
