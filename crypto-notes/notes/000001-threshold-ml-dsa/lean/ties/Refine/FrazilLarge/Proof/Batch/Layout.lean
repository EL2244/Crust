import Refine.FrazilLarge.Proof.Batch.Kits
import Refine.FrazilLarge.Proof.Batch.Made
/-! # The layout follows its script -/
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
variable {k : Constants} [W : Fact Words64]

theorem filled_eq (c : Builder) (x : Wire) (fold : Usize) (hf : 1 ≤ fold.val) : Builder.filled c x fold = filled x fold.val c := by
  have big := Build.umax
  have both := Calls.BOTH_val
  unfold Builder.filled filled Builder.filled_loop
  split <;> rename_i e
  · rw [if_pos (by scalar_tac)]; rfl
  rw [if_neg (by scalar_tac)]
  refine Sim.to_eq ?_
  simp only [run_bind, part, sum, join, pick, Build.word_zero, Build.word_one, List.map_cons, List.map_nil, long_zero, Std.lift, make_slice, List.map_map]
  refine .bind' (.refl _) ?_
  rintro ⟨first, c1⟩ _ rfl
  refine .step (Usize.div_spec 256#usize (y := fold) (by omega)) fun run hr => ?_
  replace hr : run.val = 256 / fold.val := hr
  have : run.val ≤ 256 := hr ▸ Nat.div_le_self ..
  rw [bind_tc_ok]
  refine .bind' (.refl _) ?_
  rintro ⟨zero, c2⟩ _ rfl
  rw [uncurry_apply_pair, build_loop (fun i => (word (if i % 256 < 256 / fold.val then i / 256 * (256 / fold.val) + i % 256 else 2816 / fold.val), false))
    _ _ _ ?_ (fun i it it' w hi nx l => ?_) fun it it' w nx => ?_, both]
  · simp only [bind_tc_ok, bind_ok]
    refine .bind' (.refl _) ?_
    rintro ⟨y, c3⟩ _ rfl
    rw [uncurry_apply_pair, pair_eq]
    exact .refl _
  · rfl
  · simp only [Builder.filled_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    have : i.val / 256 * run.val ≤ 11 * 256 := Nat.mul_le_mul (by omega) this
    split <;> rename_i lt
    · step as ⟨b, hb⟩
      rw [← hb] at this
      step as ⟨d, hd⟩
      step as ⟨f, hf⟩
      step as ⟨g, hg⟩
      step as ⟨w', hw⟩
      exact ⟨w', rfl, by rw [hw, if_pos (by scalar_tac), word_eq hg, hd, hb, hf, hr]⟩
    · step as ⟨b, hb⟩
      step as ⟨w', hw⟩
      exact ⟨w', rfl, by rw [hw, if_neg (by scalar_tac), word_eq hb, both]⟩
  · simp only [Builder.filled_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
omit W in
/-- The wires and the program of the code are those of the script. -/
def Alike (a : alloc.vec.Vec Wire × Builder) (s : List Wire × Program) : Prop := (a.1.val, a.2) = s
theorem nonces_sim (hk : frazil.tables.constants .Three = ok k) (c : Builder) (p : Profile) (o : Order) (hp : Seated p) (ho : Bounded o) :
    Sim (Builder.nonces c p o) (attempts k p o c) Alike := by
  have big := Build.umax
  have sz := hp.sizes
  have B := hp.bundles_le
  have sets := hp.sets_le ho
  have count := ho.count_le.1
  have fold := foldOf_cases p o
  unfold Builder.nonces attempts
  refine .step (Calls.Order.fold_spec o p hp) fun f hf => .step (Calls.Order.sets_spec o p hp) fun n hn => ?_
  rw [nonce_eq hk c n f _ (by omega) (by omega), hn, ← hf]
  simp only [run_bind, given, byValues, source, ← word_eq Calls.BOTH_val]
  refine .bind' (.refl _) ?_
  rintro ⟨x, c1⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro ⟨s, c2⟩ _ rfl
  rw [uncurry_apply_pair, filled_eq _ _ _ (by omega)]
  refine .bind' (.refl _) ?_
  rintro ⟨w, c3⟩ _ rfl
  rw [uncurry_apply_pair, no_form, bind_tc_ok, star, ← word_eq (x := 256#usize) (n := 256) rfl, ← word_eq (x := 11#usize) (n := 11) rfl]
  refine .bind' (.refl _) ?_
  rintro ⟨u, c4⟩ _ rfl
  have : o.count.val * bundles p ≤ 576 * 1280 := Nat.mul_le_mul count B.2.1
  refine .step (Calls.Profile.turns_spec p hp) fun T hT => .step (Calls.Profile.bundles_spec p hp) fun b hb => ?_
  refine .step (Usize.mul_spec (x := o.count) (y := b) (by rw [hb]; omega)) fun m hm => ?_
  rw [← word_eq hT, ← hb, ← word_eq hm]
  refine .bind' (.refl _) ?_
  rintro ⟨μ, c5⟩ _ rfl
  refine .step (Usize.add_spec (x := p.t) (y := 1#usize) (by simp; omega)) fun t ht => ?_
  replace ht : t.val = p.t.val + 1 := ht
  have : o.count.val * t.val ≤ 576 * 101 := Nat.mul_le_mul count (by omega)
  refine .step (Usize.mul_spec (x := o.count) (y := t) (by omega)) fun a ha => .step (Usize.mul_spec (x := a) (y := profile.WHOLE) (by simp; omega)) fun d hd => ?_
  rw [← ht, ← ha, ← Calls.WHOLE_val, ← word_eq hd]
  refine .bind' (.refl _) ?_
  rintro ⟨y, c6⟩ _ rfl
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok, run_pure]
  exact .ret (Prod.ext (into_val ..) rfl)
theorem load_sim (c : Builder) (p : Profile) (hp : Seated p) : Sim (Builder.load c p) (load p c) Alike := by
  have big := Build.umax
  have both := Calls.BOTH_val
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.div_spec profile.BOTH (y := 4#usize) (by simp))
  replace hn : n.val = 704 := by rw [hn, both]; rfl
  obtain ⟨T, eT, hT⟩ := spec_imp_exists (Calls.Profile.turns_spec p hp)
  unfold Builder.load load Builder.load_loop
  simp only [en, eT, Calls.PLACES_zero, no_form, bind_tc_ok, run_bind, given, byValues, linear, pick, ← word_eq hn, ← word_eq hT,
    ← word_eq (x := 1280#usize) (n := 1280) rfl, List.map_map]
  iterate 5 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
  rw [uncurry_apply_pair, build_loop (fun i => (word (i % 4 * 704 + i / 4), false)) _ _ _ ?_ (fun i it it' w hi nx l => ?_) fun it it' w nx => ?_, both,
    bind_tc_ok]
  · refine .bind' (.refl _) ?_
    rintro ⟨x, c⟩ _ rfl
    rw [uncurry_apply_pair, turns_eq _ _ _ _ hp]
    refine .bind' (.refl _) ?_
    rintro ⟨y, c'⟩ _ rfl
    simp only [uncurry_apply_pair, Std.lift, bind_tc_ok, run_pure]
    exact .ret (Prod.ext (into_val ..) rfl)
  · rfl
  · simp only [Builder.load_loop.body, nx, bind_tc_ok, uncurry_apply_pair, en]
    step as ⟨a, ha⟩
    have : a.val * n.val ≤ 4 * 704 := Nat.mul_le_mul (by omega) hn.le
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨w', hw⟩
    exact ⟨w', rfl, by rw [hw, word_eq hf, hb, hd, ha, hn]⟩
  · simp only [Builder.load_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
theorem kits_sim (hk : frazil.tables.constants .Three = ok k) (c : Builder) (p : Profile) (o : Order) (hp : Seated p) (ho : Bounded o) :
    Sim (Builder.kits c p o) (kits k p o c) Alike := by
  have sets := hp.sets_le ho
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Calls.Order.sets_spec o p hp)
  unfold Builder.kits kits
  simp only [en, bind_tc_ok, run_bind, byValues, source, word_of_val, ← hn]
  refine .bind' (number_sim hk c n (by omega)) ?_
  rintro ⟨⟨f, cell⟩, c1⟩ _ ⟨rfl, lc⟩
  refine .bind' (.refl _) ?_
  rintro ⟨ρ, c2⟩ _ rfl
  rw [uncurry_apply_pair, verdicts_eq hk _ _ n (by omega) (by rwa [Rust.deref_val]), Rust.deref_val]
  iterate 3 refine .bind' (.refl _) ?_; rintro ⟨_, _⟩ _ rfl
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok, run_pure]
  exact .ret (Prod.ext (into_val ..) rfl)

theorem layout_sim (hk : frazil.tables.constants .Three = ok k) (p : Profile) (o : Order) (hp : Seated p) :
    Sim (batch.layout p o) (layout k p o) fun a s => (match a with | .Ok x => .Ok (x.1.val, x.2) | .Err e => .Err e) = s := by
  have fits : Order.fits o = ok (decide (Bounded o)) := Build.eq_ok (spec_mono (Calls.Order.fits_spec o) fun r h => by simp [← h])
  have att : Order.attempts o = ok (decide (Attempts o)) := Build.eq_ok (spec_mono (Calls.Order.attempts_spec o) fun r h => by simp [← h])
  unfold batch.layout layout
  simp only [fits, loads_eq, att, bind_tc_ok, decide_eq_true_eq]
  by_cases ho : Bounded o
  swap
  · rw [if_neg ho, if_neg fun c => ho c.1]; exact .ret rfl
  by_cases ha : Loads o → p.absent
  swap
  · rw [if_pos ho, if_pos (Classical.not_imp.1 ha).1, if_neg (Classical.not_imp.1 ha).2, if_neg fun c => ha c.2]; exact .ret rfl
  have same {α : Type} (x y : α) : (if Loads o then if p.absent = true then x else y else x) = x := by
    split
    · exact if_pos (ha ‹_›)
    · rfl
  rw [if_pos ho, if_pos (And.intro ho ha), same]
  refine .bind' (.refl _) ?_
  rintro c _ rfl
  refine .bind' (R := fun a s => a = (p.groups, s)) ?_ ?_
  · cases p.groups
    · exact .ret rfl
    · by_cases a : Attempts o <;> simp only [a, if_true, if_false, and_self, and_false, bind_tc_ok]
      exacts [.left (.refl _) fun _ _ e => (spec_ok _).2 (e ▸ rfl), .ret rfl]
  rintro _ c rfl
  rw [uncurry_apply_pair, if_congr (show p.terms.slots = 1#usize ↔ p.terms.slots.val = 1 by simp [UScalar.eq_equiv]) rfl rfl]
  refine .bind' (.refl _) ?_
  rintro c _ rfl
  refine .bind' (R := fun a s => Alike (a.2, a.1) s) ?_ ?_
  · split
    · exact .left (kits_sim hk c p o hp ho) fun ⟨_, _⟩ _ h => (spec_ok _).2 h
    · split
      · exact .left (load_sim c p hp) fun ⟨_, _⟩ _ h => (spec_ok _).2 h
      · exact .left (nonces_sim hk c p o hp ho) fun ⟨_, _⟩ _ h => (spec_ok _).2 h
  rintro ⟨c, w⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro (P | e) _ rfl <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] <;> exact .ret rfl

omit W in
theorem layouts : Layouts := fun W k hk p o hp => by
  have := Fact.mk W
  have e := (layout_sim hk p o hp).eq
  refine ⟨e, ?_⟩
  rw [← e, Functor.map_map, batch.plan]
  exact map_of_bind fun | .Ok _ => bind_tc_ok .. | .Err _ => by simp only [branch_err, residual_err, bind_tc_ok]

end Refine.FrazilLarge.Script
