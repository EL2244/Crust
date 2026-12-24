import Refine.FrazilRobust.Proof.Rows.Base
import Refine.FrazilRobust.Proof.Case.Origin
import Refine.SeedEngine.Proof.Plan.Calls
import Refine.Frazil.Proof.Profile.Calls
/-! # The case on a claim in a dead batch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Shadow
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.firm.account.sheet (Sheet)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Parts
open seed_engine.program (Plan)
open seed_engine.store (Data)
open seed_engine.firm.dispute (Basic)
open seed_engine.lam (Lam)
open Refine.SeedEngine.Batch.Proof (ringEq_eq toVec_spec)
open Refine.SeedEngineFirm.Proof (low_four set_loop)

theorem ask_spec (W : Words64) (row : Basic) : case.ask row ⦃ r => bytes r.val = askBytes row ⦄ := by
  have := huge W
  unfold case.ask
  refine spec_bind (Pₘ := fun (y : U8 × Usize × Usize) => le 1 y.1.val ++ le 4 y.2.1.val ++ le 4 y.2.2.val = askBytes row) ?_ ?_
  · rcases row with _ | ring | _ | _
    · exact (spec_ok _).2 rfl
    · simp only [ne_of_eq seed_engine.program.Ring.Insts.CoreCmpPartialEqRing (ringEq_eq _ _), bind_tc_ok, lift, spec_ok, askBytes]
      by_cases c : ring = .K <;> simp [c]
    · simp [seed_engine.firm.lanes.Wire.number, askBytes]
    · exact (spec_ok _).2 rfl
  · rintro ⟨k, a, b⟩ e
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    refine spec_bind (extend_spec _ _ (by simp [one_val]; omega)) fun u hu => spec_mono (extend_spec _ _ (by simp [hu, one_val]; omega)) fun r hr => ?_
    rw [← e, hr, hu, one_val, bytes_append, bytes_append, to_slice_val, to_slice_val, u32_to_le, u32_to_le, low_four, low_four, le_one]; rfl
theorem askBytes_length (row : Basic) : (askBytes row).length = 9 := by cases row <;> simp [askBytes]
theorem negated_spec (d : Data) (h : (∃ x, d = .Wide x) ∨ ∃ x, d = .L x) : Tracks (case.negated d) (fun y r => r = .ok y) (negated d) := by
  have wide (v : alloc.vec.Vec U64) : case.negated_loop0 ⟨0#usize, v.len⟩ v ⦃ r => nats r.val = negWide (nats v.val) ⦄ := by
    unfold case.negated_loop0
    refine spec_mono (set_loop (·.val) _ (fun j (x : U64) => x.val = (2 ^ 64 - (v.val[j]!).val) % 2 ^ 64) (fun _ => True) _ _ _ (by simp) (by simp) trivial ?_ ?_) ?_
    · intro i it it' x _ hi e lx _ same
      have hi : i.val < x.val.length := by simpa [lx] using hi
      rw [getElem!_pos x.val _ hi] at same
      simp only [case.negated_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vix, vmx, vat x i hi, vmut x i hi]
      step as ⟨y, hy⟩
      exact ⟨_, y, rfl, by simp, by rw [hy, same]⟩
    · intro it it' x e
      simp [case.negated_loop0.body, e]
    · rintro r ⟨l, -, h, -⟩
      refine List.ext_getElem (by simp [negWide, l]) fun j h1 _ => ?_
      have hj : j < v.val.length := by simpa [l] using h1
      have := h j (by simp) (by simpa using hj)
      rw [getElem!_pos r.val j (by omega), getElem!_pos v.val j hj] at this
      simpa [negWide, nats] using this
  have whole (v : alloc.vec.Vec Lam) : Tracks (case.negated_loop1 ⟨0#usize, v.len⟩ v) (fun y r => r = .ok y.val ∧ y.val.length = v.val.length)
      (v.val.mapM fun y => ask (Lam.minus Lam.ZERO y 32#usize)) := by
    rw [mapM_eq_foldlM]
    refine .fold _ _ _ (fun k (x : alloc.vec.Vec Lam) r => ∃ o, r = .ok o ∧ o.length = k ∧ x.val = o ++ v.val.drop k) _ _ _ (by simp) ⟨_, rfl, rfl, rfl⟩ ?_ ?_ ?_
    · rintro i it it' x _ hi e ⟨o, ⟨⟩, lo, h⟩
      have lt : i.val < x.val.length := by simp [h]; omega
      refine .map (.ask fun y ey => .pure ?_)
      simp only [case.negated_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vix, vmx, vat x i lt, vmut x i lt, show x.val[i.val] = v.val[i.val] by simp [h, lo], ey]
      exact (spec_ok _).2 ⟨_, rfl, _, rfl, by simp [lo], by simp [h, lo, List.drop_eq_getElem_cons hi, -List.getElem_cons_drop]⟩
    · rintro i it it' x _ _ _ ⟨o, ⟨⟩, -⟩
    · rintro it it' x _ e ⟨o, rfl, lo, h⟩
      simp [case.negated_loop1.body, e, h, lo]
  unfold case.negated
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := h <;> simp only [Data.wide, Data.l, Shared0Slice.Insts.CoreDefaultDefault.default, bind_tc_ok, negated] <;>
    refine .step (toVec_spec _ (fun _ => rfl) _) fun a ha => .step (toVec_spec _ (fun _ => rfl) _) fun b hb => .step (wide a) fun c hc => ?_
  · have e := whole b
    rw [show b.val = [] from hb] at e
    refine .pure (spec_bind (e _ rfl) fun d hd => ?_)
    simp [alloc.vec.Vec.is_empty, ← Except.ok.inj hd.1, wordsOf_of (hc.trans (by rw [ha, deref_val]))]
  · have e := whole b
    rw [show b.val = x.val by simpa using hb] at e
    split
    · rw [‹x.val = []›] at e
      refine .pure (spec_bind (e _ rfl) fun d hd => ?_)
      simp [alloc.vec.Vec.is_empty, ← Except.ok.inj hd.1, ← toVec_of (v := c) (l := []) (by simpa [show a.val = [] from ha, negWide, nats] using hc)]
    · refine .map fun r er => ?_
      obtain ⟨_, u, rfl⟩ | ⟨l, u, v⟩ := bind_ok er
      · exact spec_bind (e _ u) nofun
      · refine spec_bind (e _ u) fun d ⟨hd, ld⟩ => ?_
        cases hd
        cases ok_inj v
        simp [alloc.vec.Vec.is_empty, show d.val ≠ [] from fun c => ‹¬ x.val = []› (List.length_eq_zero_iff.1 (by simp [← ld, c]))]
theorem last_spec (G : Plan) (views : Slice Digest) {x} (h : (beforeCommit G views.val).run = .ok (.ok x)) : case.last G views ⦃ r => bytes r.val = x ⦄ := by
  refine (?_ : Tracks _ (fun (r : Digest) y => y = .ok (bytes r.val)) _) _ h |> (spec_mono · fun _ e => (Except.ok.inj e).symm)
  unfold beforeCommit case.last
  refine .ask fun ⟨n, _⟩ e => .demand fun c => .pure ?_
  simp only [e, bind_tc_ok, uncurry_apply_pair] at c ⊢
  split
  · step as ⟨i, hi⟩
    have lt : i.val < views.val.length := by scalar_tac
    rw [sat views i lt, spec_ok, ← hi, List.getElem?_eq_getElem lt]; rfl
  · rw [spec_ok, List.getElem?_eq_none (by scalar_tac)]
    simp [zeros, bytes]; rfl
theorem lane_tracks (G : Plan) (a b : Usize) : Tracks (case.lane G a b) (Matches (· = ·)) (do
    let x ← ask (seed_engine.firm.lanes.Plan.basic G a b)
    plainly (orElse .Order ((x.filter (·.2.2 = none)).map fun a => Basic.Lane a.1 b))) := by
  unfold case.lane
  refine .ask fun o e => .plainly ?_
  rw [e, bind_tc_ok]
  rcases o with _ | ⟨w, r, _ | u⟩ <;> simp [orElse, Option.filter_some]
theorem row_spec (W : Words64) (s : items.Source) (G : Plan) (b : Slice U8) (r : letter.Reader) :
    Tracks (case.row s G b r) (fun y x => Matches (· = ·) y.1 x ∧ (r.val + 9 ≤ b.val.length → y.2.val = r.val + 9)) (rowIn s G ((bytes b.val).drop r.val)) := by
  have := huge W
  unfold rowIn case.row
  refine .test (fun c => ?_) fun c => ?_
  · simp only [List.length_drop, bytes_length] at c
    obtain ⟨k, r1, e1, hk, h1⟩ := number_ok W r b 1#usize (by simp; omega) (by simp)
    obtain ⟨u, r2, e2, hu, h2⟩ := number_ok W r1 b 4#usize (by simp at h1 ⊢; omega) (by simp)
    obtain ⟨v, r3, e3, hv, h3⟩ := number_ok W r2 b 4#usize (by simp at h1 h2 ⊢; omega) (by simp)
    refine .ask fun ⟨n, rings⟩ e => ?_
    simp only [e1, e2, e3, e, bind_tc_ok, uncurry_apply_pair, branch_ok]
    have ek : (((bytes b.val).drop r.val).getD 0 0).val = k.val := by
      rw [hk, List.drop_eq_getElem_cons (by simp; omega)]; exact (number_one (unbyte _)).symm
    have eu : number ((((bytes b.val).drop r.val).drop 1).take 4) = u.val := by rw [hu, h1, List.drop_drop]; rfl
    have ev : number ((((bytes b.val).drop r.val).drop 5).take 4) = v.val := by rw [hv, h2, h1, List.drop_drop]; rfl
    have bu := eu ▸ number_lt _
    have bv := ev ▸ number_lt _
    have er : r3.val = r.val + 9 := by rw [h3, h2, h1]; rfl
    simp only [ek, eu, ev, word_self, List.length_take, List.length_drop, bytes_length, show min 4 (b.val.length - r.val - 1) = 4 by omega,
      show min 4 (b.val.length - r.val - 5) = 4 by omega] at bu bv ⊢
    obtain ⟨i, ei, hi⟩ := spec_imp_exists (Usize.add_spec (x := u) (y := v) (by omega))
    simp only [ei, bind_tc_ok, UScalar.eq_equiv, UScalar.lt_equiv, hi, vec_len_val, UScalar.ofNatCore_val_eq, vix]
    obtain c0 | c1 | c2 | c3 | c4 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ 3 < k.val := by omega
    · simp only [c0, if_true, true_and, zero_ne_one, false_and, if_false, OfNat.zero_ne_ofNat]
      split
      · exact .pure (by simp [er])
      · exact .plainly (by simp [er])
    · simp only [c1, if_true, true_and, one_ne_zero, false_and, if_false, OfNat.one_ne_ofNat]
      by_cases a : u.val < rings.val.length ∧ v.val = 0
      · exact if_pos a ▸ .pure (by simp [a, vat rings u a.1, er])
      · exact if_neg a ▸ .plainly (by split_ifs <;> first | exact absurd ⟨‹_›, ‹_›⟩ a | simp [er])
    · simp only [c2, if_true, false_and, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      exact .last (lane_tracks G u v) fun y _ h => (spec_ok _).2 ⟨h, fun _ => er⟩
    · simp only [c3, if_true, true_and, false_and, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show ¬ 3 = 2 by decide]
      by_cases a : u.val < s.order.kits.val ∧ v.val = 0
      · exact if_pos a ▸ .pure (by simp [a, er, frazil.profile.CIRCLE])
      · exact if_neg a ▸ .plainly (by split_ifs <;> first | exact absurd ⟨‹_›, ‹_›⟩ a | simp [er])
    · simp only [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, show k.val ≠ 2 by omega, show k.val ≠ 3 by omega, false_and, if_false]
      exact .plainly (by simp [er])
  · simp only [List.length_drop, bytes_length] at c
    by_cases c1 : b.val.length < r.val + 1
    · simp [number_err r b 1#usize c1]; omega
    obtain ⟨k, r1, e1, -, h1⟩ := number_ok W r b 1#usize (by simpa using c1) (by simp)
    by_cases c2 : b.val.length < r1.val + 4
    · simp [e1, number_err r1 b 4#usize c2]; omega
    obtain ⟨u, r2, e2, -, h2⟩ := number_ok W r1 b 4#usize (by simpa using c2) (by simp)
    simp [e1, e2, number_err r2 b 4#usize (by simp at h1 h2 ⊢; omega)]; omega
theorem basic_spec [Ext] (W : Words64) (t : Terms) (j : Usize) (s : items.Source) (G : Plan) (last : Digest) (row : Basic) (claim : Data)
    (h : s.birth.body.val.length = 39) : Runs IsCase (case.basic (t, j) (s, G, last) row claim) (basicShadow t j.val s G last row claim) := by
  have := huge W
  have tail (u : Sheet) {f : alloc.vec.Vec U8 → Result (Res (alloc.vec.Vec U8 × Sheet))} {b}
      (hf : ∀ c : alloc.vec.Vec U8, bytes c.val = headOf 6 s ++ askBytes row → c.val.length = 181 → f c ⦃ r => Matches IsCase r (.ok (b, u)) ⦄) :
      Tracks (do
        let c ← case.head case.BASIC s
        let v ← case.ask row
        let c ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 c v.deref
        f c) (Matches IsCase) (pure (b, u)) :=
    .pure (spec_bind (head_spec W _ s h) fun c ⟨hc, lc⟩ => spec_bind (ask_spec W row) fun v hv =>
      have lv : v.val.length = 9 := by rw [← askBytes_length row, ← hv, bytes_length]
      spec_bind (extend_spec _ _ (by simp; omega)) fun d hd => hf d (by simp [hd, hc, hv, case.BASIC]) (by simp [hd, lc, lv]))
  have named (u : Sheet) (c : alloc.vec.Vec U8) {b} (hc : bytes c.val = b) (lc : c.val.length ≤ 245) : (do
      let v ← case.origin G row
      let c ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 c v.deref
      ok (.Ok (c, u) : Res _)) ⦃ r => Matches IsCase r (.ok (b ++ originOf G row, u)) ⦄ :=
    spec_bind (origin_spec G row) fun v hv =>
      have lv : v.val.length ≤ 31 := by rw [← bytes_length, hv]; exact origin_le G row
      spec_bind (extend_spec _ _ (by simp; omega)) fun d hd => (spec_ok _).2 ⟨by simp [hd, hc, hv], rfl⟩
  simp only [runs_iff, case.basic, basicShadow, uncurry_apply_pair, word_self]
  refine .ask fun sheet e => ?_
  rw [e, bind_tc_ok]
  by_cases c : ∃ r, row = .Word r
  · obtain ⟨r, rfl⟩ := c
    simp only [bind_tc_ok, if_true, Basic.Word.injEq, exists_eq', pure_bind, lift]
    exact on_sheet (basic_row_took _ _ _ _ _ _ _) fun u => tail u fun c hc lc => spec_bind (extend_spec _ _ (by simp; omega)) fun d hd =>
      named u d (b := _ ++ bytes last.val) (by rw [hd, bytes_append, hc]; simp) (by simp [hd, lc])
  · simp only [if_neg c, List.append_nil]
    refine .step (P := (· = false)) (by cases row <;> simp_all) ?_
    rintro _ rfl
    simp only [Bool.false_eq_true, if_false]
    by_cases d : (∃ x, claim = .Wide x) ∨ ∃ x, claim = .L x
    · refine .step (P := (· = true)) (by obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := d <;> simp) ?_
      rintro _ rfl
      refine .both (negated_spec claim d) ?_ nofun
      rintro y _ ⟨⟩
      exact on_sheet (basic_row_took _ _ _ _ _ _ _) fun u => tail u fun c hc lc => named u c hc (by omega)
    · refine .step (P := (· = false)) (by cases claim <;> simp_all) ?_
      rintro _ rfl
      rw [show negated claim = pure claim by cases claim <;> simp_all [negated], pure_bind]
      exact on_sheet (basic_row_took _ _ _ _ _ _ _) fun u => tail u fun c hc lc => named u c hc (by omega)
theorem deadCases [Ext] : DeadCases := fun W => ⟨ask_spec W, fun s G => ⟨fun b r _ _ e => row_spec W s G b r _ e, fun views _ => last_spec G views,
  fun t j => basic_spec W t j s G⟩⟩

end Refine.FrazilRobust.Proof.Shadow
