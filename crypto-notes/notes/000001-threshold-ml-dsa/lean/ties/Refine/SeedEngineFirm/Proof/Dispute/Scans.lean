import Refine.SeedEngineFirm.Proof.Dispute.Turns
/-! # Loops that look for the first fault or name the faulty -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R}

theorem firstOf_some {n k : ℕ} {p : ℕ → Prop} : firstOf n p = some k ↔ k < n ∧ p k ∧ ∀ j < k, ¬ p j := by
  simp only [firstOf, List.find?_range_eq_some, List.mem_range, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  tauto
theorem firstOf_none {n : ℕ} {p : ℕ → Prop} : firstOf n p = none ↔ ∀ j < n, ¬ p j := by simp [firstOf]
/-- A loop that ends at the first number with p. -/
theorem first_scan (body : Span → Result (ControlFlow Span (Option Usize))) (n : Usize) (p : ℕ → Prop)
    (hs : ∀ (i : Usize) it it', i.val < n.val → nextOf it = ok (some i, it') →
      body it ⦃ r => r = done (some i) ∧ p i.val ∨ r = cont it' ∧ ¬ p i.val ⦄)
    (hd : ∀ it it', nextOf it = ok (none, it') → body it ⦃ r => r = done none ⦄) :
    loop body ⟨0#usize, n⟩ ⦃ r => r.map (·.val) = firstOf n.val p ⦄ := by
  refine span_scan stepsSize body (fun k => ∀ j < k, ¬ p j) _ _ _ (by simp) (fun i it it' _ hi e h => spec_mono (hs i it it' hi e) ?_)
    fun it it' e h => spec_mono (hd it it' e) fun r er => ⟨_, er, (firstOf_none.2 fun j hj => h j (lt_max_of_lt_right hj)).symm⟩
  rintro r (⟨e, k⟩ | ⟨e, k⟩)
  · exact .inr ⟨_, e, (firstOf_some.2 ⟨hi, k, h⟩).symm⟩
  · exact .inl ⟨e, fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) fun c => c ▸ k⟩
theorem find_zip {α : Type} (l : List α) (d : α) (q : α × ℕ → Bool) :
    l.zipIdx.find? q = (firstOf l.length fun k => q (l.getD k d, k)).map fun k => (l.getD k d, k) := by
  have : l.zipIdx = (List.range l.length).map fun k => (l.getD k d, k) :=
    List.ext_getElem (by simp) fun k h _ => by simp [List.getElem?_eq_getElem (show k < l.length by simpa using h)]
  rw [this, List.find?_map, firstOf]
  simp [Function.comp_def]
/-- A loop over the ranks of U that names the bad ones. -/
theorem names_loop (body : Span × U32 → Result (ControlFlow (Span × U32) U32)) (U : ℕ) (bad : ℕ → Prop) (n : Usize) (hn : n.val = (listed U).length)
    (hs : ∀ (i : Usize) it it' s, i.val < (listed U).length → nextOf it = ok (some i, it') → s.val = namesTo U bad i.val →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ s'.val = namesTo U bad (i.val + 1) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => r = done s ⦄) :
    loop body (⟨0#usize, n⟩, 0#u32) ⦃ r => r.val = names U bad ⦄ :=
  index_loop body (fun k s => s.val = namesTo U bad k) _ _ _ _ (by simp) rfl (fun i it it' s hi => hs i it it' s (hn ▸ hi))
    fun it it' s e h => spec_mono (hd it it' s e) fun _ er => ⟨_, er, h.trans (namesTo_all _ hn.ge)⟩
/-- The end of such a turn. -/
theorem mark_rank {U : ℕ} {bad : ℕ → Prop} {l : alloc.vec.Vec Usize} (hl : nats l.val = listed U) (k : Usize) (hk : k.val < (listed U).length)
    (g : Bool) (hg : g = true ↔ ¬ bad k.val) (s : U32) (hs : s.val = namesTo U bad k.val) (it : Span) : (do
      let j ← Batch.Proof.cell l k
      let x ← UScalar.cast_fromBool .U32 (¬ g) <<< j
      ok (cont (it, s ||| x)) : Result (ControlFlow (Span × U32) U32)) ⦃ r => ∃ s', r = cont (it, s') ∧ s'.val = namesTo U bad (k.val + 1) ⦄ :=
  spec_bind (listed_at hl k hk) fun j ej => spec_bind (mark hk _ (by simpa using not_iff_comm.1 hg.symm) j ej s hs) fun _ h => (spec_ok _).2 ⟨_, rfl, h⟩
/-- The step that names some parties or goes on. -/
theorem named_step (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (bad : U32) {V} (e : bad.val = V) {y : Out R}
    (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible firm.dispute.Next) Unit →
      Result (core.result.Result firm.dispute.Next firm.dispute.Next × walk.Walk T × sums.Cache))
    (h1 : ∀ x, f (.Break (.Err x)) = ok (.Err x, a, cache))
    (h0 : f (.Continue ()) ⦃ r a' c => Moves C v y (either r) a' c ⦄) : (do
      let r ← walk.named bad
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      f cf) ⦃ r a' c => Moves C v (naming W V y) (either r) a' c ⦄ := by
  refine spec_bind (named_spec bad) ?_
  rintro _ rfl
  unfold naming
  rw [e]
  split
  · simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using h0
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, h1]
    exact (spec_ok _).2 (ha.stop hc e)
/-- The step that reads the claims. -/
theorem read_step (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) {base} (hb : IsBase C v.P base) {x y} (hx : Answered x y)
    (hl : y.length = (members W.asked).card) (whole : Slice Bool) {forms : List Prop}
    (hf : List.Forall₂ (fun (c : Bool) p => c = true ↔ p) whole.val forms) {k : List (List R) → Out R}
    (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible firm.dispute.Next) (alloc.vec.Vec (alloc.vec.Vec (sums.Value T))) →
      Result (core.result.Result firm.dispute.Next firm.dispute.Next × walk.Walk T × sums.Cache))
    (h1 : ∀ x, f (.Break (.Err x)) = ok (.Err x, a, cache))
    (h0 : ∀ c z, AreClaims C forms c.val z → z.length = y.length → f (.Continue c) ⦃ r a' c => Moves C v (k z) (either r) a' c ⦄) : (do
      let r ← walk.Walk.read I a base x whole
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      f cf) ⦃ r a' c => Moves C v (reading C W y forms k) (either r) a' c ⦄ := by
  refine spec_bind (read_spec h ha hb hx hl whole hf) fun r hr => ?_
  unfold reading naming
  cases r with
  | Ok c =>
    rw [if_pos hr.1]
    simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using h0 c _ hr.2 (by simp)
  | Err x =>
    obtain ⟨z, U, rfl, e⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, h1, if_neg z]
    exact (spec_ok _).2 (ha.stop hc e)
theorem from_err (x : firm.dispute.Next) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual firm.dispute.Next
    (core.convert.FromSame firm.dispute.Next) (.Err x) = ok (.Err x) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
/-- The five numbers of the open question. -/
theorem Idle.numbers (ha : Idle C a v W) : ∃ n0 n1 n2 n3 n4 : Usize, a.ask.n.val = [n0, n1, n2, n3, n4] ∧
    W.ask.n = [n0.val, n1.val, n2.val, n3.val, n4.val] ∧ a.ask.kind.val = W.ask.kind := by
  have e : askOf a.ask = W.ask := ha.1.2.2.2.2.1
  obtain ⟨n0, n1, n2, n3, n4, h⟩ : ∃ n0 n1 n2 n3 n4, a.ask.n.val = [n0, n1, n2, n3, n4] := by
    have := a.ask.n.property
    match a.ask.n.val, this with
    | [n0, n1, n2, n3, n4], _ => exact ⟨_, _, _, _, _, rfl⟩
  exact ⟨n0, n1, n2, n3, n4, h, by rw [← e]; simp [askOf, h, nats], by rw [← e]; rfl⟩
/-- The claims of one party, in one form. -/
theorem AreClaims.row {forms u y} (h : AreClaims C forms u y) {w : Prop} (hw : ∀ p ∈ forms, p = w) {j : ℕ} (hj : j < u.length) :
    List.Forall₂ (IsValue C w) u[j].val (y.getD j []) ∧ (y.getD j []).length = forms.length := by
  obtain ⟨l1, l2, hv⟩ := h.at hj
  refine ⟨List.forall₂_iff_get.2 ⟨l1.trans l2.symm, fun k h1 h2 => ?_⟩, l2⟩
  have := hv k h1
  rwa [List.getD_eq_getElem _ _ (l1 ▸ h1), hw _ (List.getElem_mem _), cell, List.getD_eq_getElem _ _ h2] at this
theorem isPt_zero_iff {P} (L : Laws C P I) {x : Array U64 8#usize} : C.IsPt x 0 ↔ nats x.val = List.replicate 8 0 := by
  have := L.shape.2.1
  have e : List.replicate C.parts 0 ++ List.replicate (8 - C.parts) 0 = List.replicate 8 0 := by rw [← List.replicate_add]; congr 1; omega
  refine ⟨fun ⟨l, hl, h⟩ => ?_, fun h => ⟨_, L.zero.1, h.trans e.symm⟩⟩
  rw [h, ← L.coords l 0 hl, L.coords _ 0 L.zero.1, e]
/-- The small form of a value, which is zero if the value is whole. -/
theorem value_pt {P} (L : Laws C P I) {w : Prop} {x : sums.Value T} {y} :
    IsValue C w x y ↔ C.Is x.whole y ∧ C.IsPt x.small (if w then 0 else y) := by
  unfold IsValue
  split <;> simp [isPt_zero_iff L]

end Refine.SeedEngineFirm.Dispute
