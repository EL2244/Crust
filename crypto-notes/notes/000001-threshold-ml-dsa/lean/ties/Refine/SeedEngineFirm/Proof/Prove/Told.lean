import Refine.SeedEngineFirm.Proof.Prove.Told.Levels
import Refine.SeedEngineFirm.Proof.Prove.Told.Tally
import Refine.SeedEngineFirm.Proof.Slots.Split
import Refine.SeedEngineFirm.Proof.Slots.Rings
import Refine.SeedEngineFirm.Proof.Slots.Lam
/-! # The rows of a check -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Told

/-- The call in one ring, where the first m levels pass. -/
theorem told_spec (W : Words64) {I : check.slots.Weighed T} {u : check.prove.Told} (L : Weighs C u.plan I) {x} {r y} (h : Has C r y (2 ^ 30))
    (ht : Slots.TestOk C u.plan u.test) (hs : Stands u.plan u.store x) (hr : Slots.RowsThere u.plan u.test x) (hj : u.j.val < u.plan.terms.n.val)
    (hv : u.test.weighed.val + u.test.levels.val.length < u.views.val.length) {rest : ℕ → List R} {o : ℕ → R}
    (hk : ∀ l < u.test.levels.val.length, Slots.KeptThere u.plan u.test x l ∧ (∃ a ∈ (step u.plan (nats u.test.levels.val)[l]!).mask,
      IsWire u.plan a.val C.whole (2 * Slots.blocks u.test l - 2) ∧ (x.points a.val).There) ∧ (rest l).length = 2 * Slots.blocks u.test l - 2)
    (b1 : ∀ a ∈ u.test.lasts.val, (x.points a.blind.val).There) (b2 : ∀ a, some a ∈ u.test.rows.val → (x.points a.val).There)
    (he : ∀ i ≤ u.test.levels.val.length + u.test.lasts.val.length, ∃ d, u.rest.val[i]? = some d ∧ C.Holds d (rest i) ∧ rest i ≠ [])
    (ho : ∀ i < u.test.lasts.val.length, ∃ d, u.opened.val[i]? = some d ∧ C.Holds d [o i]) {σ : ℕ → Slots.Claims R}
    (h0 : Slots.after C u.plan u.test x u.views u.check.val true 0 = some (σ 0)) (bad : Prop)
    (eb : bad ↔ u.test.levels.val.length ≠ 0 ∧ ∃ i ∈ nats u.test.small.val, (line u.plan i).form.products.val ≠ []) {m}
    (hm : ¬ bad → m ≤ u.test.levels.val.length ∧ Passes C u x σ m ∧ (m < u.test.levels.val.length → ∃ z ∈ coin C u m, Meets C.nodes z)) :
    check.prove.told I r u ⦃ e r' => if bad then e = .Err .Order ∧ r' = r else if m < u.test.levels.val.length then
      e = .Err .Test ∧ IsRows C r' (levels C u.plan u.test x u.j.val σ rest (m + 1) y)
      else e = .Ok () ∧ IsRows C r' (tally C u.plan u.test x u.j.val rest ((σ m).map (· x.points)) o u.shadow
        (levels C u.plan u.test x u.j.val σ rest m y)) ⦄ := by
  have sl := slots_le ht
  have ll := ht.lasts_le
  have n64 : u.test.levels.val.length ≤ 64 := ht.levels.1 ▸ ht.counts.1
  have V := L.toLevels
  obtain ⟨⟨σ0, j0⟩, e0, rfl⟩ : ∃ a, Slots.first C u.plan u.test x true (Slots.coins u.test u.views u.check.val 0) 0 = some a ∧ a.1 = σ 0 :=
    Option.map_eq_some_iff.1 h0
  unfold check.prove.told
  refine Slots.view_coins _ _ _ _ (by omega) fun st g => spec_bind (Slots.split_spec W L.toLaws ht hs hr g true e0 u.without) ?_
  rintro ⟨c, _⟩ ⟨hc, -, eg, sz⟩
  have eg : (∃ d ∈ c.val, d.groups.entries.val ≠ []) ↔ bad := by
    rw [eg, eb, ht.levels.1]; simp
  refine spec_bind (senders_spec W L ht c.deref (by simpa using hc.1) u.j hj) fun e he' => ?_
  rw [deref_val] at he'
  by_cases k : bad
  · rw [if_pos (eg.2 k)] at he'
    subst he'
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, k]
  rw [if_neg fun h => k (eg.1 h)] at he'
  obtain ⟨w, rfl, hw⟩ := he'
  obtain ⟨m1, m2, m3⟩ := hm k
  have hw : Are C.good C.el w.deref.val ((List.range u.plan.terms.slots.val).map (at' C u.plan u.j.val)) := by simpa using hw
  simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, if_neg k]
  refine spec_bind (levels_spec W L.toLaws ht hs (fun l hl _ _ ⟨i, hi, p, hp, _⟩ => absurd (eb.2 ⟨by omega, i, hi, List.ne_nil_of_mem hp⟩) k) hv hk
    (fun i hi => by obtain ⟨d, e, h, -⟩ := he i (by omega); exact ⟨d, e, h⟩) m1 m2 m3 h (c := c.slice)
    ⟨hc, fun d md => ⟨by_contra fun h => k (eg.1 ⟨d, md, h⟩), sz d md⟩⟩ hw) ?_
  rintro ⟨e, r1, c1⟩ h1
  dsimp only [uncurry'] at h1
  by_cases k' : m < u.test.levels.val.length
  · rw [if_pos k'] at h1
    obtain ⟨rfl, h1⟩ := h1
    simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, k'] using h1
  rw [if_neg k'] at h1
  obtain ⟨rfl, h1, bare⟩ := h1
  obtain rfl : m = u.test.levels.val.length := by omega
  set cs := (σ u.test.levels.val.length).map (· x.points) with ecs
  have lc : cs.length = u.plan.terms.slots.val := by rw [ecs, List.length_map, bare.1.length]
  have fl : List.Forall₂ (Flat C) (alloc.vec.Vec.deref ⟨c1⟩).val cs := by
    rw [ecs, List.forall₂_map_right_iff]; simpa using bare.flat x
  have hl : u.test.lasts.val.length ≤ 32 ∧ ∀ l ∈ u.test.lasts.val, ∃ p ∈ cs[l.slot.val]?, p.xw ≠ [] := ⟨ll, fun l ml => by
    have s1 : l.slot.val < cs.length := lc ▸ (ht.lasts.2.2.2 l ml).1
    have s2 : l.slot.val < c1.val.length := bare.1.1 ▸ (ht.lasts.2.2.2 l ml).1
    have f := (List.forall₂_iff_get.1 fl).2 _ (by simpa using s2) s1
    refine ⟨_, List.getElem?_eq_getElem s1, fun e => bare.1.2.2 l ml _ (List.getElem?_eq_getElem s2) ?_⟩
    have := f.x.length
    simpa [e] using this⟩
  rw [← lc] at hw
  have : firm.rule.TALLY_ROWS ⦃ _ => True ⦄ := by unfold firm.rule.TALLY_ROWS; step*
  refine spec_bind (Pₘ := (· = .Continue ())) ((spec_ok _).2 rfl) ?_
  rintro _ rfl
  refine spec_bind this fun i _ => spec_bind (off_spec _ _) fun b eb => ?_
  subst eb
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b1' e1 => spec_bind (forms_spec W V fl (by omega) h1 (by omega) _) ?_
  rintro ⟨⟨parts, inner⟩, r2⟩ ⟨h2, a2, l2, v2⟩
  have ew : ((decide (¬ false = true) && b1') = true) = (u.test.lasts.val = []) := by simp [e1]
  rw [ew] at h2 v2
  refine spec_bind (opens_spec W V fl (by omega) hw hl ho h2 (by omega) he (parts := parts.slice) a2) ?_
  rintro ⟨r3, s8⟩ ⟨h3, a3⟩
  simp only [Bool.false_eq_true, not_false_eq_true, if_true]
  refine spec_bind (Pₘ := fun v => Has C v.1 (tally C u.plan u.test x u.j.val rest cs o u.shadow
    (levels C u.plan u.test x u.j.val σ rest u.test.levels.val.length y)) (2 ^ 53)) ?_ ?_
  swap
  · rintro ⟨r7, v⟩ h7
    refine spec_bind (V.whole.wipe_vec _) fun _ _ => (spec_ok _).2 ?_
    dsimp only [uncurry']
    rw [if_neg k']
    exact ⟨rfl, h7.is⟩
  refine spec_bind (on_lasts_spec W V fl (by omega) hw hl ho h3 (by omega) hs fun l ml => ⟨(ht.lasts.2.2.2 l ml).2.2.1, b1 l ml⟩) fun r5 h5 => ?_
  have lr := ht.blinds u.test.rows.val (by simp)
  refine spec_bind (on_parts_spec W V (by omega) hw h5 (by omega) hs (by rcases lr.1 with e | e <;> simp [e, lc])
    (fun a ma => ⟨lr.2 a ma, b2 a ma⟩) (parts := alloc.vec.Vec.deref ⟨s8⟩) (by simpa using a3) (inner := inner.deref) (by simpa using l2)
    (by simpa using v2)) fun r6 h6 => ?_
  refine spec_bind (add_ok W _ _ (by simp; omega)) fun i3 e3 => first_at V u.rest i3 (z := rest (u.test.levels.val.length + u.test.lasts.val.length))
    (by rw [show i3.val = _ + _ by simpa using e3]; exact he _ le_rfl) fun t1 ht1 => spec_bind (h6.row W V (by omega) ht1) ?_
  rintro ⟨_, r7⟩ ⟨-, h7⟩
  have ef : Told.formed (u.test.lasts.val = []) cs = if u.test.lasts.val = [] then cs.zipIdx.filter (·.1.xw ≠ []) else [] := by
    unfold Told.formed; congr
  rw [ef] at h7
  exact (spec_ok _).2 (h7.mono (k' := 2 ^ 53) (by omega))

/-- The generic call, whose result the book takes. -/
theorem told_on (W : Words64) {D : ℕ → Field R T} {I : check.slots.Weighed T} (L : ∀ P, Weighs (D (deg P)) P I)
    (get : check.prove.Book → check.prove.Rows T) (set : check.prove.Book → check.prove.Rows T → check.prove.Book) (hs : ∀ b, set b (get b) = b)
    (e : ∀ b (u : check.prove.Told), u.test.ring = (D (deg u.plan)).whole → check.prove.Book.told b u = do
      let (r, v) ← check.prove.told I (get b) u
      ok (r, set b v)) : ToldOn D get set := by
  intro b u x y σ rest o P t C n coin claims hy ok _ sz ht st hr hj hv hk b1 b2 he ho h0
  have h : Has C (get b) y (2 ^ 30) := ⟨hy, sz.le, ok.1, ok.2.1⟩
  have key := fun m => told_spec (m := m) W (L P) h ht st hr hj hv hk b1 b2 he ho (h0 0 le_rfl) _ Iff.rfl
  rw [e b u ht.ring]
  split
  · next k =>
    refine spec_bind (key 0 fun h => absurd k h) ?_
    rintro ⟨r, v⟩ h1
    dsimp only [uncurry'] at h1
    rw [if_pos k] at h1
    exact (spec_ok _).2 ⟨h1.1, h1.2 ▸ hs b⟩
  next k =>
  refine ⟨fun l hl c1 c2 c3 => spec_bind (key l fun _ => ⟨hl.le, passes c1 c2, fun _ => c3⟩) ?_,
    fun c1 c2 => spec_bind (key n fun _ => ⟨le_rfl, passes c1 c2, fun h => absurd h (lt_irrefl _)⟩) ?_⟩ <;> rintro ⟨r, v⟩ h1 <;>
    dsimp only [uncurry'] at h1 <;> rw [if_neg k] at h1
  · rw [if_pos hl] at h1
    exact (spec_ok _).2 ⟨h1.1, v, rfl, h1.2⟩
  · rw [if_neg (lt_irrefl _)] at h1
    exact (spec_ok _).2 ⟨h1.1, v, rfl, h1.2⟩
theorem _root_.Refine.SeedEngineFirm.Proof.tolds_holds : Tolds := fun W => by
  refine ⟨told_on W (D := fun _ => fieldK) (Slots.weighsK W) _ _ (fun _ => rfl) fun b u e => ?_,
    told_on W (D := fun _ => fieldF) (Slots.weighsF W) _ _ (fun _ => rfl) fun b u e => ?_,
    told_on W (D := fun _ => fieldP) (Slots.weighsP W) _ _ (fun _ => rfl) fun b u e => ?_,
    told_on W (D := (fieldL · 17)) (fun P => Slots.weighsL W P (by omega) (by omega)) _ _ (fun _ => rfl) fun b u e => ?_, fun b u e => ?_⟩
  · rw [check.prove.Book.told, e]; rfl
  · rw [check.prove.Book.told, e]; rfl
  · rw [check.prove.Book.told, e]; rfl
  · have : (⟨.ofNat _ 17⟩ : Usize) = 17#usize := UScalar.eq_of_val_eq (usize_mk_val 17 (by have := usize_big; omega))
    rw [check.prove.Book.told, show u.test.ring = .L 17#usize from e.trans (congrArg _ this)]; rfl
  · rw [check.prove.Book.told]
    split <;> try first | rfl | (rename_i k; simp [k] at e)
    split
    · next k => exact absurd k e
    · rfl

end Refine.SeedEngineFirm.Prove
