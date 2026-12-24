import Refine.StatelessKeygen.Proof.Coord.Reads2
import Refine.StatelessKeygen.Proof.KeyHash
import Refine.StatelessKeygen.Proof.KeyPublished
import Refine.StatelessKeygen.Proof.TagsMacs
import Refine.StatelessKeygen.Proof.SeedsTakeJudge
import Refine.StatelessKeygen.Proof.WriteBase
import Refine.StatelessKeygen.Proof.SeedsTake
/-! # Reads of the coordinator's state that call a hash or test a signature -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

/-- The calls, with the identity keys and π of the coordinator. -/
abbrev setting (C : Calls) (c : Coordinator) : Setting := ⟨C, owned c.ids.val, bytes c.pi.val⟩
variable {C : Calls} (law : Laws C) {B : ℕ} (c : Coordinator)
include law

omit law in
theorem deref_val' {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp
theorem signed_total (i : Usize) (kind body sig : Slice U8) (hk : kind.val.length ≤ 64) (hb : body.val.length ≤ 2 ^ 30) :
    keygen.seeds.signed c.ids c.pi i kind body sig ⦃ _ => True ⦄ :=
  spec_mono (signed_spec (E := setting C c) law c.ids c.pi i kind body sig rfl rfl hk hb) fun _ _ => trivial
theorem valid_total (L) : keygen.seeds.list_valid c.ids c.pi L ⦃ b => b = true → L.val ≠ [] ⦄ :=
  spec_mono (list_valid_spec (E := setting C c) law c.ids c.pi L rfl rfl) fun _ h b e => by
    have := (h.1 b).1
    simp [toList, e] at this
theorem digest_total (L : alloc.vec.Vec keygen.seeds.Header) (h : (toList L).Fits) :
    keygen.seeds.list_digest c.pi L ⦃ _ => True ⦄ :=
  spec_mono (list_digest_spec (E := setting C c) law c.pi L rfl (by simpa [toList] using h.1)) fun _ _ => trivial
theorem ending_total (r : alloc.vec.Vec (alloc.vec.Vec U32)) (h : GoodReplies r.val) : keygen.ending c.pi c.lambda r.deref ⦃ o =>
    ∀ x ∈ o, RepliesFit (vectors r.val) ∧ x.2.val.length = 128 ⦄ := by
  refine spec_mono (ending_spec (E := setting C c) law c.pi c.lambda r.deref rfl fun v hv => (h.2 v (by simpa using hv)).1) ?_
  intro o ho x hx
  dsimp only at ho
  split at ho
  · rename_i fit
    obtain ⟨a, b, rfl, -, -, n⟩ := ho
    cases hx
    exact ⟨by simpa using fit, n⟩
  · simp [ho] at hx
@[step] theorem view_after_spec (n : Usize) (hn : n.val ≤ 3) (h : GoodCircuit c.circuit) :
    circuit.Coordinator.view_after c n ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.view_after circuit.Coordinator.view_after_loop
  have next (v) (x : alloc.vec.Vec U32) (g : GoodVector x) : keygen.key.next_view v x.deref ⦃ _ => True ⦄ :=
    spec_mono (next_view_spec law v _ (by simpa using g.1) (by simpa using g.2)) fun _ _ => trivial
  step with first_digest_spec (E := setting C c) law c.pi c.lambda rfl as ⟨a, _⟩
  step with first_view_spec law a 0#u32 rfl
  refine returns _ _ _ _ (by simp) (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have n0 := next s _ (h.opened.1 _ (mem_at c.circuit.opened 0 (by simp)))
    have n1 := next s _ (h.opened.1 _ (mem_at c.circuit.opened 1 (by simp)))
    have n2 := next s _ h.opened.2.1
    have n3 := next s _ h.opened.2.2
    simp only [circuit.Coordinator.view_after_loop.body, e, bind_tc_ok, array_at c.circuit.opened 0#usize (by simp),
      array_at c.circuit.opened 1#usize (by simp)]
    show (match k.val with | 0 => _ | 1 => _ | 2 => _ | _ => _) ⦃ _ ⦄
    split
    exacts [skip n0 fun _ => by simp, skip n1 fun _ => by simp, skip n2 fun _ => by simp, skip n3 fun _ => by simp]
  · simp only [circuit.Coordinator.view_after_loop.body, e, bind_tc_ok]
    step*
@[step] theorem check_context_spec (h : GoodCircuit c.circuit) :
    circuit.Coordinator.check_context c ⦃ _ g => Low g.val ⦄ := by
  unfold circuit.Coordinator.check_context
  step with view_after_spec law c 2#usize (by simp) h as ⟨a⟩
  step with all_windows_spec c h.windows as ⟨v, hv, _⟩
  exact spec_mono (gamma_spec law a v.deref (by simp; omega)) fun _ x => x.2.1
@[step] theorem final_holds_spec (j : Usize) (s : Slice U8) (h : GoodCircuit c.circuit) :
    circuit.Coordinator.final_holds c j s ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.final_holds
  step as ⟨v, hv⟩
  step with ending_total law c v hv as ⟨o, ho⟩
  rcases o with _ | ⟨a, b⟩
  · simp
  · have := (ho _ rfl).2
    step as ⟨k, ek⟩
    exact signed_total law c j k _ s (by simp [ek, Array.make]) (by simp_all)
@[step] theorem under_hello_spec (i : Usize) (x : keygen.seeds.Item) (hi : i.val < 4) (hx : x.to.val < 4)
    (h : GoodDealt B c.dealt) : lists.Coordinator.under_hello c i x ⦃ _ => True ⦄ := by
  unfold lists.Coordinator.under_hello
  step as ⟨o, eo⟩
  have g := h.hellos o (eo ▸ List.getElem_mem _)
  rcases o with _ | y
  · simp
  refine Check.choose (fun _ => ?_) fun _ => by simp
  step as ⟨v, ev⟩
  have := (g y rfl).2.1 i.val hi
  simp only [toHello, owned_getElem!, bytes_length, getElem!_pos y.keys.val i.val (by simpa using hi), ← ev] at this
  step with key_hash_spec law v.deref (by rw [deref_val', this]; by_cases e : i.val = y.from.val <;> simp [e])
  simp
@[step] theorem item_fits_spec (g : keygen.seeds.Header) (x : keygen.seeds.Item) (hg : g.from.val < 4) (hx : (toItem x).Fits)
    (h : GoodDealt B c.dealt) : lists.Coordinator.item_fits c g x ⦃ _ => True ⦄ := by
  unfold lists.Coordinator.item_fits
  step with item_digest_spec law x hx
  step
  refine Check.choose (fun _ => skip (under_hello_spec law c _ x hg hx.1 h) fun _ => ?_) fun _ => by simp
  simp only [deal_body_len, bind_tc_ok]
  step*
@[step] theorem proves_spec (j : Usize) (x : keygen.seeds.Complaint) (hj : j.val < 4) (hx : GoodComplaint x)
    (h : GoodDealt B c.dealt) (hl : (toList c.chosen.list).Fits) : lists.Coordinator.proves c j x ⦃ b =>
      b = true ↔ ∃ g ∈ c.dealt.hellos.val[j.val]!, x.by = j ∧
        Setting.Proves ⟨C, owned c.ids.val, bytes c.pi.val⟩ (toHello g) (toList c.chosen.list) (toComplaint x) ⦄ := by
  unfold lists.Coordinator.proves
  step as ⟨o, eo⟩
  have g := h.hellos o (eo ▸ List.getElem_mem _)
  rw [getElem!_pos c.dealt.hellos.val j.val (by simpa using hj), ← eo]
  rcases o with _ | y
  · simp
  refine Check.choose (fun e => ?_) fun e => by simp [e]
  refine spec_mono (judge_spec (E := setting C c) law c.pi c.ids y c.chosen.list x rfl rfl (g y rfl) hl hx) fun b hb => ?_
  simp [hb, e]
@[step] theorem shown_signatures_spec (L s) (kind : Slice U8) (hL : (toList L).Fits) (hs : (toSigs s).Fits)
    (hk : kind.val.length ≤ 64) : lists.Coordinator.shown_signatures c L s kind ⦃ r =>
      GoodSigned r ∧ ((∃ x, some x ∈ r.val) → L.val ≠ []) ⦄ := by
  unfold lists.Coordinator.shown_signatures lists.Coordinator.shown_signatures_loop
  step with valid_total law c L as ⟨b, hb⟩
  refine Check.choose (fun t => skip (digest_total law c L hL) fun l => ?_) fun _ => by simp [GoodSigned, Array.make]
  refine turns _ (fun _ r => GoodSigned r) _ _ _ _ (by simp) (by simp [GoodSigned, Array.make]) ?_ ?_
  · intro k it it' r hi e hr
    have hi : k.val < s.val.length := by simpa using hi
    have := hs.2 _ (List.mem_map_of_mem (List.getElem_mem hi))
    simp only [bytes_length] at this
    have set := hr.set s.val[k.val].1.val (x := some s.val[k.val].2) (by simpa using this.2)
    simp only [lists.Coordinator.shown_signatures_loop.body, e, bind_tc_ok]
    step as ⟨i, v0, e0⟩
    step as ⟨x, ex⟩
    step as ⟨i', v, e1⟩
    refine skip (signed_total law c i kind x v.deref hk (by simp [ex])) fun _ => ?_
    refine Check.choose (fun _ => ?_) fun _ => by step*
    step as ⟨i1, v1, e2⟩
    step as ⟨v2, e3⟩
    step as ⟨i2, v3, e4⟩
    rw [← e2] at set this
    obtain ⟨rfl, -⟩ := Prod.mk.inj (e4.trans e2.symm)
    dsimp only at set this
    step*
    simp_all only [GoodSigned, Std.Array.set_val_eq, List.set_set]
    exact set
  · intro it it' r e hr
    simp only [lists.Coordinator.shown_signatures_loop.body, e, bind_tc_ok]
    step*
@[step] theorem certified_spec (L x) (hL : (toList L).Fits) (hx : (toCertificate x).Fits) :
    lists.Coordinator.certified c L x ⦃ b => b = true → L.val ≠ [] ⦄ := by
  unfold lists.Coordinator.certified
  refine skip (digest_total law c L hL) fun l => ?_
  step with valid_total law c L as ⟨b, hb⟩
  refine Check.choose (fun t => ?_) fun _ => by simp
  exact spec_mono (certificate_valid_spec (E := setting C c) law x c.ids c.pi _ l rfl rfl hx) fun _ _ _ => hb t
@[step] theorem shows_spec (x) (kind : Slice U8) (n : Usize) (hx : ∀ y ∈ x, (toList y.1).Fits ∧ (toSigs y.2).Fits)
    (hk : kind.val.length ≤ 64) : lists.Coordinator.shows c x kind n ⦃ b =>
      b = true → 0 < n.val → ∀ y ∈ x, y.1.val ≠ [] ⦄ := by
  unfold lists.Coordinator.shows
  rcases x with _ | ⟨L, s⟩
  · simp
  step with shown_signatures_spec law c L s kind (hx _ rfl).1 (hx _ rfl).2 hk as ⟨a, _, ha⟩
  step as ⟨i, _, hi⟩
  rintro t h0 y ⟨⟩
  have := hi (by scalar_tac)
  grind
@[step] theorem stands_on_spec (L x) (s : RustSigned) (hL : (toList L).Fits) (hx : ∀ y ∈ x, (toCertificate y).Fits) :
    stored.Coordinator.stands_on c L x s ⦃ b => b = true → if x.isSome then L.val ≠ [] else ∃ y, some y ∈ s.val ⦄ := by
  unfold stored.Coordinator.stands_on
  rcases x with _ | y
  · simp only [commits, bind_tc_ok]
    step as ⟨i, _, hi⟩
    exact fun t => by simpa using hi (by scalar_tac)
  · simpa using certified_spec law c L y hL (hx y rfl)
@[step] theorem published_spec (h : GoodCircuit c.circuit) : Coordinator.published c ⦃ _ => True ⦄ := by
  unfold Coordinator.published
  step
  refine Check.choose (fun _ => by simp) fun _ => ?_
  step as ⟨v, hv⟩
  step with ending_total law c v hv as ⟨o, ho⟩
  rcases o with _ | ⟨a, b⟩
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step with first_signatures_spec _ _ h.finals as ⟨s, _⟩
    step with published_of_spec a v.deref s (by simpa using (ho _ rfl).1) (fun x hx => (hv.2 x (by simpa using hx)).1)

end Refine.StatelessKeygen.Coord
