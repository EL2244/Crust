import Refine.MoulinMajorityFull.Proof.WireRounds
import Rust.MoulinMajorityFull.Funs.Resharing
open MoulinMajority
open moulin_majority_full.quorum moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

theorem k_zero_of_new {t : MoulinMajority.Task G} (h : t.receivers ≠ ∅) : t.slots = 0 := by cases t <;> first | rfl | exact absurd rfl h
theorem reshare_field_new_named {N : Usize} (r : wire.Route) (e : Array wire.Vector N) :
    wire.Field.new r e ⦃ c => (c.kind.val = routeKind r ∧ c.name = routeName r ∧ c.entry.val = e.val ∧
      c.other_entry = c.entry ∧ c.from = routeFrom r ∧ c.to = routeTo r) ∧ c.named.val = [] ⦄ := by
  unfold wire.Field.new
  refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l hl => ?_
  refine spec_mono (field_of_spec _ _) fun c ⟨a, b, _, e1, e2, f, g, n⟩ => ⟨⟨a, b, ?_, e2.trans e1.symm, f, g⟩, n⟩
  rw [e1, hl]; simp [alloc.vec.Vec.with_capacity]
theorem reshare_field_new_spec {N : Usize} (r : wire.Route) (e : Array wire.Vector N) :
    wire.Field.new r e ⦃ c => c.kind.val = routeKind r ∧ c.name = routeName r ∧ c.entry.val = e.val ∧
      c.other_entry = c.entry ∧ c.from = routeFrom r ∧ c.to = routeTo r ⦄ :=
  spec_mono (reshare_field_new_named r e) fun _ h => h.1

@[step] theorem reshare_capsule_spec (a b : Side) : ciphertext a b ⦃ c => ∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 →
    (t.receivers = ∅ → a ≠ .New ∧ b ≠ .New) → FieldIs t n kept c (.ciphertexts (sideParties t a) (sideParties t b)) ⦄ := by
  unfold ciphertext
  step as ⟨v, hv⟩
  refine spec_bind (reshare_field_new_spec _ _) fun f ⟨k, nm, e, oe, fr, tt⟩ => ?_
  refine spec_mono (field_between_spec f a b) fun c hc => ?_
  intro t n kept hk hn
  subst hc
  refine ⟨rfl, hn, ?_, ?_, ?_, rfl, hk⟩
  · simpa [routeKind] using k
  · exact ⟨v, by simpa using e, by simpa [rounds.CIPHERTEXT] using hv⟩
  · exact oe

theorem reshare_first_spec : resharing.first ⦃ v => ∀ (t : MoulinMajority.Task G) n kept, t.receivers ≠ ∅ →
    List.Forall₂ (FieldIs t n kept) v.val [.nonces, .ciphertexts t.partyList t.receiverList, .ciphertexts t.receiverList (t.partyList ++ t.receiverList)] ⦄ := by
  unfold resharing.first
  refine spec_bind (rounds_nonces_spec (G := G)) fun f hf => ?_
  refine spec_bind (reshare_capsule_spec (G := G) _ _) fun f1 hf1 => ?_
  refine spec_bind (reshare_capsule_spec (G := G) _ _) fun f2 hf2 => ?_
  simp only [Std.lift, bind_tc_ok, spec_ok]
  intro t n kept hn
  have h1 := hf1 t n kept (k_zero_of_new hn) (fun h => absurd h hn)
  have h2 := hf2 t n kept (k_zero_of_new hn) (fun h => absurd h hn)
  simp only [sideParties] at h1 h2
  show List.Forall₂ _ [f, f1, f2] _
  exact .cons (hf t n kept) (.cons h1 (.cons h2 .nil))

theorem reshare_dealt_spec : dealt ⦃ v => ∃ c, v.val = [c] ∧ ∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 →
    FieldIs t n kept c (.echo "dealt" (t.partyList ++ t.receiverList) (t.partyList ++ t.receiverList)) ⦄ := by
  unfold dealt
  refine spec_mono (rounds_between_spec (G := G) _ _ _) fun v ⟨c, hv, hc⟩ => ⟨c, hv, fun t n kept hk => ?_⟩
  simpa [sideParties, nameOf, targetParties_zero hk] using hc t n kept (by simp)

theorem reshare_stored_spec : stored ⦃ v => ∃ c, v.val = [c] ∧ ∀ (t : MoulinMajority.Task G) n kept, t.receivers ≠ ∅ →
    FieldIs t n kept c (.echo "stored" t.receiverList t.receiverList) ⦄ := by
  unfold stored
  refine spec_mono (rounds_between_spec (G := G) _ _ _) fun v ⟨c, hv, hc⟩ => ⟨c, hv, fun t n kept hn => ?_⟩
  simpa [sideParties, nameOf, targetParties_zero (k_zero_of_new hn)] using hc t n kept (fun h => absurd h hn)

theorem reshare_elements_spec : ELEMENTS ⦃ e => List.Forall₂ VecIs e.val [(false, 16), (true, 32)] ⦄ := by
  unfold ELEMENTS
  simp only [field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE]
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  exact .cons (by simpa using hv) (.cons (by simpa using hv1) .nil)

theorem coin_field_is {a1 : Array wire.Vector 2#usize} {f fld : wire.Field} (ha : ELEMENTS = ok a1)
    (hf : wire.Field.new (wire.Route.Echo wire.Name.Coin) a1 = ok f)
    (hfld : fld = { f with «from» := Side.Old, «to» := Side.All }) (t : MoulinMajority.Task G) (hk : t.slots = 0) (n : ℕ) (kept : Bool) :
    FieldIs t n kept fld (.echo "coin" t.partyList (t.partyList ++ t.receiverList) [(false, 16), (true, 32)]) := by
  have he := reshare_elements_spec
  rw [ha] at he
  have hn := reshare_field_new_named (wire.Route.Echo wire.Name.Coin) a1
  rw [hf] at hn
  obtain ⟨⟨k, nm, en, oe, -, -⟩, nd⟩ := (spec_ok _).1 hn
  replace he := (spec_ok _).1 he
  subst hfld
  refine ⟨rfl, fun h => ⟨by simp, by simp⟩, ?_, ?_, ?_, ?_, targetParties_zero hk _, fun _ => nd⟩
  · simpa [routeKind] using k
  · simp [nm, routeName, nameOf]
  · simpa [VecsAre, en] using he
  · simpa [VecsAre, oe, en] using he
end Refine.MoulinMajorityFull
