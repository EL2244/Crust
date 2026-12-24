import Refine.Nunatak.Proof.Party.Frame
import Refine.Nunatak.Proof.Party.Search
import Refine.Mldsa.Proof.Claim
/-! # The parts of the party that need no step of the model, in the forms on noteOf -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

theorem answers_all_spec (steps : Slice nunatak.party.Step) (items : Slice nunatak.party.Item)
    (_ : steps.val.length < 2 ^ 40) (_ : items.val.length < 2 ^ 40) :
    nunatak.party.answers_all steps items ⦃ b => b = true ↔ (items.val.map (·.pos.val)).Nodup ∧
      ∀ pos, pos ∈ items.val.map (·.pos.val) ↔ ∃ s ∈ steps.val[pos]?, Step.attempt s ≠ none ⦄ := answers_all_iff steps items
theorem lastAttempt_eq (x : nunatak.party.Party) (id : Name) : lastAttempt x id = lastOf (noteOf x) x.number.val id := by
  unfold lastAttempt lastOf
  rw [(marked_noteOf x).lengths.2.2]
  simp only [UScalar.eq_equiv]
theorem find_attempt_spec (x : nunatak.party.Party) (id : Std.Array U8 64#usize × U32) (h : Ranges x) :
    nunatak.party.Party.find_attempt x id ⦃ r => match lastAttempt x (bytes id.1.val, id.2.val) with
      | some t => ∃ u, r = .Ok u ∧ u.val = t
      | none => r = .Err .Order ⦄ := by
  rw [lastAttempt_eq]; exact find_attempt_note x id _ (marked_noteOf x) h
theorem roles_of_spec (x : nunatak.party.Party) (items : Slice nunatak.party.Item) (h : Ranges x) :
    nunatak.party.Party.roles_of x items ⦃ r => match items.val.head?.bind (·.name) with
      | none => r = .Err .Order
      | some id => match lastAttempt x (bytes id.1.val, id.2.val) with
        | none => r = .Err .Order
        | some t => ∃ m ∈ x.attempts.val[t]?, ∃ b ∈ x.batches.val[m.batch.val]?, r = .Ok b.roles ⦄ := by
  refine WP.spec_mono (roles_of_note x items _ (marked_noteOf x) h) fun r hr => ?_
  rw [List.head?_map] at hr
  rcases e : items.val.head? with _ | ⟨k, pos, _ | id, body⟩ <;> simp only [e, itemOf, Option.map_none, Option.map_some,
    Option.bind_none, Option.bind_some, lastAttempt_eq] at hr ⊢ <;> try exact hr
  rcases g : lastOf (noteOf x) x.number.val (bytes id.1.val, id.2.val) with _ | t <;> simp only [g] at hr ⊢
  · exact hr
  obtain ⟨ρ, hρ, rfl⟩ := hr
  have ht : t < x.attempts.val.length := (marked_noteOf x).lengths.2.2 ▸ (lastOf_spec g).1
  have hb := (h _ (List.getElem_mem ht)).1
  have := ((marked_noteOf x).id (List.getElem?_eq_getElem ht) (List.getElem?_eq_getElem hb)).2
  exact ⟨_, List.getElem?_eq_getElem ht, _, List.getElem?_eq_getElem hb, by rw [Option.some.inj (hρ.symm.trans this)]⟩
theorem picks_spec (x : nunatak.party.Party) (s : nunatak.party.Signing) (h : Ranges x) :
    nunatak.party.Party.start_set_loop0 ⟨0#usize, x.attempts.len⟩ x.number x.secret x.pk x.public x.t0 x.seal x.batches
      x.nonces x.attempts x.preparing x.signing x.made x.seen s (alloc.vec.Vec.new Usize) ⦃ r => r.1 = s ∧
      r.2.val.map (·.val) = picks (noteOf x) ⟨[], s.width.val, s.roles, [], false⟩ ⦄ :=
  picks_note x s _ _ (marked_noteOf x) rfl h rfl rfl
theorem find_nonce_spec (x : nunatak.party.Party) (o : nunatak.engine.OldNonce) (roles : nunatak.Roles) :
    nunatak.party.Party.find_nonce x o roles ⦃ r => match findNonce (noteOf x) roles (oldName o) with
      | .ok k => ∃ u, r = .Ok u ∧ u.val = k
      | .error e => r = .Err e ⦄ := find_nonce_note x o roles _ (marked_noteOf x)
theorem drop_plan_spec (x : nunatak.party.Party) (plan : nunatak.engine.Plan) :
    nunatak.party.Party.drop_plan x plan ⦃ x' => x'.nonces.val = x.nonces.val.map (fun m =>
      if m.name ∈ plan.old.val ∧ m.roles = plan.roles then { m with spent := true, busy := false } else m) ∧
      { x' with nonces := x.nonces } = x ⦄ := drop_plan_dropped x plan
theorem noteOf_dropPlan (x x' : nunatak.party.Party) (plan : nunatak.engine.Plan) (h : x'.nonces.val = x.nonces.val.map
    (fun m => if m.name ∈ plan.old.val ∧ m.roles = plan.roles then { m with spent := true, busy := false } else m))
    (e : { x' with nonces := x.nonces } = x) : noteOf x' = dropPlan plan (noteOf x) := by
  have m := (marked_noteOf x).dropPlan (x' := x') h (by rw [← e]) (by rw [← e])
  have a : x'.made = x.made := by rw [← e]
  have b : working x' = working x := by rw [← e]; rfl
  simp only [noteOf, m, a, b]; rfl

/-! ## Keys -/

/-- The place of the own piece of a signer under these roles: A (named by E₂) for E₁, and B (named by E₁) for E₂. -/
def ownAt (x : nunatak.party.Party) (roles : nunatak.Roles) : Usize := if roles.first = x.number then roles.second else roles.first
theorem index3 {T : Type} [Inhabited T] (a : Std.Array T 3#usize) (i : Usize) (h : i.val < 3) :
    Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
  rw [e, hr, getElem!_pos _ _ (by simpa using h)]
theorem ownAt_lt (x : nunatak.party.Party) {roles : nunatak.Roles} (h : Valid roles) : (ownAt x roles).val < 3 := by
  unfold ownAt; split_ifs; exacts [h.2.2.1, h.2.1]
theorem piece_keys_eq (x : nunatak.party.Party) (roles : nunatak.Roles) (h : Valid roles) :
    nunatak.party.Party.piece_keys x roles = ok (x.secret.pair.val[(ownAt x roles).val]!,
      x.secret.pair.val[roles.dealer.val]!, ownAt x roles) := by
  have e : (if roles.first = x.number then nunatak.Roles.a roles else nunatak.Roles.b roles) = ok (ownAt x roles) := by
    unfold ownAt; split_ifs <;> rfl
  simp only [nunatak.party.Party.piece_keys, e, bind_tc_ok, nunatak.Roles.c, index3 _ _ (ownAt_lt x h), index3 _ _ h.1]
theorem piece_keys_spec (x : nunatak.party.Party) (roles : nunatak.Roles) (h : Valid roles) :
    nunatak.party.Party.piece_keys x roles ⦃ r => r = (x.secret.pair.val[(ownAt x roles).val]!,
      x.secret.pair.val[roles.dealer.val]!, ownAt x roles) ⦄ := by rw [piece_keys_eq x roles h]; simp
theorem key_held_eq (x : nunatak.party.Party) (roles : nunatak.Roles) (h : Valid roles) :
    nunatak.party.Party.key_held x roles = ok ⟨x.secret.s1.val[(ownAt x roles).val]!, x.secret.s2.val[(ownAt x roles).val]!,
      x.secret.s1.val[roles.dealer.val]!, x.secret.s2.val[roles.dealer.val]!, x.t0, x.public⟩ := by
  obtain ⟨k, e, hk⟩ := WP.spec_imp_exists (Mldsa.public_clone_spec x.public)
  simp only [nunatak.party.Party.key_held, piece_keys_eq x roles h, bind_tc_ok, nunatak.Roles.c, index3 _ _ (ownAt_lt x h),
    index3 _ _ h.1, clone_vec core.clone.CloneU32 (fun _ => rfl), e, hk, Std.uncurry_apply_pair]
theorem key_held_spec (x : nunatak.party.Party) (roles : nunatak.Roles) (h : Valid roles) :
    nunatak.party.Party.key_held x roles ⦃ k => k.own1 = x.secret.s1.val[(ownAt x roles).val]! ∧
      k.own2 = x.secret.s2.val[(ownAt x roles).val]! ∧ k.common1 = x.secret.s1.val[roles.dealer.val]! ∧
      k.common2 = x.secret.s2.val[roles.dealer.val]! ∧ k.t0 = x.t0 ∧ k.pk = x.public ⦄ := by rw [key_held_eq x roles h]; simp

end Refine.Nunatak
