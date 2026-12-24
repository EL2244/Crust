import Refine.SeedEngine.Statement.SealedSetup
import Refine.SeedEngine.Proof.Sealed.Process
import Refine.SeedEngine.Proof.Setup
/-! # The start and the end of a sealed set-up, and the start on firm terms -/
noncomputable section
namespace Refine.SeedEngine.Proof.Sealed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Seal Store
open Common (Bytes)

theorem encode_any (t : keys.Terms) : keys.Terms.encode t ⦃ r => Valid t → bytes r.val = termBytes t ⦄ := by
  by_cases V : Valid t
  · exact spec_mono (encodeTerms_spec t V) fun _ h _ => h
  have := @usize_big
  unfold keys.Terms.encode
  obtain ⟨x, ex⟩ : ∃ x, keys.Long.Insts.CoreCmpPartialEqLong.eq t.long .Keccak = ok x := by
    cases t.long <;> simp [keys.Long.Insts.CoreCmpPartialEqLong.eq]
  simp only [versioned]
  simp only [lift, bind_tc_ok, ex]
  step
  refine spec_mono (extend_spec _ _ (by simp [alloc.slice.Slice.into_vec]; omega)) fun _ _ h => absurd h V
theorem begins_holds : Begins := by
  refine fun W => ⟨fun κ K p q L t j kems d fresh lasting hk => ?_, fun first F s e => ?_⟩
  swap
  · obtain ⟨x, fresh⟩ : ∃ x, (if F.f = first.tag.cheaters then (do let b ← keys.blank s.to_slice; ok (¬ b)) else ok false : Result Bool) =
        ok x := by
      rw [blank_eq, bind_tc_ok]
      split <;> exact ⟨_, rfl⟩
    have bound : (if x = true then (do let b ← sealed.Keys.sealed first; ok (¬ b)) else ok false : Result Bool) = ok false := by
      split <;> simp [sealed_eq, e]
    unfold setup.Setup.beside
    simp only [family.Family.cheaters, keys.Keys.cheaters, family.Family.impl.signers, lift, bind_tc_ok, fresh, bound]
    split
    · simp
    step with family_fits_spec W F first.terms as ⟨b, _⟩
    split_ifs <;> simp_all
  unfold setup.sealed.Setup.sealed begin
  simp only [uncurry_apply_pair]
  step with filled_spec as ⟨r, hr⟩
  split at hr <;> subst hr <;> rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
    rw [if_pos (.inl ‹_›)]
    exact (spec_ok _).2 ⟨rfl, L⟩
  dsimp only
  step with next_spec L as ⟨r, p1, N⟩
  split at N <;> obtain ⟨rfl, N⟩ := N <;> rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
    rw [if_pos (.inr ‹_›), N]
    exact (spec_ok _).2 ⟨rfl, L⟩
  rw [if_neg (not_or.2 ⟨‹_›, ‹_›⟩)]
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Setup.full_index_mut]
  step with encode_any t as ⟨v, hv⟩
  step with prf_spec lasting "seed-engine/sealed-setup" _ (by unfold Label; decide) as ⟨st, G⟩
  step with squeeze_array st _ G as ⟨_, y, hy, _⟩
  have same : start κ t j.val (owned kems.val) (bytes d.val) (drawn (bytes lasting.val) t j.val q (bytes fresh.val)) =
      start κ t j.val (owned kems.val) (bytes d.val) (bytes ((Array.repeat 64#usize 0#u8).from_slice y).val) := by
    by_cases V : Valid t
    · rw [hy, drawn, ← hv V, ← L.build, ← L.made, ← Setup.byte_cast]
      simp [joined, Rust.parts, u32_to_le]
    · rw [start, start, if_neg fun c => V c.1, if_neg fun c => V c.1]
  rw [same]
  step with Setup.started_spec W K d _ ⟨t, none⟩ (by simp) j kems hk as ⟨r, hr⟩
  unfold start at hr ⊢
  split at hr <;> rename_i c <;> rcases r with ⟨s, salt⟩ | err
  rotate_left
  · exact hr.elim
  · exact hr.elim
  · rw [if_neg c]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok]
    exact (spec_ok _).2 ⟨hr, N⟩
  rw [if_pos c, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  simp only [uncurry_apply_pair]
  step with zero_ids as ⟨held, hh⟩
  step with alloc.slice.Slice.to_vec_spec (BuiltinClone _) p.names.deref (fun _ _ => rfl) as ⟨names, hn⟩
  step with blank_spec as ⟨e, e1, e2, e3, e4⟩
  obtain ⟨H, hs⟩ := hr
  have C := H.keys
  refine ⟨⟨⟨⟨C.bare, C.terms, C.me, C.sid, C.pairs, C.keys, C.run, fun y hy => ?_, fun l hl => ?_⟩, H.round, H.kems, H.count, H.sized, H.own,
    H.fresh, H.salt, H.held, H.without, .inr ⟨_, rfl, _, rfl, rfl, rfl, L.build, L.made, ?_, ?_, rfl, e, rfl, ?_, ?_, e4⟩⟩, hs⟩, N⟩
  · cases hy
    rw [e2, List.length_replicate]
    exact (C.fit.pairs.trans C.n).symm
  · show (e.marks.val.map (bytes ·.val))[l]! = _
    rw [e2, List.map_replicate, getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]; rfl
  · rw [← L.names, ← deref_val p.names, hn]; rfl
  · show held.val.map _ = _
    rw [hh, List.map_replicate, List.map_const', List.length_range]; rfl
  · rw [e1]; rfl
  · rw [e3]; rfl
theorem ends_holds : Ends := by
  intro W s h H z hz b
  refine Setup.finish_spec W H b ?_
  have hz : h.sealing = some z := hz
  obtain ⟨-, e, -⟩ | ⟨x, hx, z', hz', S⟩ := H.sealing
  · rw [e] at hz; cases hz
  obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
  have C := H.keys
  have len : x.held.val.val.length = s.keys.terms.n.val := by simpa [C.n] using congrArg List.length S.kept
  simp only [show s.sealing = some x from hx, hz, setup.sealed.Sealing.close, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    bind_assoc]
  refine spec_bind (close_spec W C.bare x.lasting.val x.held.val.deref (by simpa using len) x.birth) ?_
  rintro _ ⟨y, rfl, m, U, P⟩
  rw [deref_val] at m
  have at' : ∀ l < h.n, (y.marks.val.map (bytes ·.val))[l]! = z.kept l := fun l hl => by rw [m, S.kept, Setup.getElem!_range _ hl]
  simp only [sealed.spent, bind_tc_ok, spec_ok]
  have F : Fit (bare s.keys) := (fit_iff _).2 (S.on ▸ C.bare)
  have Z := either_sealed (s := { y with drawn := core.num.U64.MAX }) F (by rw [m, len]) (by rw [C.me, at' _ C.me_lt, S.own]; rfl)
  refine ⟨⟨C.bare, C.terms, C.me, C.sid, C.pairs, C.keys, C.run, Z.1.marks.1, at'⟩, Z, fun y' hy => ?_, fun y' hy => ?_⟩ <;> cases hy
  · exact S.lasting ▸ U y rfl
  · exact ⟨S.build ▸ (P y rfl).1, rfl⟩
theorem firm_holders (kems claims : Id) : firm.claims.holders kems claims ⦃ r => bytes r.val = firmHolders (bytes claims.val) (bytes kems.val) ⦄ := by
  unfold firm.claims.holders
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec "seed-engine/firm-holders" _ (by unfold Label; decide)) fun r hr => ?_
  rw [hr, Deal.joined_two, to_slice_val, to_slice_val, firmHolders]
theorem beginsFirm_holds : BeginsFirm := by
  refine ⟨firm_holders, fun W X κ K t j kems claims d s hn hk => ?_⟩
  unfold setup.Setup.firm
  simp only [uncurry_apply_pair]
  step with Setup.holders_spec W kems hn hk as ⟨o, ho⟩
  split at ho
  swap
  · obtain rfl := Option.map_eq_none_iff.1 ho
    rw [start, if_neg fun c => ‹¬ _› c.2.2.2.2.1, onFresh, ite_self]
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨a, rfl, ea⟩ := Option.map_eq_some_iff.1 ho
  simp only [core.option.Option.ok_or, bind_tc_ok]
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  dsimp only
  step with firm_holders a claims as ⟨g, eg⟩
  rw [array_ne, bind_tc_ok, ← ea, ← eg]
  split <;> rename_i c
  · rw [start, if_neg fun e => of_decide_eq_true c (Std.Array.ext _ _ (bytes_injective e.2.2.2.2.2.2)), onFresh, ite_self, spec_ok]; rfl
  have c : t.holders = g := by simpa using c
  step with Setup.new_spec W K d s { t with holders := a } j kems hk as ⟨r, hr⟩
  unfold onFresh at hr ⊢
  by_cases z : bytes s.val = zeros 64
  · rw [if_pos z] at hr ⊢
    rcases r with _ | err
    · exact hr.elim
    · simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
  rw [if_neg z] at hr ⊢
  unfold start at hr ⊢
  split at hr <;> rename_i e <;> rcases r with ⟨u, salt⟩ | err
  rotate_left
  · exact hr.elim
  · exact hr.elim
  · rw [if_neg fun x => e ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, ea⟩]
    simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
  rw [if_pos ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, by rw [c]⟩, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  obtain ⟨H, hs⟩ := hr
  have C := H.keys
  have F := C.fit
  have T : u.keys.terms = { t with holders := a } := C.terms
  have nf := F.named
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, -⟩ := F
  rw [T] at f2 f3 f4 f6 f8 f10
  refine (spec_ok _).2 ⟨⟨⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, by simpa only [NameFits, show u.keys.origin = .Run from C.run] using nf, rfl⟩, rfl, C.me, C.sid, C.pairs,
    C.keys, C.run, C.marks⟩, H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, H.held, H.without, .inl ?_⟩, hs⟩
  obtain x | ⟨-, -, z, hz, -⟩ := H.sealing
  exacts [x, nomatch hz]

theorem honest_holds : Seal.Honest := by
  intro κ t d fresh size kems
  refine ⟨fun lasting q ⟨V, apart, named, E⟩ free => ⟨_, Setup.played_ok (z := true) size V _ rfl E fun j hj => ?_⟩,
    fun claims ⟨V, apart, named, E⟩ => ⟨_, Setup.played_ok (z := false) size V _ rfl E fun j hj => ?_⟩⟩
  · obtain ⟨a, b, c⟩ := free j hj
    rw [begin, if_neg (not_or.2 ⟨a, b⟩), start, if_pos ⟨V.2, hj, by simp [kems], Setup.getElem!_range _ hj, by simp [kems, size.1], apart, named⟩]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, fun x hx => by cases hx; exact c⟩
  · rw [start, if_pos ⟨V.2, hj, by simp [kems], Setup.getElem!_range _ hj, by simp [kems, size.1], apart, named⟩]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, nofun⟩
theorem setupMet_holds : SetupMet := by
  obtain ⟨⟨X⟩, -⟩ := Setup.met_holds
  exact ⟨Setup.plainExt X, Setup.plainKem, _, Setup.plain_serves X, fun _ => List.length_replicate, fun t V claims =>
    ⟨Setup.plain_sound' t ⟨nofun, V⟩ id sealedName fun _ => id,
      Setup.plain_sound' t ⟨nofun, V⟩ (firmHolders claims) id fun _ _ => Setup.digest_length ..⟩⟩

end Refine.SeedEngine.Proof.Sealed
