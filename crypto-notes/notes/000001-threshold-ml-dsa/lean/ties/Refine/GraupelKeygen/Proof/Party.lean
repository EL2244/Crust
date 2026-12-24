import Refine.GraupelKeygen.Proof.Early
import Refine.GraupelKeygen.Proof.LateRound
/-! # src/party.rs -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

variable {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement} {B : Box I pl.layout En σ} {run : Run ω}
omit X in
theorem lifted_err {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    error.Abort.Insts.CoreConvertFromAbort (.Err e) = ok (.Err (.Engine e)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]
omit X in
theorem into_eq (e : Abort) : core.convert.IntoFrom.into error.Abort.Insts.CoreConvertFromAbort e = ok (.Engine e) := rfl
omit X in
theorem test_eq (a : Stop) (b : Bool) : error.check a b = ok (if b then .Ok () else .Err a) := by cases b <;> rfl
omit X in
theorem party_role {S σ' : Type} {chan : S → _} {Is : S → Chan → σ' → List Field → Prop} {p st} :
    PartyIs chan (fun s ch st fs => Is s ch st fs ∧ ch.party = true) p st ↔ PartyIs chan Is p st := by
  obtain ⟨p⟩ := p
  exact ⟨fun h => match p, st, h with | _, _, .some h => .some ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ | _, _, .none => .none,
    fun h => match p, st, h with | _, _, .some h => .some ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h.2.1⟩ | _, _, .none => .none⟩
omit X in
theorem send_some {σ' A A' : Type} {O} {S : Session σ' A A'} {p y m} (h : (Party.round O S p y).1 = .ok (.send m)) : (Party.round O S p y).2 ≠ none := by
  unfold Party.round at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · nofun
    · split at h <;> cases h
    · cases h
    · rename_i s _; cases e : S.atParty s <;> rw [e] at h <;> cases h
omit X in
theorem taken_spec (y) (a : Array U8 64#usize) (p : U8) :
    graupel_reshare.place_taken y a p ⦃ b => (b ↔ Taken (names y) (bytes a.val) p.val) ⦄ := by
  have cut (l : List U8) (h : l.length = 129) : (l.drop 64).take 64 = a.val ∧ l[128]? = some p ↔ l.drop 64 = a.val ++ [p] := by
    have la : a.val.length = 64 := by simp
    have e : l[128]? = (l.drop 64)[64]? := by simp
    have len : (l.drop 64).length = 65 := by simp [h]
    rw [e]
    generalize l.drop 64 = m at len
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => h ▸ ⟨List.take_left' la, by rw [List.getElem?_append_right la.le, la]; rfl⟩⟩
    have all := List.take_add_one (l := m) (i := 64)
    rwa [List.take_of_length_le len.le, h1, h2] at all
  refine spec_mono (Refine.GraupelReshare.Decode.place_taken_spec y _ p) fun b hb => hb.trans ?_
  simp only [Taken, names, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun n => and_congr_right fun _ => (cut _ (by simp)).trans ?_
  rw [← bytes_inj, le_one]
  simp [bytes]
omit X in
theorem admits : Admits := fun z standing => ⟨(spec_ok _).2 (deref_val _), by
  simp only [late.Stored.table_hash, graupel.key.KeyShare.impl.group, bind_tc_ok], by
  unfold late.Stored.admit graupel.key.KeyShare.impl.committee graupel.key.KeyShare.impl.party
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (taken_spec _ _ _) fun b hb => ?_
  cases b <;> simp only [Bool.false_eq_true, false_iff, true_iff] at hb <;>
    simp only [hb, test_eq, branch_ok, branch_err, residual_err, bind_tc_ok, if_true, if_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, decide_true, decide_false] <;>
    exact (spec_ok _).2 rfl⟩
theorem party_start (hU : Lawful U) (hp : layout.placement = ok pl) (hr : Runs pl B run) (c) (id : party.Identity) (com C standing) (y : Slice U8) (fresh)
    (hc : ComIs com C) (seat : C.Valid U → U.pub (bytes id.kem_seed.val.val) ∈ C.keys → σ = ⟨List.range' 1 C.N, C.keys.idxOf (U.pub (bytes id.kem_seed.val.val)), none⟩) :
    party.Party.start I c id com standing y fresh ⦃ r => Gives (fun x z => StageIs U pl B x.1 z.1 ∧ bytes x.2.val = z.2) r
      (Stage.start calls U (Stocks c pl.layout none σ.signers) (bytes id.kem_seed.val.val) (bytes id.lasting.val.val) C (names standing)
        (bytes y.val) (bytes fresh.val)) ⦄ := by
  have w := hU.1; have big := usize_big
  have e : owned com.keys.val = C.keys := hc.2.2
  have lk : com.keys.val.length = C.N := by rw [Committee.N, ← e]; simp [owned]
  unfold party.Party.start Stage.start test
  refine spec_bind (valid_spec hU.2.1 com C hc) fun b hb => ?_
  by_cases hv : C.Valid U
  swap
  · obtain rfl : b = false := by simpa [hv] using hb
    simp only [test_eq, asks, bind_tc_ok, if_false, hv, false_and]
    exact (spec_ok _).2 rfl
  obtain rfl : b = true := hb.2 hv
  have few := hv.2.2.1
  simp only [test_eq, asks, bind_tc_ok, if_true, zz_deref, graupel_reshare.kem_public_key, ct.open_slice, LawfulMonad.bind_assoc, hv, true_and]
  refine spec_bind (hU.2.1.pub _) fun own hown => spec_bind (place_of_spec _ _) fun i hi => ?_
  rw [deref_val, deref_val, e, hown] at hi
  by_cases mem : U.pub (bytes id.kem_seed.val.val) ∈ C.keys
  swap
  · have := List.idxOf_eq_length_iff.2 mem
    have c : ¬ i < alloc.vec.Vec.len com.keys := by unfold Committee.N at lk; scalar_tac
    simp only [c, mem, decide_false, if_false, asks, bind_tc_ok]; exact (spec_ok _).2 rfl
  have lt : i.val < C.N := hi ▸ List.idxOf_lt_length_of_mem mem
  have c' : i < alloc.vec.Vec.len com.keys := by scalar_tac
  obtain rfl := seat hv mem
  simp only [← hi, c', mem, decide_true, if_true, asks, bind_tc_ok, ok_bind]
  refine spec_bind (task_of_spec hU com C hc hv) fun t ht => ?_
  have eu : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) id.lasting.val () =
    ok id.lasting.val.to_slice := rfl
  simp only [eu, bind_tc_ok, Refine.GraupelReshare.held_eq]
  refine spec_bind (coins_new _ _) fun co hco => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (U8.add_spec (by scalar_tac)) fun p hp' => spec_bind (taken_spec _ _ _) fun b hb => ?_
  have ec : bytes t.committee.val = C.hash U := Option.some.inj (congrArg (·[3]?) ht.1)
  rw [ec, show p.val = i.val + 1 by scalar_tac] at hb
  by_cases taken : Taken (names standing) (C.hash U) (i.val + 1)
  · obtain rfl : b = true := hb.2 taken
    simp only [taken, not_true_eq_false, decide_false, if_false, asks, bind_tc_ok, Bool.false_eq_true]; exact (spec_ok _).2 rfl
  obtain rfl : b = false := by simpa [taken] using hb
  simp only [taken, not_false_eq_true, decide_true, if_true, asks, bind_tc_ok, ok_bind, Bool.false_eq_true]
  refine spec_bind (is_task w ht few y) ?_
  rintro _ rfl
  rw [to_slice_val] at hco
  by_cases task : encode (C.task U) = bytes y.val
  swap
  · simp only [task, if_false, asks, bind_tc_ok, lifted_err, check, false_and]; exact (spec_ok _).2 rfl
  simp only [task, if_true, asks, bind_tc_ok, true_and]
  have fine : (first C.N).Fine := ⟨by simpa [first] using few, by simp [first], fun _ => rfl⟩
  refine spec_bind (nonces_spec w fine _) fun fs hfs => spec_bind (nonce_spec hco nofun (by rw [task_signers ht]; omega)) fun v ⟨hv', lv⟩ => ?_
  rw [ht.1] at hv'
  simp only [Std.lift, bind_tc_ok, moulin_mpc.channel.Round.new]
  refine spec_bind (Usize.mul_spec (by simp [pair_key]; omega)) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (party_channel ht few lt (k := z) (by rw [hz.1, hn, pair_key]; simp [lk])) fun cn hcn => ?_
  refine spec_bind (early_new_spec hU hp hr hcn com C hc hv co _ hco _ (hi ▸ seated_at hv (hi ▸ lt) true) rfl rfl fun _ => nofun) fun s ⟨s1, s2⟩ => ?_
  simp only [into_eq, bind_tc_ok]
  refine spec_bind (served_spec w s2 (s1 ▸ hcn) c) fun b hb => ?_
  by_cases ready : Stocks c pl.layout none (List.range' 1 C.N)
  swap
  · obtain rfl : b = false := by simpa [ready] using hb
    simp only [asks, bind_tc_ok, if_false, check, ready]; exact (spec_ok _).2 rfl
  obtain rfl : b = true := hb.2 ready
  simp only [asks, bind_tc_ok, if_true, check, ready, hv', ok_bind, engine, Except.mapError]
  unfold moulin_mpc.session.Party.begin begin
  simp only [early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.channel, bind_tc_ok, Std.uncurry_apply_pair, check, LawfulMonad.bind_assoc]
  refine spec_bind (send_spec w answers (r := ⟨nonces .signers, [bytes v.val]⟩) (s1 ▸ hcn) rfl
    ⟨hfs, by simp [owned, alloc.slice.Slice.into_vec], .cons (fun _ c => ?_) .nil⟩) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
  · simp only [plain] at c
    simp [plain, Field.sent, c, Field.entryOf, lv]
  cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, lifted_err, committee_clone]
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 (And.intro ⟨hc, rfl, rfl, rfl, _, rfl, .some ⟨h1, rfl, h2, s2⟩⟩ h3)
theorem party_round (hU : Lawful U) (hr : Runs pl B run) (c) (p st) (y : Slice U8) (ready : Stocks c pl.layout none σ.signers → B.Ready c)
    (h : StageIs U pl B p st) : party.Party.round I p c y ⦃ r => let z := st.round calls U En run (Stocks c pl.layout none σ.signers) (bytes y.val)
      Gives MoveIs r.1 z.1 ∧ StageIs U pl B r.2 z.2 ⦄ := by
  have zero : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by simp [bytes]; rfl
  unfold party.Party.round party.Party.step
  simp only [Std.lift, bind_tc_ok, Refine.GraupelReshare.held_eq, asks, core.mem.replace, Std.uncurry_apply_pair]
  rcases st with ⟨C, hk, q⟩ | st | _
  · obtain ⟨h1, h2, h3, h4, e, he, h5⟩ := h
    have hv : C.Valid U := by cases e; cases h5; rename_i h5; exact h5.2.2.2.2.2.2.2.2.1
    simp only [show p.early = some e from he, Stage.round]
    refine spec_bind ((early_meets hU hr C c true fun _ => ready).party hU.1 answers e _ y (party_role.2 h5)) fun ⟨o, e'⟩ ⟨k1, k2⟩ => ?_
    have some' := fun m => send_some (O := calls) (S := session calls U En run (Stocks c pl.layout none σ.signers)) (p := some q) (y := bytes y.val) (m := m)
    generalize Party.round calls _ (some q) (bytes y.val) = z at k1 k2 some' ⊢
    obtain ⟨z, q'⟩ := z
    rcases Ends.split k1 with ⟨a, e1, e2⟩ | ⟨x, x', e1, e2, k⟩ <;> dsimp only at e1 e2 <;> subst e1 e2 <;>
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, lifted_err]
    · exact (spec_ok _).2 ⟨rfl, zero, rfl, h4⟩
    cases x <;> cases x' <;> simp only [StepIs] at k <;> simp only [into_eq, bind_tc_ok, committee_clone]
    · obtain _ | q' := q'
      · exact absurd rfl (some' _ rfl)
      · exact (spec_ok _).2 ⟨k, h1, h2, h3, h4, _, rfl, party_role.1 k2⟩
    · exact (spec_ok _).2 ⟨rfl, zero, rfl, h4⟩
    · exact (spec_ok _).2 ⟨rfl, zero, rfl, h4⟩
    · exact (spec_ok _).2 ⟨rfl, zero, rfl, h4⟩
    · rw [h3]
      refine spec_bind (begin_spec hU _ _ _ C _ k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2.1 k.2.2.2.2.2.2.2 h1 hv) ?_
      rintro _ ⟨s, m, rfl, g1, st, g2, g3⟩
      rw [h2] at g1 g2
      simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, show _ = some st from g2]
      exact (spec_ok _).2 ⟨g1, zero, rfl, s, rfl, g3⟩
  · obtain ⟨-, h2, s, hs, h3⟩ := h
    simp only [h2, show p.late = some s from hs, Stage.round, core.option.Option.ok_or, asks, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (rounds U hU s st y h3) fun o ho => ?_
    generalize st.step calls U (bytes y.val) = z at ho ⊢
    rcases o with ⟨n, m⟩ | a <;> rcases z with b | ⟨m', n'⟩ <;> simp only [Gives] at ho <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · obtain ⟨g1, g2⟩ := ho
      cases g2
      · exact (spec_ok _).2 ⟨g1, zero, rfl, _, rfl, ‹_›⟩
      · exact (spec_ok _).2 ⟨g1, zero, rfl, rfl⟩
    · exact (spec_ok _).2 ⟨ho, zero, rfl, rfl⟩
  · obtain ⟨-, h2, h3⟩ := h
    simp only [h2, h3, Stage.round, core.option.Option.ok_or, asks, bind_tc_ok, Std.uncurry_apply_pair, lifted_err]
    exact (spec_ok _).2 ⟨rfl, zero, rfl, rfl⟩
theorem party_calls (hU : Lawful U) (hp : layout.placement = ok pl) (hr : Runs pl B run) : PartyCalls U pl B run := fun c =>
  ⟨fun id com C standing y fresh hc seat => party_start hU hp hr c id com C standing y fresh hc seat, fun p st y ready h => party_round hU hr c p st y ready h⟩
end Refine.GraupelKeygen
