import Refine.SeedEngine.Witness.Run
import Refine.SeedEngine.Witness.Sealed
import Refine.SeedEngine.Proof.Safe
/-! # A target sends a round under a seal -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit

/-- Holder 0 of three guards enters eight bits under a seal, and all square them. -/
def owned : Plan := { flat with
  terms := guarded.terms
  parties := ⟨s 7, s 0, s 7, s 6, false⟩
  nodes := v [⟨.Bit, u 8, u 0, s 1, false, u 0, false, .Drawn (u 0) (u 0)⟩, ⟨.Bit, u 8, u 1, s 1, true, u 0, false, .Shown⟩,
    ⟨.Bit, u 8, u 0, s 0, false, u 0, false, .Drawn (u 1) (u 0)⟩, ⟨.Bit, u 8, u 2, s 0, true, u 0, false, .Shown⟩,
    ⟨.K, u 3, u 0, s 0, false, u 0, false, .Drawn (u 2) (u 0)⟩]
  steps := v [⟨u 1, .Input (u 0), .Bit, u 8, s 1, none, some (u 0), some (u 1), some (u 0), none, none, false, u 0, none, none, v [], v [], s 0, u 0⟩,
    ⟨u 2, .Kept, .Bit, u 8, s 7, some ⟨v [(u 1, u 1)], none, none⟩, some (u 2), some (u 3), some (u 1), none, none, false, u 0, none, none, v [], v [],
      s 0, u 0⟩]
  publics := v [⟨.Bit, u 8, u 1, false⟩, ⟨.Bit, u 8, u 2, false⟩]
  lines := v [⟨.Bit, u 8, ⟨v [(u 1, u 1)], none, none⟩, some (u 3), none, some (u 0), w 1, none, v [], u 0⟩]
  regions := v [⟨.Mask, .Known (u 0) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 1, u 0⟩,
    ⟨.Mask, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 1, u 1⟩, ⟨.Blind, .All, .Word, u 0, s 0, (u 0, u 0), none, false, u 12, u 0⟩]
  own_wires := u 4
  folds := v [⟨.K, us [0], v [], u 2, v [], v [], false, none, u 1, u 4, v [], v [], false⟩]
  seals := some ⟨s 7, false, us [0], false⟩ }
theorem owned_ok : RunOk owned ∧ FlowOk owned := by decide +kernel
theorem o1 : rounds owned = 2 ∧ places owned 1 = [0] ∧ givens owned = [] ∧ preparers owned = 7 ∧ guards owned = 7 ∧ owned.weighed.val = 2 ∧
    owned.terms.slots.val = 1 ∧ (List.range (rounds owned + 1)).map (waitsAt owned) = [[], [], []] ∧ listed 7 = [0, 1, 2] ∧ besides 1 0 = [] := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, by decide, by decide⟩
  · simp [givens, owned, node, v, List.range_succ]
  · simp [waitsAt, rounds, owned, flat, node, v, us, List.range_succ, Local]
theorem o2 : step owned 0 = ⟨u 1, .Input (u 0), .Bit, u 8, s 1, none, some (u 0), some (u 1), some (u 0), none, none, false, u 0, none, none,
    v [], v [], s 0, u 0⟩ := rfl
theorem o3 : sealers owned 1 = 1 ∧ listers owned 1 = 1 := by
  have a : Sealed owned 0 := ⟨_, rfl, .inl (by decide +kernel)⟩
  have b : SendsLists (step owned 0) := .inl ⟨_, rfl⟩
  simp only [listers, sealers, o1, List.filter_cons, a, b, decide_true, if_true, List.filter_nil]
  decide +kernel
theorem nob (ring) : bundle owned 1 ring = 0 := owned_ok.1.plain.bundle_one (by decide) (by decide +kernel) rfl ring
theorem owned_sends (aes k) (x : Party) (hp : x.plan = owned) (on : x.On k) (st : x.stage = .Ready) (d : x.done = 0) (wa : x.waiting = [[], [], []])
    (me : x.me = 0) (li : x.link = none) (cl : x.claims = []) (sr : x.mem.stars = []) {l l'} (a : x.mem.values 0 = .k l) (b : x.mem.values 1 = .k l')
    (n : l.length = 8 ∧ l'.length = 8) :
    ∃ y, x.send aes k = .ok (.ok (underSeal 7 1 0 x.g (tagsIn k 1 x.g 7) y.lists), y) ∧ y.On k ∧ y.stage = .Sent ∧ y.plan = owned ∧ y.done = 0 ∧
      y.me = 0 ∧ y.lists.length = 1 ∧ y.link = none ∧ y.claims = [] ∧ y.sum = tagSum (tagsIn k 1 x.g 7) := by
  obtain ⟨P, me', su, rid, g, sg, dn, mem, lk, cs, cn, kp, ls, wt, pr, sm⟩ := x
  dsimp only at *
  subst hp st d me wa li cl
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = owned.terms ∧ printOf k = pr := on
  have cq : CoversDraw k 1 g 0 := fun b _ => ⟨[], 0, by norm_num, by simp [coverDraw, manyBelowQ]⟩
  have cs : CoversDrawS k 1 g 0 := fun b _ => ⟨[], 0, by norm_num, by simp [coverDrawS, manyBelowP]⟩
  have tb : Nat.testBit 1 1 = false ∧ Nat.testBit 1 2 = false ∧ Nat.testBit 7 0 = true := by decide
  simp [Party.send, Party.message, Party.On, on', o1, Party.prepare, Party.form, Party.linkStep, Party.Complete, Party.Prepares, Party.sealedRound,
    Party.round, Party.mine, Sends, o2, o3, u, s, v, Batch.need, sr, Party.Owed, a, b, Party.padded, draws, nob, cq, cs, Party.ends, Party.seal, tagsOut,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, List.foldlM, keptStar, packedStars, ringBundles, bundles, ringBundleBytes,
    planeBytes, tb, Vec.There, pack, ownLists, sentBy, bundled, bundledFirst, ringBundled, ringBytes, piece, size, Party.written, Party.part, encode,
    Vec.sub, Vec.neg, Vec.add, Vec.ks, n, show le 0 0 = [] from rfl, List.take_of_length_le,
    show ∀ l : List ℕ, l.flatMap (fun _ => ([] : Common.Bytes)) = [] by simp]
theorem owned_takes (aes k) (y : Party) (hp : y.plan = owned) (on : y.On k) (st : y.stage = .Sent) (d : y.done = 0) (me : y.me = 0) (l : y.lists.length = 1)
    (li : y.link = none) (cl : y.claims = []) (b : Common.Bytes) (hb : b.length = 32) :
    ∃ z, y.take aes k b = .ok (if b = y.sum then .ok () else .error .Test, z) := by
  obtain ⟨P, me', su, rid, g, sg, dn, mem, lk, cs, cn, kp, ls, wt, pr, sm⟩ := y
  dsimp only at *
  subst hp st d me li cl
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = owned.terms ∧ printOf k = pr := on
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 l
  have : ¬ 256 ≤ number [c] := by simp [number]
  by_cases e : b = sm
  · subst e
    simp [Party.take, Party.On, on', Party.takenTagged, Party.untagged, o1, o2, o3, repliedTo, replied, sumBytes, hb, u, s, v, Party.taken,
      Party.openedAt, Party.opened, Party.entry, IsLoose, portions, rebuild, decode, unpackBits, size, ringBytes, this, Party.weigh, Party.fold,
      Batch.need, draws, Party.ends, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
  · simp [Party.take, Party.On, on', Party.takenTagged, Party.untagged, o1, o2, o3, repliedTo, replied, sumBytes, hb, e, u, Party.ends,
      Pure.pure, Except.pure, Functor.map, Except.map]

/-- On sealed keys a target joins a batch with three guards and sends its list under the seal of the two other guards. It then takes
32 bytes as the reply if they are the sum of their tags, and refuses all others. No other party is played. -/
theorem sealed_round (W : Words64) (aes : Cipher) : ∃ (X : seed_engine.Ext) (k : keys.Keys) (x y : Party) (r r' : run.Run) (o : alloc.vec.Vec U8),
    Aes X aes ∧ Either k ∧ k.«seal».isSome ∧ Reached aes x ∧ Runs r x ∧ guards x.plan = 7 ∧ (listers x.plan (x.done + 1)).testBit x.me ∧
    run.Run.send r k = .ok (.Ok o, r') ∧ Runs r' y ∧ y.lists ≠ [] ∧
    let tags := tagsIn k (x.done + 1) x.g 7
    tags.length = 64 ∧ bytes o.val = underSeal 7 (x.done + 1) x.me x.g tags y.lists ∧ ∀ b : Slice U8, b.val.length = 32 →
      ∃ r'', run.Run.take r' k b = .ok (if bytes b.val = tagSum tags then .Ok () else .Err .Test, r'') := by
  obtain ⟨k, hk⟩ := sealed_keys 0
  obtain ⟨F, e1, me, -, -, hs⟩ := hk (by decide)
  obtain ⟨X, A, L⟩ := aligned aes
  obtain ⟨x, R, on, ep, st, d, wa, cl, m⟩ := ready_on aes owned_ok.1 owned_ok.2 F e1 (by rw [me]; decide +kernel)
    ⟨by simp [hs], rfl, by decide +kernel, nofun⟩
  obtain ⟨li, m, sr, em⟩ := m rfl
  have x0 : x.me = 0 := on.1 ▸ me
  let l : List K := (List.range 8).map fun i => ∑ c ∈ Finset.range 1, bitK (bit [0#u64] (64 * (c * ((8 + 63) / 64)) + i)) * zeta (deg x.plan) ^ c
  have R1 : Reached aes (x.enter 1 (.k l)) := .gift _ _ R (.enter 1 .Bit 8 (.Words (v [0#u64])) _
    ⟨by rw [ep]; decide +kernel, by rw [ep, x0]; unfold Knows; decide +kernel, by
      rw [ep]; exact ⟨le_rfl, .inl st, d.le⟩⟩ ⟨rfl, by simp [v], by simp only [v, alloc.vec.Vec.from_val]; decide +kernel, by simp [l, v]⟩ nofun)
  obtain ⟨l0, a, n⟩ : ∃ l0, x.mem.values 0 = .k l0 ∧ l0.length = 8 := by
    have n0 : node owned 0 = ⟨.Bit, u 8, u 0, s 1, false, u 0, false, .Drawn (u 0) (u 0)⟩ := rfl
    have g0 : region owned 0 = ⟨.Mask, .Known (u 0) (s 0), .Word, u 0, s 0, (u 0, u 0), none, false, u 1, u 0⟩ := rfl
    simp [em, drawn, drawnOn, n0, g0, u, Owns, me, total]
  obtain ⟨y, e, on', s', p', d', m', n', li', cl', sm⟩ := owned_sends aes k (x.enter 1 (.k l)) ep on st d (wa.trans o1.2.2.2.2.2.2.2.1) x0 li cl
    (by simp [Party.enter, em, drawn, drawnOn, sr]) (l := l0) (l' := l) (by simp [Party.enter, a]) (by simp [Party.enter]) ⟨n, by simp [l]⟩
  obtain ⟨h, ⟨r, hr⟩, -⟩ := safe_holds W X aes A L _ R1
  obtain ⟨⟨o, r'⟩, eo, mo, hr'⟩ := spec_imp_exists (sendsMessages_holds W X aes A L r _ k _ _ h hr F e)
  cases o with
  | Err _ => exact mo.elim
  | Ok o =>
  have d1 : (x.enter 1 (.k l)).done + 1 = 1 := congrArg (· + 1) d
  refine ⟨X, k, _, y, r, r', o, A, F, by simp [hs], R1, hr, ep ▸ rfl, ?_, eo, hr', List.ne_nil_of_length_pos (by omega), ?_⟩
  · rw [d1, show (x.enter 1 (.k l)).plan = owned from ep, show (x.enter 1 (.k l)).me = 0 from x0, o3.2]; rfl
  rw [d1, show (x.enter 1 (.k l)).me = 0 from x0]
  refine ⟨by rw [tagsIn_length, me]; decide, mo, fun b hb => ?_⟩
  obtain ⟨z, ez⟩ := owned_takes aes k y p' on' s' d' m' n' li' cl' (bytes b.val) (by simpa using hb)
  obtain ⟨⟨t, r''⟩, et, mt, -⟩ := spec_imp_exists (takesReplies_holds W X aes A L r' y k b _ _ (p' ▸ owned_ok.1) hr' F ez)
  refine ⟨r'', et.trans ?_⟩
  rw [← sm]
  split <;> rename_i c <;> simp only [c, if_true, if_false] at mt <;> cases t <;> simp_all [Matches]

end Refine.SeedEngine.Batch.Witness
