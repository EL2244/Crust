import Refine.MoulinMajorityFull.Proof.BatchEarly
import Refine.MoulinMajorityFull.Proof.BatchEarlyParty
open moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem early_party (hG : G.Ok) {x : link.Link} {H : Here G} {bare : Bool} (hx : LinkRelAt .shows bare x H)
    (hE0 : EarlyStart H)
    {tries : Usize} (htries : tries.val = H.l.task.attempts)
    {c : params.Params} (hc : ClassReads c (G.params H.l.task.committee)) {S₀ : Finset (Party G)} {kr : KeyInfo}
    (htb : H.l.task = .batch S₀ kr H.l.task.attempts) (hK : H.l.task.attempts % 4 = 0 ∧ 0 < H.l.task.attempts ∧ H.l.task.attempts ≤ 32)
    (hold : 1 ≤ H.l.task.partyList.length) (hbig : 192 * H.l.task.partyList.length ≤ Usize.max) :
    Meets X.toTables (·.line) endKind (batch.early Moulin_majority_fullBatchPreparing x tries c none none)
      ((earlyP (partyRole X.K) (batchShows H.l.task H.l.party)).run H) x.line
      fun r x' v => LinkRelAt .shows bare x' v.2 ∧ EarlyFrame H v.2 ∧ v.2.past.length = v.2.l.n ∧ match v.1 with
        | .done (out, seen, nn, r3) => nn = 11 ∧ v.2.l.n + 1 = nn ∧ ∃ prog pts outs, r = .Ok (prog, pts, outs) ∧
            Check.Left H.l.task.plan H.l.task H.l.party v.2.own pts ∧ Check.Ready H.l.task.plan H.l.task H.l.party seen v.2.own prog ∧
            ∃ dz, OutputsIs H.l.task H.l.party outs out r3 (v.2.reply 4).word dz (some v.2.own)
        | .last _ => False := by
  obtain rfl : H.bare = bare := hx.2.2.1
  obtain ⟨hn, hpast, hst, htr0, hfit, hA, hsa, hruns, hshow, hrnd, hkeys, hdeal, hw⟩ := hE0
  have hI := partyRunning (X := X) hG .shows (by decide) H.bare H.l.task H.l.party
  have hE := partyEarlyLaws c (⟨hG, hn, hpast, by rw [htb]; simp, hrnd, hkeys, ⟨S₀, kr, htb⟩, hdeal, hw⟩ : Batch.Start H) hc
  have h0 : Party.At H 2 x H := ⟨⟨hx, rfl, rfl, hst, hfit, hA, hsa, hruns, htr0, hshow, hkeys⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega, fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  refine meets_weaken (early_meets Moulin_majority_fullBatchPreparing (·.line) (partyRole X.K)
    (MRel .shows H.bare H.l.task H.l.party) (fun H => H.l.sid) (fun H => H.l.task) true (LinkRoundK .shows) MOut (MShown H.l.task H.l.party)
    hI hE h0 rfl htries hc htb hK hfit.small hold hbig (fun k hk => by cases hk) (by simp)) (fun _ _ h => h) ?_
  rintro r x' ⟨v, H'⟩ ⟨⟨⟨hl, -⟩, hf, hn', hpl', -, -⟩, hv⟩
  refine ⟨hl, hf, hpl', ?_⟩
  rcases v with ⟨out, seen, nn, r3⟩ | m
  · obtain ⟨e11, -, prog, pts, outs, hr, -, hm, dyv, -, ho⟩ := hv
    exact ⟨e11, by omega, prog, pts, outs, hr, (hm rfl).1, (hm rfl).2, _, ho⟩
  · exact hv.elim
end Refine.MoulinMajorityFull.Batch
