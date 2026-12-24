import LargeTables.Witness.Honest.Join
import LargeTables.Witness.Honest.Key
import LargeTables.Witness.Honest.Runs
import LargeTables.Witness.Honest.Sign
import LargeTables.Witness.Honest.Real
import LargeTables.Witness.Honest.Anywhere
import LargeTables.Witness.Deployed

/-! # Honest runs -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Finset Classical LargeTables.Setting LargeTables.Run Frame

/-- **Beside the functionality, key generation can end with one good key at all holders.** -/
theorem keyStores : KeyStores := keyStores_of partRuns partKey
/-- **So it can on the messages of the real engine.** -/
theorem keyStoresOnEngine : KeyStoresOnEngine := keyStoresOnEngine_of partReal partKey
/-- **A whole run on the messages of the real engine can end in a signature that the stock verifier accepts,** with a dealer or with key generation. -/
theorem signsOnEngine : SignsOnEngine := signsOnEngine_of partReal partKey partSign
/-- **At each row of the specification, on pair keys** and in both forms, key generation can store a good key, and a whole run can sign for each set of T signers and each message,
with the noise from the chains of Joined. -/
theorem signs_at_size (z : Size) (hz : z ∈ rows) (chain : Bool) :
    ∃ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (fix : _) (h : 1 < F.most), p.chain = chain ∧ AtSize z F X d ∧
    ∀ C' : Finset p.Party, #C' = z.f →
      0 < (real ∅ C' X.profile).Pr (closed ((fun r => Stored r.2 C') <$> runs ∅ C' 1 F.mailPorts false (drawn d)
        (do (mailClerk X C' fix).init.via (fun z => turned _ _ (.engine z)); keyOn (mailClerk X C' fix)))) ∧
      ∀ (S : Finset p.Party) dealer msg, #S = z.T → 0 < (real ∅ C' X.profile).Pr
        (closed (signing C' 1 F.mailPorts dealer (drawn d) (signOn (mailClerk X C' fix) dealer z.r S msg ⟨0, by omega⟩) msg)) := by
  obtain ⟨p, F, X, d, c, h⟩ := deployable z hz chain
  have ex (o : F.Order) : ∃ fix : F.Dg → (p.Party → F.Listed) →+ p.Party → F.setting.Drafts, ∀ P, X.program o = some P → P.Corrects fun g => fix g := by
    rcases e : X.program o with _ | P
    · exact ⟨0, nofun⟩
    · obtain ⟨fix, m⟩ := (h.pairs.2.choose_spec.2 o P e).2.2.2
      exact ⟨fix, fun _ x => Option.some.inj x ▸ m⟩
  choose fix m using ex
  have most : 1 < F.most := lt_of_lt_of_eq (by norm_num) h.slots.2.2.2.symm
  refine ⟨p, F, X, d, fix, most, c, h, fun C' hC => ?_⟩
  have J := h.setup ∅ C' (empty_subset _) (hC.trans h.holders.2.1.symm)
  exact ⟨keyStoresOnEngine p F X C' 1 _ fix J h.sized m, fun S dealer msg hS =>
    signsOnEngine p F X C' S 1 z.r dealer msg fix most _ J h.sized m (chains_give J.profile h.noise.1 h.noise.2) (hS.trans h.holders.2.2.symm) le_rfl h.pick.1 h.pick.2⟩

end LargeTables.Witness.Honest
