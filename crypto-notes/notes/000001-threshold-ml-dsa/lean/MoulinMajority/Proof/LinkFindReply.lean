import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.CallFormAll
import MoulinMajority.Proof.CallWalkShow
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
variable {G : Setup} {g : Fix'} {m : CoordRuns G} {t : Task G}

theorem bytes_first {y : Flown G} {word} (b : Batch t) (H : Holding g t [] y word) {i} (hi : i ∈ t.parties) (ps) :
    (⟨(cutOf y.1 y.2.2.1).cs, ps⟩ : Cut G).bytes i = nonceAt [y] i ∧ (nonceAt [y] i).length = 64 := by
  obtain rfl := H.task
  obtain ⟨given, view⟩ := H.view
  have fe : y.1.fields = [.nonces, .octets (y.1.task.rounders.sort (· ≤ ·))] := by rw [(no_tag_first H.n H.tries).1, (batch_octets b).1]
  have z0 : (Field.nonces, 0) ∈ y.1.fields.zipIdx := by simp [fe]
  have s : i ∈ Field.nonces.senders y.1.task := List.mem_append_left _ (mem_olds.2 hi)
  rw [cutOf, view, cut_formed b H.fitted H.fits rfl rfl, Option.getD_some]
  obtain ⟨x, hx⟩ := listed_some (m := y.2.1) (word := word) (ps := ps) (List.fst_mem_of_mem_zipIdx z0) trivial s
  obtain ⟨n, a, -, -, rfl⟩ := listed_spec hx
  obtain rfl : n = 0 := by simpa [fe] using a
  have na : nonceAt [y] i = (atN y.2.1 i 0).headD [] := by
    show (y.2.1 i)[0]?.elim [] (·.2.headD []) = ((y.2.1 i)[0]?.elim [] (·.2)).headD []
    cases (y.2.1 i)[0]? <;> rfl
  refine ⟨by rw [Cut.bytes, hx, na]; rfl, ?_⟩
  have := at_fits b H.fitted z0 s
  rw [sentForm, if_neg (not_not.2 s)] at this
  rw [na]
  generalize atN y.2.1 i 0 = q at this; cases this with | cons h _ => exact h.bytes
end MoulinMajority.ByteBlame.Road.Empty
