import Meta.Num
import Sylvanite.Witness.Password
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Protocol.Bytes.Strings
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
import Sylvanite.Proof.Math.Nizk.Key
/-! Sylvanite on strings: evaluation is deterministic, an ideal output is hard to guess, and the witnesses of the password game. -/
open ENNReal
namespace Sylvanite.Witness
open Sylvanite.Comp hiding pure
open Final Final.Model Suite Seeding Bridge Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

noncomputable abbrev syl := scheme W (attempts W) Good β

theorem det_read {Bq A Q R} [Nonempty A] (β : Bridge Bq A Q R) (q : Q) : (β.read q).Det := by
  refine Det.map ?_ _
  generalize (Finset.univ : Finset (β.I q)).toList = l
  induction l with
  | nil => exact .pure _
  | cons i l ih => exact .query _ _ fun _ => ih.map _

theorem det_lower {α} {c : (C.seeding N).M α} (h : c.Det) : ((liftR c).subst β.lower).Det := by
  rw [liftR_lower]; exact h.subst (det_read β)

theorem det_lift {S : Suite} (Z : Seeding S) {α} {c : S.M α} (h : c.Det) : (Z.lift c).Det :=
  h.subst fun q => by
    rcases q with (_ | _ | _ | _ | _ | _) | _
    all_goals first | exact .ask _ | exact .query _ _ fun _ => .query _ _ fun _ => .ask _

theorem det_prf {S : Suite} (kid k t x) : (S.prf kid k t x).Det := by
  refine Det.bind (.ask _) fun r => ?_
  split
  · refine Det.bind (.ask _) fun r => ?_
    dsimp only
    split_ifs
    exacts [.pure _, .query _ _ fun _ => .pure _]
  · exact .pure _

theorem det_evaluate (sk t x) : ((syl W Good β).evaluate sk t x).Det := by
  simp only [syl, scheme, Scheme.lower, Final.typed, attempts, subst_map]
  refine (det_lower β (Det.map ?_ _)).map _
  unfold wPrf
  split
  exacts [det_lift _ (det_prf ..), .pure _]

theorem det_validate (hv : ∀ st A π, (N.pk.verify st A π).Det) (pk ref) :
    ((syl W Good β).validate pk ref).Det := by
  simp only [syl, scheme, Scheme.lower, Final.typed, attempts, subst_map]
  refine (det_lower β (Det.map ?_ _)).map _
  unfold wValidate
  split
  swap; · exact .pure _
  refine det_lift _ (Det.bind (.ask _) fun r => ?_)
  split
  swap; · exact .pure _
  refine Det.bind (Det.subst (hv ..) fun _ => ?_) fun b => ?_
  · exact .ask _
  split_ifs
  exacts [.query _ _ fun _ => .pure _, .pure _]

theorem out_le (y : Bytes) : (syl W Good β).out y ≤ 1 / 2 ^ num(digestBits) := by
  change ((PMF.uniformOfFintype Digest).map encD) y ≤ _
  rw [PMF.map_apply, one_div, ← Nizk.KeyCfg.card_digest]
  by_cases h : ∃ d, y = encD d
  · obtain ⟨d, rfl⟩ := h
    rw [tsum_eq_single d, if_pos rfl, PMF.uniformOfFintype_apply]
    exact fun d' e => if_neg fun c => e (encD_injective c).symm
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun d => ?_) zero_le
    exact if_neg (not_exists.1 h d)

/-- The honest client meets the guessing bound. -/
theorem syl_guesser {D t l p} (hD : Guessable D (l.length * P.nMain + 1) p) :
    Pr D (· ∈ l.flatten) * onKey (syl W Good β) (fun sk pk => (fun o => by
        classical exact decide (o.1.map Prod.fst = l.flatten ∧ o.1.map (some ·.2) = o.2 ∧ o.2.Nodup))
        <$> do
          let ps ← sessions (syl W Good β) sk pk t l
          (ps, ·) <$> values (syl W Good β) sk t l.flatten)
      ≤ (syl W Good β).pwAdv (M := rom _ _) (l.length * P.nMain) p (guesser (syl W Good β) D t l) := by
  convert guesser_wins (syl W Good β) hD fun H _ _ => (det_evaluate W Good β ..).eval_pure H
  rfl

/-- With a constant in place of `rnd`, one watched session reveals the password. -/
theorem syl_stuckRnd (hv : ∀ st A π, (N.pk.verify st A π).Det) {D t l p} (hD : Guessable D 1 p) :
    Pr D (· ∈ l) * onKey (syl W Good β) (fun sk pk => (fun ps => by
        classical exact decide (ps.map Prod.snd).Nodup) <$>
        requests (stuckRnd (syl W Good β)) pk ((syl W Good β).ref sk) t l)
      ≤ (stuckRnd (syl W Good β)).pwAdv (M := rom _ _) 0 p
        (watcher (stuckRnd (syl W Good β)) D t l) := by
  convert stuckRnd_broken (syl W Good β) hD fun H _ _ => (det_validate W Good β hv ..).eval_pure H

end Sylvanite.Witness
