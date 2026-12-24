import Selection.Proof.Threshold.Twice
import Faest.Proof.GFIrred
/-! The statements of `Spec/ThresholdSanity.lean` on honest runs and simple forgers. -/
namespace Selection.Protocol.Sanity
open Faest Selection.Thr
open Faest.Prog hiding pure bind

theorem sameDistribution : SameDistribution := fun G hG ht p hp F f pk w msg d test => by
  simp only [probWith_eq, bind_eq, ex_bind]
  have := mean_plain (F := F) (f := f) (pk := pk) (w := w) hG ht hp (rfl : _ = digestOf F pk msg) (g := .pure)
    (U := fun r => ex F (test r.1) fun b => ind (b = true)) (c := fun x => ex F (test x) fun b => ind (b = true))
    (fun _ _ _ _ _ => rfl) d
  rw [bind_pure'] at this
  exact this.ex_eq

theorem digestCollisionWins : DigestCollisionWins := fun G hG ht p hp F f msg₁ msg₂ d hne hd => by
  simp only [probWith_eq, ex_game, ex_correct hG]
  refine Mean.ex_eq ?_
  simp only [play, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind']
  refine Mean.call fun k => mean_plain hG ht hp (by rw [digestOf, hd]; rfl) (fun x s ho hs => ?_) d
  rw [← ex_wins hG (s := s) ?_ ho ?_]
  · exact Mean.pure _
  · exact Bool.eq_false_iff.2 fun h => let ⟨v, hv, e, _⟩ := signed_iff.1 h; hne ((hs v hv).1.symm.trans e)
  · exact singleUse_iff.2 fun u hu v hv _ _ _ => (hs u hu).2.trans (hs v hv).2.symm

theorem unmaskerWins : UnmaskerWins := fun G hG ht sid hw F f msg d h => by
  simp only [probWith_eq, ex_game, ex_correct hG, ex_sign hG]
  refine Mean.ex_eq ?_
  simp only [play, unmasker, bind_eq, pure_eq, simulate_query, bind_assoc']
  refine Mean.call fun k => mean_presign hw _ (fun K => sure_expand _ (h.imp_left fun h => by simpa using h)) rfl ?_
  rintro pre _ rs rx rfl
  obtain ⟨hn, hk⟩ := of_decide_eq_true hw
  have e {m} (x : Vector G.K m) (r) : G.interpolate sid.signers (entry G sid (sid.signers.map fun i => G.shareOf x r i)) = x :=
    (interpolate_congr fun i hi => entry_map _ hi).trans (interpolate_shareOf hG ht hn hk x r)
  have ea (c) : (Vector.ofFn fun j : Fin G.S.k => (G.ticket pre.2.1 c)[j.val]) = pre.2.1 := vext fun j => by
    have := j.isLt
    rw [get_ofFn]; unfold ticket
    rw [Vector.getElem_append_left (by omega), Vector.getElem_append_left (by omega), Vector.getElem_append_left j.isLt]; rfl
  simp only [blob, Fin.getElem_fin, Vector.getElem_replicate, noCoins, plus_zeros, e, ea, locally, simulate_bind, simulate_pure,
    sim_locally (h := G.oracles k.1 k.2) fun _ _ => rfl, bind_assoc', pure_bind']
  rw [← ex_mu F hG msg fun μ => ex F (G.S.fin pre μ) _, ← ex_bind]
  refine Mean.call fun x => ?_
  rw [← ex_wins hG (s := { sessions := [(sid, pre, .replicate _ ⟨zeros, zeros, 0, zeros⟩)] }) rfl rfl rfl]
  exact Mean.pure _

theorem ownerSigns : OwnerSigns := fun G F f pk w msg test => by
  show _ = G.S.probWith F (G.ownerSign pk w msg >>= test) ∧ _
  simp only [probWith_eq, ex_game, bind_eq, ex_bind]
  refine ⟨Mean.ex_eq (Mean.call fun _ _ => rfl), Mean.ex_eq ?_⟩
  simp only [play, oracles, bind_eq, pure_eq, simulate_query, simulate_pure, bind_assoc', pure_bind']
  refine Mean.skip fun k => Mean.skip fun x _ => ?_
  simp [wins, forged, ind, ex_const]

theorem instanceHolds : Instance := by
  rintro ⟨lam, O, PK, Pub, Ch, Sg, r, k, l, d, γ, c, h, gen, pre, pre', link, place, pl, sel, sd, rows, enc, ver⟩ _ mu digest bits hl hm hd G
  subst hl
  refine ⟨fun n t corrupt hn ht => ?_, fun _ _ => ⟨of_decide_eq_true rfl, Nat.le_refl 2, of_decide_eq_true rfl,
    of_decide_eq_true rfl, Nat.le_refl 2, of_decide_eq_true rfl⟩⟩
  have val (i : Fin n) : (BitVec.ofNat 128 (i.val + 1)).toNat = i.val + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have valid : (G n t corrupt).Valid := ⟨isField128.pos, isField128.noZeroDiv,
    fun i j e => Fin.ext (Nat.succ.inj ((val i).symm.trans ((congrArg (·.val.toNat) e).trans (val j)))),
    fun i e => Nat.succ_ne_zero _ ((val i).symm.trans (congrArg (·.val.toNat) e)), hm, hd⟩
  exact ⟨valid, fun P hP => hP _ valid (Nat.le_of_eq ht)⟩

end Selection.Protocol.Sanity
