import MoulinHelped.Adaptive.Proof.LinkMakeAlg
import MoulinHelped.Adaptive.Proof.LinkOldFirstBase
/-! # The relation at the first commit of a key generation -/
open Moulin.Proof MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Common MoulinHelped.Adaptive.Up MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {l : List Box.KeyState} {ρ : ℕ}
  {aim aim' : OutputShares} {π π' : Table G} {u u' : Vals}

theorem keyMove_zero (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (x : Vals) {c : ℕ → OutputShares}
    (fit : ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∀ y, y ≠ .pad → y ≠ .wideMask → pointAt w a κ s aim j y = curve a.transcript.task.f (c · y) (G.point j))
    (same : ∀ o : OutputShares, o .macKeys = aim .macKeys → o .tagTest = aim .tagTest → tagRelations (o - (aim - aim')) = tagRelations o) :
    ∑ j ∈ a.transcript.task.parties \ G.corrupt, keyMove w a κ s x aim aim' j = 0 := by
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have hh := Task.holders_plain (Task.plain_of_make ht)
  have c0 (y : Output) (h1 : y ≠ .pad) (h2 : y ≠ .wideMask) : c 0 y = aim y :=
    (total_on hG ok.1 (hh ▸ holders_honest hG ok hn) fun j hj => fit j hj y h1 h2).symm.trans
      (hh ▸ total_aimed (w := w) (κ := κ) (s := s) hG ok hn h1 fun _ _ => rfl)
  have e := quad_gap hG ok hn tagClaims_deg c (aim - aim') (x := fun j => tagRelations (pointAt w a κ s aim j))
    (x' := fun j => tagRelations (pointAt w a κ s aim' j)) fun j hj => ⟨tagClaims_congr fun y h1 h2 => (fit j hj y h1 h2).trans (curve_at ..).symm,
      tagClaims_congr fun y h1 h2 => by
        rw [Pi.sub_apply, curve_at, ← fit j hj y h1 h2]
        simp only [pointAt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub]; abel⟩
  rw [same _ (c0 _ nofun nofun) (c0 _ nofun nofun), sub_self] at e
  refine (map_sum (catA (1301, 1301)) (fun j => (_, _)) _).symm.trans ?_
  rw [show ∀ (f g : Party G → Vals) (S : Finset (Party G)), ∑ j ∈ S, (f j, g j) = (∑ j ∈ S, f j, ∑ j ∈ S, g j) from
    fun _ _ _ => Prod.ext Prod.fst_sum Prod.snd_sum, split_sum hG ok (dealers_subset _) (by
      obtain ⟨h1, h2⟩ := dealers_card hG ok; rw [h1, h2, if_pos hn]; omega), sum_neg_distrib, e, neg_zero]
  exact map_zero _
theorem held_secret {W : Weights} {r : Row} {k : Pair} {σ : OutputShares} {tk} (sec : keySecret W r k σ) (hg : σ .macKeys = tagMove (keyAndGram r k) tk) :
    keyWithMasks σ = tagsOn (keyAndGram r k) tk := by
  refine held_gap ?_ hg
  have := sec.store 1
  rwa [one_smul, one_smul] at this
variable [Side]
theorem hides_make {C : Crowd G} {γ : Party G → OutputShares} (ht : C.t = .keygen ρ) (h : HidesMake g C γ l) : Hides g w s C γ 0 l := by
  unfold Hides; rwa [ht]
theorem drew_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (hb : (w.due a κ s).base.sid.isSome)
    (hl : l.length = w.of w.committed.length) {k : Pair} (hk : k ∈ keyLaw.support) (wm wb qm ω) {m m' : Vals × Vals × Vals}
    (W) (hW : W = g (.tie (a.transcript.reply 1).sid ω)) (hm : m.1 - m'.1 = cut (21, 1301) (mbOf (moveOf W k.1))) (hu : u - u' = moveOf W k.1)
    (tk : Side.tk l.length = element m.2.1 1) (hg : m.2.1 - m'.2.1 = tagMove (keyAndGram (G.params ρ).row k) (element m.2.1 1))
    (hx : m.2.2 - m'.2.2 = testMove (element m.2.2 0) (combineBy (element m.2.2 6) (shareBlock (keyAndGram (G.params ρ).row k))))
    (pads : ∀ j ∈ a.transcript.task.parties \ G.corrupt, latePad a.transcript.task π j = latePad a.transcript.task π' j + cut (2 ^ 21, 2 ^ 21) (keyMove w a κ s (moveOf W k.1)
      (midKey (G.params ρ).row k qm ω m) (simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m') j)) :
    Drew g w s a κ l (l ++ [madeKey g (G.params ρ) (a.transcript.reply 1).sid k wm ω wb qm])
      (keyAdds w a κ (midKey (G.params ρ).row k qm ω m) π u)
      (keyAdds w a κ (simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m') π' u') := by
  generalize ha : midKey (G.params ρ).row k qm ω m = aim at pads
  generalize ha' : simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m' = aim' at pads
  have sec : keySecret W (G.params ρ).row k (aim - aim') := ha ▸ ha' ▸ secret_of W _ k qm ω hm _
  have rg : InRange k := by obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk; exact Up.Alg.inRange_keyOf e
  refine drew_of_plain (Task.plain_of_make ht) ⟨⟨_, _, _, rfl⟩, by unfold Widens; rw [ht]; exact ⟨_, rfl, rfl⟩,
    fun j => keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j, hides_make ht ?_, fun j _ => ?_⟩
  swap
  · refine (fill_sub _ j _ _ _ (keyAdds w a κ aim π u j) _).trans (congrArg _ ?_)
    show fill a.transcript.task j _ _ = _
    rw [ht]; rfl
  have tot {x : Output} := tot_make (w := w) (κ := κ) (s := s) (aim := aim) (π := π) (u := u) hG ok ht w.committed.length
    (w.of w.committed.length) (x := x)
  generalize hC : (w.due a κ s).plain w.committed.length (w.of w.committed.length) (keyAdds w a κ aim π u) = C at tot
  have cE (j) : C.E j = (w.due a κ s).raw j + keyAdds w a κ aim π u j := by
    rw [← hC]; show fill a.transcript.task j _ _ = _; rw [ht]; rfl
  have ct : C.t = a.transcript.task := hC ▸ rfl
  have co : C.of = l.length := hC ▸ hl.symm
  have cb : C.base = a.transcript.upto (a.transcript.past.length - 1) := hC ▸ rfl
  have home : a.transcript.task.committee = ρ := by rw [ht]; rfl
  have tt : C.totT .tagTest = m.2.2 := by
    have : C.totT = C.tot := by unfold Crowd.totT Crowd.tot; rw [ct, ht]; rfl
    rw [this, tot (x := .tagTest) nofun nofun, ← ha]; rfl
  have cr : C.r = element m.2.2 6 := by rw [Crowd.r, entryCoin, wide_narrow, tt, Crowd.coinAt, ct, ht]
  have cω : C.ω = ω := funext fun i => by rw [Crowd.ω, tot (x := .seedCoin) nofun nofun, ← ha]; exact nth_fin ω i
  have cA : C.A g = g (.a (rhoOf ω)) := by rw [Crowd.A, cω]
  have cW : C.W g = W := by
    have : (a.transcript.upto (a.transcript.past.length - 1)).past ≠ [] := fun e => by
      change (Transcript.sid (a.transcript.upto _)).isSome at hb
      rw [Transcript.sid, e] at hb; cases hb
    have := List.length_pos_iff.2 this
    rw [Transcript.upto_size] at this
    rw [Crowd.W, cω, Crowd.rid, cb, Transcript.reply_upto _ (by omega), hW]
  have bk : boxKey (l ++ [madeKey g (G.params ρ) (a.transcript.reply 1).sid k wm ω wb qm]) C.of = keyAndGram (G.params ρ).row k := by
    rw [co, boxKey, List.getElem?_concat_length]; rfl
  have at' (j) {x : Output} := gap_at (w := w) (κ := κ) (aim := aim) (aim' := aim') (π := π) (π' := π') (u := u) (u' := u') j ht (x := x)
  have tz (c : Fin (6 * 256)) : (C.Tz g c).1 = opened (g (.a (rhoOf ω))) k qm c := by
    rw [Crowd.Tz, cA, tz_congr _ (tot nofun nofun) (tot nofun nofun), ← ha]
    exact (if_pos c.2).trans (tz_mid _ _ k qm ω c)
  refine ⟨fun j hj => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, by rw [co]; simp, ?_, fun key md => ?_, ⟨?_, ?_⟩,
    m.2.2 - m'.2.2, fun j => ?_, fun e he => ?_, ?_, ?_⟩
  · rw [ct] at hj ⊢
    have e' : C.E j - (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) = (w.due a κ s).raw j + keyAdds w a κ aim' π' u' j := by
      rw [cE]; abel
    refine (sub_eq_zero.1 ((keySum_gap ..).trans ?_)).symm
    dsimp only
    rw [e', tagClaims_congr fun x h1 h2 => point_make j ht h1 h2, cE, tagClaims_congr fun x h1 h2 => point_make j ht h1 h2,
      moved_congr (at' j nofun nofun) (at' j nofun nofun), lin_moved.map_smul, sec.moved, gap_wide j ht (by rw [← ha, ← ha']; rfl),
      gap_pad j ht (by rw [← ha, ← ha']; rfl), hu, pads j hj, add_sub_cancel_left, cut_plus, cut_big (by decide) (by decide), ← cut_plus,
      keyMove, ← cat_add, add_neg_cancel, ← Fast.First.cat_cut, ← cutL_apply (1301, 1301)]
    simp only [map_add, map_smul, map_sub, cutL_apply, cut_cut, min_self]
    rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero, cat_zero]
    exact map_zero (cutL _)
  · rw [at' j (x := .seedCoin) nofun nofun, Pi.smul_apply, sec.1, smul_zero]
  · rw [tz_congr _ (at' j nofun nofun) (at' j nofun nofun), (lin_tzPoints _).map_smul, ← cutL_apply, map_smul, cutL_apply, cA,
      ← ha, ← ha', tz_secret, smul_zero]
  · rw [keyMore, at' j (x := .testBits) nofun nofun, moved_congr (at' j nofun nofun) (at' j nofun nofun), ← keyMore, (lin_keyMore _).map_smul, cW,
      sec.more, smul_zero]
  · rw [held_congr' (at' j nofun nofun) (at' j nofun nofun) (at' j nofun nofun), lin_keyHeld.map_smul,
      held_secret sec (by rw [← ha, ← ha']; exact hg), ← cutL_apply, map_smul, cutL_apply, cut_tagsOn_all (cut_cut ..), fullKey, bk, co, tk, ct]
  · rw [tot (x := .key) nofun nofun, bk, ← ha]; exact cut_cut ..
  · obtain ⟨b1, b2, b3⟩ := md.lives
    have bt : C.tot .testBits = ofP (nth ![(bits (G.params ρ).row k).1.toNat, (bits (G.params ρ).row k).2.toNat]) := by
      rw [tot (x := .testBits) nofun nofun, ← ha]; rfl
    rw [keyMore, bt] at b1 b2
    have lt (c : Fin (6 * 256)) : (opened (g (.a (rhoOf ω))) k qm c).val < 2 ^ 20 * q := tz c ▸ b3 c c.2
    have lv : Lives (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) := ⟨Prod.ext (toNat_one b1) (toNat_one b2), lt⟩
    have rho : key.rho = rhoOf ω := cω ▸ md.rho
    have T : key.t = reduced (opened (g (.a (rhoOf ω))) k qm) := md.T.trans (congrArg _ (funext tz))
    refine ⟨madeKey g (G.params ρ) (a.transcript.reply 1).sid k wm ω wb qm, by rw [← md.of, co]; exact List.getElem?_concat_length .., by rw [md.cls, ct, home]; rfl, ?_, rg, ?_⟩
    · rw [KeyInfo.pk, rho, T]; exact if_pos lv
    · rw [rho, T]; exact (Up.reduces _ _ qm rg lt).symm
  · rw [tot (x := .key) nofun nofun, bk, ← ha]; exact raised_key _ rg
  · rw [tot (x := .macKeys) nofun nofun, co, tk, ← ha]; rfl
  · rw [at' j (x := .tagTest) nofun nofun, ct, ← ha, ← ha']; rfl
  · rw [hx, element_testMove, if_neg (by revert e; decide), if_neg (by revert e; decide)]
  · rw [hx, element_testMove, if_pos rfl, cr, bk]
  · rw [hx, element_testMove, element_testMove, if_neg (by decide), if_pos rfl, if_pos rfl, Crowd.test, tt]
end MoulinHelped.Adaptive.Link
