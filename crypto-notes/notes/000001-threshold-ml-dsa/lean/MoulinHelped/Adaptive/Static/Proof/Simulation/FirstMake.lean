-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstMake`.
import Moulin.Proof.Signer.Whole.AlgRead
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstMakeAlg
open Moulin.Proof MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {l : List Box.KeyState} {ρ : ℕ}

theorem added_make (ht : a.transcript.task = .keygen ρ) (aim : OutputShares) (π : Table G) (j : Party G) (x : Output) : w.added a κ aim π j x =
    vanishing a.transcript.task.committee j • (aim x - w.secrets a κ x) + (Pi.single .pad (latePad a.transcript.task π j) : OutputShares) x := by
  rw [added_old (by rw [ht]; exact notMem_empty _)]
  generalize w.secrets a κ = tot
  generalize a.transcript.task = t at ht
  subst ht
  rfl
def keyAdds (w : World G) (a : PrepRun G) (κ : PrepResult G) (aim : OutputShares) (π : Table G) (u : Vals) : Party G → OutputShares :=
  w.added a κ aim π + fun j => Pi.single .wideMask (if a.transcript.task.IsLeader j then u else 0)
variable {aim aim' : OutputShares} {π π' : Table G} {u u' : Vals} (j : Party G)
theorem adds_at (ht : a.transcript.task = .keygen ρ) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
    keyAdds w a κ aim π u j x = vanishing a.transcript.task.committee j • (aim x - w.secrets a κ x) := by
  rw [keyAdds, Pi.add_apply, Pi.add_apply, added_make ht, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero, add_zero]
theorem smul_gap (c : Twin) (x y t : Vals) : c • (x - t) - c • (y - t) = c • (x - y) := by
  rw [← smul_sub, sub_sub_sub_cancel_right]
theorem gap_at (ht : a.transcript.task = .keygen ρ) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
    (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) x = (vanishing a.transcript.task.committee j • (aim - aim')) x := by
  rw [Pi.sub_apply, adds_at j ht h1 h2, adds_at j ht h1 h2, smul_gap]; rfl
theorem gap_wide (ht : a.transcript.task = .keygen ρ) (h : aim .wideMask = aim' .wideMask) :
    (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) .wideMask = if a.transcript.task.IsLeader j then u - u' else 0 := by
  simp only [keyAdds, Pi.sub_apply, Pi.add_apply, added_make ht, h, Pi.single_eq_same,
    Pi.single_eq_of_ne (show Output.wideMask ≠ .pad from nofun), add_zero, add_sub_add_left_eq_sub]
  split_ifs
  exacts [rfl, sub_zero _]
theorem gap_pad (ht : a.transcript.task = .keygen ρ) (h : aim .pad = aim' .pad) :
    (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) .pad = latePad a.transcript.task π j - latePad a.transcript.task π' j := by
  simp only [keyAdds, Pi.sub_apply, Pi.add_apply, added_make ht, h, Pi.single_eq_same,
    Pi.single_eq_of_ne (show Output.pad ≠ .wideMask from nofun), add_zero, add_sub_add_left_eq_sub]
theorem tot_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (no of : ℕ) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
    ((w.due a κ s).plain no of (keyAdds w a κ aim π u)).tot x = aim x :=
  (congrArg (secretOf · _ _ x) (Task.holders_plain (Task.plain_of_make ht)).symm).trans <|
    total_aimed (w := w) (κ := κ) (s := s) hG ok (by rw [ht]; rfl) h1 fun j _ => by
    show fill a.transcript.task j _ _ x = _
    rw [← adds_at (π := π) (u := u) j ht h1 h2, ht]; rfl
theorem fill_make {t : Task G} (ht : t = .keygen ρ) (k o) : fill t j k o = o := by subst ht; rfl
theorem hides_make {C : Crowd G} {γ : Party G → OutputShares} (ht : C.t = .keygen ρ) (h : HidesMake g s C γ l) : Hides g w s C γ 0 l := by
  unfold Hides; rwa [ht]
theorem own_make (ht : a.transcript.task = .keygen ρ) (n : Fin 1301 → ℤ) :
    midOwn a.transcript.task n = fun j => Pi.single .wideMask (if a.transcript.task.IsLeader j then wideVals n else 0) := by
  funext j; unfold midOwn
  exact congrArg _ (if_congr (and_iff_right (by rw [ht])) rfl rfl)

def keyMove (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : State G) (x : Vals) (aim aim' : OutputShares) (j : Party G) : Vals :=
  let t := a.transcript.task; let L := weightIn t.dealers.toFinset j
  cat (1301, 1301) (((1, -1) : Twin) • ((if t.IsLeader j then x else 0) - L • vanishing t.committee j • x))
    (-(L • (tagRelations (pointAt w a κ s aim j) - tagRelations (pointAt w a κ s aim' j))))
theorem point_make (ht : a.transcript.task = .keygen ρ) {x : Output} (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
    ((w.due a κ s).raw j + keyAdds w a κ aim π u j) x = pointAt w a κ s aim j x := by
  rw [Pi.add_apply, adds_at j ht h1 h2]; rfl
theorem keyMove_sum (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (x : Vals) {c : ℕ → OutputShares}
    (fit : ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∀ y, y ≠ .pad → y ≠ .wideMask → pointAt w a κ s aim j y = curve a.transcript.task.f (c · y) (G.point j))
    (tk : element (aim .macKeys) 1 = 0) (hg : aim .macKeys = aim' .macKeys) (hx : ∀ e < 6, element ((aim - aim') .tagTest) e = 0) :
    ∑ j ∈ a.transcript.task.parties \ G.corrupt, keyMove w a κ s x aim aim' j = 0 := by
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have hh := Task.holders_plain (Task.plain_of_make ht)
  have c0 : c 0 .macKeys = aim .macKeys := (total_on hG ok.1 (hh ▸ holders_honest hG ok hn) fun j hj => fit j hj .macKeys nofun nofun).symm.trans
    (hh ▸ total_aimed (w := w) (κ := κ) (s := s) hG ok hn nofun fun _ _ => rfl)
  have e := quad_gap hG ok hn tagClaims_deg c (aim - aim') (x := fun j => tagRelations (pointAt w a κ s aim j))
    (x' := fun j => tagRelations (pointAt w a κ s aim' j)) fun j hj => ⟨tagClaims_congr fun y h1 h2 => (fit j hj y h1 h2).trans (curve_at ..).symm,
      tagClaims_congr fun y h1 h2 => by
        rw [Pi.sub_apply, curve_at, ← fit j hj y h1 h2]
        simp only [pointAt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub]; abel⟩
  rw [tagClaims_less (c0 ▸ tk) (by rw [Pi.sub_apply, hg, sub_self]) hx, sub_self] at e
  refine (map_sum (catA (1301, 1301)) (fun j => (_, _)) _).symm.trans ?_
  rw [show ∀ (f g : Party G → Vals) (S : Finset (Party G)), ∑ j ∈ S, (f j, g j) = (∑ j ∈ S, f j, ∑ j ∈ S, g j) from
    fun _ _ _ => Prod.ext Prod.fst_sum Prod.snd_sum, split_sum hG ok (dealers_subset _) (by
      obtain ⟨h1, h2⟩ := dealers_card hG ok; rw [h1, h2, if_pos hn]; omega), sum_neg_distrib, e, neg_zero]
  exact map_zero _
theorem drew_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (hb : (w.due a κ s).base.sid.isSome)
    (hl : l.length = w.of w.committed.length) {k : Pair} (hk : k ∈ keyLaw.support) (wm wb qm ω) {m m' : Vals × Vals × Vals}
    (W) (hW : W = g (.tie (a.transcript.reply 1).sid ω)) (hm : m.1 - m'.1 = cut (21, 1301) (mbOf (moveOf W k.1))) (hu : u - u' = moveOf W k.1)
    (hg : m.2.1 = m'.2.1) (hx : ∀ e < 7, element (m.2.2 - m'.2.2) e = 0) (fresh : ∀ n ≠ 0, ¬ s.Drawn w.committed.length n)
    (quiet : ∀ j d, s.Tagged j d → ¬ ((w.due a κ s).plain w.committed.length (w.of w.committed.length)
      (keyAdds w a κ (midKey (G.params ρ).row k qm ω m) π u)).Under d)
    (pads : ∀ j ∈ a.transcript.task.parties \ G.corrupt, latePad a.transcript.task π j = latePad a.transcript.task π' j + cut (2 ^ 21, 2 ^ 21) (keyMove w a κ s (moveOf W k.1)
      (midKey (G.params ρ).row k qm ω m) (simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m') j)) :
    Drew g w s a κ l (l ++ [madeKey g (G.params ρ) (a.transcript.reply 1).sid k wm ω wb qm])
      (keyAdds w a κ (midKey (G.params ρ).row k qm ω m) π u)
      (keyAdds w a κ (simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m') π' u') := by
  generalize ha : midKey (G.params ρ).row k qm ω m = aim at pads quiet
  generalize ha' : simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω m' = aim' at pads
  have sec : keySecret W (G.params ρ).row k (aim - aim') := ha ▸ ha' ▸ secret_of W _ k qm ω hm _
  refine drew_of_plain (Task.plain_of_make ht) ⟨⟨_, _, _, rfl⟩, by unfold Widens; rw [ht]; exact ⟨_, rfl, rfl⟩,
    fun j => keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j, hides_make ht ?_, fun j _ => ?_⟩
  swap
  · refine (fill_sub _ j _ _ _ (keyAdds w a κ aim π u j) _).trans (congrArg _ ?_)
    show fill a.transcript.task j _ _ = _
    rw [ht]; rfl
  have tot {x : Output} := tot_make (w := w) (κ := κ) (s := s) (aim := aim) (π := π) (u := u) hG ok ht w.committed.length
    (w.of w.committed.length) (x := x)
  generalize hC : (w.due a κ s).plain w.committed.length (w.of w.committed.length) (keyAdds w a κ aim π u) = C at tot quiet
  have cE (j) : C.E j = (w.due a κ s).raw j + keyAdds w a κ aim π u j := by
    rw [← hC]; show fill a.transcript.task j _ _ = _; rw [ht]; rfl
  have cn : C.no = w.committed.length := hC ▸ rfl
  have ct : C.t = a.transcript.task := hC ▸ rfl
  have co : C.of = l.length := hC ▸ hl.symm
  have cb : C.base = a.transcript.upto (a.transcript.past.length - 1) := hC ▸ rfl
  have home : a.transcript.task.committee = ρ := by rw [ht]; rfl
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
  refine ⟨fun _ j hj => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, by rw [co]; simp, ?_, fun key md => ?_, fun j => ?_,
    m.2.2 - m'.2.2, hidesTest_new (cn ▸ fresh) quiet (fun j hj => ?_) (fun e he => hx e (by omega)) (hx _ ?_)⟩
  rotate_right 3
  · rw [at' j (x := .macKeys) nofun nofun, Pi.smul_apply, ← ha, ← ha']
    exact (congrArg _ (sub_eq_zero.2 hg)).trans (smul_zero _)
  · have : G.committee j = a.transcript.task.committee := by
      rw [ct, Task.testers, if_pos (by rw [ht]; rfl)] at hj
      exact (mem_filter.1 (ok.1 hj)).2
    rw [at' j (x := .tagTest) nofun nofun, this, ← ha, ← ha']; rfl
  · rw [Crowd.coinAt, ct, ht]; exact (by decide : 6 < 7)
  · rw [ct] at hj ⊢
    have e' : C.E j - (keyAdds w a κ aim π u j - keyAdds w a κ aim' π' u' j) = (w.due a κ s).raw j + keyAdds w a κ aim' π' u' j := by
      rw [cE]; abel
    refine (sub_eq_zero.1 ((keySum_gap ..).trans ?_)).symm
    dsimp only
    rw [e', tagClaims_congr fun x h1 h2 => point_make j ht h1 h2, cE, tagClaims_congr fun x h1 h2 => point_make j ht h1 h2,
      moved_congr (at' j nofun nofun) (at' j nofun nofun), lin_moved.map_smul, sec.moved, gap_wide j ht (by rw [← ha, ← ha']; rfl),
      gap_pad j ht (by rw [← ha, ← ha']; rfl), hu, pads j hj, add_sub_cancel_left, cut_plus, cut_big (by decide) (by decide), ← cut_plus,
      keyMove, ← cat_add, add_neg_cancel, ← cat_cut, ← cutL_apply (1301, 1301)]
    simp only [map_add, map_smul, map_sub, cutL_apply, cut_cut, min_self]
    rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero, cat_zero]
    exact map_zero (cutL _)
  · rw [at' j (x := .seedCoin) nofun nofun, Pi.smul_apply, sec.1, smul_zero]
  · rw [tz_congr _ (at' j nofun nofun) (at' j nofun nofun), (lin_tzPoints _).map_smul, ← cutL_apply, map_smul, cutL_apply, cA,
      ← ha, ← ha', tz_secret, smul_zero]
  · rw [keyMore, at' j (x := .testBits) nofun nofun, moved_congr (at' j nofun nofun) (at' j nofun nofun), ← keyMore, (lin_keyMore _).map_smul, cW,
      sec.more, smul_zero]
  · rw [at' j (x := .key) nofun nofun, at' j (x := .tieMask) nofun nofun, sec.store, bk, ct]
  · rw [tot (x := .key) nofun nofun, bk, ← ha]; exact cut_cut ..
  · obtain ⟨b1, b2, b3⟩ := md.lives
    have bt : C.tot .testBits = ofP (nth ![(bits (G.params ρ).row k).1.toNat, (bits (G.params ρ).row k).2.toNat]) := by
      rw [tot (x := .testBits) nofun nofun, ← ha]; rfl
    rw [keyMore, bt] at b1 b2
    have lt (c : Fin (6 * 256)) : (opened (g (.a (rhoOf ω))) k qm c).val < 2 ^ 20 * q := tz c ▸ b3 c c.2
    have lv : Lives (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) := ⟨Prod.ext (toNat_one b1) (toNat_one b2), lt⟩
    have rho : key.rho = rhoOf ω := cω ▸ md.rho
    have T : key.t = reduced (opened (g (.a (rhoOf ω))) k qm) := md.T.trans (congrArg _ (funext tz))
    obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    have rg := Up.Alg.inRange_keyOf e
    refine ⟨madeKey g (G.params ρ) (a.transcript.reply 1).sid (keyOf e) wm ω wb qm, by rw [← md.of, co]; exact List.getElem?_concat_length .., by rw [md.cls, ct, home]; rfl, ?_, rg, ?_⟩
    · rw [KeyInfo.pk, rho, T]; exact if_pos lv
    · rw [rho, T]; exact (Up.reduces _ _ qm rg lt).symm

theorem _root_.MoulinHelped.Adaptive.firstMake : FirstMake := by
  intro firsts G g hG w₀ w s ds p γ l a κ I W J fresh _ ps hn sd kind ready F F' h
  obtain ⟨ok, rid, ix, cap⟩ := first_facts firsts hG W ps hn
  obtain ⟨ρ, ht⟩ : ∃ ρ, a.transcript.task = .keygen ρ := by
    rcases e : a.transcript.task with _ | _ | _ <;> rw [e] at kind
    · exact ⟨_, rfl⟩
    · cases kind
    · cases kind
  have hl : l.length = w.of w.committed.length := (J.goes ps.grows).keys
  have hR : l.length < G.maxKeys := by
    rw [ht] at cap
    rw [hl, World.of, List.take_length]
    refine lt_of_eq_of_lt (List.countP_congr fun y _ => ?_) cap
    rcases y with ⟨⟨_ | _ | _, _⟩, _⟩ <;> simp [Task.cap]
  refine (mid_first sd ix _ F).trans_le ((ideal_make ht fun aim => avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW)
    fun u => F (w.added a κ aim π + midOwn a.transcript.task u)).trans_le ?_)
  rw [first_make hG ok ht hR, Up.mean_comm (unif (Table G × _))]
  refine Up.mean_mono _ fun k hk => ?_
  rw [Up.mean_comm (unif Moulin.Proof.Quotient), Up.mean_comm (unif (Table G × _))]
  simp only [Up.mean_comm (unif (Table G × Three)) (unif Omega)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun ω _ => ?_
  simp only [Up.mean_comm (unif (Table G × Three)) (each 21 _),
    Up.mean_comm (unif (Table G × Three)) (unif Moulin.Proof.Quotient), Up.mean_comm (each 21 _) (unif Moulin.Proof.Quotient)]
  rw [Up.mean_comm (each (5 * 256) _)]
  refine Up.mean_mono _ fun qm _ => ?_
  simp only [Up.mean_comm (unif (Table G)) (each 1301 _)]
  rw [Up.mean_comm (unif Three)]
  simp only [own_make ht]
  let Wt := g (.tie (a.transcript.reply 1).sid ω)
  let Φ (n : ℕ → ℤ) := avg (unif Three) fun u => avg (unif (Table G)) fun π =>
    F (keyAdds w a κ (midKey (G.params ρ).row k qm ω (keyVals (56, 112) u)) π fun i => (n i : ℤ))
  refine (mean_each_add (gauss sW) 21 (5 * 256) Φ).trans_le (Up.mean_mono _ fun wm _ => Up.mean_mono _ fun wb _ => ?_)
  simp only [Φ]
  rw [Up.mean_unif_prod, Up.mean_comm (unif (Table G)), ← Up.mean_unif_add (![upTo 5912 (mbOf (moveOf Wt k.1)), 0, 0] : Three)]
  refine Up.mean_mono _ fun x _ => ?_
  generalize hm : keyVals (56, 112) (x + ![upTo 5912 (mbOf (moveOf Wt k.1)), 0, 0]) = m
  have h1 : m.1 - (keyVals (64, 128) x).1 = cut (21, 1301) (mbOf (moveOf Wt k.1)) := by
    simp only [← hm, keyVals, Pi.add_apply, Matrix.cons_val_zero, nth_plus, cut_plus, add_sub_cancel_left]
    exact cut_upTo (by decide) (by decide) _
  have h2 : m.2.1 = (keyVals (64, 128) x).2.1 := by simp [← hm, keyVals]
  have h3 (e) (he : e < 7) : element (m.2.2 - (keyVals (64, 128) x).2.2) e = 0 := by
    simp only [← hm, keyVals, Pi.add_apply, Matrix.cons_val, add_zero, testMasks_cut]
    exact element_masks he _
  have hp := ps.grows.passed
  have mem (v) := crowd_plain (w := w) (κ := κ) (s := s) (Task.plain_of_make ht) ▸ crowd_mem (I := I) (a := a) (κ := κ) W hp v
  obtain ⟨c, fit⟩ := (ready (midKey (G.params ρ).row k qm ω m) 0 fun j => if a.transcript.task.IsLeader j then 0 else 0).well.fit _ (mem _)
    (by show a.transcript.task matches .keygen _; rw [ht])
  have hh := Task.holders_plain (Task.plain_of_make ht)
  obtain ⟨cπ, -, hc⟩ := padOn_zero sdiff_disjoint (honest_nonempty hG ok) _ (keyMove_sum (w := w) (κ := κ) (s := s) hG ok ht (moveOf Wt k.1)
    (aim := midKey (G.params ρ).row k qm ω m) (aim' := simKey (bits (G.params ρ).row k) (opened (g (.a (rhoOf ω))) k qm) ω (keyVals (64, 128) x))
    (fun j hj y h1 h2 => by
      rw [← point_make (π := 0) (u := 0) j ht h1 h2]
      refine Eq.trans ?_ (fit j hj y h1 h2)
      exact (congrFun (fill_make j ht _ _) y).symm)
    (by
      show element m.2.1 1 = 0
      rw [← hm, element, ← wide_cut (n := (8, 16)) le_rfl le_rfl, ← wide_zero]
      exact congrArg wide (funext fun i => Prod.ext (by simp only [keyVals, cut, skip, cat]; split_ifs <;> first | rfl | omega)
        (by simp only [keyVals, cut, skip, cat]; split_ifs <;> first | rfl | omega)))
    h2 fun e he => h3 e (by omega))
  rw [← Up.mean_unif_add cπ]
  refine Up.mean_mono _ fun π _ => h _ _ _ ?_
  exact drew_make hG ok ht (by rw [rid]; rfl) hl hk wm wb qm ω Wt rfl h1 (wide_less _) h2 h3 (hp ▸ fresh)
    (quiet_of W (ready _ _ _).well (mem _) (hp ▸ W.owes.length.symm)) fun j hj => by rw [latePad, latePad, hh]; exact hc π j hj
end MoulinHelped.Adaptive.Up
