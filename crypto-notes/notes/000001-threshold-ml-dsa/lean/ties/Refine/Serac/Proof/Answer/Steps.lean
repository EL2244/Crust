import Refine.Serac.Proof.Answer.Pads
import Refine.Serac.Proof.Answer.Statistic
import Refine.Serac.Proof.Deposits.Send
/-! # The parts of Open and Answer at a signer -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.NunatakCores.Proof.Sign (hold_length hold_red)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

variable {sh : key.Share} {layer : Slice (Array U8 32#usize)} {L : view.Limits}

theorem wipe_twin (x : seed_engine.prime.Six × seed_engine.k.K) : Pair.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) x
    ⦃ _ => True ⦄ := by
  unfold Pair.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (show _ ⦃ _ => True ⦄ from spec_mono defaultSix_spec fun _ _ => trivial) fun _ _ =>
    spec_bind (show _ ⦃ _ => True ⦄ from spec_mono defaultK_spec fun _ _ => trivial) fun _ _ => (spec_ok _).2 trivial
theorem everyone_lt (p : profile.Profile) : everyone p < 2 ^ N p := Nat.sub_lt (Nat.two_pow_pos _) one_pos
/-- The weights over all holders and over the signers of a kit. -/
theorem kitWeights {κ : items.Kit} (h : Signer sh layer L κ.signers.val) (hκ : FitKit sh.group.profile κ) {e} (he : IsSmall e (deg sh.group.profile.cores)) :
    deposits.weights e κ.preparers sh.me ⦃ r => IsP r.1 (weights sh (everyone sh.group.profile)).1 ∧ elK r.2 = (weights sh (everyone sh.group.profile)).2 ⦄ ∧
    deposits.weights e κ.signers sh.me ⦃ r => IsP r.1 (weights sh κ.signers.val).1 ∧ elK r.2 = (weights sh κ.signers.val).2 ⦄ :=
  ⟨hκ.sets.2 ▸ weights_spec sh e _ h.share.group.row he h.share.me (hκ.sets.2 ▸ everyone_lt _),
    weights_spec sh e _ h.share.group.row he h.share.me h.signs.1.2⟩

theorem send_open_spec (W : Words64) {c b} (names : answer.Names) (κ : items.Kit) (vw : Array U8 64#usize) (out : alloc.vec.Vec U8)
    (t : answer.Statistic) (D : U64) (β : items.Blinds) (u : Slice U64) (h : Signer sh layer L κ.signers.val) (hκ : FitKit sh.group.profile κ)
    (ho : out.val.length < 2 ^ 58) (ht : IsStatistic t sh.group.profile.scale.val c) (hD : D.val < wideP) (hβ : RedP β.1.val)
    (lu : u.val.length = 256) (hu : RedP u.val) (e : openMessage sh (keyBytes layer.val) κ (bytes names.kit.1.val, names.kit.2.val) (bytes vw.val)
      (bytes names.nonce.1.val, names.nonce.2.val) c D.val (twin β) (resPs u.val) = some b) :
    answer.send_open (sh, layer, L) names κ vw t D β u out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  have row := h.share.group.row
  obtain ⟨⟨g, i⟩, ⟨g', i'⟩⟩ := names
  obtain ⟨b1, b2⟩ := β
  obtain ⟨y1, e1, d1⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨y2, e2, d2⟩ := Option.bind_eq_some_iff.1 d1
  obtain ⟨y3, e3, d3⟩ := Option.bind_eq_some_iff.1 d2
  obtain ⟨y, e4, rfl⟩ := Option.map_eq_some_iff.1 d3
  clear e d1 d2 d3
  unfold answer.send_open
  refine spec_bind (NunatakCores.Proof.small_spec' row.cores) fun E hE => ?_
  refine spec_bind (kitWeights h hκ hE).1 fun ⟨l1, l2⟩ ⟨hl1, hl2⟩ => spec_bind (kitWeights h hκ hE).2 fun ⟨m1, m2⟩ ⟨hm1, hm2⟩ => ?_
  refine spec_bind (on_spec W t u _ ht lu hu (deref_val _ ▸ h.share.gamma.1) (deref_val _ ▸ h.share.gamma.2)) fun s hs => ?_
  rw [deref_val] at hs
  refine spec_bind (addP s _ hs (isP_self hκ.mask)) fun s' hs' => ?_
  refine spec_bind (subP s' D hs' (isP_self hD)) fun gap hgap => ?_
  refine spec_bind (hands_spec W sh L layer g .Pool _ _ row h.named h.layer hκ.sets.1 hκ.sets.2 e1) fun x1 ⟨s1, q1⟩ => ?_
  refine spec_bind (hands_spec W sh L layer g (.Kit i) _ _ row h.named h.layer hκ.sets.1 hκ.sets.2 e2) fun x2 ⟨s2, q2⟩ => ?_
  refine spec_bind (hands_spec W sh L layer g (.Nonce g' i') _ _ row h.named h.layer hκ.sets.1 hκ.sets.2 e3) fun x3 ⟨s3, q3⟩ => ?_
  refine spec_bind (weigh_spec W t D x1 x2 x3 ht hD s1 s2 s3) fun ⟨w1, w2⟩ ⟨rw1, ew⟩ => spec_bind (zeros_spec _ _) fun x ⟨sx, _⟩ => ?_
  rw [q1, q2, q3] at ew
  refine spec_bind (mulP gap l1 hgap hl1) fun a1 h1 => spec_bind (scaleSix b1 a1 (isSix_self hβ) h1) fun a2 h2 => ?_
  have rs := hκ.screens
  generalize hsc : κ.screens = sc at rs
  obtain ⟨c1, c2⟩ := sc
  refine spec_bind (scaleSix c1 m1 (isSix_self rs) hm1) fun a3 h3 => spec_bind (minusSix a2 a3 h2 h3) fun a4 h4 => ?_
  refine spec_bind (minusSix a4 w1 h4 (isSix_self rw1)) fun a5 h5 => spec_bind (vec_put x.p 0#usize (by rw [sx.1]; decide)) fun ⟨_, back⟩ hb => ?_
  refine spec_bind (powers_spec E hE) fun z hz => spec_bind (failing_spec W κ D hκ.products) fun p hp => ?_
  refine spec_bind (embed_spec z p hE.1 hz hp) fun k5 h6 => spec_bind (timesK_spec b2 k5) fun k6 h7 => spec_bind (timesK_spec k6 l2) fun k7 h8 => ?_
  refine spec_bind (timesK_spec c2 m2) fun k8 h9 => spec_bind (plusK_spec k7 k8) fun k9 h10 => spec_bind (plusK_spec k9 w2) fun k10 h11 => ?_
  refine spec_bind (vec_put x.k 0#usize (by rw [sx.2.1]; decide)) fun ⟨_, back'⟩ hb' => spec_bind (wipe_twin _) fun _ _ => ?_
  obtain ⟨_, v1⟩ := List.length_eq_one_iff.1 sx.1
  obtain ⟨_, v2⟩ := List.length_eq_one_iff.1 sx.2.1
  have f1 : (back a5).val = [a5] := by rw [hb a5, v1]; rfl
  have f2 : (back' k10).val = [k10] := by rw [hb' k10, v2]; rfl
  refine spec_bind (among_spec (n := (1, 1)) (y := y) _ h ⟨back a5, back' k10⟩ _ _ vw (by constructor <;> decide +kernel) (by constructor <;> decide +kernel)
    ⟨by simp [f1], by simp [f2], fun a ha => (List.mem_singleton.1 (f1 ▸ ha)) ▸ h5.1⟩ ?_) fun r ⟨sr, er⟩ => ?_
  · rw [← e4, ← ew, hsc]
    simp only [both, f1, f2, elsSix, elsK, List.map_cons, List.map_nil, h5.2, h11, h10, h9, h8, h7, h6, hl2, hm2, twin]
    rfl
  exact er ▸ encodeBoth_spec W r out sr (by decide) (by decide) (by omega)

theorem neg_K (x : K) : -x = x := CharTwo.neg_eq x
theorem toward_spec {t ξ φ} (κ : items.Kit) (signers : Slice Usize) (me : Usize) (a keys : seed_engine.prime.Six × seed_engine.k.K)
    (hand : deposits.Both) (ls : signers.val.length = t) (ht : t ≤ 32) (lf : κ.factors.val.length = t) (hf : ∀ x ∈ κ.factors.val, RedP x.1.val)
    (ha : RedP a.1.val ∧ twin a = φ) (hk : RedP keys.1.val ∧ twin keys = ξ) (hh : Sized hand (1 + t, 63 + t)) :
    let l := (nats signers.val).mapIdx fun i l => twin κ.factors.val[i]! * φ - ((both hand).p[1 + i]!, (both hand).k[63 + i]!) + if l = me.val then ξ else 0
    answer.toward κ signers me a hand keys ⦃ r => Sized r (t, t) ∧ both r = ⟨l.map (·.1), l.map (·.2)⟩ ⦄ := by
  intro l
  obtain ⟨a1, a2⟩ := a
  obtain ⟨k1, k2⟩ := keys
  obtain ⟨ra, rfl⟩ := ha
  obtain ⟨rk, rfl⟩ := hk
  have ll : l.length = t := by simp [l, ls]
  unfold answer.toward answer.toward_loop
  refine spec_bind (zeros_spec _ _) fun x ⟨sx, _⟩ => ?_
  refine index_loop _ (fun k (y : deposits.Both) => y.p.val.length = t ∧ y.k.val.length = t ∧
    ∀ i < k, IsSix y.p.val[i]! l[i]!.1 ∧ elK y.k.val[i]! = l[i]!.2) _ _ _ _ (by simp) ⟨sx.1.trans ls, sx.2.1.trans ls, by simp⟩ ?_ ?_
  · rintro i it it' y hi en ⟨lp, lk, hy⟩
    have hi : i.val < t := by simpa [ls] using hi
    have el : l[i.val]! = twin κ.factors.val[i.val]! * twin (a1, a2) - ((both hand).p[1 + i.val]!, (both hand).k[63 + i.val]!) +
        if (signers.val[i.val]!).val = me.val then twin (k1, k2) else 0 := by
      rw [getElem!_pos l _ (by omega), ← Residue.nats_get, getElem!_pos (nats signers.val) _ (by simpa [ls] using hi)]
      exact List.getElem_mapIdx
    have fin : ∀ (v : alloc.vec.Vec seed_engine.prime.Six) (w : alloc.vec.Vec seed_engine.k.K) c d, v.val = y.p.val.set i.val c →
        w.val = y.k.val.set i.val d → IsSix c l[i.val]!.1 → elK d = l[i.val]!.2 → v.val.length = t ∧ w.val.length = t ∧
        ∀ j < i.val + 1, IsSix v.val[j]! l[j]!.1 ∧ elK w.val[j]! = l[j]!.2 := fun v w c d ev ew hc hd =>
      ⟨by simp [ev, lp], by simp [ew, lk], fun j hj => by
        rw [ev, ew, set_at _ (by omega), set_at _ (by omega)]
        split
        · subst_vars; exact ⟨hc, hd⟩
        · exact hy j (by omega)⟩
    obtain ⟨_, ef, rfl⟩ := spec_imp_exists (vec_at κ.factors i (by omega))
    have rf : RedP (κ.factors.val[i.val]!).1.val := by rw [getElem!_pos κ.factors.val _ (by omega)]; exact hf _ (List.getElem_mem _)
    generalize κ.factors.val[i.val]! = φ at ef rf el
    obtain ⟨f1, f2⟩ := φ
    simp only [answer.toward_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    simp only [ef, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (timesSix f1 a1 (isSix_self rf) (isSix_self ra)) fun s2 h2 => spec_bind (Usize.add_spec (by scalar_tac)) fun i1 e1 => ?_
    refine spec_bind (vec_at hand.p i1 (by rw [hh.1]; scalar_tac)) fun s3 e3 => ?_
    have h3 := hh.atP (i := 1 + i.val) (by omega)
    rw [show i1.val = 1 + i.val by scalar_tac] at e3
    refine spec_bind (minusSix s2 s3 h2 (e3 ▸ h3)) fun s4 h4 => spec_bind (vec_put y.p i (by omega)) fun ⟨_, back⟩ hb => ?_
    refine spec_bind (timesK_spec f2 a2) fun c2 g2 => spec_bind (Usize.add_spec (by scalar_tac)) fun i2 e2 => ?_
    refine spec_bind (vec_at hand.k i2 (by rw [hh.2.1]; scalar_tac)) fun c3 g3 => ?_
    rw [show i2.val = 63 + i.val by scalar_tac] at g3
    have g3 : elK c3 = (both hand).k[63 + i.val]! := g3 ▸ hh.atK (by omega)
    refine spec_bind (plusK_spec c2 c3) fun c4 g4 => spec_bind (vec_put y.k i (by omega)) fun ⟨_, back'⟩ hb' => ?_
    refine spec_bind (Residue.slice_at_spec signers i (by omega)) fun s es => ?_
    dsimp only at hb hb'
    by_cases c : s = me
    · rw [if_pos c]
      rw [if_pos (by rw [← es, c])] at el
      refine spec_bind (vec_at _ i (by simp [hb]; omega)) fun s5 e5 => ?_
      rw [hb, set_at _ (by omega), if_pos rfl] at e5
      refine spec_bind (plusSix s5 k1 (e5 ▸ h4) (isSix_self rk)) fun s7 h7 => spec_bind (vec_at _ i (by simp [hb']; omega)) fun c6 e6 => ?_
      rw [hb', set_at _ (by omega), if_pos rfl] at e6
      refine spec_bind (plusK_spec c6 k2) fun c7 g7 => spec_bind (vec_put _ i (by simp [hb]; omega)) fun ⟨_, b2⟩ hb2 => ?_
      refine spec_bind (vec_put _ i (by simp [hb']; omega)) fun ⟨_, b3⟩ hb3 => (spec_ok _).2 ⟨_, rfl, fin _ _ s7 c7 ?_ ?_ ?_ ?_⟩
      · rw [hb2, hb, List.set_set]
      · rw [hb3, hb', List.set_set]
      · rw [el]; exact h7
      · rw [el, g7, e6, g4, g2, g3]; simp [twin, sub_eq_add_neg, neg_K]
    · rw [if_neg c]
      rw [if_neg fun e => c (UScalar.eq_of_val_eq (es ▸ e))] at el
      refine (spec_ok _).2 ⟨_, rfl, fin _ _ s4 c4 (hb _) (hb' _) ?_ ?_⟩
      · rw [el, add_zero]; exact h4
      · rw [el, g4, g2, g3]; simp [twin, sub_eq_add_neg, neg_K]
  · rintro it it' y en ⟨lp, lk, hy⟩
    simp only [answer.toward_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    have := both_of (x := y) (y := ⟨l.map (·.1), l.map (·.2)⟩) (by simp [lp, ll]) (by simp [lk, ll]) (fun i hi => ?_) fun i hi => ?_
    · exact (spec_ok _).2 ⟨_, rfl, ⟨lp, lk, this.1.2.2⟩, this.2⟩
    · have hi : i < l.length := by simpa using hi
      simpa [hi] using (hy i (by simp; omega)).1
    · have hi : i < l.length := by simpa using hi
      simpa [hi] using (hy i (by simp; omega)).2

theorem twins_spec (W : Words64) {n} (x : deposits.Both) (hx : Sized x n) (h : n.2 ≤ 32) : answer.twins x ⦃ r =>
    bytes r.1.val.val = (both x).k.flatMap kBytes ∧ Sized r.2 (n.1, 0) ∧ both r.2 = ⟨(both x).p, []⟩ ⦄ := by
  have := hx.2.1
  unfold answer.twins answer.twins_loop
  step
  refine spec_bind (putK_loop W _ x.k _ (by simp [alloc.vec.Vec.with_capacity]; omega) fun _ _ => rfl) fun o ho => ?_
  obtain ⟨m, hm⟩ := Mldsa.each_returns (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes).zeroize
    (fun _ => (spec_imp_exists defaultK_spec).imp fun _ h => h.1) x.k.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, zeroize.Zeroizing.new, bind_tc_ok]
  exact (spec_ok _).2 ⟨by simpa [alloc.vec.Vec.with_capacity, both] using ho, ⟨hx.1, rfl, hx.2.2⟩, rfl⟩

theorem answer_keys_spec {ξ} (own : Array U8 32#usize) (vw : Array U8 64#usize) (j : Usize)
    (e : (nextSix (prf (bytes own.val) "serac/key-p" (bytes vw.val ++ le 1 j.val))).run' 0 = some ξ) : answer.answer_keys own vw j ⦃ r =>
      RedP r.1.val ∧ twin r = (ξ, kOf (read (prf (bytes own.val) "serac/key-k" (bytes vw.val ++ le 1 j.val)) 0 32)) ⦄ := by
  obtain ⟨k, e0⟩ := run_some e
  obtain ⟨⟨l, k'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e0
  cases e2
  have ej : joined (Array.make 2#usize [vw.to_slice, (Array.make 1#usize [UScalar.cast .U8 j]).to_slice]).to_slice = bytes vw.val ++ le 1 j.val := by
    simp [joined, Rust.parts, ← lowByte]
  unfold answer.answer_keys
  simp only [lift, bind_tc_ok]
  refine spec_bind (prf_spec own _ _ (by constructor <;> decide +kernel)) fun s hs => ?_
  rw [ej] at hs
  refine spec_bind (drawSix s hs e1) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
  refine spec_bind (prf_spec own _ _ (by constructor <;> decide +kernel)) fun t ht => ?_
  rw [ej] at ht
  refine spec_bind (drawK_spec t ht) fun ⟨b, _⟩ ⟨hb, _⟩ => (spec_ok _).2 ⟨ha.1, ?_⟩
  rw [twin, ha.2, hb]
/-- The keys of Answer in either form. -/
theorem keys_then {ξ β post} (sh : key.Share) (vw : Array U8 64#usize) (e : (nextSix (keyTapes sh (bytes vw.val)).1).run' 0 = some ξ)
    (k : seed_engine.prime.Six × seed_engine.k.K → Result β)
    (h : ∀ r, RedP r.1.val ∧ twin r = (ξ, kOf (read (keyTapes sh (bytes vw.val)).2 0 32)) → k r ⦃ post ⦄) : (do
      let o ← sealed.Share.answer_keys sh vw
      let keys ← match o with
        | none => answer.answer_keys sh.own vw sh.me
        | some keys => ok keys
      k keys) ⦃ post ⦄ := by
  unfold sealed.Share.answer_keys
  unfold keyTapes sealedKid at e h
  split
  swap
  · rw [if_neg ‹_›] at e h
    rw [bind_tc_ok]
    exact spec_bind (answer_keys_spec sh.own vw sh.me e) h
  rw [if_pos ‹_›] at e h
  obtain ⟨_, e0⟩ := run_some e
  obtain ⟨⟨l, k'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e0
  cases e2
  have ej : joined (Array.make 3#usize [sh.group.kid.to_slice, vw.to_slice, (Array.make 1#usize [UScalar.cast .U8 sh.me]).to_slice]).to_slice =
      bytes sh.group.kid.val ++ (bytes vw.val ++ le 1 sh.me.val) := by simp [joined, Rust.parts, ← lowByte]
  simp only [lift, bind_tc_ok, bind_assoc]
  refine spec_bind (prf_spec sh.own _ _ (by constructor <;> decide +kernel)) fun s hs => ?_
  rw [ej] at hs
  refine spec_bind (drawSix s hs e1) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
  simp only [uncurry_apply_pair, bind_assoc]
  refine spec_bind (prf_spec sh.own _ _ (by constructor <;> decide +kernel)) fun t ht => ?_
  rw [ej] at ht
  refine spec_bind (drawK_spec t ht) fun ⟨b, _⟩ ⟨hb, _⟩ => ?_
  simp only [uncurry_apply_pair, bind_tc_ok]
  exact h _ ⟨ha.1, by rw [twin, ha.2, hb]⟩

end Refine.Serac.Proof
