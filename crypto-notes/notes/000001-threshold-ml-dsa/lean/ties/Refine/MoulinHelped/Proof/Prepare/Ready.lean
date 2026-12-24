import Refine.MoulinHelped.Proof.Batch.Writes
import Refine.MoulinHelped.Proof.Engine.Shows
import Refine.MoulinHelped.Proof.Rounding.Sums
import Refine.MoulinHelped.Proof.Sign.Round2
import Refine.MoulinHelped.Proof.Task.Start
import MoulinHelped.Proof.PostPut
open Common Refine.Moulin Moulin MoulinMajority MoulinHelped
/-! # The attempts of a finished batch -/
noncomputable section
namespace Refine.Helped.Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
open Moulin.Engine (nth)
variable {G : Setup} {role : Role} {P : Type} {inst : prepare.Program P} {s : prepare.Prepare P} {t : MoulinHelped.Task G} {keep : OutputShares}
  {word : Vals} {A : Mat}

/-- The public part of the response of an attempt whose opened part is x. -/
def pubOf (t : MoulinHelped.Task G) (x : ℕ → Fp) : ℕ → Fq := nth fun k => ((rounded t x 0).1 k : Fq)
theorem flat_zero (g : ℕ) : flat (0 : Pair) g = 0 := by simp only [flat, nth]; split_ifs <;> rfl
theorem image_flat (A : Mat) (v : Pair) {y : ℕ → Fq} (h : ∀ g < 2816, y g = ((flat v g : ℤ) : Fq)) : imageOf A y = Common.image A v := by
  unfold imageOf Common.image
  refine congrArg₂ (· + ·) (congrArg _ ?_) ?_
  · funext k
    have := k.isLt
    show y k = _
    rw [h k (by omega), flat, if_pos this, nth, dif_pos this]; rfl
  · funext k
    have := k.isLt
    show y (1280 + k) = _
    rw [h _ (by omega), flat, if_neg (by omega), Nat.add_sub_cancel_left, nth, dif_pos this]; rfl
theorem app_zero (A : Mat) : A.app 0 = 0 := by funext k; simp [Mat.app, ringMul]
theorem zeros_tab (n : Usize) (hn : n.val = 2816) : Audit.Tab Audit.IsZ (Array.repeat n 0#i64).to_slice.val 2816 0 := by
  have e : (Array.repeat n 0#i64).to_slice.val = List.replicate n.val 0#i64 := by simp [-List.reduceReplicate]
  rw [e, ← hn]
  exact ⟨List.length_replicate, fun j hj => by rw [List.getElem_replicate]; rfl⟩
theorem statistic_spec {τ : ℕ} {a b : alloc.vec.Vec U64} (ha : PointsP role a.val 2816 (keep (.nonce τ))) (hb : PointsP role b.val 256 (keep (.cross τ)))
    {β : Type} (k : alloc.vec.Vec U64 → Result β) {post : β → Prop}
    (h : ∀ v : alloc.vec.Vec U64, (role ≠ .follower → HoldsP v.val 3072 (ofP (Gate.gateOf τ keep))) → k v ⦃ post ⦄) :
    (do let s1 ← ntt.forward_each a.slice
        let v ← secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes (⟨s1⟩ : alloc.vec.Vec U64) (alloc.vec.Vec.deref b); k v) ⦃ post ⦄ := by
  unfold PointsP at ha hb
  have := usize_big
  by_cases r : role = .follower
  · rw [if_pos r] at ha hb
    exact spec_bind (forward_each_spec _ 0 0 (show Fps a.val 0 _ from ha ▸ Fps.nil _)) fun s1 h1 => spec_bind (Sign.extend_secret _ (fun _ => rfl) _ _
      (by rw [deref_val, hb]; have := h1.1; show s1.val.length + _ ≤ _; simp only [List.length_nil]; omega)) fun v _ => h v fun c => absurd r c
  · rw [if_neg r] at ha hb
    refine spec_bind (forward_each_spec _ (256 * 11) _ ha.fps) fun s1 h1 => spec_bind (Sign.extend_secret _ (fun _ => rfl) _ _
      (by rw [deref_val, hb.fps.1]; have := h1.1; show s1.val.length + _ ≤ _; omega)) fun v ev => h v fun _ => Fps.holds ?_
    rw [ev, deref_val]
    have a1 : Fps s1.val 2816 fun g => slot (fun k => (keep (.nonce τ) k).1) (g / 256) (g % 256) := Plain.slots_at (n := 11) h1
    exact Fps.append (n := 2816) (m := 256) (a1.congr fun n hn => by simp only [ofP, Gate.gateOf, if_pos hn])
      (hb.fps.congr fun n _ => by simp only [ofP, Gate.gateOf, if_neg (show ¬ 2816 + n < 2816 by omega), Nat.add_sub_cancel_left])
theorem attempt_spec {rho T k} (hk : PublicKeyIs s.key rho A T) (hp : ClassReads s.early.params k) (hr : k.row = t.row) {τ x m}
    (h : MadeIs role keep word τ x m) : prepare.Prepare.attempt inst s m ⦃
      Sign.AttemptIs role keep (pubOf t x) τ fun j => (word (1536 * τ + j)).2 + Common.image A (rounded t x 0) j ⦄ := by
  have rf : ∀ g < 2816, Audit.roundedAt k.row x 0 g = ((flat (rounded t x 0) g : ℤ) : Fq) := fun g hg => by
    rw [Audit.rounded_flat t x 0 hg, hr]; congr 1; funext n; exact (flat_zero n).symm
  have pb : ∀ g < 1280, pubOf t x g = Audit.roundedAt k.row x 0 g := fun g hg => by
    rw [rf g (by omega), pubOf, flat, if_pos hg, nth, nth, dif_pos hg, dif_pos hg]
  have im := Sign.holdsQ_tab.1 h.image
  have cn : role ≠ .follower → _ := fun r => (if_neg r).mp h.coin
  have mk : role ≠ .follower → _ := fun r => (if_neg r).mp h.mask
  unfold prepare.Prepare.attempt
  refine spec_bind Key.len_l fun i hi => spec_bind (alloc.vec.from_elem_spec _ _ i rfl) fun pub hpub => ?_
  have lp : pub.val.length = 1280 := by rw [hpub.1, List.length_replicate, hi]
  step as ⟨b, hb⟩
  simp only [Moulin.secret_deref, Moulin.secret_deref_mut, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  split
  · next c =>
    have z : x = 0 := h.told.elim (fun q => by have := q.fps.1; simp [hb] at c; simp [c] at this) (·.2)
    have z' : ∀ g, Audit.roundedAt k.row x 0 g = 0 := fun g => by simp [z, Audit.roundedAt]
    refine statistic_spec h.nonce h.correlation _ fun v hv => (spec_ok _).2 ⟨?_, Sign.holdsQ_tab.2 ⟨lp, fun j hj => ?_⟩, hv, cn, mk⟩
    · rw [← image_flat A _ rf, show Audit.roundedAt k.row x 0 = 0 from funext z']
      have : imageOf A 0 = 0 := by
        have b : both (0 : ℕ → Fq) = (0, 0) := rfl
        rw [imageOf, b, app_zero, add_zero]
      rw [this]
      exact Sign.below_tab.2 (im.congr fun j hj => by rw [nth, dif_pos hj]; exact (add_zero _).symm)
    · have : j < 1280 := lp ▸ hj
      simp only [ofQ, pb j this, z', hpub.1, List.getElem_replicate]
      unfold field.Fq.ZERO; rfl
  next c =>
  have tl : HoldsP m.told.val 2816 (ofP x) := h.told.resolve_right fun q => c (by simp [hb, q.1])
  refine spec_bind (Audit.rounded_spec hp (f := x) (e := 0) (by rw [deref_val]; exact Audit.tab_p.2 tl)
    (zeros_tab _ rfl) (by simp)) fun y hy => ?_
  have hy' : Sign.Tab (show alloc.vec.Vec U32 from y).val 2816 (Audit.roundedAt k.row x 0) := Sign.holdsQ_tab.1 ((Audit.tab_q (z := ofQ (Audit.roundedAt k.row x 0))).1 hy)
  refine spec_bind (Sign.image_spec hk (by rw [deref_val]; exact hy')) fun more hm => ?_
  rw [image_flat A _ rf] at hm
  unfold prepare.Prepare.attempt_loop
  refine spec_bind (span_loop _ (fun n (v : alloc.vec.Vec U32) => Sign.Tab v.val 1536 fun j =>
      if j < n then (word (1536 * τ + j)).2 + nth (Common.image A (rounded t x 0)) j else (word (1536 * τ + j)).2)
    (fun v : alloc.vec.Vec U32 => Sign.Tab v.val 1536 fun j => (word (1536 * τ + j)).2 + nth (Common.image A (rounded t x 0)) j) _ _ _ (by simp)
    (im.congr fun _ _ => rfl) (fun n it it' v _ hn en I => ?_) fun it it' v en I => ?_) fun v2 h2 => ?_
  · have hn : n.val < 1536 := by simpa [hm.1] using hn
    have := I.1
    unfold prepare.Prepare.attempt_loop.body
    simp only [en, bind_tc_ok, Moulin.secret_deref]
    refine spec_bind (I.vec n hn) fun f hf => spec_bind (hm.vec n hn) fun g hg => spec_bind (Sign.add_q hf hg) fun u hu => ?_
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    exact I.set (by simpa using hu) fun j _ c => by simp only [show j < n.val + 1 ↔ j < n.val by omega]
  · unfold prepare.Prepare.attempt_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.congr fun j hj => if_pos (by simpa [hm.1] using hj)⟩
  refine spec_bind Key.len_l fun i2 h2' => spec_bind (vec_to y i2 (by rw [h2']; exact (show 1280 ≤ 2816 by omega).trans hy'.1.ge)) fun s3 e3 => spec_bind (to_vec_q s3) fun pv e4 =>
    statistic_spec h.nonce h.correlation _ fun v hv => (spec_ok _).2 ⟨?_, Sign.holdsQ_tab.2 ?_, hv, cn, mk⟩
  · exact Sign.below_tab.2 (h2.congr fun j hj => by rw [nth, nth, dif_pos hj, dif_pos hj])
  · show Sign.Tab pv.val _ _
    rw [e4, e3, h2']
    exact (hy'.slice (a := 0) (b := 1280) (by omega)).congr fun j hj => by simp [ofQ, pb j hj]
/-- The attempts that the program left. -/
structure MadeAre (role : Role) (v : List (Option prepare.Made)) (attempts : ℕ) (out : OutputShares) (word : Vals) (told : ℕ → Option (ℕ → Fp)) : Prop where
  count : v.length = attempts
  beyond : ∀ τ, attempts ≤ τ → told τ = none
  attempts : ∀ τ (h : τ < v.length), Option.Rel (fun m x => MadeIs role out word τ x m) v[τ] (told τ)
theorem ready_loop_spec {rho T k} (hk : PublicKeyIs s.key rho A T) (hp : ClassReads s.early.params k) (hr : k.row = t.row) {attempts told}
    {v : alloc.vec.Vec (Option prepare.Made)} (h : MadeAre role v.val attempts keep word told) (h32 : attempts ≤ 32) :
    prepare.Prepare.ready_loop inst ⟨0#usize, v.len⟩ s.early.ch s.early.task s.early.params s.early.seeds s.early.dithers s.early.audit s.key s.share
      s.share_q s.late s.draw s.stage v (alloc.vec.Vec.new _) ⦃ w => w.val.length = attempts ∧ ∀ τ (h : τ < w.val.length),
        Option.Rel (fun a x => Sign.AttemptIs role keep (pubOf t x) τ (fun j => (word (1536 * τ + j)).2 + Common.image A (rounded t x 0) j) a) w.val[τ] (told τ) ⦄ := by
  have c := h.count
  unfold prepare.Prepare.ready_loop
  refine span_loop _ (fun n (z : alloc.vec.Vec (Option prepare.Made) × alloc.vec.Vec (Option sign.Attempt)) => z.1.val.length = attempts ∧
      (∀ τ, n ≤ τ → z.1.val[τ]? = v.val[τ]?) ∧ z.2.val.length = n ∧ ∀ τ (h : τ < z.2.val.length),
      Option.Rel (fun a x => Sign.AttemptIs role keep (pubOf t x) τ (fun j => (word (1536 * τ + j)).2 + Common.image A (rounded t x 0) j) a) z.2.val[τ] (told τ))
    _ _ _ _ (by simp) ⟨c, fun _ _ => rfl, rfl, fun τ h => absurd h (by simp)⟩ (fun n it it' z _ hn en I => ?_) fun it it' z en I => by
      unfold prepare.Prepare.ready_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [I.2.2.1]; simpa using c, I.2.2.2⟩
  obtain ⟨u, w⟩ := z
  obtain ⟨l1, same, l2, I⟩ := I
  dsimp only at l1 same l2 I
  have hn : n.val < attempts := by simpa [c] using hn
  have push : ∀ (u' : alloc.vec.Vec (Option prepare.Made)) (a : Option sign.Attempt), u'.val = u.val.set n.val none →
      Option.Rel (fun a x => Sign.AttemptIs role keep (pubOf t x) n.val (fun j => (word (1536 * n.val + j)).2 + Common.image A (rounded t x 0) j) a) a (told n.val) →
      (do let w' ← alloc.vec.Vec.push w a; ok (ControlFlow.cont (it', u', w'))) ⦃ r => ∃ z : alloc.vec.Vec (Option prepare.Made) × alloc.vec.Vec (Option sign.Attempt),
        r = (ControlFlow.cont (it', z) : ControlFlow _ (alloc.vec.Vec (Option sign.Attempt))) ∧ z.1.val.length = attempts ∧
        (∀ τ, n.val + 1 ≤ τ → z.1.val[τ]? = v.val[τ]?) ∧ z.2.val.length = n.val + 1 ∧ ∀ τ (h : τ < z.2.val.length),
        Option.Rel (fun a x => Sign.AttemptIs role keep (pubOf t x) τ (fun j => (word (1536 * τ + j)).2 + Common.image A (rounded t x 0) j) a) z.2.val[τ] (told τ) ⦄ :=
    fun u' a eu ha => spec_bind (push_eq w a (by omega)) fun w' e4 => (spec_ok _).2 ⟨(u', w'), rfl, by simp [eu, l1], fun τ hτ => by
      simp only [eu]; rw [List.getElem?_set_ne (by omega)]; exact same τ (by omega), by simp [e4, l2], fun j hj => by
      simp only [e4] at hj ⊢
      by_cases c : j < w.val.length
      · rw [List.getElem_append_left c]; exact I j c
      · obtain rfl : j = n.val := by simp at hj; omega
        rw [List.getElem_append_right (by omega)]; simpa using ha⟩
  unfold prepare.Prepare.ready_loop.body
  simp only [en, bind_tc_ok]
  step as ⟨o2, back, e2, hback⟩
  have q := h.attempts n.val (by omega)
  have e3 : o2 = v.val[n.val]'(by omega) := by
    have := same n.val le_rfl
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    rw [e2]; exact Option.some.inj this
  rw [← e3] at q
  generalize told n.val = x at q push
  cases q with
  | none => exact push _ none (by simp [hback]) .none
  | some q => exact spec_bind (attempt_spec (s := s) hk hp hr q) fun a ha => push _ (some a) (by simp [hback]) (.some ha)
end Refine.Helped.Prep
