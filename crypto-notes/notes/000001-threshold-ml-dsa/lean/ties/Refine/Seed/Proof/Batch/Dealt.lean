import Refine.Seed.Proof.Batch.World

/-! # The join, a void and the dealing -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}
variable [varve_keys.Ext] {id : setup.Identity} {k : ext.SigningKey} {b : Slice U8} {ps : Slice log.Post}

theorem seed_owner (w : World H st γ π c m t r) (hn : last st m < 25) :
    sourceOf r.seed = (seedOf (planOf H st γ m) (env H st π) m, π.me, nameOf (planOf H st γ m) m) := by
  have := w.holds.2.2.2.2.2.2.2.1; rwa [if_pos hn] at this

theorem kem_seed_is (w : World H st γ π c m t r) (hn : last st m < 25) :
    count.kem_seed r.seed ⦃ z => wide z.val = (tables H st).kemSeed (nameOf (planOf H st γ m) m) (π.me : F)
      (seedOf (planOf H st γ m) (env H st π) m) ⦄ := by
  have e := seed_owner w hn
  have := w.me
  unfold count.kem_seed
  refine spec_mono (source_wide_spec H.S w.S r.seed 0#u8 0#u16 (by
    have := congrArg (·.2.1) e; simp only [sourceOf] at this; omega)) fun z hz => ?_
  rw [hz]
  have e1 : key r.seed.seed.val = seedOf (planOf H st γ m) (env H st π) m := congrArg (·.1) e
  have e2 : r.seed.owner.val = π.me := congrArg (·.2.1) e
  have e3 : dig r.seed.context = nameOf (planOf H st γ m) m := congrArg (·.2.2) e
  simp only [tables, e1, e2, e3, w.me_val]
  rfl

theorem join_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hl : m.last = none) (b : Slice U8) :
    varve_keys.batch.Member.step r st id b ⦃ o => Outcome H st γ π c t r id k
      (_root_.Seed.Phase.join (planOf H st γ m) (tables H st) (env H st π) m) .TooFew o ⦄ := by
  have n0 : last st m = 0 := by rw [last, hl]; rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    a25, a26⟩ := w.holds
  have ha := w.admits
  have hb : m.batch.val ≤ st.f.val ∧ #m.out ≤ st.f.val ∧ (π.me : F) ∈ active (planOf H st γ m) m := by
    refine ⟨?_, ?_, (active_planOf ..).symm ▸ w.mine⟩
    · rw [w.inv.batch, start]; simp only [Fin.val_ofNat]; have := ha.1; have := ha.2.1; exact (Nat.mod_le _ _).trans (by omega)
    · rw [w.inv.out, start]; exact (List.toFinset_card_le _).trans (by simpa using ha.2.2.2.1)
  have rl : r.last = none := by
    have := last_of (m := m) (r := r.last) (a2.trans rfl); rw [hl] at this; simpa using this
  unfold varve_keys.batch.Member.step
  rw [session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok, if_neg (by simp [w.own])]
  simp only [rl]
  rw [_root_.Seed.Phase.join, if_pos (show m.batch.val ≤ (types st).f ∧ #m.out ≤ (types st).f ∧ (env H st π).me ∈ _ from hb)]
  have kl := w.laws.1
  (try dsimp only); refine spec_bind (kem_seed_is w (by omega)) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (CallsAre.kemKey_is w.S _) ?_; rintro v hv
  rw [hz] at hv
  try simp only [bind_tc_ok, lift, deref_eq]
  have l : v.val.length ≤ 2 ^ 50 := by rw [← Rust.nats_length, hv]; exact ((kl _).1).le.trans (by norm_num)
  refine spec_mono (w.post hk id { m with last := some .join } (context (planOf H st γ m) m .join,
    .join (_root_.Seed.Phase.keyPair (planOf H st γ m) (tables H st) (nameOf (planOf H st γ m) m) (π.me : F)
      (seedOf (planOf H st γ m) (env H st π) m)).1, fun _ => none, fun _ => none) r .Join r.base v.slice
    (Std.Array.empty _).to_slice ⟨rfl, rfl⟩ rfl rfl rfl (.inr (by omega)) rfl w.base (by rw [slice_val, hv]; rfl)
    (by simp [Std.Array.empty, partsBytes]) l (by simp [Std.Array.empty])) ?_
  rintro o ⟨e1, e2⟩
  refine ⟨?_, e2⟩
  rw [e1]
  have n1 : last st { m with last := some .join } = 17 := rfl
  have hv0 := w.inv.unvalued (by omega)
  have hp : t.posted = none := (w.inv.posted (by rw [hl]; nofun)).trans hl
  have hj := w.inv.early (by omega)
  rw [n0] at a8 a16 a17 a22 a23 a24 a26
  simp only [after, hp, if_neg (show ¬ some Step.join = some Step.reveal from nofun)] at a11 a12 a25 ⊢
  refine ⟨a1, rfl, w.base, a4, a5, a6, a7, by rw [n1]; exact a8, a9, by rw [a10, hj]; rfl, by simpa using a11, by simpa using a12,
    by rw [a13]; rfl, by simp [a14, hv0], a15, by rw [n1]; exact a16, by rw [n1]; exact a17, a18, a19, a20, a21,
    by rw [n1]; exact a22, by rw [n1]; exact a23, by rw [n1]; exact a24, a25, by rw [n1]; exact a26⟩



theorem vec_ne16 (a b : alloc.vec.Vec U16) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU16 a b ⦃ r => r = true ↔ nats a.val ≠ nats b.val ⦄ := by
  have key : ∀ u v : List U16, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU16.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact (key _ _ ‹_›) ▸ (spec_ok _).2 (decide_eq_true_iff.trans
      (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff.not.symm)
  · exact (spec_ok _).2 ⟨fun _ h => ‹¬ _› (by simpa using congrArg List.length h), fun _ => rfl⟩

theorem after_self (hp : t.posted = m.last) : after t m = t := by
  cases t; simp only [after] at hp ⊢; rw [← hp]; split <;> simp_all

/-- A void: the member signs the decision void under the batch's name. -/
theorem void_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hn : last st m ≤ 22)
    (hr : m.last ≠ some .reveal) (r' : varve_keys.batch.Member) (hr' : r' = { r with held := r'.held, own := r'.own })
    (h1 : r'.held.val = []) (h2 : r'.own.val = []) (e : Abort) :
    varve_keys.batch.Member.void r' id ⦃ o => Outcome H st γ π c t r id k
      (_root_.Seed.Phase.void (planOf H st γ m) m) e o ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    a25, a26⟩ := w.holds
  have hp := w.inv.posted hr
  generalize r'.held = hd at hr' h1
  generalize r'.own = ow at hr' h2
  subst hr'
  unfold varve_keys.batch.Member.void
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine spec_mono (w.post hk id { m with last := some .decide } (context (planOf H st γ m) m .decide, .decide none,
    fun _ => none, fun _ => none) _ .Decide r.base (Std.Array.empty _).to_slice (Std.Array.empty _).to_slice ⟨rfl, rfl⟩ rfl rfl
    rfl (.inr (by omega)) rfl w.base (by simp [Std.Array.empty, bodyBytes, nats]) (by simp [Std.Array.empty, partsBytes])
    (by simp [Std.Array.empty]) (by simp [Std.Array.empty])) ?_
  rintro o ⟨e1, e2⟩
  refine ⟨?_, e2⟩
  rw [e1]
  have n1 : last st { m with last := some .decide } = 22 := rfl
  simp only [after, if_neg (show ¬ some Step.decide = some Step.reveal from nofun)] at a11 a12 a25 ⊢
  refine ⟨a1, rfl, w.base, a4, a5, a6, a7, by rw [n1, if_pos (by omega)]; rw [if_pos (by omega)] at a8; exact a8, a9, a10,
    by simp [h2], by simp [h1], a13, by rw [n1]; rw [if_congr (Iff.rfl.and (show last st m < 25 ↔ 22 < 25 by omega)) rfl rfl] at a14; exact a14,
    a15, by rw [n1, if_neg (by omega)]; rw [if_neg (by omega)] at a16; exact a16,
    by rw [n1, if_neg (by omega)]; rw [if_neg (by omega)] at a17; exact a17, a18, a19, a20, a21,
    by rw [n1, if_pos (by omega)]; rw [if_pos (by omega)] at a22; exact a22,
    by rw [n1, if_pos (by omega)]; rw [if_pos (by omega)] at a23; exact a23,
    by rw [n1, if_pos (by omega)]; rw [if_pos (by omega)] at a24; exact a24, a25,
    by rw [n1, if_neg (by omega)]; rw [if_neg (by omega)] at a26; exact a26⟩

/-- The valid keys among the joins that the member reads. -/
def joinsOf (H : Calls) (x : F → Option Log.Message) (j : F) : Option (List ℕ) :=
  (x j).bind fun y => if y.body.length = 1568 ∧ H.S.kemValid y.body then some y.body else none

theorem postOf_none {b k s j} (h : j ∉ activeOf st m) : postOf H st π m c b k s j = none := by
  unfold postOf; rw [if_neg h]

theorem joinsIn_heard (hl : m.last = some .join) (b : List ℕ) (j : F) :
    _root_.Seed.Phase.joinsIn (planOf H st γ m) m (heard H st γ π c m b) j =
      joinsOf H (postOf H st π m c b (context (planOf H st γ m) m .join) .join) j := by
  unfold _root_.Seed.Phase.joinsIn heard joinsOf
  rw [active_planOf]
  split
  · cases postOf H st π m c b (context (planOf H st γ m) m .join) .join j with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some, bodyOf]
      by_cases d : y.body.length = 1568 ∧ H.S.kemValid y.body
      · rw [if_pos d, if_pos d]
      · rw [if_neg d, if_neg d]
  · rw [postOf_none ‹_›]; rfl

theorem deal_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hl : m.last = some .join)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .join) .join)) :
    varve_keys.batch.Member.deal r st id ps b ⦃ o => Outcome H st γ π c t r id k
      (_root_.Seed.Phase.deal (planOf H st γ m) (tables H st) (env H st π) m (heard H st γ π c m (nats b.val))) .Order o ⦄ := by
  have hs := w.ok
  have hn := hs.2.1
  have n0 : last st m = 17 := last_some hl
  obtain ⟨H', run0, step0, keys0, hR⟩ := h.reads
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    a25, a26⟩ := w.holds
  have hp : t.posted = some .join := (w.inv.posted (by rw [hl]; nofun)).trans hl
  rw [hp, if_neg (by simp)] at a11 a12
  generalize hx : postOf H st π m c (nats b.val) (context (planOf H st γ m) m .join) .join = x at h hR
  generalize hJ : joinsOf H x = J
  have ej : ∀ j, _root_.Seed.Phase.joinsIn (planOf H st γ m) m (heard H st γ π c m (nats b.val)) j = J j := fun j => by
    rw [joinsIn_heard hl, hx, hJ]
  obtain ⟨G, hG⟩ : ∃ G, G = ps.val.filter fun p => (spanOf b.val p.body).length = 1568 + 0 ∧
    H.S.kemValid ((spanOf b.val p.body).take 1568) := ⟨_, rfl⟩
  have xA : ∀ j, (x j).isSome → j ∈ activeOf st m := fun j a => by
    by_contra d; rw [← hx, postOf_none d] at a; cases a
  have PJ : present (parties st) J = G.map fun p => (pt p.sender, spanOf b.val p.body) := by
    rw [← hJ, show joinsOf H x = fun j => (x j).bind fun y => if y.body.length = 1568 ∧ H.S.kemValid y.body then some y.body
      else none from rfl, hR.present hn (Session.Proof.parties_rises hn), hG, ← filterMap_if]
    refine List.filterMap_congr fun p hp => ?_
    rw [if_pos ((Session.Proof.mem_parties hn).2 (hR.party hn hp))]
    have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (u : List ℕ) (v : F × List ℕ), (P ↔ Q) → v = (pt p.sender, u) →
        Option.map (fun x => (pt p.sender, x)) (if P then some u else none) = if Q then some v else none := by
      intro P Q _ _ u v e ev; subst ev; by_cases d : P
      · rw [if_pos d, if_pos (e.1 d)]; rfl
      · rw [if_neg d, if_neg (mt e.2 d)]; rfl
    refine key _ _ _ _ ?_ rfl
    simp only [msgOf, decide_eq_true_eq, Nat.add_zero]
    constructor <;> rintro ⟨d1, d2⟩ <;> refine ⟨d1, ?_⟩
    · rwa [List.take_of_length_le d1.le]
    · rwa [List.take_of_length_le d1.le] at d2
  have Gs : ∀ p ∈ G, p ∈ ps.val := fun p hp => List.mem_of_mem_filter (hG ▸ hp)
  generalize hD : _root_.Seed.Session.dom (p := Session.model st) () J = D
  have nm : numbers D = nats (G.map (·.sender)) := by
    rw [numbers, ← hD, Session.Proof.rising_dom hn, PJ, nats, List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun p hp => hR.pt_val hn (Gs p hp)
  have JA : ∀ j, (J j).isSome → j ∈ activeOf st m := fun j a => xA j (by
    rw [← hJ] at a; simp only [joinsOf] at a; cases e : x j <;> simp_all)
  have DA : D = activeOf st m ↔ ∀ j ∈ activeOf st m, (J j).isSome := by
    rw [← hD]
    constructor
    · rintro e j hj; rw [← e] at hj; exact (Session.Proof.mem_dom.1 hj).2
    · intro a; ext j; rw [Session.Proof.mem_dom]
      exact ⟨fun d => JA j d.2, fun d => ⟨committee_eq hn ▸ active_sub m d, a j d⟩⟩
  have numbers_inj : ∀ X Y : Finset F, numbers X = numbers Y → X = Y := fun X Y e => by
    rw [← rising_toFinset X, ← rising_toFinset Y, ← numbers_cast X, ← numbers_cast Y, e]
  have lp := hR.length hn
  have hw : ∀ p ∈ ps.val, Within b.val p.body := fun p hp => (hR.within p hp).1
  have hsd : ∀ p ∈ ps.val, p.sender.val < 256 := fun p hp => by have := hR.range p hp; omega
  have own0 : r.own.val = [] := List.map_eq_nil_iff.1 a11
  have held0 : r.held.val = [] := List.map_eq_nil_iff.1 a12
  have hA := active_planOf (H := H) (γ := γ) m m
  unfold varve_keys.batch.Member.deal
  (try dsimp only); refine spec_bind (frame_spec w.S w.big st.n r.base 0#usize (by simp) (by omega) hw hsd) ?_; rintro fr ⟨f1, f2, f3, f4, f5⟩
  simp only [show (0#usize : Usize).val = 0 from rfl, ← hG] at f3 f4 f5
  (try dsimp only); refine spec_bind (vec_ne16 fr.members r.active) ?_; rintro ne hne
  rw [_root_.Seed.Phase.deal]
  by_cases allj : ∀ j ∈ activeOf st m, (J j).isSome
  swap
  · have e1 : ne = true := by
      rw [hne, f3, ← nm, show nats r.active.val = numbers (activeOf st m) from a7]
      exact fun e => allj (DA.1 (numbers_inj _ _ e))
    have c1 : ∃ j ∈ active (planOf H st γ m) m,
        _root_.Seed.Phase.joinsIn (planOf H st γ m) m (heard H st γ π c m (nats b.val)) j = none := by
      obtain ⟨j, hj, d⟩ := not_forall₂.1 allj
      refine ⟨j, by rw [hA]; exact hj, ?_⟩
      rw [ej]; simpa using d
    rw [if_pos c1]
    simp only [e1, if_true]
    exact void_step w hk (by omega) (by rw [hl]; nofun) r rfl held0 own0 .Order
  have e1 : ne = false := by
    rw [Bool.eq_false_iff]; intro a; rw [hne] at a; apply a
    rw [f3, ← nm, DA.2 allj, show nats r.active.val = numbers (activeOf st m) from a7]
  have c1 : ¬ ∃ j ∈ active (planOf H st γ m) m,
      _root_.Seed.Phase.joinsIn (planOf H st γ m) m (heard H st γ π c m (nats b.val)) j = none := by
    rintro ⟨j, hj, d⟩
    rw [hA] at hj
    have := allj j hj
    rw [← ej, d] at this; cases this
  rw [if_neg c1]
  simp only [e1, Bool.false_eq_true, if_false]
  have kl := w.laws.1
  (try dsimp only); refine spec_bind (kem_seed_is w (by omega)) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (CallsAre.kemKey_is w.S _) ?_; rintro v hv
  rw [hz] at hv
  (try dsimp only); refine spec_bind (posted_spec hR hn r.me (by have := w.me; omega) v.slice) ?_; rintro yb hyb
  obtain ⟨ek, hek⟩ : ∃ ek, (_root_.Seed.Phase.keyPair (planOf H st γ m) (tables H st) (nameOf (planOf H st γ m) m) (π.me : F)
    (seedOf (planOf H st γ m) (env H st π) m)).1 = ek := ⟨_, rfl⟩
  replace hv : nats v.val = ek := hv.trans hek
  have ekl : ek.length = 1568 ∧ H.S.kemValid ek := by rw [← hek]; exact kl _
  have ye : yb = true ↔ J (π.me : F) = some ek := by
    rw [hyb, w.pt_me, slice_val, hv, ← hJ]
    simp only [joinsOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨y, hy, e⟩; exact ⟨y, hy, by rw [e]; exact ekl, e⟩
    · rintro ⟨y, hy, -, e⟩; exact ⟨y, hy, e⟩
  have e2 : ((env H st π).me : F) = (π.me : F) := rfl
  by_cases pj : J (π.me : F) = some ek
  swap
  · have c2 : _root_.Seed.Phase.joinsIn (planOf H st γ m) m (heard H st γ π c m (nats b.val)) (env H st π).me ≠
        some (_root_.Seed.Phase.keyPair (planOf H st γ m) (tables H st) (nameOf (planOf H st γ m) m) (env H st π).me
          (seedOf (planOf H st γ m) (env H st π) m)).1 := by rw [e2, ej, hek]; exact pj
    rw [if_pos c2]
    have : yb = false := by rw [Bool.eq_false_iff]; exact fun a => pj (ye.1 a)
    simp only [this, Bool.false_eq_true, if_false]
    refine ret ⟨?_, rfl⟩
    rw [after_self (w.inv.posted (by rw [hl]; nofun))]
    exact w.holds
  have c2 : ¬ _root_.Seed.Phase.joinsIn (planOf H st γ m) m (heard H st γ π c m (nats b.val)) (env H st π).me ≠
      some (_root_.Seed.Phase.keyPair (planOf H st γ m) (tables H st) (nameOf (planOf H st γ m) m) (env H st π).me
        (seedOf (planOf H st γ m) (env H st π) m)).1 := by rw [e2, ej, hek]; exact not_not.2 pj
  rw [if_neg c2]
  have : yb = true := ye.2 pj
  simp only [this, if_true]
  have ejf : _root_.Seed.Phase.joinsIn (planOf H st γ m) m (heard H st γ π c m (nats b.val)) = J := funext ej
  rw [ejf]
  have lm : fr.members.val.length = #(activeOf st m) := by
    rw [← numbers_length, ← DA.2 allj, nm, f3]; simp [nats]
  (try dsimp only); refine spec_bind (sharings_spec (hr := w.ready) fr w.many lm f2) ?_; rintro fr1 ⟨g1, g2⟩
  generalize hm2 : ({ m with joins := some J } : Member F (types st)) = m2
  have jd : Joined H (activeOf st m) J := ⟨fun j => ⟨JA j, allj j⟩, fun j y hy => by
    rw [← hJ] at hy
    obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 hy
    split at e
    · rename_i d; obtain rfl := Option.some.inj e; exact d
    · cases e⟩
  have PA : present (rising (activeOf st m)) J = present (parties st) J :=
    Session.Proof.present_congr (rising_rises _) (Session.Proof.parties_rises hn) fun j a => by
      rw [Session.Proof.mem_rising, Session.Proof.mem_parties hn, ← committee_eq hn]
      exact ⟨fun d => ⟨active_sub m d.1, d.2⟩, fun d => ⟨JA j (by rw [d.2]; rfl), d.2⟩⟩
  have fr2 : Framed H st γ m2 fr1 := by
    subst hm2
    have Gl : ∀ p ∈ G, (spanOf b.val p.body).length = 1568 := fun p hp => by
      have := (List.mem_filter.1 (hG ▸ hp)).2; simp only [decide_eq_true_eq] at this; exact this.1
    refine ⟨w.many, ⟨J, rfl, jd, ?_⟩, ?_, by rw [g1]; exact f1, ?_, g2⟩
    · rw [g1]; dsimp only; rw [f4, show activeOf st { m with joins := some J } = activeOf st m from rfl, PA, PJ, List.map_map]
      exact List.map_congr_left fun p hp => List.take_of_length_le (Gl p hp).le
    · rw [g1]; dsimp only; rw [f5, a4]
      show _ = (H.S.run _ _, _).1
      dsimp only
      congr 1
      rw [show (frameOf (planOf H st γ { m with joins := some J }) { m with joins := some J }).joins = J from rfl, PJ,
        List.flatMap_map]
      exact List.flatMap_congr fun p hp => by rw [hR.pt_val hn (Gs p hp)]
    · rw [g1]; show nats fr.members.val = _; rw [f3, ← nm, DA.2 allj]; rfl
  have A2 : activeOf st m2 = activeOf st m := by rw [← hm2]; rfl
  have hi : r.me.val ∈ numbers (activeOf st m2) := by
    rw [A2, w.me.1]; exact (Session.Proof.mem_numbers (by have := w.me; omega)).2 w.mine
  have so := seed_owner w (by omega)
  have ho : r.seed.owner = r.me := UScalar.eq_of_val_eq (by
    have := congrArg (·.2.1) so; simp only [sourceOf] at this; rw [this, w.me.1])
  have ks : key r.seed.seed.val = seedOf (planOf H st γ m2) (env H st π) m2 := by
    have := congrArg (·.1) so; simp only [sourceOf] at this; rw [this, ← hm2]; rfl
  (try dsimp only); refine spec_bind (deal_model (hH := w.calls) (hr := w.ready) fr2 r.me hi r.seed ho) ?_; rintro o ⟨d, rfl, d1, d2, d3, d4, d5⟩
  rw [w.pt_me, ks] at d1 d2 d3
  simp only [varve_keys.batch.need, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have pl : planOf H st γ m2 = planOf H st γ m := by rw [← hm2]; rfl
  rw [pl] at d1 d2 d3 ks
  refine spec_bind (w.post hk id { m2 with last := some .deal } (context (planOf H st γ m) m2 .deal,
    .deal (_root_.Seed.Phase.dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m2) (env H st π).me
      (seedOf (planOf H st γ m) (env H st π) m2)),
    _root_.Seed.Phase.parts (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m2) (env H st π).me
      (seedOf (planOf H st γ m) (env H st π) m2), fun _ => none) r .Deal fr1.run d.body.slice d.parts.slice
    (by rw [← hm2]; exact ⟨rfl, rfl⟩) rfl rfl rfl (.inr (by omega)) (by rfl) ?_ ?_ ?_ (by simpa using d4) (by simpa using d5)) ?_
  · have := fr2.run; rw [pl] at this; exact this
  · rw [slice_val]; exact d1
  · rw [slice_val]; exact d2
  rintro ⟨reply, self1⟩ ⟨e1, e2⟩
  refine ret ⟨?_, e2⟩
  dsimp only at e1 ⊢
  rw [e1]
  have n1 : last st { m2 with last := some .deal } = 18 := rfl
  have hv0 := w.inv.unvalued (by omega)
  have hj2 : m2.joins = some J := by rw [← hm2]
  obtain ⟨J', hJ', -, fk⟩ := fr2.joined
  rw [hj2] at hJ'; obtain rfl := Option.some.inj hJ'
  rw [n0] at a8 a16 a17 a22 a23 a24 a26
  simp only [after, if_neg (show ¬ some Step.deal = some Step.reveal from nofun)]
  subst hm2
  refine ⟨a1, rfl, fr2.run, a4, a5, a6, a7, by rw [n1]; exact a8, a9, ?_, ?_, ?_, by rw [a13, if_neg (by simp [hv0]), if_neg (by simp [hv0])]; rfl,
    by simp [a14, hv0], a15,
    by rw [n1]; exact a16, by rw [n1]; exact a17, a18, a19, a20, a21, by rw [n1]; exact a22, by rw [n1]; exact a23,
    by rw [n1]; exact a24, a25, by rw [n1]; exact a26⟩
  · show some _ = some _
    dsimp only
    rw [fr2.run, fr2.n, fr2.members, fk, show (fr1.sharings.val.map fun s => (s.degree.val, s.len.val, s.zero)) = _ from fr2.sharings]
    rfl
  · rw [if_pos rfl]; exact d3
  · rw [if_neg (by simp)]; exact a12

end Refine.Seed.Batch.Proof
