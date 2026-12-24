import Refine.MoulinHelped.Proof.Channel.Take
import Refine.MoulinHelped.Proof.Packed.FinishBase
open Common Refine.Moulin MoulinMajority MoulinMajority.Check MoulinHelped MoulinHelped.Packed
/-! # Rounds 14 to 17 of a packed batch -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (ClaimIs KsAre MClaim RelationsIs)
open Refine.Helped.Fold (Tab tab_vec tab_slice)
open Refine.Helped.Check (quadAt at_fps kis_fps entry_p entry_q join_bytes d_val dq_val)
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed}

theorem next_coin_spec (R : Round X role n H H' e d x common γ o) (K : KeptAs role H'.l.task H'.l.party o p) {cnt : ℕ} {by'}
    (hf : H'.l.task.rounds.getD n [] = [.sum by' [(false, 8 * cnt)]]) (a c : Usize) (hc : c.val ≤ 32)
    (ha : a.val + 8 * cnt ≤ 40 + 16 * (plan H'.l.task).k1 + 16 * (plan H'.l.task).k2) :
    packed.finish.Packed.next_coin p e d a c ⦃ z => (∃ h, z.2 = { p with h := h } ∧ (Holder role H'.l.task H'.l.party → KsAre h.val cnt
        fun k => quad (γ (n + 1)).sum (8 * k) + ch H'.l.task (vals H'.l.task H'.l.party o) true (a.val + 8 * k))) ∧
      ∀ (H₂ : Here G) (b : MoulinHelped.Message G), H₂.l.task = H'.l.task → H₂.l.party = H'.l.party → b.entry H'.l.party = (if H'.l.party ∈ H'.l.task.dealers.toFinset then
        narrow (ch H'.l.task (vals H'.l.task H'.l.party o) true c.val, 0) else 0) → Helped.PartIs X role H₂ b [.list [(false, 8)]] z.1 ⦄ := by
  have d8 := d_val; have pl := plan_le K.layout.ok
  unfold packed.finish.Packed.next_coin
  refine spec_bind (R.landed.values_sum side_p (M := [(false, 8 * cnt)]) (by rw [R.fields, hf]; rfl) rfl (H.linkAt X x common)
    { pk := fun _ => [] } (H.auditAt X x) common) fun s hs => ?_
  rw [← R.heard] at hs
  have hs' : Fps s.val (8 * cnt) fun k => ((γ (n + 1)).sum k).1 := (holdsIn_p.1 hs).fps.congr fun k _ => by simp [skip, Form.span]
  refine spec_bind K.holds fun b hb => spec_bind (Pₘ := fun q : packed.Packed => ∃ h, q = { p with h := h } ∧ (Holder role H'.l.task H'.l.party → KsAre h.val cnt
    fun k => quad (γ (n + 1)).sum (8 * k) + ch H'.l.task (vals H'.l.task H'.l.party o) true (a.val + 8 * k))) ?_ ?_
  · split
    · have ho : Holder role H'.l.task H'.l.party := of_decide_eq_true (hb ▸ ‹b = true›)
      have sl : s.len.val = 8 * cnt := by simp [hs'.1]
      refine spec_bind (K.own R.early.task.attempts a s.len (by omega)) fun m hm => ?_
      rw [if_pos ho, sl] at hm
      exact spec_bind (Check.quads_spec (by rwa [deref_val]) hm (by omega)) fun h hh => (spec_ok _).2 ⟨h, rfl, fun _ =>
        Tab.congr (R := KIs) hh fun k _ => by rw [ch_quad]; rfl⟩
    · exact (spec_ok _).2 ⟨p.h, rfl, fun u => absurd (hb ▸ decide_eq_true u) ‹_›⟩
  rintro _ ⟨h, rfl, hh⟩
  step as ⟨v, hv⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Check.coin_field_spec R.early.ch.group rfl (F := [(false, 8)]) (.cons (d8 ▸ hv) .nil)) fun f hf' =>
    spec_bind (KeptAs.own (p := { p with h := h }) ⟨K.layout, K.kept⟩ R.early.task.attempts c suite.D (by omega)) fun s1 h1 =>
    spec_bind (entry_if (c := Holder role H'.l.task H'.l.party) (m := 8) (z := narrow (ch H'.l.task (vals H'.l.task H'.l.party o) true c.val, 0)) (by
      split_ifs at h1 ⊢; exacts [(d8 ▸ h1).congr fun k hk => (narrow_ch _ _ _ _ hk).symm, h1]) (by simp)) fun y hy =>
    spec_bind (single_spec f y) fun m hm => (spec_ok _).2 ⟨⟨h, rfl, hh⟩, fun H₂ b ht hs hb =>
      part_one (hf'.move ht (by simp [isTagged]) (by simp)) (fun r u => ?_) hm⟩
  rw [ht, hs] at u
  rw [hy.2 ⟨r, dealer_keeps R.sound K.layout.ok.packed u⟩, Here.entryAt, hs, hb, if_pos (List.mem_toFinset.2 (show _ ∈ H'.l.task.dealers from u))]; rfl
theorem Unkept.of (h : Unkept p) {q : packed.Packed} (e1 : q.kept = p.kept) (e2 : q.kept_q = p.kept_q) (e3 : q.nonces = p.nonces) (e4 : q.tied = p.tied)
    (e5 : q.correlations = p.correlations) (e6 : q.second = p.second) : Unkept q :=
  ⟨e1 ▸ h.kept, e2 ▸ h.keptQ, e3 ▸ h.nonces, e4 ▸ h.tied, e5 ▸ h.correlations, e6 ▸ h.second⟩
theorem coin_round (R : Round X role 12 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 12 p) (a c : Usize) (ha : a.val = 32) (hc : c.val = 16) :
    packed.finish.Packed.next_coin p e d a c ⦃ Sends X role 14 H' γ o ⦄ := by
  have L := S.all.layout; have pl := plan_le L.ok; have := (plan H'.l.task).k1_pos
  refine spec_mono (next_coin_spec R (S.keptAs (by omega)) (cnt := 2 * (plan H'.l.task).k1 - 2) (by' := H'.l.task.partyList)
    (by rw [rounds_eq L.ok.packed, show 8 * (2 * (plan H'.l.task).k1 - 2) = 16 * (plan H'.l.task).k1 - 16 by omega]; rfl) a c (by omega) (by omega)) ?_
  rintro ⟨m, _⟩ ⟨⟨h, rfl, hh⟩, hm⟩
  refine ⟨fun _ u => ?_, S.all.late (by omega) (by omega) rfl rfl rfl (S.all.sigma le_rfl) fun _ => S.all.folded (by omega),
    fun r => ⟨(S.idle r).toUnkept.of rfl rfl rfl rfl rfl rfl, (S.idle r).relations, (S.idle r).folded⟩, fun r => ?_, fun r k => ?_,
    fun k => (S.helper k).of rfl rfl rfl rfl rfl rfl⟩
  · rw [R.next (by omega), rounds_eq L.ok.packed]
    exact hm _ _ rfl rfl (by rw [hc]; rfl)
  · have P := S.plain r
    exact .late (by omega) (fun _ => P.plain (by omega) (by omega)) (fun _ => P.part le_rfl (by omega)) (fun _ => P.fit le_rfl (by omega)) (by omega)
  · have P := S.held r k
    refine .late (by omega) (P.kept (by omega)) (P.keptQ (by omega)) (fun _ => P.part le_rfl (by omega)) (fun _ => P.fit le_rfl (by omega))
      (fun _ => Tab.congr (R := KIs) (hh ⟨r, k⟩) fun k hk => ?_) (by omega) (by omega)
    rw [nth, dif_pos (show k < 6400 by omega), ha]; rfl
theorem coin_round' (R : Round X role 14 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 14 p) (a c : Usize)
    (ha : a.val = 16 * (plan H'.l.task).k1 + 32) (hc : c.val = 24) : packed.finish.Packed.next_coin p e d a c ⦃ Sends X role 16 H' γ o ⦄ := by
  have L := S.all.layout; have pl := plan_le L.ok
  refine spec_mono (next_coin_spec R (S.keptAs (by omega)) (cnt := 2 * (plan H'.l.task).k2) (by' := H'.l.task.partyList)
    (by rw [rounds_eq L.ok.packed, show 8 * (2 * (plan H'.l.task).k2) = 16 * (plan H'.l.task).k2 by omega]; rfl) a c (by omega) (by omega)) ?_
  rintro ⟨m, _⟩ ⟨⟨h, rfl, hh⟩, hm⟩
  refine ⟨fun _ u => ?_, S.all.late (by omega) (by omega) rfl rfl rfl (S.all.sigma (by omega)) (by omega),
    fun r => ⟨(S.idle r).toUnkept.of rfl rfl rfl rfl rfl rfl, (S.idle r).relations, (S.idle r).folded⟩, fun r => ?_, fun r k => ?_,
    fun k => (S.helper k).of rfl rfl rfl rfl rfl rfl⟩
  · rw [R.next (by omega), rounds_eq L.ok.packed]
    exact hm _ _ rfl rfl (by rw [hc]; rfl)
  · have P := S.plain r
    exact .late (by omega) (by omega) (by omega) (fun _ => P.fit (by omega) (by omega)) fun _ _ => P.folded le_rfl (by omega)
  · have P := S.held r k
    refine .late (by omega) (P.kept (by omega)) (P.keptQ (by omega)) (by omega) (fun _ => P.fit (by omega) (by omega)) (by omega)
      (fun _ _ => P.folded le_rfl (by omega)) fun _ => Tab.congr (R := KIs) (hh ⟨r, k⟩) fun k hk => ?_
    rw [nth, dif_pos (show k < 6400 by omega), ha]; rfl

abbrev Both := Array (secret.Secret (alloc.vec.Vec K)) 2#usize
theorem products_of {P : Plan} (hP : Eng.Sized P) {v : alloc.vec.Vec Both} (j : Usize) {y : Both} (hy : v.val[j.val]? = some y) {M : MClaim}
    (h : FoldedIs y P.k2 M) {β : Type} {k : secret.Secret (alloc.vec.Vec K) → Result β} {post : β → Prop}
    (hk : ∀ z : alloc.vec.Vec K, KsAre z.val (2 * P.k2) (P.fourth.masked M 0) → k z ⦃ post ⦄) : (do
      let a ← v.index_usize j
      let s ← Array.index_usize a 0#usize
      let a1 ← v.index_usize j
      let s1 ← Array.index_usize a1 1#usize
      let z ← fold.second_products (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref s1)
      k z) ⦃ post ⦄ := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  simp only [vec_at' v j hj, bind_tc_ok]
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  refine spec_bind (Eng.second_products_spec P hP (by rw [deref_val, hs]; exact h.1) (by rw [deref_val, hs1]; exact h.2)) fun z hz =>
    hk z (Tab.congr (R := KIs) hz fun m _ => (sub_zero _).symm)
theorem masked_less (R : Check.Fold) (c : MClaim) (ρ : ℕ → Kp) (k : ℕ) : R.masked c ρ k = R.masked c 0 k - ρ k :=
  congrArg (· - ρ k) (sub_zero _).symm
theorem fold_round (R : Round X role 13 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 13 p) :
    packed.finish.Packed.fold (X := X.ext) p e d ⦃ Passes X role 15 H' γ o ⦄ := by
  have L := S.all.layout; have pl := plan_le L.ok; have hP := plan_sized L.ok; have C := R.early.ch; have d8 := d_val
  obtain ⟨q1, q2⟩ := pieces_at L; obtain ⟨c0, -, -⟩ := counts_at L
  have f0 := S.all.folded le_rfl; have mx := L.max
  set y := course H'.l.task γ
  set v := vals H'.l.task H'.l.party o
  unfold packed.finish.Packed.fold
  simp only [take_vec, bind_tc_ok, uncurry_apply_pair]
  step as ⟨k1, h1⟩
  step as ⟨k2, h2⟩
  have h1 : k1.val = (plan H'.l.task).k1 := h1 ▸ q1
  have h2 : k2.val = (plan H'.l.task).k2 := h2 ▸ q2
  have ks : (Array.make 2#usize [k1, k2]).val.map (·.val) = [(plan H'.l.task).k1, (plan H'.l.task).k2] := by simp [h1, h2]
  refine spec_bind (R.coin (by rw [rounds_eq L.ok.packed]; rfl)) fun r hr => ?_
  unfold Passes
  rw [show Test H'.l.task γ (15 - 1) = (fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ 14).list).isSome by simp [Test]]
  split at hr
  swap
  · subst hr
    simp only [err_branch, err_back, bind_tc_ok, spec_ok, if_neg ‹_›]
  obtain ⟨ρ, rfl, hρ⟩ := hr
  have hρ : KIs ρ y.r₁ := hρ
  simp only [ok_branch, none_ok, secret_deref, secret_deref_mut, bind_tc_ok, if_pos ‹_ = true›]
  refine spec_bind C.is_party fun b hb => spec_bind (Pₘ := fun z : coins.Work × alloc.vec.Vec Both × alloc.vec.Vec K =>
    z.1.relations = p.work.relations ∧ if role = .follower then z.2.1.val = [] else ∃ a, z.2.1.val = [a] ∧
      FoldedIs a (plan H'.l.task).k2 (c₃ H'.l.task y v (G.point H'.l.party)) ∧
      KsAre z.2.2.val (2 * (plan H'.l.task).k2) ((plan H'.l.task).fourth.masked (c₃ H'.l.task y v (G.point H'.l.party)) 0)) ?_ ?_
  · by_cases r : role = .follower
    · rw [if_neg (by simp [hb, r]), spec_ok, if_pos r]; exact ⟨rfl, f0⟩
    rw [if_pos (by simp [hb, r])]
    obtain ⟨Q, eQ, hQ⟩ := (S.plain r).part (by omega) le_rfl
    obtain ⟨lQ, rfl⟩ := List.getElem?_eq_some_iff.1 eQ
    have pp := (S.plain r).plain (by omega) le_rfl
    have c24 : 24 ≤ (count H'.l.task false).1 := by simp [count]
    rw [vec_at' _ 0#usize lQ, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    have e2 : j2.val = top H'.l.task false := by rw [hj2, hj, c0, hj1, d8]; rfl
    refine spec_bind (Pts.vec_from _ j2 (by rw [pp.1, e2]; exact Nat.sub_le ..)) fun s hs =>
      spec_bind (fold_spec hP ks hQ hρ s (hs ▸ pp.drop j2.val) (by rw [e2]; show 16 ≤ _ - (_ - 24); omega) 0 0) fun a ha => ?_
    step as ⟨w, hw⟩
    rw [f0, List.nil_append] at hw
    have fa : FoldedIs a (plan H'.l.task).k2 (c₃ H'.l.task y v (G.point H'.l.party)) := by
      simpa only [c₃, ch, e2, add_assoc, zero_add] using ha
    exact products_of hP 0#usize (by rw [hw]; rfl) fa fun z hz => (spec_ok _).2 ⟨rfl, by rw [if_neg r]; exact ⟨a, hw, fa, hz⟩⟩
  rintro ⟨w, v1, first⟩ ⟨e1, h3⟩
  have KA := S.keptAs (by omega)
  simp only [uncurry_apply_pair]
  refine spec_bind (KeptAs.holds (p := { p with work := w, parts := alloc.vec.Vec.new _, folded := v1 }) ⟨KA.layout, KA.kept⟩) fun b1 hb1 =>
    spec_bind (Pₘ := fun z : alloc.vec.Vec Both × Array K 1#usize => if Holder role H'.l.task H'.l.party then ∃ a, z.1.val = v1.val ++ [a] ∧
      FoldedIs a (plan H'.l.task).k2 (c₃' H'.l.task y v) ∧ KIs (z.2.val[0]'(by simp)) (c₃' H'.l.task y v).z else z.1 = v1) ?_ ?_
  · by_cases ho : Holder role H'.l.task H'.l.party
    swap
    · rw [if_neg (by simp [hb1, ho]), spec_ok, if_neg ho]
    rw [if_pos (by simp [hb1, ho])]
    have P := S.held ho.1 ho.2
    obtain ⟨⟨Q, eQ, hQ⟩, hz⟩ := P.part (by omega) le_rfl
    obtain ⟨lQ, rfl⟩ := List.getElem?_eq_some_iff.1 eQ
    rw [vec_at' _ 1#usize lQ, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    have ej : suite.D.val * j1.val = 16 * (plan H'.l.task).k1 + 16 := by rw [d8]; omega
    step as ⟨j2, hj2⟩
    step as ⟨j3, hj3⟩
    refine spec_bind (KeptAs.own (p := { p with work := w, parts := alloc.vec.Vec.new _, folded := v1 }) ⟨KA.layout, KA.kept⟩
      R.early.task.attempts j2 j3 (by omega)) fun s hs => ?_
    rw [if_pos ho] at hs
    refine spec_bind (fold_spec hP ks hQ hρ s hs (by omega) (mask2 H'.l.task v) y.τ₂) fun a ha => ?_
    have : v1.val.length ≤ 1 := by rw [if_neg ho.1] at h3; obtain ⟨_, u, -⟩ := h3; simp [u]
    step as ⟨w', hw⟩
    step as ⟨z0, hz0⟩
    refine spec_bind (Eng.first_value_spec _ hP k1 h1 hρ (hz0 ▸ hz) (by rw [deref_val]; exact P.first rfl)) fun z1 hz1 => ?_
    step as ⟨a3, ha3⟩
    rw [if_pos ho]
    refine ⟨a, hw, ?_, by simp only [ha3, Array.set_val_eq, List.getElem_set]; exact hz1⟩
    simpa only [c₃', ch, hj2.trans ej, add_assoc, show ∀ c : ℕ, 16 + (8 + c) = 24 + c by omega] using ha
  rintro ⟨v2, z⟩ h4
  simp only [uncurry_apply_pair]
  refine spec_bind C.group.dealers_spec fun ds hds => spec_bind (C.among dealers_sub (by rwa [deref_val])) fun b2 hb2 =>
    spec_bind (Pₘ := fun s : alloc.vec.Vec K => if role ≠ .follower ∧ H'.l.party ∈ H'.l.task.dealers then
      KsAre s.val (2 * (plan H'.l.task).k2) ((plan H'.l.task).fourth.masked (c₃' H'.l.task y v) 0) else s.val = []) ?_ fun second h5 => ?_
  · by_cases c : role ≠ .follower ∧ H'.l.party ∈ H'.l.task.dealers
    · rw [if_pos (by simp only [hb2, decide_eq_true c])]
      rw [if_pos ⟨c.1, dealer_keeps R.sound L.ok.packed c.2⟩] at h4
      rw [if_neg c.1] at h3
      obtain ⟨a, u1, u2, -⟩ := h4; obtain ⟨a0, u0, -⟩ := h3
      have := products_of hP (v := v2) 1#usize (by rw [u1, u0]; rfl) u2 (k := .ok) fun z hz => (spec_ok z).2 (show if role ≠ .follower ∧
        H'.l.party ∈ H'.l.task.dealers then KsAre z.val _ _ else z.val = [] by rw [if_pos c]; exact hz)
      simpa only [show ∀ m : Result (secret.Secret (alloc.vec.Vec K)), (m >>= fun z => Result.ok z) = m from fun m => bind_pure m] using this
    · rw [if_neg (by simp only [hb2, decide_eq_false c]; simp), spec_ok, if_neg c]; rfl
  step as ⟨j, hj⟩
  step as ⟨j1, hj1⟩
  have : suite.D.val * j1.val = 16 * (plan H'.l.task).k1 + 32 := by rw [d8]; omega
  step as ⟨j2, hj2⟩
  step as ⟨j3, hj3⟩
  have e3 : j3.val = 2 * (plan H'.l.task).k2 := by omega
  refine spec_bind (summed_spec (p := { p with work := w, parts := alloc.vec.Vec.new _, folded := v2, z := z }) R ⟨KA.layout, KA.kept⟩ (by omega)
    (S.all.sigma (by omega)) (fun r => by rw [if_neg r] at h3; obtain ⟨_, -, -, u⟩ := h3; rw [deref_val, e3]; exact u)
    (by rw [deref_val, e3]; exact h5) (by omega)) fun m hm => (spec_ok _).2 ⟨m, rfl, fun _ u => ?_,
      S.all.late (by omega) (by omega) rfl rfl rfl (S.all.sigma (by omega)) (by omega), fun r => ⟨(S.idle r).toUnkept.of rfl rfl rfl rfl rfl rfl,
        e1 ▸ (S.idle r).relations, ?_⟩, fun r => ?_, fun r k => ?_, fun k => (S.helper k).of rfl rfl rfl rfl rfl rfl⟩
  · subst u
    rw [R.next (by omega), rounds_eq L.ok.packed]
    have := hm (H'.sent' (Packed.sentAt H'.l.task γ H'.l.party 15)) ((Packed.sentAt H'.l.task γ H'.l.party 15).body H'.own) rfl rfl (by
      rw [e3, hj2, this, show 8 * (2 * (plan H'.l.task).k2) = 16 * (plan H'.l.task).fourth.len - 16 by show _ = 16 * (_ + 1) - 16; omega]
      show cut _ (ofP (flatten (field4 H'.l.task y v H'.l.party)) + _) = _
      exact congrArg (fun φ => cut _ (ofP (flatten φ) + _)) (funext fun k => by rw [field4, masked_less _ _ (mask4 H'.l.task v)]; rfl))
    rwa [e3, show 8 * (2 * (plan H'.l.task).k2) = 16 * (plan H'.l.task).k2 by omega] at this
  · rw [if_neg fun u : Holder .. => u.1 r] at h4; rw [if_pos r] at h3; exact (congrArg alloc.vec.Vec.val h4).trans h3
  · rw [if_neg r] at h3
    obtain ⟨a, u0, u1, -⟩ := h3
    refine .late (by omega) (by omega) (by omega) (fun _ => (S.plain r).fit (by omega) (by omega)) fun _ _ => ?_
    by_cases k : H'.l.party ∈ H'.l.task.holders
    · rw [if_pos ⟨r, k⟩] at h4; obtain ⟨a', u, -⟩ := h4
      exact ⟨by simp [u, u0, k], a, by simp [u, u0], u1⟩
    · rw [if_neg fun u : Holder .. => k u.2] at h4; subst h4
      exact ⟨by simp [u0, k], a, by simp [u0], u1⟩
  · have P := S.held r k
    rw [if_pos ⟨r, k⟩] at h4; rw [if_neg r] at h3
    obtain ⟨a, u1, u2, u3⟩ := h4; obtain ⟨a0, u0, -⟩ := h3
    exact .late (by omega) (P.kept (by omega)) (P.keptQ (by omega)) (by omega) (fun _ => P.fit (by omega) (by omega)) (by omega)
      (fun _ _ => ⟨⟨a, by simp [u1, u0], u2⟩, u3⟩) (by omega)
end Refine.Helped.Packed
